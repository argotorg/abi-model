# abi-model

A Lean 4 model of Core Solidity's ABI encoding/decoding for **algebraic data
types**, as implemented by
[solcore-rs](https://github.com/argotorg/solcore-rs): its std library
(`std/std.sol`, `std/ABIGeneric.sol`, `std/dispatch.sol`) and the ABI code it
derives for enums (`crates/specialize/src/specialize/derived_abi.rs`). The
project has two parts:

1. a **verified model**: an encoder, a decoder and machine-checked
   **round-trip** theorems (no `sorry`);
2. a **differential test harness** that compiles solcore-rs contracts generated
   from the model, runs them on the EVM and compares the bytes solcore-rs produces
   with the model's prediction.

## What it models

The type universe (`AbiModel/Core/Ty.lean`) is the algebraic core of the ABI plus
dynamic arrays:

- products are right-nested `pair`s;
- the primitive **binary sum** `sum f g` (`std/ABIGeneric.sol`'s `sum<f, g>`), with a
  tag word `0 = inl`, `1 = inr` at every nesting level;
- a derived **multi-constructor enum** `enum n₀ t₀ cs` (solcore-rs
  `derived_abi.rs`), static exactly when its SOP rep `sum<t₀, sum<t₁, …>>` is,
  but with a *single* tag word `keccak256("Name(argSigs)")` (computed by the FFI
  `keccak256`, signatures in `AbiModel/Core/Sig.lean`) and a flat layout: one tag
  word and the widest payload head, `1 + max(h₀, h₁, …)`, where the rep would
  nest one tag word per level;
- `tup` is the ABITuple grouping wrapper;
- **`array a` is a dynamic array** of `a` (element type may itself be dynamic);
- atoms `word`, `bool`, and `unit`.

Values are given by a dependent `Value : Ty → Type` (`AbiModel/Core/Val.lean`).

Encoding is **head/tail canonical**, aligned with the std `ABIEncode.encodeInto`:
`encode t v = encHead t v (headWords t) ++ encTail t v`.

- A static value is written inline in the head.
- A **dynamic node** (array, dynamic sum, enum, or dynamic `tup`) writes one **offset
  word** into the head. The offset points at the node's block in the shared
  tail. An array of dynamic elements gets an inner offset table, like the std
  `abiArrayGet`.
- An array element is laid out as one ABI value (solcore-rs's `ABIElement`,
  `elemWords`): a product element uses `ABITuple`'s layout, inline when static
  and a single offset word when dynamic, so `(uint256, uint256[])[]` has one
  offset per element, as `calldata<array<(uint256, uint256[])>>` expects
  (checked on the EVM; the wire is a `#guard` in `AbiModel/Core/Test/Sanity.lean`).
- A static `sum` writes `[tag | branch]`, padded to the widest branch. A static
  enum writes `[tag | payload]`, padded to the widest payload.
- A dynamic `sum` puts the same padded `[tag | branch head]` block in the tail,
  followed by the branch's tail. The branch's offsets are relative to the tag
  word, as in `ABIGeneric.sol`'s `encodeInto` (`newBase = tail`, branch at
  offset 32).

Offsets are **word-indexed** in `encode`; the std's byte offset is `32 ×` this.
`AbiModel/Core/EncodeAnn.lean` gives the byte-level wire (`encodeBytes`) and proves it
equal to `encode` at unit scale (`encodeAnn_one`), and the wire with every offset
word `× 32` at byte scale (`encodeBytes_eq`, `encodeBytes_length`).

The decoder (`AbiModel/Core/Decode.lean`) is base-relative (it follows offsets),
total (out-of-bounds reads give `0`) and **lenient**: as in solcore-rs, a `sum`
tag `0` means `inl` and any other value `inr`, but where solcore-rs reverts
(truncated input, a `bool` word above `1`, an unknown enum tag) it returns a
value. It is an abstraction of solcore-rs's decoder that agrees with it on
canonical input.

The **strict decoder** `decStrict` (`AbiModel/Core/DecodeStrict.lean`) follows
solcore-rs's calldata decoder step by step, at the byte level. It reads through
a bounded reader (any read or advance past `calldatasize` is
`ABIInputTruncated`, `0x08638556`), checks that the head fits before decoding
(`do_exec`), rejects a `bool` word above `1` (`0x0557dbbf`), an unknown enum tag
(`absurd`, an empty revert) and array lengths whose byte size would wrap. It
accepts what solcore-rs accepts: offsets are arbitrary (non-canonical,
unaligned, shared), padding and trailing bytes are not checked, and any nonzero
`sum` tag is `inr`. Its `#guard`s are in `AbiModel/Core/Test/Strict.lean`; it is the oracle
of the mutated-calldata calls of the differential test, and
`decStrict_encodeBytes` proves that it accepts every canonical encoding.

### Differences from the Haskell Solcore

The model first followed the Haskell Solcore
([argotorg/solcore](https://github.com/argotorg/solcore)), whose ABI differs
from solcore-rs in three places (compared at `b1161992`):

- **Static enum width.** Its derived `ABIAttribs` forwards to the rep, so a
  static enum reserves `1 + max(h₀, 1 + max(h₁, …))`, one unused word per
  nesting level. solcore-rs reserves `1 + max(h₀, h₁, …)`, which the model now
  follows; enums with three or more constructors encode differently.
- **Padding.** solcore-rs zeroes the padding after a short sum branch or enum
  payload (`zeroize_memory`); the Haskell std leaves memory as it was.
- **Unknown enum tags.** The Haskell decoder takes the last constructor as the
  default; solcore-rs reverts.


## The theorems and the checks

`AbiModel/Core/Roundtrip.lean` proves the retraction law (T1) — decoding a canonical
encoding recovers the value — for **every type**, static and dynamic (arrays,
dynamic sums, tuples and enums, with the offset indirection), in the
base-relative model:

```lean
-- static types: no offsets, so no length bound
theorem decode_encode_static (t : Ty) (hst : isStatic t = true) (v : Value t)
    (hfit : Fits t v) : decode t (encode t v) = v

theorem decodeAll_encode_static (t : Ty) (hst : isStatic t = true) (v : Value t)
    (hfit : Fits t v) : decodeAll t (encode t v) = some v

-- all types
theorem decode_encode_fits (t : Ty) (v : Value t) (hfit : Fits t v)
    (hlen : (encode t v).length < 2 ^ 256) : decode t (encode t v) = v

-- dynamic types (the case the offset machinery is for)
theorem decode_encode_dynamic : ∀ (t : Ty), isStatic t = false → ∀ (v : Value t),
    Fits t v → (encode t v).length < 2 ^ 256 → decode t (encode t v) = v
```

The general theorem rests on the placement lemma `decAt_place`: if a value's head
(written with tail cursor `tb`) sits at `base + ho` in the wire and its tail at
`base + tb`, the base-relative decoder recovers the value. That lemma follows each
offset word to the tail block it points at. Its static counterpart `decAt_static`
needs no tail. Both rest on the structural lemmas `encHead_length`,
`encTail_nil_of_static`, `encHead_static_tb_irrel` and `decAt_shift` (decoding is
invariant under prepending a prefix and shifting the base). The enum cases go
through the per-constructor `arm*_of` lemmas.

`AbiModel/Core/RoundtripStrict.lean` proves the same law for the strict, byte-level
decoder: solcore-rs's decoder, run on the byte-level encoding of `v` as a public
method's arguments, succeeds with `v`. None of its checks fires on canonical
input (every read is in bounds, every bool word is `0`/`1`, every enum tag is a
constructor's, every array length passes the overflow checks):

```lean
theorem decStrict_encodeBytes (t : Ty) (v : Value t) (hfit : Fits t v)
    (hlen : 32 * (encode t v).length < 2 ^ 256) :
    decStrict t (Input.ofWire (encodeBytes t v)) = .ok v
```

Its placement lemma `decS_place` is `decAt_place` at the byte level: heads and
tails at byte scale (`annHead 32`, offsets in bytes), positions `32 ×` word
indices, and every read and advance shown to be within the input. The length
bound is in bytes, since the byte offsets must not wrap.

The decoder is also **stable**: whatever it returns, from any input, canonical
or not, re-encodes into input it accepts and decodes back to the same value.

```lean
theorem decStrict_stable {t : Ty} {I : Input} {v : Value t} (htags : TagsOK t)
    (h : decStrict t I = .ok v) (hlen : 32 * (encode t v).length < 2 ^ 256) :
    decStrict t (Input.ofWire (encodeBytes t v)) = .ok v
```

It rests on `decStrict_fits`: a decoded value satisfies `Fits`, because the
decoder itself rejects array lengths at or above `~0 / 32`. Two hypotheses
remain. `TagsOK t` (every enum in the type has distinct constructor tags) is a
property of the type, where `Fits` states it for the enums on a value's path.
And the re-encoding must fit in a word: offsets in the input may be shared
(several heads pointing at one tail), so a decoded value's canonical encoding
can be much larger than the input it came from.

Finally, the strict decoder **refines** the lenient one. `decLax`
(`AbiModel/Core/DecodeStrict.lean`) is `decode`'s semantics on the byte-level input:
total reads, a nonzero bool is `true`, a nonzero sum tag is `inr`, an unknown
enum tag is the last constructor. Where `decStrict` succeeds, `decLax` returns
the same value, so `decStrict` is `decLax` with checks added; on canonical
input all three decoders agree (`decoders_agree`).

```lean
theorem decStrict_refines {t : Ty} {I : Input} {v : Value t}
    (h : decStrict t I = .ok v) : decLax t I 0 0 = v
```

The refinement is stated against `decLax` rather than the word-level `decode`
because on arbitrary input the two do not read the same offsets: `decode` takes
an offset word as a word index, the byte-level decoders as a byte count, and
only the encoding's structure says which words are offsets.

### Side conditions

`Fits t v` collects the value-level side conditions: array lengths are below
`2^251 - 1`, solcore-rs's decoder bound `length < ~0 / 32` (which also keeps
them in a word), and every enum on the value's path has pairwise-distinct constructor tags (without
it, e.g. `enum "A" word (last "A" word)` decodes `inr 5` as `inl 5`).

The general and dynamic theorems additionally assume
`(encode t v).length < 2 ^ 256`. Dynamic nodes write their tail position as an
offset *word*, i.e. modulo `2^256`, and the decoder reads it back with `.toNat`; the
round trip holds only if no offset wraps. Every offset points inside the wire, so
bounding the wire's length bounds all of them. Without it, e.g. a
`pair (array word) (array word)` whose first array has more than `2^256` elements
writes a wrapped offset for the second array, which then decodes from the wrong
place. The static theorems need no such bound because static types write no
offsets. The array-length condition in `Fits` is separate: an `array unit` of
length `2^256` has a tiny encoding (zero-width elements) but its length word wraps
to `0`. Neither condition excludes anything real: no calldata or memory comes near
`2^256` bytes.

The converse (a _section_ `encode ∘ decode = id`) is **false** for the lenient
decoder — a non-canonical tag decodes as `inr` (or, for an enum, as the last
constructor) and re-encodes canonically, so the model is deliberately
non-injective, matching the real decoder.

### Assumptions about keccak256

Enum tags come from the FFI `keccak256` (see below), an `opaque` function the
proofs cannot look inside. The theorems therefore hold for **any** function the
opaque constant might denote. Their only assumption about the hash is the
distinct-tags condition in `Fits`:

- **Local collision-freeness.** Only the signature strings `"Name(argSigs)"` of
  the constructors of the enums a value passes through must hash to distinct
  words. This is not a global injectivity assumption about keccak, which would be
  false (all byte strings map to 256 bits) and, as an axiom, inconsistent. It
  holds when the signatures are distinct (solcore rejects duplicate constructor
  names) and keccak has no collision among them, the standard cryptographic
  assumption.
- **No new axioms.** The assumption is a hypothesis of the theorems, not an
  axiom: `#print axioms` lists only `propext`, `Classical.choice` and
  `Quot.sound`.
- **Checking it needs native code.** Because the function is opaque, the
  condition can't be discharged by `decide`. For concrete enums it is checked by
  evaluating the FFI natively, which trusts the C implementation (SHA3IUF) and
  its agreement with EVM Keccak, as tested by the known answers in
  `AbiTest/Keccak.lean`.

### Concrete checks

`AbiModel/Core/Test/Sanity.lean` complements the theorems with a battery of `#guard`s, each
of which fails at elaboration unless it holds: round trips on concrete values and
exact wire layouts. Checks involving enums evaluate tags, i.e. the FFI, which
needs native code: `AbiModel/Core/Test/Enum.lean` checks enum
round trips and wires, including the wire of solcore-rs's `rtS2` test and the tags
and selector from its E2E expectations (`tests/e2e/abi-sum-roundtrip`). `AbiTest/Keccak.lean` checks the
FFI `keccak256` against OpenSSL known answers. The whole project builds with
**no `sorry`**.

## Project layout

| path                                  | contents                                                          |
| ------------------------------------- | ----------------------------------------------------------------- |
| `AbiModel/Word.lean`                  | `Word := BitVec 256`, `Wire := List Word` (shared)                |
| `AbiModel/FFI/Keccak.lean`            | `keccak256` via FFI (`keccakWord`, `selector`) (shared)           |
| `AbiModel/Core.lean`                  | the Core Solidity model (imports `AbiModel/Core/*`)               |
| `AbiModel/Core/Ty.lean`               | `Ty`/`Ctors` (+ `array`, `enum`), `isStatic`, `headWords`         |
| `AbiModel/Core/Val.lean`              | `Value : Ty → Type` (dependent; `array a ↦ List`)                 |
| `AbiModel/Core/Sig.lean`              | ABI signature strings (`sigStr`) and enum tags (`ctorTag`)        |
| `AbiModel/Core/External.lean`         | the external ABI boundary (`isExternal`) and selectors (`extSig`) |
| `AbiModel/Core/Encode.lean`           | head/tail `encode` with word offsets (`encHead`/`encTail`)        |
| `AbiModel/Core/EncodeAnn.lean`        | byte-offset encoder with word roles (`encodeBytes`)               |
| `AbiModel/Core/Decode.lean`           | base-relative `decode` following offsets (`decAt`/`decSeq`)       |
| `AbiModel/Core/DecodeStrict.lean`     | byte-level strict decoder `decStrict`, as solcore-rs's            |
| `AbiModel/Core/Roundtrip.lean`        | round-trip theorems (T1), static and dynamic, and their lemmas    |
| `AbiModel/Core/RoundtripStrict.lean`  | completeness, stability and refinement of `decStrict`             |
| `AbiModel/Core/Test.lean`             | the Core model's tests (imports `AbiModel/Core/Test/*`)           |
| `AbiModel/Core/Test/Check.lean`       | `rt`/`wireIs` Boolean checks used by the `#guard`s                |
| `AbiModel/Core/Test/Sanity.lean`      | `#guard` round-trip and exact-wire battery                        |
| `AbiModel/Core/Test/Enum.lean`        | enum `#guard`s: tags, wires, round trips                          |
| `AbiModel/Core/Test/Strict.lean`      | `decStrict` `#guard`s: canonical input, reverts, accepted input   |
| `AbiModel/Classic.lean`               | the Classic Solidity model (imports `AbiModel/Classic/*`)         |
| `AbiModel/Classic/PLAN.md`            | the plan of the Classic model (C0–C7)                             |
| `AbiModel/Classic/Ty.lean`            | the spec's ABI types and their ranges (`Ty.wf`)                   |
| `AbiModel/Classic/Val.lean`           | `Value : Ty → Type`                                               |
| `AbiModel/Classic/Sig.lean`           | canonical names, selectors, source types (`SolTy.toAbi`)          |
| `AbiModel/Classic/Encode.lean`        | the spec's `enc` (byte offsets), `isStatic`, `headWords`, lengths |
| `AbiModel/Classic/Test/Sig.lean`      | `#guard`s: names, ranges, mapping, the spec's selectors           |
| `AbiModel/Classic/Test/Encode.lean`   | `#guard`s: the spec's example calldata, one check per rule        |
| `c/ffi.c`, `c/sha3/`                  | C glue and the vendored SHA3IUF Keccak implementation             |
| `AbiTest/Keccak.lean`                 | Keccak known-answer `#guard`s                                     |
| `AbiDiff/Solc.lean`        | renders cases as a solcore-rs contract with E2E directives      |
| `AbiDiff/Cases.lean`       | hand-picked cases, one per layout rule                           |
| `AbiDiff/Gen.lean`         | Plausible generators and shrinkers for random cases              |
| `AbiDiff/Runner.lean`      | runs batches through solcore-rs, bisects compile failures, shrinks |
| `AbiDiff/Report.lean`      | the Markdown report (`out/report.md`)                            |
| `AbiDiff/Main.lean`        | `abidiff` command-line entry point                               |
| `Main.lean`                | `abitest`: a small wire-level round-trip check                   |
| `scripts/diff-solcore.sh`  | builds and runs `abidiff`                                        |
| `scripts/run-solcore-rs.sh`| compiles one generated contract and runs its calls on Anvil      |
| `flake.nix`, `flake.lock`  | pins solcore-rs and the tools the differential test needs        |
| `.github/workflows/`       | CI: `lake build`, and the differential test against solcore-rs   |

`AbiModel.FFI.keccak256 : ByteArray → ByteArray` is Ethereum's Keccak-256
(original padding, as the `KECCAK256` opcode, not FIPS SHA3-256), implemented in
C following the approach of EVMYulLean's `EvmYul/FFI`. It is `opaque`, so proofs
see it as an uninterpreted function. The interpreter cannot call it, so
`#eval`/`#guard` on it only work in modules built with
`precompileModules := true`, as both libraries are: `AbiTest`
(`AbiTest/Keccak.lean`) holds its known-answer `#guard`s, checked against
`openssl dgst -keccak-256`, and `AbiModel` the enum checks that evaluate tags
(`AbiModel/Core/Test/Enum.lean`, `AbiModel/Core/Test/Strict.lean`).

Lake targets (`lakefile.lean`):

| target      | kind    | notes                                                           |
| ----------- | ------- | --------------------------------------------------------------- |
| `AbiModel`  | library | the models, their theorems and tests (`precompileModules`)      |
| `AbiTest`   | library | the FFI's known answers (`precompileModules`)                   |
| `AbiDiff`   | library | the differential harness                                        |
| `libabiffi` | C lib   | `c/ffi.c` + `c/sha3/sha3.c`, linked into the targets above      |
| `abitest`   | exe     | `Main.lean`; also the `lake test` driver                        |
| `abidiff`   | exe     | `AbiDiff/Main.lean`                                             |

## Dependencies

**Lean side**

- Lean `v4.33.0` (pinned in `lean-toolchain`; `elan` installs it).
- [Plausible](https://github.com/leanprover-community/plausible) `v4.33.0`, for
  random generation and shrinking (pinned in `lake-manifest.json`).
- A C compiler (`cc`), to build the Keccak FFI library.

**Differential test** (all provided by `flake.nix`)

- [solcore-rs](https://github.com/argotorg/solcore-rs), from the flake input
  `solcore-rs` (pinned in `flake.lock`). The flake builds its `solcore`
  compiler with the Rust toolchain of its `rust-toolchain.toml`; its `std`
  sources are passed to the compiler with `--std-root`.
- `solc` (compiles the generated Yul to bytecode), `anvil` (Foundry; runs the
  contracts), `curl` and `jq` (JSON-RPC), `git`, `elan`, `coreutils`.

The flake exports three variables used by the scripts: `SOLCORE` (the compiler
binary), `SOLCORE_STD` (the std library root) and `SOLCORE_REV` (the pinned
revision, shown in the report). Each keeps a value already set in the
environment, so a local build can be tested with, e.g.,
`SOLCORE=../solcore-rs/target/debug/solcore SOLCORE_STD=../solcore-rs/std nix run .#diff`.

## Building and the Lean checks

Without Nix, with `elan` and a C compiler installed:

```sh
lake build   # the model, the theorems, the #guard batteries and AbiDiff
lake test    # runs abitest (exit code 0 on success)
```

`lake build` is itself a test: the theorems are checked, and each `#guard` in
`AbiModel/Core/Test/Sanity.lean`, `AbiTest/Keccak.lean`, `AbiModel/Core/Test/Enum.lean` and
`AbiDiff/Gen.lean` fails the build if it does not hold.

With Nix, the same commands work inside the development shell:

```sh
nix develop
lake build
lake test
```

## Differential tests against solcore-rs (Nix)

For each case (a model type `T` and a value `v` of it), `abidiff` generates
two solcore-rs methods and the calls that check them against the model:

- `caseI()` returns `abi_encode(v)` for `v` built in memory, and must return
  the model's encoding (`encodeBytes`) as `memory<bytes>`. This checks the
  encoder.
- `echoI(x: T) returns (T) { return x; }` is called with the selector followed
  by the model's encoding of `v` as calldata, and must return those argument
  bytes unchanged: the dispatcher decodes them and re-encodes the result. This
  checks the decoder on canonical input. It is generated only when solcore-rs
  accepts `T` as a public parameter (`AbiModel.isExternal`,
  `AbiModel/Core/External.lean`): `uint256`, `bool`, `memory<DynArray<uint256>>`,
  products of these without `()`, and derived enums (whose payloads may hold
  sums and `()`, but no `ABITuple`). Sums, `ABITuple` and `()` are rejected by
  its dispatch ABI. The selector signature is the one solcore-rs derives
  (`AbiModel.extSig`): products are flattened into one tuple, and an enum signs
  as its generic representation, the model's `sigStr`, e.g.
  `enum E { A(uint256), B(bool, uint256), C }` as `sum(uint256,sum(bool,uint256,))`.
- the same `echoI` is also called on **mutated calldata**, with the strict
  decoder `decStrict` as the oracle: if it decodes the mutated arguments to
  `v'`, the call must return `encodeBytes v'`, and if it fails, the call must
  revert with that error's data. The mutations (`AbiDiff.Case.mutations`) are
  derived from the roles of the canonical words: an offset `+ 1` (unaligned) or
  `2^256 - 1`, a length `+ 1` or `2^255`, a sum tag `7`, an unknown enum tag, a
  data word `2`, dirty padding, the input truncated by one byte or to less than
  the head, and a trailing word. At most 15 per case.

Each batch of cases is one
contract, compiled with `solcore --emit-yul` and `solc`, deployed on Anvil
(`osaka`, as solcore-rs's E2E tests) and called over JSON-RPC
(`scripts/run-solcore-rs.sh`). `abidiff` starts one Anvil per run; set
`ABIDIFF_RPC` to use a node that is already running.

Run from the repository root:

```sh
nix run .#diff                                 # the fixed cases (AbiDiff/Cases.lean)
nix run .#diff -- --random --seed 7 --n 100    # 100 random cases, shrunk on failure
nix run .#diff -- --help                       # all options
```

Options (everything after `--` is passed to `abidiff`):

| option        | default | meaning                                              |
| ------------- | ------- | ---------------------------------------------------- |
| `--random`    | off     | random cases instead of the fixed ones               |
| `--seed S`    | clock   | seed for the random cases (same seed, same cases)    |
| `--n N`       | 50      | number of random cases                               |
| `--depth D`   | 3       | maximum depth of the generated types                 |
| `--batch B`   | 25      | cases per compiled contract                          |
| `--no-shrink` | off     | do not shrink diverging random cases                 |
| `--out DIR`   | `out`   | output directory                                     |

Set `SOLC_OPTIMIZE=1` to compile with the `solc` optimizer (it only changes
gas, and it is slow on large batches).

Choosing the solcore-rs revision:

```sh
nix run .#diff --override-input solcore-rs github:argotorg/solcore-rs   # current main
nix run .#diff --override-input solcore-rs path:../solcore-rs           # a local checkout
nix flake update solcore-rs                                             # move the pin to main
```

Inside `nix develop` the driver can also be run directly:
`scripts/diff-solcore.sh [options]`.

### Results

Each case ends as:

- **agree**: solcore-rs returned exactly the predicted bytes;
- **diverge**: one of the case's calls returned other bytes, or reverted (the
  report says which: encoding or echo). Random cases are
  shrunk with Plausible's `Shrinkable`;
- **compile-fail**: solcore-rs rejected the generated source. A batch that
  does not compile is bisected to find the offending cases.

The output directory contains:

- `report.md`: a summary per area (static, dynamic, arrays, sums, `ABITuple`,
  enums, and `calldata` for the cases with an echo call),
  and for each divergence the generated source and a word-by-word table, with
  every word labelled offset / tag / length / data / padding;
- `regressions/caseN/main.sol`: one contract per divergence. Its leading
  comment block is a solcore-rs E2E scenario (`#[scenario]`, `#[deploy]`,
  `#[raw(…) -> success(…)]`), so the directory can be copied as is to
  solcore-rs's `tests/e2e/` and run with
  `E2E=1 cargo test -p solcore-yul --test e2e`;
- `batches/batchK/`: the generated contract (in the same format), its calldata
  (`calls`), the call results (`out.jsonl`) and the compiler logs (`work/`).

`abidiff` exits with `1` if any case diverges or fails to compile.

Random cases are generated type-first from the fragment the std can encode
(`AbiDiff.supported`; arrays are restricted to `memory<DynArray<uint256>>`), so
the generated source is well typed by construction.

### Agreement with solcore-rs

At the pinned solcore-rs (`7d81b8d`) all cases agree, encoding and echo: the
28 fixed cases (15 with an echo call), and the random runs with seeds 7
(N = 100), 2 (N = 150) and 11 (N = 150, depth 4), 260 of whose 400 cases have
an echo call.

## Bugs found

Bugs found by the differential tests in the Haskell Solcore
([argotorg/solcore](https://github.com/argotorg/solcore)), the target of the
harness before it moved to solcore-rs:

| #   | Solcore rev | Component                                    | Symptom                                                                                                                                                        | Found by                                                     | Status                                                                      |
| --- | ----------- | -------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------ | --------------------------------------------------------------------------- |
| 1   | `a7b7afb`   | `ABIEncode<ABITuple<tuple>>` (`std/std.sol`) | A dynamic `ABITuple` writes its offset to `basePtr` instead of `basePtr + offset`, overwriting the first word of the enclosing region (a field, or a sum's tag) | `nix run .#diff` (fixed cases; random cases with `--seed 2`) | Fixed: solcore#620, solcore-rs#90 ([bug001](bugs-found/bug001/README.md)) |
| 2   | `a7b7afb`   | `SigString` resolution (`std/dispatch.sol`)  | An enum constructor with a `memory<DynArray<t>>` field gets the tag `keccak256("Name(<method>)")`: the `Generic` default `SigString` is picked without a `Generic` instance and signs as the enclosing method's name | `nix run .#diff` (fixed cases)                               | Not present in solcore-rs `f11d56f` (the tag is `keccak256("B(uint256[])")`) ([bug002](bugs-found/bug002/README.md)) |

## Continuous integration

- `lean_action_ci.yml`: `lake build` and `lake test`, without Nix, on every
  push and pull request.
- `solcore_diff.yml`: the fixed cases and 100 random cases (seeded with the run
  number) against the pinned solcore-rs on every push to `main` and every pull
  request, and also against the current solcore-rs main weekly and on manual
  runs. The Nix store is cached (`cache-nix-action`, keyed by the flake's pins,
  with the `solcore` build kept as a GC root), as are elan's toolchain and the
  lake build (`actions/cache`), so a run rebuilds `solcore` only when the pins
  move. The reports go to the job summary, and the reports, regressions and
  batches are uploaded as artifacts.
