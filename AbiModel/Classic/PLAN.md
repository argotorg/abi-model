# Plan: a model of the Classic Solidity ABI

The Classic model formalizes the Contract ABI Specification of Solidity
v0.9.0 (<https://docs.soliditylang.org/en/v0.9.0/abi-spec.html>), with the same
method as the Core model (`AbiModel/Core`): a dependent `Value : Ty → Type`, an
encoder that follows the spec's formal definition, decoders, round-trip
theorems, `#guard`s on the spec's examples, and a differential test against
solc. It lives in `AbiModel/Classic/` under the namespace `AbiModel.Classic`,
and shares `AbiModel.Word` and the FFI `keccak256` with the Core model.

## C0. Types and values (`Ty.lean`, `Val.lean`): done

- `Ty`, mutually with `List Ty` for tuples:
  - elementary: `uint M`, `int M`, `address`, `bool`, `fixed M N`,
    `ufixed M N`, `bytesN M` (`bytes<M>`), `function`;
  - `bytes`, `string`, `sarray t k` (`T[k]`), `darray t` (`T[]`),
    `tuple ts` (`(T1,…,Tn)`, `n ≥ 0`).
- `Ty.WF`: the spec's parameter ranges (`0 < M ≤ 256`, `M % 8 = 0`;
  fixed `8 ≤ M ≤ 256`, `0 < N ≤ 80`; `0 < M ≤ 32` for `bytes<M>`).
  `k = 0` is allowed by the spec but not by the compiler; the model allows
  it, and the generator does not draw it.
- `Value`: `uint M ↦ BitVec M`, `int M ↦ BitVec M` (two's complement),
  `address ↦ BitVec 160`, `bool ↦ Bool`, `fixed`/`ufixed ↦` the integer
  `X × 10^N` as `BitVec M`, `bytes<M> ↦` `M` bytes, `function ↦` 24 bytes,
  `bytes ↦ ByteArray`, `string ↦ String` (encoded by `String.toUTF8`),
  `T[k] ↦` vectors of length `k`, `T[] ↦ List`, tuples `↦` heterogeneous lists.
- The Solidity-to-ABI mapping as a function on a small source-type grammar:
  `address payable` and contracts to `address`, enums to `uint8`, user-defined
  value types to their underlying type, structs to tuples.

## C1. Signatures and selectors (`Sig.lean`): done

- `canon : Ty → String`: canonical names (`uint ↦ uint256`, `int ↦ int256`,
  `fixed ↦ fixed128x18`, `ufixed ↦ ufixed128x18`), tuples as `(T1,…,Tn)`, no
  spaces.
- `selector name ts`: the first 4 bytes of `keccak256(name(canon ts))`.
- `#guard`s on the spec's selectors: `baz` `0xcdcd77c0`, `bar` `0xfce353f6`,
  `sam` `0xa5643bf2`, `f` `0x8be65246`, `g` `0x2289b18c`.

## C2. The encoder (`Encode.lean`): done

- `isStatic`, as the spec defines it: `bytes`, `string`, `T[]` are dynamic;
  `T[k]` and tuples are dynamic when an element is.
- `headWords : Ty → Nat` (in words): 1 for elementary types and for dynamic
  types; the sum of the members for a static `T[k]` or tuple.
- `enc : (t : Ty) → Value t → Wire`, word-level with offsets in **bytes**, so
  that it is the spec's `enc` directly:
  - tuples: `head(X(1)) … head(X(k)) tail(X(1)) … tail(X(k))`, with the
    head of a dynamic member the byte offset of its tail from the start of
    the tuple's encoding;
  - `T[k]` as a `k`-tuple, `T[]` as its length then a `k`-tuple;
  - `bytes`: its length, then the bytes right-padded to a multiple of 32;
    `string`: its UTF-8 bytes as `bytes`;
  - `uint<M>`, `address`: big-endian, left-padded with zeros; `int<M>`:
    sign-extended; `bool`: `0`/`1`; `bytes<M>`, `function`: right-padded;
    fixed types: the integer `X × 10^N` as `int256`/`uint256`.
- First lemmas: the length of a static type's encoding is `headWords` words
  (it depends on the value only for dynamic types), and the encoding of a
  tuple splits into the heads and the tails.
- `#guard`s on the spec's examples, word for word: `baz(69, true)`,
  `bar(["abc", "def"])`, `sam("dave", true, [1, 2, 3])`,
  `f(0x123, [0x456, 0x789], "1234567890", "Hello, world!")` and
  `g([[1, 2], [3]], ["one", "two", "three"])`, including the offsets the page
  lists; and the remark that `g`'s argument encodings do not depend on their
  order.

## C3. A lenient decoder and the round trip (`Decode.lean`, `Roundtrip.lean`)

- `dec`: total, follows offsets from the start of each tuple's encoding, and
  reads past the end as zeros, like the Core model's `decode`.
- Theorem: `dec t (enc t v) = v` under side conditions on the value (lengths
  and offsets fit in a word) and `Ty.WF`. The proof reuses the Core model's
  structure: a placement lemma, here over a list of tuple members.
- Strict mode: a predicate `Strict t W` (offsets as small as possible, no gaps
  or overlaps), with the theorem that `enc` always produces strict-mode data
  (the page states this of the encoder).

## C4. The differential test against solc (`AbiDiff`)

Early, so that the encoder is checked against solc before the decoders grow:

- generate Solidity contracts with, per case, a method returning
  `abi.encode(v)` and an echo method `function echoI(T x) external pure
  returns (T)`; compile with the solc pinned in the flake; run the calls on
  Anvil;
- reuse the harness: generalize `Case`, the runner and the report over the
  model (Core or Classic), and add Classic generators (types and values within
  `Ty.WF`);
- check the spec's examples end to end as fixed cases.

## C5. A strict decoder (`DecodeStrict.lean`, `RoundtripStrict.lean`)

The page does not say what a decoder must check, so this models solc's ABI
coder v2 decoder (its Yul utility functions), not the page:

- bounds: reads past `calldatasize`, offsets and lengths too large, the tail
  of an array past the end;
- value validation: a `uint<M>`, `address`, `bool` or `bytes<M>` word with
  bits outside the type reverts (and `int<M>` that is not sign-extended);
- errors as revert data (empty revert, or `Panic`/`Error` data where solc emits
  them).

Then the same three theorems as for `decStrict` in the Core model:
completeness on canonical input, stability, and refinement of the lenient
decoder. The differential test adds mutated calldata with this decoder as the
oracle, as for the Core model.

## C6. The other encodings

- Errors: `selector(Name(types))` followed by the encoded arguments; the
  built-in `Error(string)` and `Panic(uint256)` (defined in the Solidity docs
  on errors, not on this page).
- Events: `topics[0]` the signature's hash (unless anonymous), indexed
  arguments as topics (at most 3, or 4 when anonymous), the others as the
  data. An indexed dynamic or complex value is the hash of its in-place
  encoding (elements padded to 32 bytes, no lengths).
- Packed mode (`abi.encodePacked`): direct arguments without padding, array
  elements padded, no lengths, structs and nested arrays rejected. Theorem:
  it is not injective (the spec's `("a", "bc")` / `("ab", "c")`), and the
  spec's example `int16(-1), bytes1(0x42), uint16(0x03), "Hello, world!"`
  as a `#guard`.
- The JSON ABI description, if a use for it appears (for example, to drive
  the differential test from solc's `--abi` output).

## C7. Core and Classic

On the fragment the two languages share, `uint256`, `bool`, `uint256[]` and
products, the Core encoding is the Classic encoding: a translation of the Core
types to Classic types and the theorem
`Classic.enc (tr t) (trV v) = Core.encodeBytes t v`. Sums and enums have no
Classic counterpart.

## Order

C0 and C1, then C2 with the spec's examples, then C4 (the encoder against
solc), then C3, C5 and C6, and C7 at the end.

## Decisions

- `string` values are bytes, not Lean `String`s (C0): a decoder can then
  return any byte sequence, valid UTF-8 or not, as calldata may hold;
  `Value.ofString` builds one from a Lean string.
- Fixed-point types are in `Ty` and `Value` (C0), as the integer `v × 10^N`.
  Still open: whether the differential test can check them, since solc does
  not fully support them yet.
- `Ty` derives `BEq` but not `DecidableEq`, which Lean cannot derive for a
  nested inductive (`tuple : List Ty → Ty`); a hand-written instance can
  come when a proof needs it.
- Still open: which solc the differential test pins (the spec is v0.9.0's, so
  solc 0.9.0 if the flake can provide it).
