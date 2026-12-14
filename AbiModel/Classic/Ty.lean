import AbiModel.Word

/-!
# Classic Solidity ABI types

The types of the Contract ABI Specification (Solidity v0.9.0,
<https://docs.soliditylang.org/en/v0.9.0/abi-spec.html>, "Types"):

- elementary: `uint<M>`, `int<M>`, `address`, `bool`, `fixed<M>x<N>`,
  `ufixed<M>x<N>`, `bytes<M>` and `function`;
- `bytes`, `string`, the fixed-size array `<type>[M]`, the dynamic array
  `<type>[]`, and tuples `(T1,T2,...,Tn)` with `n ≥ 0`.

The synonyms `uint`, `int`, `fixed` and `ufixed` are source names
(`AbiModel.Classic.SolTy`), not ABI types: they map to `uint256`, `int256`,
`fixed128x18` and `ufixed128x18`. The spec's ranges for `M` and `N` are not part
of the type: they are `Ty.wf`.
-/

namespace AbiModel.Classic

inductive Ty where
  /-- `uint<M>`: an `M`-bit unsigned integer. -/
  | uint (m : Nat)
  /-- `int<M>`: an `M`-bit two's complement signed integer. -/
  | int (m : Nat)
  /-- `address`: as `uint160`, but signs as `address`. -/
  | address
  /-- `bool`: as `uint8` restricted to `0` and `1`, but signs as `bool`. -/
  | bool
  /-- `fixed<M>x<N>`: a signed fixed-point number `v` stored as the `M`-bit
      integer `v × 10^N`. -/
  | fixed (m n : Nat)
  /-- `ufixed<M>x<N>`: the unsigned variant of `fixed<M>x<N>`. -/
  | ufixed (m n : Nat)
  /-- `bytes<M>`: `M` bytes. -/
  | fixedBytes (m : Nat)
  /-- `function`: an address (20 bytes) followed by a selector (4 bytes),
      encoded as `bytes24`. -/
  | function
  /-- `bytes`: a dynamic byte sequence. -/
  | bytes
  /-- `string`: a dynamic UTF-8 string. -/
  | string
  /-- `<type>[M]`: `M` elements of the given type. -/
  | sarray (t : Ty) (k : Nat)
  /-- `<type>[]`: any number of elements of the given type. -/
  | darray (t : Ty)
  /-- `(T1,T2,...,Tn)`: a tuple, possibly empty. -/
  | tuple (ts : List Ty)
  deriving Repr, BEq, Inhabited

mutual

/-- The spec's ranges: `0 < M ≤ 256` and `M % 8 = 0` for `uint<M>`/`int<M>`;
    `8 ≤ M ≤ 256`, `M % 8 = 0` and `0 < N ≤ 80` for the fixed-point types;
    `0 < M ≤ 32` for `bytes<M>`. A fixed-size array may be empty (`k = 0`):
    the spec allows it, though the compiler does not. -/
def Ty.wf : Ty → Bool
  | .uint m | .int m => 0 < m && m ≤ 256 && m % 8 == 0
  | .fixed m n | .ufixed m n => 8 ≤ m && m ≤ 256 && m % 8 == 0 && 0 < n && n ≤ 80
  | .fixedBytes m => 0 < m && m ≤ 32
  | .address | .bool | .function | .bytes | .string => true
  | .sarray t _ | .darray t => t.wf
  | .tuple ts => Ty.wfL ts

def Ty.wfL : List Ty → Bool
  | [] => true
  | t :: ts => t.wf && Ty.wfL ts

end

/-- `uint256`, the type of lengths and offsets. -/
abbrev Ty.uint256 : Ty := .uint 256

/-- `int256`. -/
abbrev Ty.int256 : Ty := .int 256

/-- `bytes32`. -/
abbrev Ty.bytes32 : Ty := .fixedBytes 32

end AbiModel.Classic
