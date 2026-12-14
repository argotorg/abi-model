import AbiModel.Classic.Ty

/-!
# Classic Solidity ABI values

`Value t` is the type of the values of the ABI type `t`:

- `uint<M>`, `int<M>`: `M`-bit vectors (an `int<M>` is read in two's complement);
- `address`: 160 bits; `bool`: `Bool`;
- `fixed<M>x<N>`, `ufixed<M>x<N>`: the `M`-bit integer `v × 10^N` that stands
  for the number `v` (the spec encodes exactly this integer);
- `bytes<M>`: `8 × M` bits, the first byte the most significant; `function`:
  192 bits (`bytes24`: the address, then the selector);
- `bytes`, `string`: byte lists. A `string` is its UTF-8 encoding, which the
  spec encodes as `bytes`; keeping bytes, not a Lean `String`, lets a decoder
  return any byte sequence, valid UTF-8 or not, as calldata may hold;
- `<type>[k]`: lists of length `k`; `<type>[]`: lists;
- tuples: one value per member (`Values`), nested pairs ending in `Unit`.
-/

namespace AbiModel.Classic

mutual

@[reducible] def Value : Ty → Type
  | .uint m | .int m => BitVec m
  | .address => BitVec 160
  | .bool => Bool
  | .fixed m _ | .ufixed m _ => BitVec m
  | .fixedBytes m => BitVec (8 * m)
  | .function => BitVec 192
  | .bytes | .string => List UInt8
  | .sarray t k => { xs : List (Value t) // xs.length = k }
  | .darray t => List (Value t)
  | .tuple ts => Values ts

/-- The values of a tuple's members. -/
@[reducible] def Values : List Ty → Type
  | [] => Unit
  | t :: ts => Value t × Values ts

end

/-- A `string` value from a Lean string: its UTF-8 bytes. -/
def Value.ofString (s : String) : Value .string := s.toUTF8.toList

/-- A `bytes` value from a Lean string's UTF-8 bytes (e.g. `"dave"`). -/
def Value.bytesOfString (s : String) : Value .bytes := s.toUTF8.toList

/-- A `bytes<M>` value from the first `M` bytes of a string (zeros if it is
    shorter), the first byte the most significant: `bytes3` `"abc"` is
    `0x616263`. -/
def Value.fixedBytesOfString (m : Nat) (s : String) : Value (.fixedBytes m) :=
  BitVec.ofNat (8 * m)
    (((s.toUTF8.toList.take m) ++ List.replicate (m - s.toUTF8.size) 0).foldl
      (fun (acc : Nat) (b : UInt8) => acc * 256 + b.toNat) 0)

-- the arguments of the spec's examples have these types
example : Value (.tuple [.uint 32, .bool]) := (69, true, ())
example : Value (.tuple [.sarray (.fixedBytes 3) 2]) :=
  (⟨[Value.fixedBytesOfString 3 "abc", Value.fixedBytesOfString 3 "def"], rfl⟩, ())
example : Value (.tuple [.bytes, .bool, .darray .uint256]) :=
  (Value.bytesOfString "dave", true, [1, 2, 3], ())
example : Value (.tuple [.darray (.darray .uint256), .darray .string]) :=
  ([[1, 2], [3]], [Value.ofString "one", Value.ofString "two", Value.ofString "three"], ())

#guard Value.fixedBytesOfString 3 "abc" == 0x616263#24
#guard Value.fixedBytesOfString 10 "1234567890" == 0x31323334353637383930#80
#guard Value.fixedBytesOfString 4 "ab" == 0x61620000#32

end AbiModel.Classic
