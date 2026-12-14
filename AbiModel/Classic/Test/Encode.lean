import AbiModel.Classic.Encode

/-!
Checks of the encoder: the spec's examples ("Examples" and "Use of Dynamic
Types"), compared hex digit for hex digit with the calldata the page gives,
and one check per encoding rule. The calls evaluate selectors, i.e. the FFI
`keccak256` (native code).
-/

namespace AbiModel.Classic

/-- A word as 64 hex digits. -/
def hexWord (w : Word) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  String.ofList (List.replicate (64 - s.length) '0') ++ s

/-- The calldata of `name(vs)` as `0x`-prefixed hex. -/
def callHex (name : String) (ts : List Ty) (vs : Values ts) : String :=
  let (sel, W) := callData name ts vs
  let s := String.ofList (Nat.toDigits 16 sel.toNat)
  "0x" ++ String.ofList (List.replicate (8 - s.length) '0') ++ s ++ String.join (W.map hexWord)

/-- Words given as hex strings, e.g. the rows of the spec's tables. -/
def words (ws : List String) : Wire :=
  ws.map fun s => BitVec.ofNat 256 (s.foldl (fun n c =>
    n * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)) 0)

abbrev bytesV := Value.bytesOfString
abbrev strV := Value.ofString
abbrev fbV := Value.fixedBytesOfString

/-! ### The spec's examples -/

-- `baz(69, true)`
#guard callHex "baz" [.uint 32, .bool] (69, true, ()) ==
  "0xcdcd77c0" ++
  "0000000000000000000000000000000000000000000000000000000000000045" ++
  "0000000000000000000000000000000000000000000000000000000000000001"
-- its return value `false`
#guard encArgs [.bool] (false, ()) == [0]

-- `bar(["abc", "def"])`
#guard callHex "bar" [.sarray (.fixedBytes 3) 2] (⟨[fbV 3 "abc", fbV 3 "def"], rfl⟩, ()) ==
  "0xfce353f6" ++
  "6162630000000000000000000000000000000000000000000000000000000000" ++
  "6465660000000000000000000000000000000000000000000000000000000000"

-- `sam("dave", true, [1, 2, 3])`
#guard callHex "sam" [.bytes, .bool, .darray .uint256] (bytesV "dave", true, [1, 2, 3], ()) ==
  "0xa5643bf2" ++
  "0000000000000000000000000000000000000000000000000000000000000060" ++
  "0000000000000000000000000000000000000000000000000000000000000001" ++
  "00000000000000000000000000000000000000000000000000000000000000a0" ++
  "0000000000000000000000000000000000000000000000000000000000000004" ++
  "6461766500000000000000000000000000000000000000000000000000000000" ++
  "0000000000000000000000000000000000000000000000000000000000000003" ++
  "0000000000000000000000000000000000000000000000000000000000000001" ++
  "0000000000000000000000000000000000000000000000000000000000000002" ++
  "0000000000000000000000000000000000000000000000000000000000000003"

-- `f(0x123, [0x456, 0x789], "1234567890", "Hello, world!")`
#guard callHex "f" [.uint256, .darray (.uint 32), .fixedBytes 10, .bytes]
    (0x123, [0x456, 0x789], fbV 10 "1234567890", bytesV "Hello, world!", ()) ==
  "0x8be65246" ++
  "0000000000000000000000000000000000000000000000000000000000000123" ++
  "0000000000000000000000000000000000000000000000000000000000000080" ++
  "3132333435363738393000000000000000000000000000000000000000000000" ++
  "00000000000000000000000000000000000000000000000000000000000000e0" ++
  "0000000000000000000000000000000000000000000000000000000000000002" ++
  "0000000000000000000000000000000000000000000000000000000000000456" ++
  "0000000000000000000000000000000000000000000000000000000000000789" ++
  "000000000000000000000000000000000000000000000000000000000000000d" ++
  "48656c6c6f2c20776f726c642100000000000000000000000000000000000000"

/-- `g`'s arguments, `[[1, 2], [3]]` and `["one", "two", "three"]`. -/
abbrev gArr : Value (.darray (.darray .uint256)) := [[1, 2], [3]]
abbrev gStr : Value (.darray .string) := [strV "one", strV "two", strV "three"]

/-- The rows of the spec's table for `g([[1, 2], [3]], ["one", "two", "three"])`,
    after the selector `0x2289b18c`. -/
def gWords : Wire := words [
  "40", "140",                       -- offsets of the two arguments
  "2", "40", "a0", "2", "1", "2", "1", "3",                  -- [[1, 2], [3]]
  "3", "60", "a0", "e0",                                     -- ["one", "two", "three"]
  "3", "6f6e65" ++ String.ofList (List.replicate 58 '0'),
  "3", "74776f" ++ String.ofList (List.replicate 58 '0'),
  "5", "7468726565" ++ String.ofList (List.replicate 54 '0')]

#guard selector "g" [.darray (.darray .uint256), .darray .string] == 0x2289b18c#32
#guard encArgs [.darray (.darray .uint256), .darray .string] (gArr, gStr, ()) == gWords
-- the arguments' encodings do not depend on their positions: `g(string[], uint256[][])`
-- reuses the same blocks, behind new offsets
#guard encArgs [.darray .string, .darray (.darray .uint256)] (gStr, gArr, ()) ==
  words ["40", "180"] ++ gWords.drop 10 ++ (gWords.drop 2).take 8

/-! ### Elementary types -/

-- `uint<M>` and `address` are left-padded with zeros
#guard enc (.uint 8) 255 == [255]
#guard enc .address 0xdeadbeef == [0xdeadbeef]
-- `int<M>` is sign-extended
#guard enc (.int 8) (-1) == [BitVec.allOnes 256]
#guard enc (.int 16) (-2) == [-2]
#guard enc (.int 16) 5 == [5]
-- `bool`
#guard enc .bool true == [1] && enc .bool false == [0]
-- `bytes<M>` is right-padded
#guard enc (.fixedBytes 32) (BitVec.allOnes 256) == [BitVec.allOnes 256]
#guard enc (.fixedBytes 1) 0x42 == [0x42#256 <<< 248]
-- `function` is `bytes24`: an address, then a selector
#guard enc .function ((0xdeadbeef#160) ++ (0xcdcd77c0#32)) ==
  [((0xdeadbeef#256) <<< 96 ||| (0xcdcd77c0#256) <<< 64)]
-- fixed point: the integer `v × 10^N`, here `-1.5` as `fixed128x18`
#guard enc (.fixed 128 18) (BitVec.ofInt 128 (-1500000000000000000)) ==
  [BitVec.ofInt 256 (-1500000000000000000)]
#guard enc (.ufixed 128 18) 1500000000000000000 == [1500000000000000000]

/-! ### `bytes` and `string` -/

#guard enc .bytes [] == [0]
#guard enc .string (strV "") == [0]
#guard enc .bytes (List.replicate 32 0xff) == [32, BitVec.allOnes 256]
#guard enc .bytes (List.replicate 33 0xff) == [33, BitVec.allOnes 256, 0xff#256 <<< 248]
-- a string's length is its UTF-8 byte count: "é" is 2 bytes
#guard enc .string (strV "é") == [(2 : Word), 0xc3a9#256 <<< 240]

/-! ### Arrays and tuples -/

-- a static tuple inside a tuple is in place
#guard encArgs [.uint256, .tuple [.bool, .uint 8]] (1, (true, 7, ()), ()) == [1, 1, 7]
-- a dynamic one is behind an offset, and its own offsets are from its start
#guard encArgs [.uint256, .tuple [.bool, .string]] (1, (true, strV "abc", ()), ()) ==
  words ["1", "40", "1", "40", "3", "616263" ++ String.ofList (List.replicate 58 '0')]
-- `T[k]` with a dynamic `T` is dynamic: its elements are behind offsets
#guard encArgs [.sarray .string 2] (⟨[strV "a", strV "b"], rfl⟩, ()) ==
  words ["20", "40", "80", "1", "61" ++ String.ofList (List.replicate 62 '0'),
    "1", "62" ++ String.ofList (List.replicate 62 '0')]
-- a static `T[k]` is in place
#guard encArgs [.sarray (.uint 8) 3, .bool] (⟨[1, 2, 3], rfl⟩, true, ()) == [1, 2, 3, 1]
-- empty: the tuple `()`, `T[0]` (static: no words; dynamic: an offset to nothing), `T[]`
#guard encArgs [] () == []
#guard encArgs [.sarray .uint256 0, .uint256] (⟨[], rfl⟩, 9, ()) == [9]
#guard encArgs [.sarray .string 0, .uint256] (⟨[], rfl⟩, 9, ()) == [0x40, 9]
#guard encArgs [.darray .bool] ([], ()) == [0x20, 0]
-- an array of tuples
#guard encArgs [.darray (.tuple [.uint256, .bytes])] ([(1, bytesV "x", ()), (2, [], ())], ()) ==
  words ["20", "2", "40", "c0", "1", "40", "1", "78" ++ String.ofList (List.replicate 62 '0'),
    "2", "40", "0"]

/-! ### Lengths -/

#guard (Ty.tuple [.uint256, .sarray (.tuple [.bool, .address]) 3]).headWords == 7
#guard (Ty.tuple [.uint256, .string]).headWords == 1
#guard Ty.headWordsL [.uint256, .string, .sarray .bool 2] == 4

end AbiModel.Classic
