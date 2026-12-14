import AbiModel.Classic.Ty
import AbiModel.FFI.Keccak

/-!
# Canonical type names and selectors

The spec's "Function Selector": the first 4 bytes of the Keccak-256 hash of a
function's signature, its name followed by the parenthesised list of its
parameters' canonical types, separated by single commas, without spaces and
without data locations. Return types are not part of the signature.

Source types (`SolTy`) map to ABI types (the spec's "Mapping Solidity to ABI
types"): `address payable` and contracts to `address`, enums to `uint8`,
user-defined value types to their underlying type, structs to tuples; and the
synonyms `uint`, `int`, `fixed`, `ufixed` to `uint256`, `int256`,
`fixed128x18`, `ufixed128x18`, which the signature must use.
-/

namespace AbiModel.Classic

mutual

/-- The canonical name of an ABI type, as it appears in a signature. -/
def Ty.canon : Ty → String
  | .uint m => s!"uint{m}"
  | .int m => s!"int{m}"
  | .address => "address"
  | .bool => "bool"
  | .fixed m n => s!"fixed{m}x{n}"
  | .ufixed m n => s!"ufixed{m}x{n}"
  | .fixedBytes m => s!"bytes{m}"
  | .function => "function"
  | .bytes => "bytes"
  | .string => "string"
  | .sarray t k => t.canon ++ s!"[{k}]"
  | .darray t => t.canon ++ "[]"
  | .tuple ts => "(" ++ Ty.canonL ts ++ ")"

/-- The canonical names of a list of types, separated by commas. -/
def Ty.canonL : List Ty → String
  | [] => ""
  | [t] => t.canon
  | t :: ts => t.canon ++ "," ++ Ty.canonL ts

end

/-- The signature `name(T1,...,Tn)` of a function with parameters `ts`. -/
def signature (name : String) (ts : List Ty) : String := name ++ "(" ++ Ty.canonL ts ++ ")"

/-- The function selector: the first 4 bytes of `keccak256(signature)`. The FFI
    `keccak256` is `opaque`: proofs treat selectors as uninterpreted, and
    evaluating one needs native code. -/
def selector (name : String) (ts : List Ty) : BitVec 32 := FFI.selector (signature name ts)

/-! ## Source types -/

/-- Parameter types as written in Solidity source, before the mapping to ABI types. -/
inductive SolTy where
  /-- `uint<M>`, or `uint` (`none`). -/
  | uint (m : Option Nat)
  /-- `int<M>`, or `int` (`none`). -/
  | int (m : Option Nat)
  | address
  | addressPayable
  /-- A contract type, by name. -/
  | contract (name : String)
  | bool
  /-- `fixed<M>x<N>`, or `fixed` (`none`). -/
  | fixed (mn : Option (Nat × Nat))
  /-- `ufixed<M>x<N>`, or `ufixed` (`none`). -/
  | ufixed (mn : Option (Nat × Nat))
  | fixedBytes (m : Nat)
  | function
  | bytes
  | string
  /-- An enum, by name (at most 256 members since 0.8.0). -/
  | enum (name : String)
  /-- A user-defined value type `type name is underlying`. -/
  | udvt (name : String) (underlying : SolTy)
  /-- A struct, by name, with its members' types. -/
  | struct (name : String) (fields : List SolTy)
  | sarray (t : SolTy) (k : Nat)
  | darray (t : SolTy)
  deriving Repr, Inhabited

mutual

/-- The ABI type of a source type. -/
def SolTy.toAbi : SolTy → Ty
  | .uint m => .uint (m.getD 256)
  | .int m => .int (m.getD 256)
  | .address | .addressPayable | .contract _ => .address
  | .bool => .bool
  | .fixed mn => let (m, n) := mn.getD (128, 18); .fixed m n
  | .ufixed mn => let (m, n) := mn.getD (128, 18); .ufixed m n
  | .fixedBytes m => .fixedBytes m
  | .function => .function
  | .bytes => .bytes
  | .string => .string
  | .enum _ => .uint 8
  | .udvt _ u => u.toAbi
  | .struct _ fs => .tuple (SolTy.toAbiL fs)
  | .sarray t k => .sarray t.toAbi k
  | .darray t => .darray t.toAbi

def SolTy.toAbiL : List SolTy → List Ty
  | [] => []
  | t :: ts => t.toAbi :: SolTy.toAbiL ts

end

/-- The selector of a function as declared in source, `name(p1, ..., pn)`. -/
def solSelector (name : String) (ps : List SolTy) : BitVec 32 :=
  selector name (SolTy.toAbiL ps)

end AbiModel.Classic
