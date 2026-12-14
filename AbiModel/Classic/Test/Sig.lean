import AbiModel.Classic.Sig

/-!
Checks of canonical names, the Solidity-to-ABI mapping and selectors. The
selectors are those of the spec's examples ("Examples", "Use of Dynamic
Types", "Errors") and well-known ones. Selectors evaluate the FFI `keccak256`,
which runs as native code (the `AbiModel` library is built with
`precompileModules`).
-/

namespace AbiModel.Classic

/-! ### Canonical names -/

#guard Ty.canon (.uint 32) == "uint32"
#guard Ty.canon (.sarray (.fixedBytes 3) 2) == "bytes3[2]"
#guard Ty.canon (.darray (.darray .uint256)) == "uint256[][]"
#guard Ty.canon (.fixed 128 18) == "fixed128x18"
#guard Ty.canon (.tuple []) == "()"
#guard Ty.canon (.tuple [.uint256, .tuple [.bool, .darray .address]]) ==
  "(uint256,(bool,address[]))"
-- an array of tuples
#guard Ty.canon (.darray (.tuple [.uint256, .string])) == "(uint256,string)[]"
#guard signature "f" [.uint256, .darray (.uint 32), .fixedBytes 10, .bytes] ==
  "f(uint256,uint32[],bytes10,bytes)"
#guard signature "g" [] == "g()"

/-! ### Well-formedness -/

#guard (Ty.uint 8).wf && (Ty.uint 256).wf && (Ty.int 64).wf
#guard !(Ty.uint 0).wf && !(Ty.uint 7).wf && !(Ty.uint 264).wf
#guard (Ty.fixed 128 18).wf && !(Ty.fixed 128 0).wf && !(Ty.ufixed 4 1).wf && !(Ty.fixed 8 81).wf
#guard (Ty.fixedBytes 1).wf && (Ty.fixedBytes 32).wf && !(Ty.fixedBytes 0).wf && !(Ty.fixedBytes 33).wf
#guard (Ty.tuple [.sarray .bool 0, .darray (.uint 16)]).wf
#guard !(Ty.tuple [.bool, .darray (.uint 12)]).wf

/-! ### Source types -/

#guard (SolTy.uint none).toAbi == .uint256
#guard (SolTy.int none).toAbi == .int256
#guard (SolTy.fixed none).toAbi == .fixed 128 18
#guard (SolTy.ufixed none).toAbi == .ufixed 128 18
#guard (SolTy.addressPayable).toAbi == .address
#guard (SolTy.contract "Token").toAbi == .address
#guard (SolTy.enum "Color").toAbi == .uint 8
#guard (SolTy.udvt "Price" (.uint (some 128))).toAbi == .uint 128
#guard (SolTy.darray (.struct "S" [.uint none, .darray (.enum "E"), .string])).toAbi ==
  .darray (.tuple [.uint256, .darray (.uint 8), .string])

/-! ### Selectors -/

-- `function baz(uint32 x, bool y)`
#guard selector "baz" [.uint 32, .bool] == 0xcdcd77c0#32
-- `function bar(bytes3[2] memory)`
#guard selector "bar" [.sarray (.fixedBytes 3) 2] == 0xfce353f6#32
-- `function sam(bytes memory, bool, uint[] memory)`: `uint` signs as `uint256`
#guard solSelector "sam" [.bytes, .bool, .darray (.uint none)] == 0xa5643bf2#32
-- `function f(uint256, uint32[], bytes10, bytes)`
#guard selector "f" [.uint256, .darray (.uint 32), .fixedBytes 10, .bytes] == 0x8be65246#32
-- `function g(uint256[][], string[])`
#guard selector "g" [.darray (.darray .uint256), .darray .string] == 0x2289b18c#32
-- `error InsufficientBalance(uint256 available, uint256 required)`
#guard solSelector "InsufficientBalance" [.uint none, .uint none] == 0xcf479181#32
-- the built-in errors and the ERC-20 `transfer`
#guard selector "Error" [.string] == 0x08c379a0#32
#guard selector "Panic" [.uint256] == 0x4e487b71#32
#guard solSelector "transfer" [.address, .uint none] == 0xa9059cbb#32

end AbiModel.Classic
