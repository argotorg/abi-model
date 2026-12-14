import AbiModel.Core.Test.Check
import AbiModel.Core.Test.Sanity
import AbiModel.Core.Test.Enum
import AbiModel.Core.Test.Strict

/-!
# Tests of the Core Solidity model

`#guard`s, checked when the modules are built: round trips and exact wires
(`Sanity`), enum tags and wires from solcore-rs's E2E tests (`Enum`), and the
strict decoder's reverts and accepted non-canonical input (`Strict`).
-/
