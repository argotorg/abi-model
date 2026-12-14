import AbiModel.Classic.Test.Sig
import AbiModel.Classic.Test.Encode

/-!
# Tests of the Classic Solidity model

`#guard`s, checked when the modules are built: canonical names,
well-formedness, the Solidity-to-ABI mapping and selectors (`Sig`), and the
encoder on the spec's examples and on each encoding rule (`Encode`).
-/
