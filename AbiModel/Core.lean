import AbiModel.Core.Ty
import AbiModel.Core.Val
import AbiModel.Core.Sig
import AbiModel.Core.Encode
import AbiModel.Core.Decode
import AbiModel.Core.Roundtrip
import AbiModel.Core.EncodeAnn
import AbiModel.Core.DecodeStrict
import AbiModel.Core.RoundtripStrict
import AbiModel.Core.External

/-!
# The Core Solidity ABI

The model of Core Solidity's ABI encoding and decoding for algebraic data
types, as implemented by solcore-rs, and its theorems. Its tests live in
`AbiModel/Core/Test/`.
-/
