namespace AbiModel

abbrev Word : Type := BitVec 256

abbrev Wire : Type := List Word

/-- A `Nat` (a length or an offset) as a 256-bit word, modulo `2^256`. The
    Core model's `encode` puts offsets in words (bytes = 32 × this), its
    `encodeBytes` and the Classic model's `enc` in bytes. -/
def natW (n : Nat) : Word := BitVec.ofNat 256 n

end AbiModel
