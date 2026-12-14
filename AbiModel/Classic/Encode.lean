import AbiModel.Classic.Val
import AbiModel.Classic.Sig

/-!
# The encoder

The spec's "Formal Specification of the Encoding", word by word. `enc t v` is
`enc(X)` as a list of 32-byte words (every encoding is a multiple of 32 bytes),
with offsets in **bytes**:

- a tuple `(T1,...,Tk)` is `head(X(1)) ... head(X(k)) tail(X(1)) ... tail(X(k))`:
  a static member's head is its encoding and its tail is empty; a dynamic
  member's head is the byte offset of its tail from the start of `enc(X)`, and
  its tail is its encoding;
- `T[k]` is the `k`-tuple of its elements; `T[]` is its length, then the
  tuple of its elements;
- `bytes` is its length, then its bytes right-padded with zeros to a multiple
  of 32; `string` is its UTF-8 bytes as `bytes`;
- `uint<M>` and `address` are left-padded with zeros, `int<M>` sign-extended,
  `bool` is `0`/`1`, `bytes<M>` and `function` (as `bytes24`) are
  right-padded, and a fixed-point number is its integer `v × 10^N` as an
  `int256`/`uint256`.

A call is `function_selector(f) enc((a_1, ..., a_n))` (`callData`); return
values are `enc((v_1, ..., v_k))` (`encArgs`).
-/

namespace AbiModel.Classic

mutual

/-- The spec's static types: all but `bytes`, `string`, `T[]`, and the arrays
    and tuples with a dynamic element. -/
def Ty.isStatic : Ty → Bool
  | .bytes | .string | .darray _ => false
  | .sarray t _ => t.isStatic
  | .tuple ts => Ty.isStaticL ts
  | _ => true

def Ty.isStaticL : List Ty → Bool
  | [] => true
  | t :: ts => t.isStatic && Ty.isStaticL ts

end

mutual

/-- The words of a type's head in an enclosing tuple: its whole encoding when
    static, one offset word when dynamic. -/
def Ty.headWords : Ty → Nat
  | .sarray t k => if t.isStatic then k * t.headWords else 1
  | .tuple ts => if Ty.isStaticL ts then Ty.headWordsL ts else 1
  | .bytes | .string | .darray _ => 1
  | _ => 1

/-- The words of the heads of a tuple's members. -/
def Ty.headWordsL : List Ty → Nat
  | [] => 0
  | t :: ts => t.headWords + Ty.headWordsL ts

end

/-- The 32-byte word of up to 32 bytes, right-padded with zeros (the first byte
    the most significant). -/
def wordOfBytes (bs : List UInt8) : Word :=
  BitVec.ofNat 256
    ((bs.take 32 ++ List.replicate (32 - bs.length) 0).foldl
      (fun (acc : Nat) (b : UInt8) => acc * 256 + b.toNat) 0)

/-- `pad_right(X)`: the bytes in 32-byte words, the last one right-padded with
    zeros (no word for no bytes). -/
def padRight : List UInt8 → Wire
  | [] => []
  | bs@(_ :: _) => wordOfBytes (bs.take 32) :: padRight (bs.drop 32)
  termination_by bs => bs.length
  decreasing_by subst_vars; simp only [List.length_drop, List.length_cons]; omega

/-- `enc` of a `bytes` value: its length, then its padded bytes. -/
def encBytes (bs : List UInt8) : Wire := natW bs.length :: padRight bs

mutual

/-- `enc(X)` for a value `X` of type `t`. -/
def enc : (t : Ty) → Value t → Wire
  | .uint _, v => [v.setWidth 256]
  | .int _, v => [v.signExtend 256]
  | .address, v => [v.setWidth 256]
  | .bool, b => [if b then 1 else 0]
  | .fixed _ _, v => [v.signExtend 256]
  | .ufixed _ _, v => [v.setWidth 256]
  | .fixedBytes m, v => [v.setWidth 256 <<< (256 - 8 * m)]
  | .function, v => [v.setWidth 256 <<< 64]
  | .bytes, bs => encBytes bs
  | .string, bs => encBytes bs
  | .sarray t _, xs =>
      encSeqH t xs.val (32 * (xs.val.length * t.headWords)) ++ encSeqT t xs.val
  | .darray t, xs =>
      natW xs.length :: (encSeqH t xs (32 * (xs.length * t.headWords)) ++ encSeqT t xs)
  | .tuple ts, vs => encTupH ts vs (32 * Ty.headWordsL ts) ++ encTupT ts vs
  termination_by t => (sizeOf t, 1)

/-- The heads of the elements of an array of `t`s, the first dynamic one's
    tail at byte offset `off`. -/
def encSeqH (t : Ty) : List (Value t) → Nat → Wire
  | [], _ => []
  | x :: xs, off =>
      if t.isStatic then enc t x ++ encSeqH t xs off
      else natW off :: encSeqH t xs (off + 32 * (enc t x).length)
  termination_by xs => (sizeOf t, 2 + xs.length)

/-- The tails of the elements of an array of `t`s. -/
def encSeqT (t : Ty) : List (Value t) → Wire
  | [] => []
  | x :: xs => (if t.isStatic then [] else enc t x) ++ encSeqT t xs
  termination_by xs => (sizeOf t, 2 + xs.length)

/-- The heads of a tuple's members, the first dynamic one's tail at byte
    offset `off`. -/
def encTupH : (ts : List Ty) → Values ts → Nat → Wire
  | [], (), _ => []
  | t :: ts, (v, vs), off =>
      if t.isStatic then enc t v ++ encTupH ts vs off
      else natW off :: encTupH ts vs (off + 32 * (enc t v).length)
  termination_by ts => (sizeOf ts, 2)

/-- The tails of a tuple's members. -/
def encTupT : (ts : List Ty) → Values ts → Wire
  | [], () => []
  | t :: ts, (v, vs) => (if t.isStatic then [] else enc t v) ++ encTupT ts vs
  termination_by ts => (sizeOf ts, 2)

end

/-- The encoding of a function's arguments (or return values), `enc((a_1, ..., a_n))`. -/
def encArgs (ts : List Ty) (vs : Values ts) : Wire := enc (.tuple ts) vs

/-! ## Lengths

The length of a static type's encoding depends only on the type: it is the
type's head (`enc_length_static`). So a tuple's heads take `headWordsL` words
whatever the values, and the offsets the encoder writes point right after
them (`encTupH_length`, `enc_tuple`).
-/

mutual

theorem enc_length_static : (t : Ty) → (v : Value t) → t.isStatic = true →
    (enc t v).length = t.headWords
  | .uint _, _, _ | .int _, _, _ | .address, _, _ | .bool, _, _ | .fixed _ _, _, _
  | .ufixed _ _, _, _ | .fixedBytes _, _, _ | .function, _, _ => by
      simp [enc, Ty.headWords]
  | .bytes, _, h | .string, _, h | .darray _, _, h => by simp [Ty.isStatic] at h
  | .sarray t k, xs, h => by
      simp only [Ty.isStatic] at h
      simp only [enc, Ty.headWords, h, if_true, List.length_append, encSeqH_length_static t xs.val h,
        encSeqT_static t xs.val h, List.length_nil, Nat.add_zero, xs.property]
  | .tuple ts, vs, h => by
      simp only [Ty.isStatic] at h
      simp only [enc, Ty.headWords, h, if_true, List.length_append, encTupH_length ts vs,
        encTupT_static ts vs h, List.length_nil, Nat.add_zero]
  termination_by t => (sizeOf t, 1)

theorem encSeqH_length_static (t : Ty) : (xs : List (Value t)) → t.isStatic = true →
    ∀ off, (encSeqH t xs off).length = xs.length * t.headWords
  | [], _, _ => by simp [encSeqH]
  | x :: xs, h, off => by
      simp only [encSeqH, h, if_true, List.length_append, enc_length_static t x h,
        encSeqH_length_static t xs h off, List.length_cons, Nat.succ_mul]
      omega
  termination_by xs => (sizeOf t, 2 + xs.length)

theorem encSeqT_static (t : Ty) : (xs : List (Value t)) → t.isStatic = true →
    encSeqT t xs = []
  | [], _ => by simp [encSeqT]
  | _ :: xs, h => by simp [encSeqT, h, encSeqT_static t xs h]
  termination_by xs => (sizeOf t, 2 + xs.length)

/-- The heads of a tuple take `headWordsL` words, whatever the values. -/
theorem encTupH_length : (ts : List Ty) → (vs : Values ts) →
    ∀ off, (encTupH ts vs off).length = Ty.headWordsL ts
  | [], (), _ => by simp [encTupH, Ty.headWordsL]
  | t :: ts, (v, vs), off => by
      by_cases h : t.isStatic = true
      · simp only [encTupH, h, if_true, List.length_append, enc_length_static t v h,
          encTupH_length ts vs off, Ty.headWordsL]
      · have hd : t.headWords = 1 := by
          cases t <;> simp_all [Ty.isStatic, Ty.headWords]
        simp only [encTupH, h, Bool.false_eq_true, if_false, List.length_cons,
          encTupH_length ts vs, Ty.headWordsL, hd]
        omega
  termination_by ts => (sizeOf ts, 2)

theorem encTupT_static : (ts : List Ty) → (vs : Values ts) → Ty.isStaticL ts = true →
    encTupT ts vs = []
  | [], (), _ => by simp [encTupT]
  | t :: ts, (v, vs), h => by
      simp only [Ty.isStaticL, Bool.and_eq_true] at h
      simp [encTupT, h.1, encTupT_static ts vs h.2]
  termination_by ts => (sizeOf ts, 2)

end

/-- A tuple's encoding is its heads, then its tails; the first tail starts at
    byte `32 × headWordsL ts`, right after the heads. -/
theorem enc_tuple (ts : List Ty) (vs : Values ts) :
    enc (.tuple ts) vs = encTupH ts vs (32 * Ty.headWordsL ts) ++ encTupT ts vs ∧
    (encTupH ts vs (32 * Ty.headWordsL ts)).length = Ty.headWordsL ts :=
  ⟨by simp [enc], encTupH_length ts vs _⟩

/-! ## Calls -/

/-- The calldata of `name(a_1, ..., a_n)`: the selector, then the arguments'
    encoding. -/
def callData (name : String) (ts : List Ty) (vs : Values ts) : BitVec 32 × Wire :=
  (selector name ts, encArgs ts vs)

end AbiModel.Classic
