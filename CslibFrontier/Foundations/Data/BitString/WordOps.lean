/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.BitString.Weight.ZeroExtend

/-!
# Word-level bitwise, slicing, weight, and `BitVec` operations on `BitString`

Completes the word-level algebraic and structural bridge between fixed-length bit strings
`Cslib.BitString w` (`Fin w → Bool`) and Lean's `BitVec w` through `Cslib.BitString.equivBitVec`,
placed in a dedicated topic module to avoid expanding the public surface and import cone of
`CslibFrontier/Foundations/Data/BitString/BitVec.lean`.

1. **Bitwise algebra across `equivBitVec`:** transports the `BooleanRing` operations `+` (XOR),
   `*` (AND), `1` (all ones), and lattice join `⊔` (OR) to `BitVec`'s `^^^`, `&&&`, `allOnes`,
   and `|||` in both directions (`equivBitVec_add`, `equivBitVec_mul`, `equivBitVec_sup`,
   `equivBitVec_one`, and their `equivBitVec.symm` companions).
2. **`BitVec.ofNat`, `equivFin`, and `Nat.testBit` round-trips:** identifies `equivBitVec` with
   `BitVec.ofFin ∘ equivFin` (`equivBitVec_eq_ofFin`, `equivFin_equivBitVec_symm`,
   `val_equivFin_equivBitVec_symm`) and characterizes `BitVec.ofNat w k` unconditionally via
   `Nat.testBit` (`equivBitVec_symm_ofNat`, `equivBitVec_of_testBit`).
3. **Structural operations on words:** relates `Fin.append` (little-endian low-first concatenation)
   to `BitVec.append` (MSB-first concatenation, `equivBitVec_append`), along with `fstBits`,
   `sndBits`, `zeroExtend`, and unit basis vectors `Pi.single i true` (`1#w <<< i`).
4. **Contiguous subword slicing (`sliceBits`):** extracts a length-`len` window starting at offset
   `lo` (zero-padded past `n`), matching `BitVec.extractLsb'` (`equivBitVec_sliceBits`) and
   unsigned integer division/modulus (`val_equivFin_sliceBits`), with unconditional concatenation
   reconstruction (`append_sliceBits`), nested slicing (`sliceBits_sliceBits`), bitwise linearity,
   and monotonicity. For an in-range slice, `ofFn_sliceBits_of_le` identifies the corresponding
   list segment.
5. **Coordinatewise order, Hamming weight algebra, and `𝔽₂` inner products:** proves the modular
   valuation law `wt(x ∧ y) + wt(x ∨ y) = wt(x) + wt(y)`, the XOR-weight identity
   `wt(x ⊕ y) + 2 wt(x ∧ y) = wt(x) + wt(y)` and its mod-2 parity, coordinatewise-to-numeric order
   transport (`equivFin_le_of_le`, `equivBitVec_le_of_le`), `BitVec` Hamming distance and weight
   under `^^^`/`++`/`setWidth`/`extractLsb'`, and the `Bool`/`ZMod 2` dot-product bridge to
   `weight (x * y)`.

## Main definitions

* `Cslib.BitString.sliceBits`: contiguous length-`len` subword of `BitString n` starting at `lo`,
  padded with `false` beyond `n`.

## Main results

* `Cslib.BitString.equivBitVec_add`, `Cslib.BitString.equivBitVec_mul`,
  `Cslib.BitString.equivBitVec_sup`, `Cslib.BitString.equivBitVec_one`: bitwise operations across
  `equivBitVec`.
* `Cslib.BitString.equivBitVec_eq_ofFin`, `Cslib.BitString.val_equivFin_equivBitVec_symm`,
  `Cslib.BitString.equivBitVec_symm_ofNat`, `Cslib.BitString.equivBitVec_of_testBit`: `BitVec` /
  `equivFin` / `Nat.testBit` round-trips.
* `Cslib.BitString.equivBitVec_append`, `Cslib.BitString.equivBitVec_fstBits`,
  `Cslib.BitString.equivBitVec_sndBits`, `Cslib.BitString.equivBitVec_zeroExtend`,
  `Cslib.BitString.equivBitVec_single`: structural word-operation bridges.
* `Cslib.BitString.append_sliceBits`, `Cslib.BitString.sliceBits_sliceBits`,
  `Cslib.BitString.equivBitVec_sliceBits`, `Cslib.BitString.val_equivFin_sliceBits`: subword
  slicing, reconstruction, and `BitVec`/`equivFin` transport.
* `Cslib.BitString.equivFin_le_of_le`, `Cslib.BitString.equivBitVec_le_of_le`: coordinatewise
  order implies unsigned numeric order.
* `Cslib.BitString.weight_append`, `Cslib.BitString.weight_sliceBits_le`,
  `Cslib.BitString.weight_mul_add_weight_sup`,
  `Cslib.BitString.weight_add_add_two_mul_weight_mul`, `Cslib.BitString.weight_add_mod_two`:
  Hamming weight identities on the Boolean cube.
* `Cslib.BitString.hammingDist_equivBitVec_symm`,
  `Cslib.BitString.weight_equivBitVec_symm_xor_mod_two`,
  `Cslib.BitString.weight_equivBitVec_symm_append`,
  `Cslib.BitString.weight_equivBitVec_symm_setWidth_of_le`,
  `Cslib.BitString.weight_equivBitVec_symm_extractLsb'_le`: `BitVec` Hamming distance and weight
  identities.
* `Cslib.BitString.dotProduct_eq_decide_weight_mul`,
  `Cslib.BitString.toZModSpace_dotProduct_eq_weight_mul`,
  `Cslib.BitString.dotProduct_equivBitVec_symm`, `Cslib.BitString.dotProduct_append`: `𝔽₂` inner
  product bridges to AND-weight and concatenation.
-/

public section

namespace Cslib.BitString

variable {w : ℕ}

/-! ### Bitwise operations across `equivBitVec` -/

/-- `equivBitVec` maps the all-`true` bit string `1 : BitString w` to `BitVec.allOnes w`. -/
@[simp] theorem equivBitVec_one : equivBitVec (1 : BitString w) = BitVec.allOnes w :=
  BitVec.eq_of_getElem_eq fun _ _ => by simp [Bool.one_eq_true]

/-- `equivBitVec.symm` maps `BitVec.allOnes w` to `1 : BitString w`. -/
@[simp] theorem equivBitVec_symm_allOnes : equivBitVec.symm (BitVec.allOnes w) = 1 :=
  equivBitVec.symm_apply_eq.mpr equivBitVec_one.symm

/-- `equivBitVec` maps `BooleanRing` addition (coordinatewise XOR) to `BitVec` XOR `^^^`. -/
@[simp] theorem equivBitVec_add (x y : BitString w) :
    equivBitVec (x + y) = equivBitVec x ^^^ equivBitVec y :=
  BitVec.eq_of_getElem_eq fun i hi => by
    simp only [getElem_equivBitVec, BitVec.getElem_xor, Pi.add_apply]
    cases x ⟨i, hi⟩ <;> cases y ⟨i, hi⟩ <;> rfl

/-- `equivBitVec` maps `BooleanRing` multiplication (coordinatewise AND) to `BitVec` AND `&&&`. -/
@[simp] theorem equivBitVec_mul (x y : BitString w) :
    equivBitVec (x * y) = equivBitVec x &&& equivBitVec y :=
  BitVec.eq_of_getElem_eq fun i hi => by
    simp only [getElem_equivBitVec, BitVec.getElem_and, Pi.mul_apply]
    cases x ⟨i, hi⟩ <;> cases y ⟨i, hi⟩ <;> rfl

/-- `equivBitVec` maps coordinatewise join `⊔` (OR) to `BitVec` OR `|||`. -/
@[simp] theorem equivBitVec_sup (x y : BitString w) :
    equivBitVec (x ⊔ y) = equivBitVec x ||| equivBitVec y :=
  BitVec.eq_of_getElem_eq fun i hi => by
    simp only [getElem_equivBitVec, BitVec.getElem_or, Pi.sup_apply]
    cases x ⟨i, hi⟩ <;> cases y ⟨i, hi⟩ <;> rfl

/-- `equivBitVec.symm` maps `BitVec` XOR `^^^` to `BooleanRing` addition `+`. -/
@[simp] theorem equivBitVec_symm_xor (u v : BitVec w) :
    equivBitVec.symm (u ^^^ v) = equivBitVec.symm u + equivBitVec.symm v :=
  equivBitVec.symm_apply_eq.mpr (by simp)

/-- `equivBitVec.symm` maps `BitVec` AND `&&&` to `BooleanRing` multiplication `*`. -/
@[simp] theorem equivBitVec_symm_and (u v : BitVec w) :
    equivBitVec.symm (u &&& v) = equivBitVec.symm u * equivBitVec.symm v :=
  equivBitVec.symm_apply_eq.mpr (by simp)

/-- `equivBitVec.symm` maps `BitVec` OR `|||` to coordinatewise join `⊔`. -/
@[simp] theorem equivBitVec_symm_or (u v : BitVec w) :
    equivBitVec.symm (u ||| v) = equivBitVec.symm u ⊔ equivBitVec.symm v :=
  equivBitVec.symm_apply_eq.mpr (by simp)

/-- `equivBitVec.symm` maps `BitVec` bitwise complement `~~~` to Boolean complement `ᶜ`. -/
@[simp] theorem equivBitVec_symm_not (u : BitVec w) :
    equivBitVec.symm (~~~u) = (equivBitVec.symm u)ᶜ :=
  equivBitVec.symm_apply_eq.mpr (by simp)

/-! ### `BitVec.ofNat`, `equivFin`, and `Nat.testBit` round-trips -/

/-- `equivBitVec x` is `BitVec.ofFin (equivFin w x)`. -/
theorem equivBitVec_eq_ofFin (x : BitString w) :
    equivBitVec x = BitVec.ofFin (equivFin w x) :=
  BitVec.eq_of_toNat_eq (toNat_equivBitVec_eq_equivFin x)

/-- `equivFin w` of `equivBitVec.symm v` recovers `v.toFin`. -/
@[simp] theorem equivFin_equivBitVec_symm (v : BitVec w) :
    equivFin w (equivBitVec.symm v) = v.toFin :=
  Fin.ext <| by
    rw [← toNat_equivBitVec_eq_equivFin, Equiv.apply_symm_apply]
    rfl

/-- The unsigned value of `equivBitVec.symm v` under `equivFin w` is `v.toNat`. -/
theorem val_equivFin_equivBitVec_symm (v : BitVec w) :
    (equivFin w (equivBitVec.symm v) : ℕ) = v.toNat := by
  rw [← toNat_equivBitVec_eq_equivFin, Equiv.apply_symm_apply]

/-- `equivBitVec.symm (BitVec.ofNat w k)` reads the lowest `w` binary digits of `k`. -/
theorem equivBitVec_symm_ofNat (w k : ℕ) :
    equivBitVec.symm (BitVec.ofNat w k) = fun i : Fin w => k.testBit i.val := by
  funext i
  rw [equivBitVec_symm_apply, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  simp [i.isLt]

/-- Packing the lowest `w` binary digits of `k` via `equivBitVec` gives `BitVec.ofNat w k`. -/
theorem equivBitVec_of_testBit (w k : ℕ) :
    equivBitVec (fun i : Fin w => k.testBit i.val) = BitVec.ofNat w k :=
  equivBitVec.eq_symm_apply.mp (equivBitVec_symm_ofNat w k).symm

/-! ### Structural word operations across `equivBitVec` -/

/-- Little-endian `Fin.append u v` (putting `u` in low coordinates `0, …, a - 1` and `v` in high
coordinates `a, …, a + b - 1`) corresponds under `equivBitVec` to MSB-first `BitVec` concatenation
`equivBitVec v ++ equivBitVec u` cast along `b + a = a + b`. -/
theorem equivBitVec_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    equivBitVec (Fin.append u v) = (equivBitVec v ++ equivBitVec u).cast (Nat.add_comm b a) := by
  refine BitVec.eq_of_getElem_eq fun i hi => ?_
  rw [getElem_equivBitVec, BitVec.getElem_cast, BitVec.getElem_append]
  by_cases h : i < a
  · simp only [h, ↓reduceDIte, getElem_equivBitVec]
    exact Fin.append_left u v ⟨i, h⟩
  · simp only [h, ↓reduceDIte, getElem_equivBitVec]
    have hsub : i - a < b := by omega
    have hidx : (⟨i, hi⟩ : Fin (a + b)) = Fin.natAdd a ⟨i - a, hsub⟩ := by
      ext
      simp only [Fin.val_natAdd]
      omega
    rw [hidx, Fin.append_right]

/-- `fstBits` corresponds under `equivBitVec` to low-bit truncation `BitVec.setWidth a`. -/
theorem equivBitVec_fstBits {a b : ℕ} (x : BitString (a + b)) :
    equivBitVec (fstBits x) = (equivBitVec x).setWidth a := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_equivBitVec _ ⟨i, hi⟩, BitVec.getLsbD_setWidth, fstBits_apply,
    ← getLsbD_equivBitVec x (Fin.castAdd b ⟨i, hi⟩)]
  simp [hi]

/-- `sndBits` corresponds under `equivBitVec` to `BitVec.extractLsb' a b`. -/
theorem equivBitVec_sndBits {a b : ℕ} (x : BitString (a + b)) :
    equivBitVec (sndBits x) = (equivBitVec x).extractLsb' a b := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_equivBitVec _ ⟨i, hi⟩, BitVec.getLsbD_extractLsb', sndBits_apply,
    ← getLsbD_equivBitVec x (Fin.natAdd a ⟨i, hi⟩)]
  simp [hi]

/-- `zeroExtend` (both widening when `d ≤ d'` and truncating when `d' ≤ d`) corresponds under
`equivBitVec` to `BitVec.setWidth d'`. -/
theorem equivBitVec_zeroExtend {d d' : ℕ} (x : BitString d) :
    equivBitVec (zeroExtend (d' := d') x) = (equivBitVec x).setWidth d' := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_equivBitVec _ ⟨i, hi⟩, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, zeroExtend]
  split_ifs with hd
  · exact (getLsbD_equivBitVec x ⟨i, hd⟩).symm
  · exact (BitVec.getLsbD_of_ge (equivBitVec x) i (Nat.le_of_not_lt hd)).symm

/-- The unit basis vector `Pi.single i true : BitString w` corresponds under `equivBitVec` to the
single-bit mask `1#w <<< i.val`. -/
theorem equivBitVec_single (i : Fin w) :
    equivBitVec (Pi.single i true : BitString w) = 1#w <<< i.val := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [getLsbD_equivBitVec _ ⟨j, hj⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases hji : j = i.val
  · have hfin : (⟨j, hj⟩ : Fin w) = i := Fin.ext hji
    subst hfin
    simp [hj, show 0 < w by omega]
  · have hne : (⟨j, hj⟩ : Fin w) ≠ i := fun h => hji (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hne]
    by_cases hlt : j < i.val
    · simp [hlt, Bool.zero_eq_false]
    · have hsub : j - i.val ≠ 0 := by omega
      simp [hlt, hsub, Bool.zero_eq_false]

/-! ### Contiguous subword slicing (`sliceBits`) -/

/-- Extract a contiguous subword of length `len` starting at coordinate `lo` of `x : BitString n`,
padding out-of-range coordinates (`lo + i ≥ n`) with `false`. -/
@[expose] def sliceBits {n : ℕ} (x : BitString n) (lo len : ℕ) : BitString len :=
  fun i => if h : lo + i.val < n then x ⟨lo + i.val, h⟩ else false

/-- In-range bit evaluation of `sliceBits`. -/
@[simp] theorem sliceBits_apply_of_lt {n lo len : ℕ} (x : BitString n) (i : Fin len)
    (h : lo + i.val < n) : sliceBits x lo len i = x ⟨lo + i.val, h⟩ := by
  simp [sliceBits, h]

/-- Out-of-range bit evaluation of `sliceBits` returns `false`. -/
@[simp] theorem sliceBits_apply_of_le {n lo len : ℕ} (x : BitString n) (i : Fin len)
    (h : n ≤ lo + i.val) : sliceBits x lo len i = false := by
  simp [sliceBits, Nat.not_lt.mpr h]

/-- An in-range slice is the corresponding segment of the bit list, in order. -/
theorem ofFn_sliceBits_of_le {n lo len : ℕ} (x : BitString n) (h : lo + len ≤ n) :
    List.ofFn (sliceBits x lo len) = ((List.ofFn x).drop lo).take len := by
  apply List.ext_getElem <;> grind [sliceBits]

/-- Slicing from offset `0` is `zeroExtend`. -/
@[simp] theorem sliceBits_zero {n len : ℕ} (x : BitString n) :
    sliceBits x 0 len = zeroExtend (d' := len) x := by
  funext i
  simp [sliceBits, zeroExtend]

/-- Slicing all `n` coordinates from offset `0` returns `x`. -/
theorem sliceBits_zero_self {n : ℕ} (x : BitString n) :
    sliceBits x 0 n = x := by
  rw [sliceBits_zero, zeroExtend_self]

/-- Slicing the first `a` coordinates of `Fin.append u v` recovers `u`. -/
theorem sliceBits_append_left {a b : ℕ} (u : BitString a) (v : BitString b) :
    sliceBits (Fin.append u v) 0 a = u := by
  funext i
  have h : 0 + i.val < a + b := by omega
  rw [sliceBits_apply_of_lt _ _ h]
  have hidx : (⟨0 + i.val, h⟩ : Fin (a + b)) = Fin.castAdd b i := Fin.ext (Nat.zero_add i.val)
  rw [hidx, Fin.append_left]

/-- Slicing `b` coordinates starting at `a` from `Fin.append u v` recovers `v`. -/
@[simp] theorem sliceBits_append_right {a b : ℕ} (u : BitString a) (v : BitString b) :
    sliceBits (Fin.append u v) a b = v := by
  funext i
  have h : a + i.val < a + b := by omega
  rw [sliceBits_apply_of_lt _ _ h]
  exact Fin.append_right u v i

/-- Concatenating adjacent slices `[lo, lo + a)` and `[lo + a, lo + a + b)` reconstructs the slice
`[lo, lo + a + b)`. -/
theorem append_sliceBits {n lo a b : ℕ} (x : BitString n) :
    Fin.append (sliceBits x lo a) (sliceBits x (lo + a) b) = sliceBits x lo (a + b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    simp only [sliceBits, Fin.val_natAdd, Nat.add_assoc]

/-- Taking an in-bounds subslice of a slice composes the offsets. -/
theorem sliceBits_sliceBits {n lo₁ len₁ lo₂ len₂ : ℕ} (x : BitString n)
    (h : lo₂ + len₂ ≤ len₁) :
    sliceBits (sliceBits x lo₁ len₁) lo₂ len₂ = sliceBits x (lo₁ + lo₂) len₂ := by
  funext i
  have h1 : lo₂ + i.val < len₁ := by omega
  rw [sliceBits_apply_of_lt _ _ h1]
  simp only [sliceBits, Nat.add_assoc]

/-- `sliceBits x lo len` corresponds under `equivBitVec` to `BitVec.extractLsb' lo len`. -/
theorem equivBitVec_sliceBits {n lo len : ℕ} (x : BitString n) :
    equivBitVec (sliceBits x lo len) = (equivBitVec x).extractLsb' lo len := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_equivBitVec _ ⟨i, hi⟩, BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and, sliceBits]
  split_ifs with h
  · exact (getLsbD_equivBitVec x ⟨lo + i, h⟩).symm
  · exact (BitVec.getLsbD_of_ge (equivBitVec x) (lo + i) (Nat.le_of_not_lt h)).symm

/-- The unsigned value of `sliceBits x lo len` is `(equivFin n x : ℕ) / 2 ^ lo % 2 ^ len`. -/
theorem val_equivFin_sliceBits {n lo len : ℕ} (x : BitString n) :
    (equivFin len (sliceBits x lo len) : ℕ) = (equivFin n x : ℕ) / 2 ^ lo % 2 ^ len := by
  refine val_equivFin_eq_div_mod_of_testBit fun i => ?_
  by_cases h : lo + i.val < n
  · rw [sliceBits_apply_of_lt _ _ h]
    exact (testBit_equivFin x ⟨lo + i.val, h⟩).symm
  · rw [sliceBits_apply_of_le _ _ (Nat.le_of_not_lt h)]
    exact (Nat.testBit_lt_two_pow ((equivFin n x).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))).symm

/-- `sliceBits` preserves coordinatewise XOR (`+`). -/
@[simp] theorem sliceBits_add {n lo len : ℕ} (x y : BitString n) :
    sliceBits (x + y) lo len = sliceBits x lo len + sliceBits y lo len := by
  funext i
  simp only [sliceBits, Pi.add_apply]
  split_ifs <;> rfl

/-- `sliceBits` preserves coordinatewise AND (`*`). -/
@[simp] theorem sliceBits_mul {n lo len : ℕ} (x y : BitString n) :
    sliceBits (x * y) lo len = sliceBits x lo len * sliceBits y lo len := by
  funext i
  simp only [sliceBits, Pi.mul_apply]
  split_ifs <;> rfl

/-- `sliceBits` preserves coordinatewise OR (`⊔`). -/
@[simp] theorem sliceBits_sup {n lo len : ℕ} (x y : BitString n) :
    sliceBits (x ⊔ y) lo len = sliceBits x lo len ⊔ sliceBits y lo len := by
  funext i
  simp only [sliceBits, Pi.sup_apply]
  split_ifs <;> rfl

/-- `sliceBits` is monotone in the coordinatewise Boolean order. -/
theorem monotone_sliceBits {n lo len : ℕ} :
    Monotone (fun x : BitString n => sliceBits x lo len) := by
  intro x y hxy i
  simp only [sliceBits]
  split_ifs with h
  · exact hxy ⟨lo + i.val, h⟩
  · exact le_rfl

/-! ### Coordinatewise order, Hamming weight algebra, and `𝔽₂` inner products -/

/-- Coordinatewise Boolean order `x ≤ y` is characterized algebraically by `x * y = x`. -/
theorem le_iff_mul_eq_left {ι : Type*} {x y : ι → Bool} : x ≤ y ↔ x * y = x := by
  simp only [Pi.le_def, funext_iff, Pi.mul_apply]
  refine forall_congr' fun i => ?_
  cases x i <;> cases y i <;> decide

/-- Coordinatewise Boolean order implies unsigned numeric order under `equivFin`. -/
theorem equivFin_le_of_le {w : ℕ} {x y : BitString w} (h : x ≤ y) :
    equivFin w x ≤ equivFin w y := by
  rw [Fin.le_def, val_equivFin_eq_sum, val_equivFin_eq_sum]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
  have hi : x i ≤ y i := h i
  revert hi
  cases x i <;> cases y i <;> decide

/-- Coordinatewise Boolean order implies unsigned `BitVec` order under `equivBitVec`. -/
theorem equivBitVec_le_of_le {w : ℕ} {x y : BitString w} (h : x ≤ y) :
    equivBitVec x ≤ equivBitVec y := by
  rw [BitVec.le_def, toNat_equivBitVec_eq_equivFin, toNat_equivBitVec_eq_equivFin]
  exact equivFin_le_of_le h

/-- Appending two bit strings adds their Hamming weights. -/
@[simp] theorem weight_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    weight (Fin.append u v) = weight u + weight v := by
  simp only [weight_eq_sum_toNat, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Extracting a contiguous subword cannot increase the Hamming weight. -/
theorem weight_sliceBits_le {n lo len : ℕ} (x : BitString n) :
    weight (sliceBits x lo len) ≤ weight x := by
  have hlt : ∀ i : {j : Fin len // sliceBits x lo len j = true}, lo + i.val.val < n := fun i => by
    by_contra h
    simpa [sliceBits, h] using i.property
  rw [weight_eq_card_subtype, weight_eq_card_subtype]
  refine Fintype.card_le_of_injective
    (fun i => ⟨⟨lo + i.val.val, hlt i⟩, by
      simpa only [sliceBits, dite_eq_left (hlt i)] using i.property⟩) ?_
  intro a b hab
  have hval : lo + a.val.val = lo + b.val.val := congrArg (fun z => z.val.val) hab
  exact Subtype.ext (Fin.ext (by omega))

/-- The weight of a sliced window splits additively across adjacent subwindows. -/
theorem weight_sliceBits_add {n lo a b : ℕ} (x : BitString n) :
    weight (sliceBits x lo (a + b)) =
      weight (sliceBits x lo a) + weight (sliceBits x (lo + a) b) := by
  rw [← append_sliceBits, weight_append]

/-- **Modular valuation law for Hamming weight:** `wt(x ∧ y) + wt(x ∨ y) = wt(x) + wt(y)`. -/
theorem weight_mul_add_weight_sup {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    weight (x * y) + weight (x ⊔ y) = weight x + weight y := by
  simp only [weight_eq_sum_toNat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply, Pi.sup_apply]
  cases x i <;> cases y i <;> rfl

/-- **XOR-weight identity:** `wt(x ⊕ y) + 2 · wt(x ∧ y) = wt(x) + wt(y)`. -/
theorem weight_add_add_two_mul_weight_mul {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    weight (x + y) + 2 * weight (x * y) = weight x + weight y := by
  simp only [weight_eq_sum_toNat, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  cases x i <;> cases y i <;> rfl

/-- **XOR-weight parity:** `wt(x ⊕ y) ≡ wt(x) + wt(y) (mod 2)`. -/
theorem weight_add_mod_two {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    weight (x + y) % 2 = (weight x + weight y) % 2 := by
  have h := weight_add_add_two_mul_weight_mul x y
  omega

/-- Hamming distance between `BitVec` words via `equivBitVec.symm` equals the weight of their
XOR. -/
theorem hammingDist_equivBitVec_symm (u v : BitVec w) :
    hammingDist (equivBitVec.symm u) (equivBitVec.symm v) =
      weight (equivBitVec.symm (u ^^^ v)) := by
  rw [hammingDist_eq_weight_add, equivBitVec_symm_xor]

/-- XOR-weight parity transported to `BitVec` words. -/
theorem weight_equivBitVec_symm_xor_mod_two (u v : BitVec w) :
    weight (equivBitVec.symm (u ^^^ v)) % 2 =
      (weight (equivBitVec.symm u) + weight (equivBitVec.symm v)) % 2 := by
  rw [equivBitVec_symm_xor, weight_add_mod_two]

/-- Concatenating two `BitVec` words adds their Hamming weights. -/
theorem weight_equivBitVec_symm_append {a b : ℕ} (u : BitVec a) (v : BitVec b) :
    weight (equivBitVec.symm (u ++ v)) =
      weight (equivBitVec.symm u) + weight (equivBitVec.symm v) := by
  have hcast : equivBitVec (Fin.append (equivBitVec.symm v) (equivBitVec.symm u)) =
      (u ++ v).cast (Nat.add_comm a b) := by
    simp [equivBitVec_append]
  have hsymm : equivBitVec.symm (u ++ v) =
      (Fin.append (equivBitVec.symm v) (equivBitVec.symm u)) ∘ finCongr (Nat.add_comm a b) := by
    funext i
    rw [Function.comp_apply, equivBitVec_symm_apply]
    have hget := congrArg (fun bv : BitVec (b + a) => bv[i.val]'(by omega)) hcast
    simp only [BitVec.getElem_cast, getElem_equivBitVec] at hget
    exact hget.symm
  rw [hsymm, weight_comp_equiv, weight_append, Nat.add_comm]

/-- Zero-extending a `BitVec` to width `w' ≥ w` preserves its Hamming weight. -/
theorem weight_equivBitVec_symm_setWidth_of_le {w w' : ℕ} (h : w ≤ w') (v : BitVec w) :
    weight (equivBitVec.symm (v.setWidth w')) = weight (equivBitVec.symm v) := by
  have hze : v.setWidth w' = equivBitVec (zeroExtend (d' := w') (equivBitVec.symm v)) := by
    rw [equivBitVec_zeroExtend, Equiv.apply_symm_apply]
  rw [hze, Equiv.symm_apply_apply, weight_zeroExtend h]

/-- Extracting a `BitVec` bit-field cannot increase its Hamming weight. -/
theorem weight_equivBitVec_symm_extractLsb'_le {w lo len : ℕ} (v : BitVec w) :
    weight (equivBitVec.symm (v.extractLsb' lo len)) ≤ weight (equivBitVec.symm v) := by
  have hsl : v.extractLsb' lo len = equivBitVec (sliceBits (equivBitVec.symm v) lo len) := by
    rw [equivBitVec_sliceBits, Equiv.apply_symm_apply]
  rw [hsl, Equiv.symm_apply_apply]
  exact weight_sliceBits_le (equivBitVec.symm v)

/-- The Boolean inner product `x ⬝ᵥ y` is the parity of the Hamming weight of `x * y`. -/
theorem dotProduct_eq_decide_weight_mul {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    x ⬝ᵥ y = decide (weight (x * y) % 2 = 1) := by
  have hfilt : (Finset.univ.filter fun i => y i = true).filter (fun i => x i = true) =
      Finset.univ.filter (fun i => (x * y) i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply]
    cases x i <;> cases y i <;> decide
  rw [dotProduct_eq_parityOn, parityOn, weight, hfilt]

/-- The `ZMod 2` inner product of `toZModSpace ι x` and `toZModSpace ι y` equals the cast of the
Hamming weight `weight (x * y)` in `ZMod 2`. -/
theorem toZModSpace_dotProduct_eq_weight_mul {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    toZModSpace ι x ⬝ᵥ toZModSpace ι y = (weight (x * y) : ZMod 2) := by
  rw [toZModSpace_dotProduct, dotProduct_eq_decide_weight_mul]
  have hcast : ∀ k : ℕ, bitEquiv.symm (decide (k % 2 = 1)) = (k : ZMod 2) := fun k => by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have h0 : (k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr hk))
      simp [hk, h0]
    · have h2 : (2 : ZMod 2) = 0 := rfl
      have h1 : (k : ZMod 2) = 1 := by
        rw [← Nat.div_add_mod k 2, hk, Nat.cast_add, Nat.cast_mul]
        simp [h2]
      simp [hk, h1]
  exact hcast (weight (x * y))

/-- The `𝔽₂` inner product of two `BitVec` words via `equivBitVec.symm` is the parity of the
Hamming weight of their bitwise AND. -/
theorem dotProduct_equivBitVec_symm (u v : BitVec w) :
    equivBitVec.symm u ⬝ᵥ equivBitVec.symm v =
      decide (weight (equivBitVec.symm (u &&& v)) % 2 = 1) := by
  rw [dotProduct_eq_decide_weight_mul, equivBitVec_symm_and]

/-- The `𝔽₂` inner product splits across `Fin.append` as the XOR of the component inner products. -/
theorem dotProduct_append {a b : ℕ} (u₁ u₂ : BitString a) (v₁ v₂ : BitString b) :
    Fin.append u₁ v₁ ⬝ᵥ Fin.append u₂ v₂ = (u₁ ⬝ᵥ u₂ ^^ v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Bool.add_eq_xor]

end Cslib.BitString
