/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Basic

/-!
# Non-Uniform `B₂` Arithmetic `Synthesis` Bounds in `ZMod (2 ^ m + 1)`

This module establishes linear-size `Synthesis` and existential circuit-size bounds over `B₂`
for canonical `(m + 1)`-bit Fermat-ring arithmetic in `ZMod (2 ^ m + 1)`:

* Addition (`synthesis_b2_fermatAdd`, `exists_b2Circuit_fermatAdd_on_canonical`) in `13 * m + 19`
  (resp. `13 * m + 21`) gates.
* Negation (`synthesis_b2_fermatNeg`) in `8 * m + 8` gates.
* Subtraction (`synthesis_b2_fermatSub`, `exists_b2Circuit_fermatSub_on_canonical`) in `14 * m + 15`
  (resp. `14 * m + 17`) gates.
* Zero-multiplier power-of-2 twiddle scaling (`synthesis_b2_fermatMulPow2`,
  `exists_b2Circuit_fermatMulPow2_on_canonical`) in `14 * m + 15` (resp. `14 * m + 17`) gates.
* Canonical reduction of arbitrary `(W + 1)`-bit words (`synthesis_b2_fermatCanonRed`) in
  `8 * W + 9` gates.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatAdd_on_canonical`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatSub_on_canonical`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatMulPow2_on_canonical`:
  standalone linear-size existential `B₂` circuit-size bounds on canonical `[0, 2 ^ m]` inputs.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatAdd`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatNeg`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatSub`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatMulPow2`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatCanonRed`: composable `Synthesis`
  gadgets consumed by the negacyclic FFT and Garner CRT stages.

## Implementation notes

Each Fermat operation is first expressed as a pure `BitVec` formula (`fermatAddWord`,
`fermatNegWord`, `fermatSubWord`, `fermatMulPow2Word`) on arbitrary `(m + 1)`-bit words. Proving
wire synthesis once at the `BitVec` level lets both the composable `Synthesis` theorems (for
`canonicalFermatWord`-encoded inputs) and the standalone `ComputesOn` circuit theorems share the
same synthesis proof without duplicating gate plumbing.
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Compile-time `k`-bit modulus word `2 ^ m + 1`. -/
private abbrev fermatModWord (k m : ℕ) : BitVec k :=
  BitVec.ofNat k (2 ^ m + 1)

/-- Bit-vector formula for canonical Fermat addition on `[0, 2 ^ m]`. -/
private def fermatAddWord (m : ℕ) (U V : BitVec (m + 1)) : BitVec (m + 1) :=
  let S : BitVec (m + 2) := U.setWidth (m + 2) + V.setWidth (m + 2)
  let M : BitVec (m + 2) := fermatModWord (m + 2) m
  if S.ult M then S.setWidth (m + 1) else (S - M).setWidth (m + 1)

/-- Bit-vector formula for canonical Fermat negation on `[0, 2 ^ m]`. -/
private def fermatNegWord (m : ℕ) (U : BitVec (m + 1)) : BitVec (m + 1) :=
  if !decide (U = 0) then fermatModWord (m + 1) m - U else 0

/-- Bit-vector formula for canonical Fermat subtraction on `[0, 2 ^ m]`. -/
private def fermatSubWord (m : ℕ) (U V : BitVec (m + 1)) : BitVec (m + 1) :=
  if U.ult V then (U - V) + fermatModWord (m + 1) m else U - V

/-- Low `(m - r)` bits of `U` shifted left by `r`, used in power-of-2 Fermat twiddle scaling. -/
private def twiddleLowShift (m r : ℕ) (U : BitVec (m + 1)) : BitVec (m + 1) :=
  ((U.setWidth (m - r)).setWidth (m + 1)) <<< r

/-- High bits `U >>> (m - r)`, used in power-of-2 Fermat twiddle scaling. -/
private def twiddleHighPart (m r : ℕ) (U : BitVec (m + 1)) : BitVec (m + 1) :=
  U >>> (m - r)

/-- Bit-vector formula for power-of-2 twiddle scaling `(U * 2 ^ t) mod (2 ^ m + 1)`. -/
private def fermatMulPow2Word (m t : ℕ) (U : BitVec (m + 1)) : BitVec (m + 1) :=
  let t' := t % (2 * m)
  let q := t' / m
  let r := t' % m
  if r = 0 then
    if q = 0 then U else fermatNegWord m U
  else if q = 0 then
    fermatSubWord m (twiddleLowShift m r U) (twiddleHighPart m r U)
  else
    fermatSubWord m (twiddleHighPart m r U) (twiddleLowShift m r U)

/-! ### 1. Exact `BitVec` formulas on canonical Fermat words -/

private theorem canonicalFermatWord_add_eq (m : ℕ) (u v : ZMod (2 ^ m + 1)) :
    canonicalFermatWord m (u + v) =
      fermatAddWord m (canonicalFermatWord m u) (canonicalFermatWord m v) := by
  have hu := u.val_lt
  have hv := v.val_lt
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m ∧ 2 ^ (m + 2) = 4 * 2 ^ m ∧ 1 ≤ 2 ^ m :=
    ⟨by grind [pow_succ], by grind [pow_succ], Nat.one_le_two_pow⟩
  dsimp only [fermatAddWord, fermatModWord]
  set S := (canonicalFermatWord m u).setWidth (m + 2) + (canonicalFermatWord m v).setWidth (m + 2)
  have hS : S.toNat = u.val + v.val := by
    simp only [S, BitVec.toNat_add, BitVec.toNat_setWidth, toNat_canonicalFermatWord,
      Nat.mod_eq_of_lt (by omega : u.val < 2 ^ (m + 2)),
      Nat.mod_eq_of_lt (by omega : v.val < 2 ^ (m + 2)),
      Nat.mod_eq_of_lt (by omega : u.val + v.val < 2 ^ (m + 2))]
  have hM : (BitVec.ofNat (m + 2) (2 ^ m + 1)).toNat = 2 ^ m + 1 := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ m + 1 < 2 ^ (m + 2))]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord, ZMod.val_add]
  split_ifs with h <;> simp only [BitVec.ult, hS, hM, decide_eq_true_eq] at h
  · rw [BitVec.toNat_setWidth, hS, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hS, hM,
      mod_eq_sub_of_le_of_lt (by omega) (by omega), sub_add_mod_self (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]

private theorem canonicalFermatWord_neg_eq (m : ℕ) (u : ZMod (2 ^ m + 1)) :
    canonicalFermatWord m (-u) = fermatNegWord m (canonicalFermatWord m u) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_canonicalFermatWord]
  rcases eq_or_ne u 0 with rfl | h0
  · have h0 : canonicalFermatWord m 0 = 0 :=
      BitVec.eq_of_toNat_eq (by simp [toNat_canonicalFermatWord])
    simp [fermatNegWord, h0]
  · have hu := u.val_lt
    have hupos : 0 < u.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero u).mp h0)
    have hpow := two_pow_add_one_le_two_pow_succ m
    simp only [fermatNegWord, fermatModWord,
      show canonicalFermatWord m u ≠ 0 from
        fun h => h0 (by simpa [toNat_canonicalFermatWord] using congrArg BitVec.toNat h),
      decide_false, Bool.not_false, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat,
      toNat_canonicalFermatWord, ZMod.neg_val, ite_eq_right_iff.mpr fun h => absurd h h0,
      Nat.add_mod_mod]
    rw [show 2 ^ (m + 1) - u.val + (2 ^ m + 1) = (2 ^ m + 1 - u.val) + 2 ^ (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem canonicalFermatWord_sub_eq (m : ℕ) (u v : ZMod (2 ^ m + 1)) :
    canonicalFermatWord m (u - v) =
      fermatSubWord m (canonicalFermatWord m u) (canonicalFermatWord m v) := by
  have hu := u.val_lt
  have hv := v.val_lt
  have hpow := two_pow_add_one_le_two_pow_succ m
  apply BitVec.eq_of_toNat_eq
  simp only [fermatSubWord, fermatModWord, toNat_canonicalFermatWord]
  split_ifs with h <;> simp only [BitVec.ult, toNat_canonicalFermatWord, decide_eq_true_eq] at h
  · rw [show u - v = ((2 ^ m + 1 + u.val - v.val : ℕ) : ZMod (2 ^ m + 1)) by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_sub,
      BitVec.toNat_ofNat, toNat_canonicalFermatWord, toNat_canonicalFermatWord,
      Nat.add_mod_mod, Nat.mod_add_mod,
      show 2 ^ (m + 1) - v.val + u.val + (2 ^ m + 1) =
        (2 ^ m + 1 + u.val - v.val) + 2 ^ (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show u - v = ((u.val - v.val : ℕ) : ZMod (2 ^ m + 1)) by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), BitVec.toNat_sub, toNat_canonicalFermatWord,
      toNat_canonicalFermatWord, sub_add_mod_self (by omega) (by omega)]

/-- Zero-multiplier power-of-2 twiddle identity in `ZMod (2 ^ m + 1)` (`m ≥ 1`, `0 < r < m`):
splitting `u = L + 2 ^ (m - r) * H` gives `u * 2 ^ r = L * 2 ^ r - H` with both terms pure wire
shifts of `canonicalFermatWord m u` bounded by `2 ^ m`. -/
private theorem fermat_mul_two_pow_eq_sub {m r : ℕ} (hrm : r < m) (u : ZMod (2 ^ m + 1)) :
    u * (2 : ZMod (2 ^ m + 1)) ^ r =
        ((twiddleLowShift m r (canonicalFermatWord m u)).toNat : ZMod (2 ^ m + 1)) -
          ((twiddleHighPart m r (canonicalFermatWord m u)).toNat : ZMod (2 ^ m + 1)) ∧
      (twiddleLowShift m r (canonicalFermatWord m u)).toNat ≤ 2 ^ m ∧
      (twiddleHighPart m r (canonicalFermatWord m u)).toNat ≤ 2 ^ m := by
  have hu := u.val_lt
  have hpow1 := two_pow_add_one_le_two_pow_succ m
  have hpow_mr : 2 ^ (m - r) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul_pow : 2 ^ (m - r) * 2 ^ r = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hrm.le]
  have hrem_lt : u.val % 2 ^ (m - r) < 2 ^ (m - r) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrem_mul_lt : (u.val % 2 ^ (m - r)) * 2 ^ r < 2 ^ m :=
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hrem_lt (Nat.two_pow_pos r)) hmul_pow
  have hLval : (twiddleLowShift m r (canonicalFermatWord m u)).toNat =
      (u.val % 2 ^ (m - r)) * 2 ^ r := by
    simp only [twiddleLowShift, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      toNat_canonicalFermatWord, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : u.val % 2 ^ (m - r) < 2 ^ (m + 1)),
      Nat.mod_eq_of_lt (by omega : (u.val % 2 ^ (m - r)) * 2 ^ r < 2 ^ (m + 1))]
  have hHval : (twiddleHighPart m r (canonicalFermatWord m u)).toNat = u.val / 2 ^ (m - r) := by
    simp only [twiddleHighPart, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      toNat_canonicalFermatWord]
  refine ⟨?_, by omega, hHval ▸ ((Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _)).mpr
      (by omega)).trans (Nat.pow_le_pow_right (by decide) hrm.le)⟩
  rw [hLval, hHval]
  conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Nat.mod_add_div u.val (2 ^ (m - r))]
  push_cast
  rw [add_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hrm.le, two_pow_eq_neg_one_zmod]
  ring

/-- `fermatMulPow2Word m t` agrees with multiplication by `2 ^ t` on canonical Fermat words. -/
private theorem canonicalFermatWord_mul_two_pow_eq {m : ℕ} (hm : 1 ≤ m) (t : ℕ)
    (u : ZMod (2 ^ m + 1)) :
    canonicalFermatWord m (u * (2 : ZMod (2 ^ m + 1)) ^ t) =
      fermatMulPow2Word m t (canonicalFermatWord m u) := by
  dsimp only [fermatMulPow2Word]
  rw [two_pow_mod_two_mul_zmod m t]
  set t' := t % (2 * m)
  set q := t' / m
  set r := t' % m
  have hqr : t' = q * m + r := by grind [Nat.div_add_mod]
  have hq : q = 0 ∨ q = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mod_lt t (by omega))))
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · rcases hq with hq0 | hq1
    · simp [hr0, hq0, show t' = 0 by grind]
    · simpa [hr0, hq1, show t' = m by grind, two_pow_eq_neg_one_zmod] using
        canonicalFermatWord_neg_eq m u
  · obtain ⟨hmul, hLle, hHle⟩ := fermat_mul_two_pow_eq_sub (r := r) (Nat.mod_lt t' (by omega)) u
    rcases hq with hq0 | hq1
    · simp [hrpos.ne', hq0, show t' = r by grind, hmul, canonicalFermatWord_sub_eq,
        canonicalFermatWord_natCast_of_le hLle, canonicalFermatWord_natCast_of_le hHle]
    · simp only [hrpos.ne', hq1, one_ne_zero, ↓reduceIte, show t' = m + r by grind,
        pow_add, two_pow_eq_neg_one_zmod]
      rw [show u * (-1 * (2 : ZMod (2 ^ m + 1)) ^ r) = -(u * (2 : ZMod (2 ^ m + 1)) ^ r) by ring,
        hmul, neg_sub, canonicalFermatWord_sub_eq, canonicalFermatWord_natCast_of_le hHle,
        canonicalFermatWord_natCast_of_le hLle]

/-! ### 2. Composable `B₂` Fermat-ring synthesis gadgets -/

section SynthesisGadgets

variable {n m : ℕ} {s : Set (BooleanFunction n)}

private theorem synthesis_b2_fermatAdd_words
    (U V : BitString n → BitVec (m + 1)) (hU : wordWires U ⊆ s) (hV : wordWires V ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => fermatAddWord m (U x) (V x)) (13 * m + 19) := by
  let S : BitString n → BitVec (m + 2) := fun x => (U x).setWidth (m + 2) + (V x).setWidth (m + 2)
  let M : BitVec (m + 2) := fermatModWord (m + 2) m
  exact (((synthesis_b2_word_add_ext U V hU hV hF).comp
    (synthesis_b2_word_sub_const_ult S M Set.subset_union_right
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))).trans
    (synthesis_b2_word_mux (fun x => (S x).ult M)
      (fun x => (S x).setWidth (m + 1)) (fun x => (S x - M).setWidth (m + 1))
      (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _ rfl)))
      (wordWires_setWidth_subset (Set.subset_union_left.trans Set.subset_union_right)
        (Set.mem_union_left _ hF))
      (wordWires_setWidth_subset
        ((Set.subset_union_left.trans Set.subset_union_right).trans Set.subset_union_right)
        (Set.mem_union_left _ hF)))).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Canonical `(m + 1)`-bit Fermat addition in `13 * m + 19` `B₂` gates. -/
theorem synthesis_b2_fermatAdd (u v : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x + v x)) (13 * m + 19) := by
  simpa only [canonicalFermatWord_add_eq] using synthesis_b2_fermatAdd_words _ _ hu hv hF hT

private theorem synthesis_b2_fermatNeg_words
    (U : BitString n → BitVec (m + 1)) (hU : wordWires U ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => fermatNegWord m (U x)) (8 * m + 8) := by
  let M : BitVec (m + 1) := fermatModWord (m + 1) m
  exact (((synthesis_b2_word_sub (fun _ => M) U (wordWires_const_subset M hF hT) hU hT).comp
    (synthesis_b2_word_isZero U (hU.trans Set.subset_union_left) (Set.mem_union_left _ hT))).trans
    (synthesis_b2_word_mask (fun x => decide (U x = 0)) true (fun x => M - U x)
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))
      (Set.subset_union_left.trans Set.subset_union_right))).mono Set.Subset.rfl Set.Subset.rfl
    (by omega)

/-- Canonical `(m + 1)`-bit Fermat negation in `8 * m + 8` `B₂` gates. -/
theorem synthesis_b2_fermatNeg (u : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (-u x)) (8 * m + 8) := by
  simpa only [canonicalFermatWord_neg_eq] using synthesis_b2_fermatNeg_words _ hu hF hT

/-- Synthesize conditional Fermat subtraction `fermatSubWord m (A x) (B x)` on two `(m + 1)`-bit
words in `14 * m + 15` `B₂` gates. -/
private theorem synthesis_b2_fermatSub_words
    (A B : BitString n → BitVec (m + 1)) (hA : wordWires A ⊆ s) (hB : wordWires B ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => fermatSubWord m (A x) (B x)) (14 * m + 15) := by
  let M : BitVec (m + 1) := fermatModWord (m + 1) m
  exact (((synthesis_b2_word_sub_ult A B hA hB hT).comp
    (synthesis_b2_word_add (fun x => A x - B x) (fun _ => M)
      (Set.subset_union_left.trans Set.subset_union_right)
      ((wordWires_const_subset M hF hT).trans Set.subset_union_left)
      (Set.mem_union_left _ hF))).trans
    (synthesis_b2_word_mux (fun x => (A x).ult (B x))
      (fun x => (A x - B x) + M) (fun x => A x - B x)
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
      (Set.subset_union_right.trans Set.subset_union_right)
      ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_right))).mono
    Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Canonical `(m + 1)`-bit Fermat subtraction in `14 * m + 15` `B₂` gates. -/
theorem synthesis_b2_fermatSub (u v : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x - v x)) (14 * m + 15) := by
  simpa only [canonicalFermatWord_sub_eq] using synthesis_b2_fermatSub_words _ _ hu hv hF hT

/-- Word-level power-of-2 twiddle synthesis `fermatMulPow2Word m t (U x)` in `14 * m + 15` `B₂`
gates (pure wire shifts plus at most one Fermat subtraction or negation). -/
private theorem synthesis_b2_fermatMulPow2_words (t : ℕ)
    (U : BitString n → BitVec (m + 1)) (hU : wordWires U ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s (wordWires fun x => fermatMulPow2Word m t (U x)) (14 * m + 15) := by
  dsimp only [fermatMulPow2Word]
  have hL : wordWires (fun x => twiddleLowShift m ((t % (2 * m)) % m) (U x)) ⊆ s :=
    wordWires_shiftLeft_subset (wordWires_setWidth_subset (wordWires_setWidth_subset hU hF) hF) hF
  have hH : wordWires (fun x => twiddleHighPart m ((t % (2 * m)) % m) (U x)) ⊆ s :=
    wordWires_ushiftRight_subset hU hF
  split_ifs
  · exact (Synthesis.of_subset hU).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  · exact (synthesis_b2_fermatNeg_words U hU hF hT).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  · exact synthesis_b2_fermatSub_words _ _ hL hH hF hT
  · exact synthesis_b2_fermatSub_words _ _ hH hL hF hT

/-- Zero-multiplier power-of-2 twiddle scaling `(u * 2 ^ t) mod (2 ^ m + 1)` for `m ≥ 1` in at most
`14 * m + 15` `B₂` gates (pure wire shifts plus at most one Fermat subtraction or negation). -/
theorem synthesis_b2_fermatMulPow2 (hm : 1 ≤ m) (t : ℕ)
    (u : BitString n → ZMod (2 ^ m + 1))
    (hu : wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord m (u x * (2 : ZMod (2 ^ m + 1)) ^ t))
      (14 * m + 15) := by
  simpa only [canonicalFermatWord_mul_two_pow_eq hm t] using
    synthesis_b2_fermatMulPow2_words t _ hu hF hT

/-- Canonicalize an arbitrary `(W + 1)`-bit wire vector (`1 ≤ W`) into `canonicalFermatWord W`
modulo `2 ^ W + 1` in `8 * W + 9` `B₂` gates. -/
theorem synthesis_b2_fermatCanonRed {W : ℕ} (hW : 1 ≤ W)
    (z : BitString n → BitString (W + 1))
    (hz : wordWires (fun x => BitString.equivBitVec (z x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord W (fermatWordMod W (z x))) (8 * W + 9) := by
  let U : BitString n → BitVec (W + 1) := fun x => BitString.equivBitVec (z x)
  let M : BitVec (W + 1) := fermatModWord (W + 1) W
  refine ((synthesis_b2_word_sub_const_ult U M hz hF hT).trans
    (synthesis_b2_word_mux (fun x => (U x).ult M) U (fun x => U x - M)
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))
      (hz.trans Set.subset_union_left) (Set.subset_union_left.trans Set.subset_union_right))).mono
    Set.Subset.rfl (fun _ ⟨i, hi⟩ => hi ▸ ⟨i, funext fun x =>
      congrArg (BitVec.getLsbD · i.val) (BitVec.eq_of_toNat_eq ?_)⟩) (by omega)
  have h2W : 2 ≤ 2 ^ W := Nat.le_self_pow (by omega) 2
  have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by grind [pow_succ]
  have hM : M.toNat = 2 ^ W + 1 := by
    simp only [M, fermatModWord, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ W + 1 < 2 ^ (W + 1))]
  dsimp only [U]
  rw [toNat_canonicalFermatWord, fermatWordMod, ZMod.val_natCast,
    ← BitString.toNat_equivBitVec_eq_equivFin (z x)]
  split_ifs with h <;> simp only [BitVec.ult, hM, decide_eq_true_eq] at h
  · exact (Nat.mod_eq_of_lt h).symm
  · have := (BitString.equivBitVec (z x)).isLt
    rw [BitVec.toNat_sub, hM, sub_add_mod_self (by omega) (by omega),
      mod_eq_sub_of_le_of_lt (by omega) (by omega)]

end SynthesisGadgets

/-! ### 3. Standalone `B₂` circuit-size bounds on canonical `[0, 2 ^ m]` inputs -/

/-- Non-uniform existential `B₂` circuit-size bound (via `Synthesis`) for computing
`fermatAddBits m` on canonical `[0, 2 ^ m]` inputs in at most `13 * m + 21` gates. -/
theorem exists_b2Circuit_fermatAdd_on_canonical (m : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) ((m + 1) + (m + 1)) (m + 1),
      c.ComputesOn B2Interp
        {uv | (BitString.equivFin (m + 1) (BitString.fstBits uv)).val ≤ 2 ^ m ∧
              (BitString.equivFin (m + 1) (BitString.sndBits uv)).val ≤ 2 ^ m}
        (fermatAddBits m) ∧
      c.size ≤ 13 * m + 21 := by
  obtain ⟨c, hc, hsz⟩ := ((synthesis_b2_with_consts fun hin hF hT =>
    synthesis_b2_fermatAdd_words _ _ (wordWires_fstBits_subset (m + 1) hin)
      (wordWires_sndBits_subset (m + 1) hin) hF hT).mono Set.Subset.rfl Set.Subset.rfl
      (b := 13 * m + 21) (by omega)).exists_circuit_outputs (m := m + 1)
  exact ⟨c, fun uv huv => (hc uv).trans (funext fun i => by
    change (fermatAddWord m _ _).getLsbD i.val = fermatAddBits m uv i
    rw [← canonicalFermatWord_fermatWordMod huv.1, ← canonicalFermatWord_fermatWordMod huv.2,
      ← canonicalFermatWord_add_eq, getLsbD_canonicalFermatWord]
    simp only [fermatAddBits, fermatWordMod, ZMod.natCast_mod, Nat.cast_add]), hsz⟩

/-- Non-uniform existential `B₂` circuit-size bound (via `Synthesis`) for computing
`fermatSubBits m` on canonical `[0, 2 ^ m]` inputs in at most `14 * m + 17` gates. -/
theorem exists_b2Circuit_fermatSub_on_canonical (m : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) ((m + 1) + (m + 1)) (m + 1),
      c.ComputesOn B2Interp
        {uv | (BitString.equivFin (m + 1) (BitString.fstBits uv)).val ≤ 2 ^ m ∧
              (BitString.equivFin (m + 1) (BitString.sndBits uv)).val ≤ 2 ^ m}
        (fermatSubBits m) ∧
      c.size ≤ 14 * m + 17 := by
  obtain ⟨c, hc, hsz⟩ := ((synthesis_b2_with_consts fun hin hF hT =>
    synthesis_b2_fermatSub_words _ _ (wordWires_fstBits_subset (m + 1) hin)
      (wordWires_sndBits_subset (m + 1) hin) hF hT).mono Set.Subset.rfl Set.Subset.rfl
      (b := 14 * m + 17) (by omega)).exists_circuit_outputs (m := m + 1)
  exact ⟨c, fun uv huv => (hc uv).trans (funext fun i => by
    change (fermatSubWord m _ _).getLsbD i.val = fermatSubBits m uv i
    rw [← canonicalFermatWord_fermatWordMod huv.1, ← canonicalFermatWord_fermatWordMod huv.2,
      ← canonicalFermatWord_sub_eq, getLsbD_canonicalFermatWord]
    rfl), hsz⟩

/-- Non-uniform existential `B₂` circuit-size bound (via `Synthesis`) for computing
`fermatMulPow2Bits m t` on canonical `[0, 2 ^ m]` inputs (`m ≥ 1`) in at most
`14 * m + 17` gates. -/
theorem exists_b2Circuit_fermatMulPow2_on_canonical {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) (m + 1) (m + 1),
      c.ComputesOn B2Interp
        {u | (BitString.equivFin (m + 1) u).val ≤ 2 ^ m}
        (fermatMulPow2Bits m t) ∧
      c.size ≤ 14 * m + 17 := by
  obtain ⟨c, hc, hsz⟩ := ((synthesis_b2_with_consts fun hin hF hT =>
    synthesis_b2_fermatMulPow2_words (m := m) t _ (wordWires_equivBitVec_subset hin) hF hT).mono
    Set.Subset.rfl Set.Subset.rfl (b := 14 * m + 17) (by omega)).exists_circuit_outputs (m := m + 1)
  exact ⟨c, fun u hu => (hc u).trans (funext fun i => by
    change (fermatMulPow2Word m t _).getLsbD i.val = fermatMulPow2Bits m t u i
    rw [← canonicalFermatWord_fermatWordMod hu, ← canonicalFermatWord_mul_two_pow_eq hm t,
      getLsbD_canonicalFermatWord]
    rfl), hsz⟩

end Cslib.Circuits.Boolean.FermatNegacyclicB2
