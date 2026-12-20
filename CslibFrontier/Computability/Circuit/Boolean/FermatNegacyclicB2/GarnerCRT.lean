/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplier-Free Garner CRT and Radix-`2 ^ b` Fermat Recombination

This module establishes `B₂` `Synthesis` bounds and algebraic correctness for the reconstruction
half of one recursive Schönhage–Strassen stage over `ZMod (2 ^ W + 1)` (`W = 2 ^ k * b`,
`m = 2 * b`):

1. **Multiplier-free Garner CRT (`garner_crt_signed_reconstruct`, `synthesis_b2_garnerStage`):**
   whenever `(2 ^ m + 1) % 2 ^ (k + 2) = 1`, the signed integer negacyclic convolution entry
   `c ∈ (-(2 ^ k - 1) * (2 ^ m + 1), 2 ^ k * (2 ^ m + 1))` is reconstructed from
   `y = (c : ZMod (2 ^ m + 1))` and `z = (c : ZMod (2 ^ (k + 2)))` using only a `(k + 2)`-bit
   subtraction `δ = z - y` and sign-bit magnitude splitting (`garnerPos`, `garnerNeg`), in
   `14 * 2 ^ k * (k + 2)` `B₂` gates.
2. **Radix-`2 ^ b` recombination (`fermatRecombineVal`, `synthesis_b2_fermatRecombine`,
   `fermatRecombine_eq_mul`):** repacks the three `b`-bit limbs of `y` and the signed magnitudes
   `pos, neg < 2 ^ k < 2 ^ b` at zero gate cost and folds them into `ZMod (2 ^ W + 1)` in
   `108 * W + 136` `B₂` gates.
3. **Top-bit `-1` multiplexer (`synthesis_b2_fermatTopMux`)** and zero-gate limb extraction
   (`vecFermatWires_limbs_subset`) handle the exceptional residue `2 ^ W ≡ -1` in `22 * W + 22`
   `B₂` gates.

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatLimbs`: `R` radix-`2 ^ b` limbs sliced from a
  canonical `W`-bit Fermat residue.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.garnerDelta`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.garnerPos`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.garnerNeg`: multiplier-free Garner CRT difference and
  signed-magnitude extraction.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatRecombineVal`: radix-`2 ^ b` recombination of
  Garner CRT outputs into `ZMod (2 ^ W + 1)`.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_garnerStage`: `B₂` `Synthesis` bound
  for per-coordinate Garner CRT signed-magnitude extraction.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatRecombine`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatRecombine_eq_mul`: synthesis and algebraic
  correctness of radix-`2 ^ b` Fermat recombination on strict inputs `< 2 ^ W`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatTopMux`: `B₂` `Synthesis` bound
  for the top-bit `-1` multiplexer extending strict-input multiplication to all of
  `ZMod (2 ^ W + 1)`.

## Implementation notes

Multi-part Garner CRT arithmetic invariants are bundled into the documented `Prop`-valued structure
`GarnerReconstructSpec` rather than anonymous conjunction tuples, avoiding positional `.2.1`
projection chains and keeping every theorem statement free of `let` bindings.
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset

/-! ### 1. Limb slicing and Garner CRT signed-magnitude primitives -/

/-- Radix-`2 ^ b` limb slices of a canonical `W`-bit Fermat word. -/
@[expose] def fermatLimbs (R b W : ℕ) (u : ZMod (2 ^ W + 1)) : Fin R → BitVec b :=
  fun i => (canonicalFermatWord W u >>> (i.val * b)).setWidth b

/-- Garner CRT difference `δ = z - y (mod 2 ^ (k + 2))` from a `(k + 2)`-bit residue `z` and a
canonical Fermat residue `y : ZMod (2 ^ m + 1)`. -/
abbrev garnerDelta {k m : ℕ} (z : BitVec (k + 2)) (y : ZMod (2 ^ m + 1)) : BitVec (k + 2) :=
  z - (canonicalFermatWord m y).setWidth (k + 2)

/-- Nonnegative magnitude extracted from Garner difference `δ` when its sign bit `k + 1` is `0`. -/
@[expose] def garnerPos (k : ℕ) (δ : BitVec (k + 2)) : BitVec (k + 2) :=
  if !δ.getLsbD (k + 1) then δ else 0

/-- Negative magnitude extracted from Garner difference `δ` when its sign bit `k + 1` is `1`. -/
@[expose] def garnerNeg (k : ℕ) (δ : BitVec (k + 2)) : BitVec (k + 2) :=
  if δ.getLsbD (k + 1) then (0 : BitVec (k + 2)) - δ else 0

/-- Garner difference computed directly from an integer `c`'s residues modulo `2 ^ (k + 2)` and
`2 ^ m + 1`. -/
private abbrev garnerIntDelta (k m : ℕ) (c : ℤ) : BitVec (k + 2) :=
  BitVec.ofNat (k + 2) (c : ZMod (2 ^ (k + 2))).val -
    BitVec.ofNat (k + 2) (c : ZMod (2 ^ m + 1)).val

/-- Signed-magnitude Garner CRT reconstruction invariants for an integer `c` in the balanced window
`(-(2 ^ k - 1) * (2 ^ m + 1), 2 ^ k * (2 ^ m + 1))`. -/
private structure GarnerReconstructSpec (k m : ℕ) (c : ℤ) : Prop where
  /-- Exact integer identity `c = y + pos * (2 ^ m + 1) - neg * (2 ^ m + 1)`. -/
  val_eq :
    c = ((c : ZMod (2 ^ m + 1)).val : ℤ) +
      ((garnerPos k (garnerIntDelta k m c)).toNat : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) -
      ((garnerNeg k (garnerIntDelta k m c)).toNat : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ)
  /-- Positive magnitude is strictly below `2 ^ k`. -/
  pos_lt : (garnerPos k (garnerIntDelta k m c)).toNat < 2 ^ k
  /-- Negative magnitude is strictly below `2 ^ k`. -/
  neg_lt : (garnerNeg k (garnerIntDelta k m c)).toNat < 2 ^ k

/-! ### 2. Multiplier-free Garner CRT correctness -/

/-- Multiplier-free Garner CRT signed reconstruction for an integer `c` with
`-(2 ^ k - 1) * (2 ^ m + 1) < c < 2 ^ k * (2 ^ m + 1)` when `(2 ^ m + 1) % 2 ^ (k + 2) = 1`. -/
private theorem garner_crt_signed_reconstruct {k m : ℕ} {c : ℤ}
    (hgarner : (2 ^ m + 1) % 2 ^ (k + 2) = 1)
    (hlo : -((2 ^ k - 1 : ℕ) : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) < c)
    (hhi : c < (2 ^ k : ℕ) * ((2 ^ m + 1 : ℕ) : ℤ)) :
    GarnerReconstructSpec k m c := by
  let R := 2 ^ k
  let M₁ := 2 ^ m + 1
  let y : ℕ := (c : ZMod M₁).val
  let δ : BitVec (k + 2) := garnerIntDelta k m c
  let w : ℕ := y + δ.toNat * M₁
  have h2d : 2 ^ (k + 2) = 4 * R := by
    dsimp only [R]
    ring
  have hR_pos : 0 < R := Nat.two_pow_pos k
  have hδ_lt : δ.toNat < 4 * R := h2d ▸ δ.isLt
  have hy_lt : y < M₁ := ZMod.val_lt _
  have hdvd_prod : ((4 * R * M₁ : ℕ) : ℤ) ∣ ((w : ℤ) - c) := by
    rw [show ((4 * R * M₁ : ℕ) : ℤ) = (M₁ : ℤ) * ((2 ^ (k + 2) : ℕ) : ℤ) by
      push_cast [h2d]
      ring]
    refine (Nat.isCoprime_iff_coprime.mpr (by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hgarner,
        Nat.gcd_one_left])).mul_dvd ?_ ?_
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [w]
      simp [y]
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [w]
      rw [show (M₁ : ZMod (2 ^ (k + 2))) = 1 by rw [← ZMod.natCast_mod, hgarner, Nat.cast_one],
        mul_one]
      simp only [δ, garnerIntDelta, BitVec.toNat_sub, BitVec.toNat_ofNat, ZMod.natCast_mod]
      rw [Nat.cast_add, Nat.cast_sub (Nat.mod_lt y (Nat.two_pow_pos _)).le, ZMod.natCast_self,
        zero_sub, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_zmod_val]
      ring
  have hflag : δ.getLsbD (k + 1) = true ↔ 2 * R ≤ δ.toNat := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
      show 2 ^ (k + 1) = 2 * R from (pow_succ' 2 k).trans rfl]
    have hq : δ.toNat / (2 * R) < 2 :=
      (Nat.div_lt_iff_lt_mul (show 0 < 2 * R by omega)).mpr (by omega)
    have hdiv := Nat.div_add_mod δ.toNat (2 * R)
    have hmod := Nat.mod_lt δ.toNat (show 0 < 2 * R by omega)
    rcases hq' : δ.toNat / (2 * R) with _ | _ | q <;> rw [hq'] at hq hdiv <;> omega
  obtain ⟨q, hq⟩ := hdvd_prod
  have hq' : (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) - c = 4 * (R : ℤ) * (M₁ : ℤ) * q := by
    simpa only [w, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hq
  have hM₁_pos : (0 : ℤ) < M₁ := by positivity
  have hRM_pos : (0 : ℤ) < (R : ℤ) * (M₁ : ℤ) := by positivity
  have hw_nn : (0 : ℤ) ≤ (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) := by positivity
  have hw_ltZ : (y : ℤ) + (δ.toNat : ℤ) * (M₁ : ℤ) < 4 * (R : ℤ) * (M₁ : ℤ) := by
    exact_mod_cast (by nlinarith only [hδ_lt, hy_lt] : y + δ.toNat * M₁ < 4 * R * M₁)
  have hzero : (0 : BitVec (k + 2)).toNat = 0 := rfl
  by_cases hc : 0 ≤ c
  · have hhiZ : c < (R : ℤ) * (M₁ : ℤ) := hhi
    have hq0 : q = 0 := by
      have : -1 < q ∧ q < 1 :=
        ⟨by nlinarith only [hq', hhiZ, hw_nn, hRM_pos],
         by nlinarith only [hq', hc, hw_ltZ, hRM_pos]⟩
      omega
    rw [hq0, mul_zero] at hq'
    have hδ_lt_R : δ.toNat < R := by
      exact_mod_cast
        (by nlinarith only [hq', hhiZ, hM₁_pos, Nat.cast_nonneg (α := ℤ) y] :
          (δ.toNat : ℤ) < (R : ℤ))
    have hnf : (garnerIntDelta k m c).getLsbD (k + 1) = false :=
      Bool.eq_false_iff.mpr fun h => Nat.not_le_of_lt (by omega) (hflag.mp h)
    have hpos : garnerPos k (garnerIntDelta k m c) = δ :=
      ite_eq_left (by simp only [hnf, Bool.not_false])
    have hneg : garnerNeg k (garnerIntDelta k m c) = 0 :=
      ite_eq_right (by simp only [hnf, Bool.false_eq_true, not_false_eq_true])
    refine ⟨?_, hpos ▸ hδ_lt_R, hneg ▸ hR_pos⟩
    rw [hpos, hneg, hzero]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    linear_combination -hq'
  · have hlo' : -((R : ℤ) - 1) * (M₁ : ℤ) < c := by
      rwa [Nat.cast_sub hR_pos, Nat.cast_one] at hlo
    have hq1 : q = 1 := by
      have : 0 < q ∧ q < 2 :=
        ⟨by nlinarith only [hq', hc, hw_nn, hRM_pos],
         by nlinarith only [hq', hlo', hw_ltZ, hRM_pos, hM₁_pos]⟩
      omega
    rw [hq1, mul_one] at hq'
    have hδ_gt : 3 * R < δ.toNat := by
      exact_mod_cast (by nlinarith only [hq', hlo', (by exact_mod_cast hy_lt : (y : ℤ) < M₁),
        hM₁_pos] : (3 * R : ℤ) < (δ.toNat : ℤ))
    have hnf : (garnerIntDelta k m c).getLsbD (k + 1) = true := hflag.mpr (by omega)
    have hneg_eq : (garnerNeg k (garnerIntDelta k m c)).toNat = 4 * R - δ.toNat := by
      rw [garnerNeg, ite_eq_left hnf, BitVec.toNat_sub, hzero, Nat.add_zero, h2d]
      exact Nat.mod_eq_of_lt (show 4 * R - δ.toNat < 4 * R by omega)
    have hpos : garnerPos k (garnerIntDelta k m c) = 0 :=
      ite_eq_right (by simp only [hnf, Bool.not_true, Bool.false_eq_true, not_false_eq_true])
    refine ⟨?_, hpos ▸ hR_pos, hneg_eq.symm ▸ (by omega : 4 * R - δ.toNat < R)⟩
    rw [hpos, hzero, hneg_eq, Nat.cast_sub hδ_lt.le]
    push_cast [M₁] at hq' ⊢
    linear_combination -hq'

/-! ### 3. Radix-`2 ^ b` limb evaluation and integer negacyclic range bounds -/

/-- Evaluating integer negacyclic convolution at `2 ^ b` in `ZMod (2 ^ (R * b) + 1)` equals the
product of the two radix-`2 ^ b` evaluations (since `(2 ^ b) ^ R = 2 ^ (R * b) = -1`). -/
private theorem eval_negacyclicMul_mod_fermat {R b : ℕ} (a bv : Fin R → ℕ) :
    ((∑ r : Fin R, (Cslib.negacyclicMul (fun i => (a i : ℤ)) (fun j => (bv j : ℤ)) r) *
        ((2 ^ b : ℕ) : ℤ) ^ r.val : ℤ) : ZMod (2 ^ (R * b) + 1)) =
      (((∑ i : Fin R, a i * 2 ^ (i.val * b) : ℕ) : ZMod (2 ^ (R * b) + 1)) *
       ((∑ j : Fin R, bv j * 2 ^ (j.val * b) : ℕ) : ZMod (2 ^ (R * b) + 1))) := by
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp
  have : NeZero R := ⟨hRpos.ne'⟩
  let t : ZMod (2 ^ (R * b) + 1) := (2 : ZMod (2 ^ (R * b) + 1)) ^ b
  have htR : t ^ R = -1 := by simp only [t, ← pow_mul, mul_comm b R, two_pow_eq_neg_one_zmod]
  push_cast
  simp_rw [show ∀ i : Fin R, (2 : ZMod (2 ^ (R * b) + 1)) ^ (i.val * b) = t ^ i.val from
      fun i => by simp only [t, ← pow_mul, mul_comm b i.val],
    Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight, Matrix.of_apply]
  change _ * t ^ (i + j : Fin R).val = _
  by_cases hij : i.val + j.val < R
  · have hval : (i + j : Fin R).val = i.val + j.val := by rw [Fin.val_add, Nat.mod_eq_of_lt hij]
    rw [dite_eq_left (by omega),
      show (⟨(i + j : Fin R).val - j.val, by omega⟩ : Fin R) = i from
        Fin.ext (by dsimp only; omega),
      hval, pow_add, Int.cast_natCast]
    ring
  · have hval : (i + j : Fin R).val = i.val + j.val - R := by
      rw [Fin.val_add, mod_eq_sub_of_le_of_lt (by omega) (by omega)]
    have hpow : -t ^ (i.val + j.val - R) = t ^ i.val * t ^ j.val := by
      rw [← neg_one_mul, ← htR, ← pow_add, show R + (i.val + j.val - R) = i.val + j.val by omega,
        pow_add]
    rw [dite_eq_right (by omega),
      show (⟨R + (i + j : Fin R).val - j.val, by omega⟩ : Fin R) = i from
        Fin.ext (by dsimp only; omega), hval, Int.cast_neg, Int.cast_natCast]
    linear_combination (a i : ZMod (2 ^ (R * b) + 1)) * (bv j : ZMod (2 ^ (R * b) + 1)) * hpow

/-- Radix-`2 ^ b` limb decomposition of a canonical Fermat word `u` with `u.val < 2 ^ W`
(`R * b = W`, `0 < b`). -/
private theorem sum_limbs_eq_val {R b W : ℕ} (hRb : R * b = W) (hb_pos : 0 < b)
    (u : ZMod (2 ^ W + 1)) (hu_strict : u.val < 2 ^ W) :
    ∑ i : Fin R, ((fermatLimbs R b W u i).toNat * 2 ^ (i.val * b)) = u.val := by
  have hpack : packWords (s := b) (fermatLimbs R b W u) =
      ((canonicalFermatWord W u).setWidth W).cast hRb.symm := by
    refine BitVec.eq_of_getLsbD_eq fun idx hidx => ?_
    rw [getLsbD_packWords hb_pos _ hidx, BitVec.getLsbD_cast, BitVec.getLsbD_setWidth]
    simp [Nat.mod_lt idx hb_pos, show idx < W by omega, fermatLimbs,
      show idx / b * b + idx % b = idx by have := Nat.div_add_mod idx b; linarith]
  rw [← toNat_packWords le_rfl hb_pos, hpack, BitVec.toNat_cast, BitVec.toNat_setWidth,
    toNat_canonicalFermatWord, Nat.mod_eq_of_lt hu_strict]

/-- Signed integer range bound for the negacyclic convolution of two `R = 2 ^ k`-vectors (`k ≥ 2`)
of `b`-bit limbs when `m = 2 * b`: `-(R - 1) * (2 ^ m + 1) < c r < R * (2 ^ m + 1)`. -/
private theorem negacyclicMul_int_bounds {k b m : ℕ} (hk : 2 ≤ k) (hm_eq : m = 2 * b)
    (a bvec : Fin (2 ^ k) → BitVec b) (r : Fin (2 ^ k)) :
    (-((2 ^ k - 1 : ℕ) : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) <
      Cslib.negacyclicMul (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r) ∧
    (Cslib.negacyclicMul (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r <
      (2 ^ k : ℕ) * ((2 ^ m + 1 : ℕ) : ℤ)) := by
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hterm_lt (i j : Fin (2 ^ k)) :
      ((a i).toNat : ℤ) * ((bvec j).toNat : ℤ) < ((2 ^ m + 1 : ℕ) : ℤ) := by
    have hprod : (a i).toNat * (bvec j).toNat < 2 ^ m :=
      hm_eq ▸ (two_mul b).symm ▸ mul_lt_two_pow_add (a i).isLt (bvec j).isLt
    exact_mod_cast Nat.lt_succ_of_lt hprod
  have hterm_nn (i j : Fin (2 ^ k)) : (0 : ℤ) ≤ ((a i).toNat : ℤ) * ((bvec j).toNat : ℤ) := by
    positivity
  have hM_pos : (0 : ℤ) < ((2 ^ m + 1 : ℕ) : ℤ) := by positivity
  rw [Cslib.negacyclicMul, Matrix.mulVec, dotProduct]
  constructor
  · have h4 : 4 ≤ 2 ^ k := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right two_pos hk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 ^ k)))]
    have h0_nn :
        (0 : ℤ) ≤ Cslib.rotMatrix (fun i => ((a i).toNat : ℤ)) r 0 * ((bvec 0).toNat : ℤ) := by
      simp only [Cslib.rotMatrix, Matrix.of_apply, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      exact hterm_nn _ _
    have hlt : ∑ _ ∈ Finset.univ.erase (0 : Fin (2 ^ k)), -((2 ^ m + 1 : ℕ) : ℤ) <
        ∑ j ∈ Finset.univ.erase 0,
          Cslib.rotMatrix (fun i => ((a i).toNat : ℤ)) r j * ((bvec j).toNat : ℤ) :=
      Finset.sum_lt_sum_of_nonempty
        ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
        fun j _ => by
          simp only [Cslib.rotMatrix, Matrix.of_apply]
          split_ifs
          · linarith [hterm_nn ⟨r.val - j.val, by omega⟩ j]
          · rw [neg_mul]
            linarith [hterm_lt ⟨2 ^ k + r.val - j.val, by omega⟩ j]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_neg] at hlt
    linarith only [h0_nn, hlt]
  · refine (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨0⟩)
      (g := fun _ : Fin (2 ^ k) => ((2 ^ m + 1 : ℕ) : ℤ)) fun j _ => by
        simp only [Cslib.rotMatrix, Matrix.of_apply]
        split_ifs
        · exact hterm_lt _ _
        · rw [neg_mul]
          linarith [hterm_nn ⟨2 ^ k + r.val - j.val, by omega⟩ j]).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 4. Garner CRT synthesis, radix recombination, and top-bit `-1` multiplexer -/

/-- Three-limb radix-`2 ^ b` expansion of `v : ℕ` cast into `ZMod (2 ^ W + 1)`. -/
private theorem natCast_three_limb_split (W b v : ℕ) :
    (v : ZMod (2 ^ W + 1)) =
      ((v % 2 ^ b : ℕ) : ZMod (2 ^ W + 1)) +
      (((v / 2 ^ b) % 2 ^ b : ℕ) : ZMod (2 ^ W + 1)) * (2 : ZMod (2 ^ W + 1)) ^ b +
      ((v / 2 ^ (2 * b) : ℕ) : ZMod (2 ^ W + 1)) * (2 : ZMod (2 ^ W + 1)) ^ (2 * b) := by
  have hnat : v = v % 2 ^ b + (v / 2 ^ b) % 2 ^ b * 2 ^ b + v / 2 ^ (2 * b) * 2 ^ (2 * b) := by
    have h1 := Nat.mod_add_div v (2 ^ b)
    have h2 := Nat.mod_add_div (v / 2 ^ b) (2 ^ b)
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← two_mul] at h2
    conv_lhs => rw [← h1, ← h2]
    rw [two_mul, pow_add]
    ring
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (Nat.cast (R := ZMod (2 ^ W + 1))) hnat

/-- Radix-`2 ^ b` Fermat recombination of Garner CRT outputs into `ZMod (2 ^ W + 1)`. -/
@[expose] def fermatRecombineVal {k b m W : ℕ} (hRb : 2 ^ k * b = W)
    (y : Fin (2 ^ k) → ZMod (2 ^ m + 1)) (pos neg : Fin (2 ^ k) → BitVec (k + 2)) :
    ZMod (2 ^ W + 1) :=
  let toZ (w : BitVec (2 ^ k * b)) : ZMod (2 ^ W + 1) := ((w.cast hRb).toNat : ZMod (2 ^ W + 1))
  let Y0z := toZ (packWords (s := b) fun r => (canonicalFermatWord m (y r)).setWidth b)
  let Y1z := toZ (packWords (s := b) fun r => ((canonicalFermatWord m (y r)) >>> b).setWidth b)
  let Y2z := toZ (packWords (s := b) fun r =>
    ((canonicalFermatWord m (y r)) >>> (2 * b)).setWidth b)
  let Pz := toZ (packWords (s := b) fun r => (pos r).setWidth b)
  let Qz := toZ (packWords (s := b) fun r => (neg r).setWidth b)
  Y0z + Pz - Qz + Y1z * (2 : ZMod (2 ^ W + 1)) ^ b +
    (Y2z + Pz - Qz) * (2 : ZMod (2 ^ W + 1)) ^ (2 * b)

/-- Correctness of Garner CRT radix-`2 ^ b` recombination in `ZMod (2 ^ W + 1)` on strict inputs
`u.val, v.val < 2 ^ W`. -/
theorem fermatRecombine_eq_mul {k b m W : ℕ} (hk : 2 ≤ k) (hb2 : 2 ≤ b)
    (hRb : 2 ^ k * b = W) (hm_eq : m = 2 * b) (hR_lt_2b : 2 ^ k < 2 ^ b)
    (hgarner : (2 ^ m + 1) % 2 ^ (k + 2) = 1)
    (u v : ZMod (2 ^ W + 1)) (hu_strict : u.val < 2 ^ W) (hv_strict : v.val < 2 ^ W) :
    fermatRecombineVal hRb
      (Cslib.negacyclicMul
        (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ZMod (2 ^ m + 1)))
        (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ZMod (2 ^ m + 1))))
      (fun r => garnerPos k <| garnerDelta
        (BitVec.ofNat (k + 2)
          (((Cslib.negacyclicMul (R := ℤ)
            (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ℤ))
            (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ℤ)) r : ℤ) :
              ZMod (2 ^ (k + 2)))).val)
        (Cslib.negacyclicMul
          (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ZMod (2 ^ m + 1)))
          (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ZMod (2 ^ m + 1))) r))
      (fun r => garnerNeg k <| garnerDelta
        (BitVec.ofNat (k + 2)
          (((Cslib.negacyclicMul (R := ℤ)
            (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ℤ))
            (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ℤ)) r : ℤ) :
              ZMod (2 ^ (k + 2)))).val)
        (Cslib.negacyclicMul
          (fun i => ((fermatLimbs (2 ^ k) b W u i).toNat : ZMod (2 ^ m + 1)))
          (fun j => ((fermatLimbs (2 ^ k) b W v j).toNat : ZMod (2 ^ m + 1))) r)) = u * v := by
  let R := 2 ^ k
  let aLimb := fermatLimbs R b W u
  let bLimb := fermatLimbs R b W v
  let yVec := Cslib.negacyclicMul (fun i => ((aLimb i).toNat : ZMod (2 ^ m + 1)))
    (fun j => ((bLimb j).toNat : ZMod (2 ^ m + 1)))
  let cInt := Cslib.negacyclicMul (fun i => ((aLimb i).toNat : ℤ)) (fun j => ((bLimb j).toNat : ℤ))
  let δWord (r : Fin R) :=
    garnerDelta (BitVec.ofNat (k + 2) (cInt r : ZMod (2 ^ (k + 2))).val) (yVec r)
  change fermatRecombineVal hRb yVec (fun r => garnerPos k (δWord r))
    (fun r => garnerNeg k (δWord r)) = u * v
  have hb_pos : 0 < b := by omega
  have hy_eq_c (r : Fin R) : yVec r = (cInt r : ZMod (2 ^ m + 1)) := by
    simpa only [Function.comp_def, Int.coe_castRingHom, Int.cast_natCast, yVec, cInt] using
      (congrFun (Cslib.map_negacyclicMul (Int.castRingHom (ZMod (2 ^ m + 1)))
        (fun i => ((aLimb i).toNat : ℤ)) (fun j => ((bLimb j).toNat : ℤ))) r).symm
  have hδ_eq (r : Fin R) : garnerIntDelta k m (cInt r) = δWord r := by
    simp only [garnerIntDelta, δWord, garnerDelta, ← hy_eq_c r]
    congr 1
    exact BitVec.eq_of_toNat_eq
      (by rw [BitVec.toNat_setWidth, toNat_canonicalFermatWord, BitVec.toNat_ofNat])
  let toZ (w : BitVec (R * b)) : ZMod (2 ^ W + 1) := ((w.cast hRb).toNat : ZMod (2 ^ W + 1))
  have hpackZ (w : Fin R → BitVec b) :
      toZ (packWords (s := b) w) =
        ∑ r : Fin R, ((w r).toNat : ZMod (2 ^ W + 1)) * (2 : ZMod (2 ^ W + 1)) ^ (r.val * b) := by
    simp only [toZ, BitVec.toNat_cast, toNat_packWords le_rfl hb_pos]
    push_cast
    rfl
  trans ((∑ r : Fin R, cInt r * ((2 ^ b : ℕ) : ℤ) ^ r.val : ℤ) : ZMod (2 ^ W + 1))
  · unfold fermatRecombineVal
    change toZ _ + toZ _ - toZ _ + toZ _ * _ + (toZ _ + toZ _ - toZ _) * _ = _
    simp only [hpackZ]
    push_cast
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hbnd := negacyclicMul_int_bounds hk hm_eq aLimb bLimb r
    have hgr := garner_crt_signed_reconstruct hgarner hbnd.1 hbnd.2
    have hdiv_lt : (yVec r).val / 2 ^ (2 * b) < 2 ^ b := Nat.div_lt_of_lt_mul (by
      have hy : (yVec r).val < 2 ^ (2 * b) + 1 := hm_eq ▸ (yVec r).val_lt
      have h2b : 4 ≤ 2 ^ b := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right two_pos hb2
      nlinarith only [hy, h2b, Nat.two_pow_pos (2 * b)])
    have hcr := congrArg (Int.cast (R := ZMod (2 ^ W + 1))) hgr.val_eq
    rw [← hy_eq_c r, hδ_eq r] at hcr
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, hm_eq] at hcr
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      toNat_canonicalFermatWord, Nat.mod_eq_of_lt hdiv_lt,
      Nat.mod_eq_of_lt ((hδ_eq r ▸ hgr.pos_lt).trans hR_lt_2b),
      Nat.mod_eq_of_lt ((hδ_eq r ▸ hgr.neg_lt).trans hR_lt_2b)]
    rw [hcr, natCast_three_limb_split W b (yVec r).val, ← pow_mul, mul_comm b r.val]
    push_cast
    ring
  · have heval := hRb ▸ eval_negacyclicMul_mod_fermat (b := b) (fun i => (aLimb i).toNat)
      (fun j => (bLimb j).toNat)
    rw [heval, sum_limbs_eq_val hRb hb_pos u hu_strict, sum_limbs_eq_val hRb hb_pos v hv_strict,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

section SynthesisStages

variable {n : ℕ} {s : Set (BooleanFunction n)}

/-- Per-coordinate multiplier-free Garner CRT signed-magnitude wire synthesis
(`14 * 2 ^ k * (k + 2)` gates). -/
theorem synthesis_b2_garnerStage {k m : ℕ}
    (yVec : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (zWord : Fin (2 ^ k) → BitString n → BitVec (k + 2))
    (hy : ∀ r, wordWires (fun x => canonicalFermatWord m (yVec r x)) ⊆ s)
    (hz : ∀ r, wordWires (zWord r) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (⋃ r : Fin (2 ^ k),
        wordWires (fun x => garnerPos k (garnerDelta (zWord r x) (yVec r x))) ∪
        wordWires (fun x => garnerNeg k (garnerDelta (zWord r x) (yVec r x))))
      (14 * 2 ^ k * (k + 2)) := by
  refine (Synthesis.iUnion (I := B2Interp) (s := s)
    (fun r : Fin (2 ^ k) =>
      wordWires (fun x => garnerPos k (garnerDelta (zWord r x) (yVec r x))) ∪
      wordWires (fun x => garnerNeg k (garnerDelta (zWord r x) (yVec r x))))
    (fun _ => 14 * (k + 2)) fun r => by
      let δr : BitString n → BitVec (k + 2) := fun x => garnerDelta (zWord r x) (yVec r x)
      have hflag : (fun x => (δr x).getLsbD (k + 1)) ∈ s ∪ wordWires δr :=
        Set.subset_union_right ⟨⟨k + 1, by omega⟩, rfl⟩
      exact ((synthesis_b2_word_sub (zWord r) _ (hz r)
        (wordWires_setWidth_subset (hy r) hF) hT).trans
        ((synthesis_b2_word_sub (fun _ => (0 : BitVec (k + 2))) δr
            (wordWires_const_subset 0 (Set.mem_union_left _ hF) (Set.mem_union_left _ hT))
            Set.subset_union_right (Set.mem_union_left _ hT)).trans
          ((synthesis_b2_word_mask _ true δr (Set.mem_union_left _ hflag)
              (Set.subset_union_right.trans Set.subset_union_left)).union
            (synthesis_b2_word_mask _ false (fun x => (0 : BitVec (k + 2)) - δr x)
              (Set.mem_union_left _ hflag) Set.subset_union_right)))).mono .rfl .rfl
            (by omega)).mono .rfl .rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

/-- Zero-gate radix-`2 ^ b` packing and Fermat recombination of Garner CRT outputs
`yVec, posWord, negWord` into `ZMod (2 ^ W + 1)` (`108 * W + 136` gates). -/
theorem synthesis_b2_fermatRecombine {k b m W : ℕ} (hRb : 2 ^ k * b = W) (hW : 1 ≤ W)
    (yVec : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (posWord negWord : Fin (2 ^ k) → BitString n → BitVec (k + 2))
    (hy : ∀ r, wordWires (fun x => canonicalFermatWord m (yVec r x)) ⊆ s)
    (hpos : ∀ r, wordWires (posWord r) ⊆ s) (hneg : ∀ r, wordWires (negWord r) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x =>
        canonicalFermatWord W (fermatRecombineVal hRb (fun r => yVec r x) (fun r => posWord r x)
          (fun r => negWord r x)))
      (108 * W + 136) := by
  let toZ (f : BitString n → BitVec (2 ^ k * b)) (x : BitString n) : ZMod (2 ^ W + 1) :=
    (((f x).cast hRb).toNat : ZMod (2 ^ W + 1))
  let Y0z := toZ fun x => packWords (s := b) fun r => (canonicalFermatWord m (yVec r x)).setWidth b
  let Y1z := toZ fun x => packWords (s := b) fun r =>
    ((canonicalFermatWord m (yVec r x)) >>> b).setWidth b
  let Y2z := toZ fun x => packWords (s := b) fun r =>
    ((canonicalFermatWord m (yVec r x)) >>> (2 * b)).setWidth b
  let Pz := toZ fun x => packWords (s := b) fun r => (posWord r x).setWidth b
  let Qz := toZ fun x => packWords (s := b) fun r => (negWord r x).setWidth b
  have hcastW (f : Fin (2 ^ k) → BitString n → BitVec b) (hf : ∀ r, wordWires (f r) ⊆ s) :
      wordWires (fun x =>
        canonicalFermatWord W (toZ (fun x => packWords (s := b) (fun r => f r x)) x)) ⊆ s := by
    simp_rw [show ∀ x,
        canonicalFermatWord W (toZ (fun x => packWords (s := b) (fun r => f r x)) x) =
      ((packWords (s := b) (fun r => f r x)).cast hRb).setWidth (W + 1) from
      fun x => canonicalFermatWord_of_lt _ ((packWords (s := b) _).cast hRb).isLt]
    refine wordWires_setWidth_subset ?_ hF
    rintro _ ⟨i, rfl⟩
    exact wordWires_packWords_subset f hf hF
      ⟨i.cast hRb.symm, funext fun x => (BitVec.getLsbD_cast hRb _).symm⟩
  have hPz := hcastW _ fun r => wordWires_setWidth_subset (hpos r) hF
  have hQz := hcastW _ fun r => wordWires_setWidth_subset (hneg r) hF
  have hC3 := ((synthesis_b2_fermatAdd Y2z Pz
      (hcastW _ fun r =>
        wordWires_setWidth_subset (wordWires_ushiftRight_subset (k := 2 * b) (hy r) hF) hF)
      hPz hF hT).trans
    (synthesis_b2_fermatSub _ Qz Set.subset_union_right (hQz.trans Set.subset_union_left)
      (.inl hF) (.inl hT))).trans
    (synthesis_b2_fermatMulPow2 hW (2 * b) _ Set.subset_union_right (.inl hF) (.inl hT))
  have hD3 := (synthesis_b2_fermatAdd Y0z Pz
      (hcastW _ fun r => wordWires_setWidth_subset (hy r) hF) hPz hF hT).trans
    (synthesis_b2_fermatSub _ Qz Set.subset_union_right (hQz.trans Set.subset_union_left)
      (.inl hF) (.inl hT))
  let T3 := fun x => (Y2z x + Pz x - Qz x) * (2 : ZMod (2 ^ W + 1)) ^ (2 * b)
  let S3 := fun x => Y1z x * (2 : ZMod (2 ^ W + 1)) ^ b
  let S2 := fun x => Y0z x + Pz x - Qz x
  exact ((((hC3.union (synthesis_b2_fermatMulPow2 hW b Y1z
      (hcastW _ fun r =>
        wordWires_setWidth_subset (wordWires_ushiftRight_subset (k := b) (hy r) hF) hF)
      hF hT)).union hD3).comp
    (synthesis_b2_fermatAdd S2 S3
      (Set.subset_union_right.trans Set.subset_union_right)
      ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_right)
      (.inl hF) (.inl hT))).trans
    (synthesis_b2_fermatAdd _ T3 (Set.subset_union_right.trans Set.subset_union_right)
      (((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left).trans
        Set.subset_union_right)
      (.inl hF) (.inl hT))).mono .rfl .rfl (by omega)

/-- Top-bit test `getLsbD W = true ↔ z.val = 2 ^ W` on canonical Fermat residues in
`ZMod (2 ^ W + 1)`. -/
private theorem getLsbD_top_canonicalFermatWord_iff (W : ℕ) (z : ZMod (2 ^ W + 1)) :
    (canonicalFermatWord W z).getLsbD W = true ↔ z.val = 2 ^ W := by
  rw [← BitVec.testBit_toNat, toNat_canonicalFermatWord]
  rcases (Nat.lt_succ_iff.mp z.val_lt).lt_or_eq with hlt | heq
  · simp [Nat.testBit_lt_two_pow hlt, hlt.ne]
  · simp [heq]

/-- Combine a strict-input Fermat product wire vector `recomb` with top-bit negation multiplexers to
obtain `canonicalFermatWord W (u x * v x)` on all inputs in `22 * W + 22` `B₂` gates. -/
theorem synthesis_b2_fermatTopMux {W : ℕ}
    (u v : BitString n → ZMod (2 ^ W + 1)) (recomb : BitString n → BitVec (W + 1))
    (hu : wordWires (fun x => canonicalFermatWord W (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord W (v x)) ⊆ s)
    (hrec : wordWires recomb ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s)
    (hstrict : ∀ x, (u x).val < 2 ^ W → (v x).val < 2 ^ W →
      recomb x = canonicalFermatWord W (u x * v x)) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord W (u x * v x)) (22 * W + 22) := by
  let s1 := s ∪ (wordWires (fun x => canonicalFermatWord W (-u x)) ∪
    wordWires (fun x => canonicalFermatWord W (-v x)))
  have hNegs := (synthesis_b2_fermatNeg u hu hF hT).union (synthesis_b2_fermatNeg v hv hF hT)
  have hMux1 := synthesis_b2_word_mux (s := s1)
    (fun x => (canonicalFermatWord W (v x)).getLsbD W) (fun x => canonicalFermatWord W (-u x))
    recomb (.inl (hv ⟨⟨W, by omega⟩, rfl⟩))
    (Set.subset_union_left.trans Set.subset_union_right) (hrec.trans Set.subset_union_left)
  refine (hNegs.trans (hMux1.trans (synthesis_b2_word_mux
    (fun x => (canonicalFermatWord W (u x)).getLsbD W) (fun x => canonicalFermatWord W (-v x)) _
    (.inl (.inl (hu ⟨⟨W, by omega⟩, rfl⟩)))
    ((Set.subset_union_right.trans Set.subset_union_right).trans Set.subset_union_left)
    Set.subset_union_right))).mono .rfl ?_ (by omega)
  rintro _ ⟨i, rfl⟩
  refine ⟨i, funext fun x => congrArg (fun w : BitVec (W + 1) => w.getLsbD i.val) ?_⟩
  have htop {z : ZMod (2 ^ W + 1)} (h : (canonicalFermatWord W z).getLsbD W = true) : z = -1 := by
    rw [← ZMod.natCast_zmod_val z, (getLsbD_top_canonicalFermatWord_iff W z).mp h,
      Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_neg_one_zmod]
  have hlt {z : ZMod (2 ^ W + 1)} (h : ¬ (canonicalFermatWord W z).getLsbD W = true) :
      z.val < 2 ^ W :=
    lt_of_le_of_ne (Nat.lt_succ_iff.mp z.val_lt) fun heq =>
      h ((getLsbD_top_canonicalFermatWord_iff W z).mpr heq)
  dsimp only
  split_ifs with huW hvW
  · rw [htop huW, neg_one_mul]
  · rw [htop hvW, mul_neg_one]
  · exact hstrict x (hlt huW) (hlt hvW)

/-- Zero-gate limb extraction: `b`-bit slices `fermatLimbs R b W (u x)` of a `W`-bit canonical
Fermat word, lifted into `ZMod (2 ^ m + 1)` when `b ≤ m`, already live in `s`. -/
theorem vecFermatWires_limbs_subset {R b m W : ℕ} (hbm : b ≤ m)
    (u : BitString n → ZMod (2 ^ W + 1))
    (hu : wordWires (fun x => canonicalFermatWord W (u x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) :
    (∀ i : Fin R, wordWires (fun x => fermatLimbs R b W (u x) i) ⊆ s) ∧
      vecFermatWires (fun i : Fin R => fun x =>
        ((fermatLimbs R b W (u x) i).toNat : ZMod (2 ^ m + 1))) ⊆ s := by
  have huLimb (i : Fin R) : wordWires (fun x => fermatLimbs R b W (u x) i) ⊆ s :=
    wordWires_setWidth_subset (wordWires_ushiftRight_subset hu hF) hF
  refine ⟨huLimb, Set.iUnion_subset fun i => ?_⟩
  simp_rw [show ∀ x, canonicalFermatWord m ((fermatLimbs R b W (u x) i).toNat : ZMod (2 ^ m + 1)) =
    (fermatLimbs R b W (u x) i).setWidth (m + 1) from fun x =>
    canonicalFermatWord_of_lt _
      ((fermatLimbs R b W (u x) i).isLt.trans_le (Nat.pow_le_pow_right two_pos hbm))]
  exact wordWires_setWidth_subset (huLimb i) hF

end SynthesisStages

end Cslib.Circuits.Boolean.FermatNegacyclicB2
