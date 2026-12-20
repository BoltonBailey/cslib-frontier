/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.Basic
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.MiddleState
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified-block variational projector bound for depth-2 `QAC⁰` `Fanout_n`

This internal module proves Step 5 (Case 2) of the depth-2 `QAC⁰` lower bound for clean `Fanout_n`
when `n ≥ 3`: once every target wire lies in both `ctrlBlock1 C` and `ctrlBlock2 C`
(`TargetsInCtrlBlocks C`), averaging the target-register projection overlap `case2ProbT` over
`y : Fin n → Bool` yields incompatible upper and lower bounds:

1. **Left-side variational upper bound** (`case2_left_avg`): an elementary `2 × 2` projector
   inequality (`variational_two_by_two_bound`, requiring no matrix square root) bounds each input
   by `2 · √(δ(y)(1 - δ(y)))`; Cauchy–Schwarz and `∑_y δ(y) ≤ 1` give the average upper bound
   `2 · √(2⁻ⁿ · (1 - 2⁻ⁿ))`.
2. **Right-side averaging lower bound** (`case2_right_avg`): choosing `bStar : Bool` with
   non-target `L₂`-weight `sR(bStar) ≤ 1/2` gives the average lower bound
   `1 - 2 · 2⁻ⁿ - 2 · 4⁻ⁿ`.
3. **Contradiction for `n ≥ 3`** (`fanout_case2_contradiction`): for `x = 2⁻ⁿ ≤ 1/8`,
   `(1 - 2x - 2x²)² > 4x(1 - x)`.

## Main results

* `Cslib.Quantum.QAC0Depth2Parity.fanout_case2_contradiction`: no depth-2 `QAC⁰` circuit with
  `n ≥ 3` can cleanly compute `Fanout_n` while placing all target wires in `ctrlBlock1 C` and
  `ctrlBlock2 C`.

## Implementation notes

All projection observables (`case2ProbT`, `case2Qproj`, `case2PS1`), weight abbreviations
(`targetTrueWeight`, `nonTargetTrueWeight`), and local quadratic/Cauchy–Schwarz lemmas are
`private` to this module; only `fanout_case2_contradiction` is exported for the top-level
`QAC0Depth2Parity` driver.

## References

* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
-/

public section

namespace Cslib.Quantum.QAC0Depth2Parity

open Matrix Finset Cslib.Quantum

/-! ### 1. Local quadratic, Cauchy–Schwarz, and `2 × 2` variational helpers -/

section VariationalHelpers

private lemma cNormSq_linComb {ι : Type*} [Fintype ι] (a b : ℝ) (v w : ι → ℂ) :
    cNormSq (fun i => (a : ℂ) * v i + (b : ℂ) * w i) =
      a ^ 2 * cNormSq v + b ^ 2 * cNormSq w + 2 * a * b * (cInner v w).re := by
  have hC : (cNormSq (fun i => (a : ℂ) * v i + (b : ℂ) * w i) : ℂ) =
      ((a ^ 2 * cNormSq v + b ^ 2 * cNormSq w : ℝ) : ℂ) +
      ((a * b : ℝ) : ℂ) * (cInner v w + star (cInner v w)) := by
    rw [← cInner_self, cInner_linComb, cInner_self, cInner_self, ← star_cInner v w]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hr := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.star_def,
    Complex.conj_re] at hr
  linarith

private lemma cInner_norm_sq_le {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ‖cInner v w‖ ^ 2 ≤ cNormSq v * cNormSq w := by
  have htri : ‖cInner v w‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖))

private lemma sq_le_mul_of_quad_nonneg {a b r : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * a + b + 2 * t * r) : r ^ 2 ≤ a * b := by
  by_cases haz : a = 0
  · subst haz
    by_contra! hr
    have hrne : r ≠ 0 := by nlinarith
    have h1 := h (-(b + 1) / (2 * r))
    have hm : 2 * (-(b + 1) / (2 * r)) * r = -(b + 1) := by field_simp
    linarith
  · have h1 := mul_nonneg (h (-r / a)) ha
    have halg : ((-r / a) ^ 2 * a + b + 2 * (-r / a) * r) * a = a * b - r ^ 2 := by
      field_simp
      ring
    linarith

private lemma sum_sq_ge_inv_two_pow_mul_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (2 ^ n : ℝ)⁻¹ * (∑ y : Fin n → Bool, f y) ^ 2 ≤ ∑ y : Fin n → Bool, f y ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n → Bool)) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at h
  exact (inv_mul_le_iff₀ (by positivity)).mpr h

private lemma inv_two_pow_le {n k : ℕ} (h : k ≤ n) : (2 ^ n : ℝ)⁻¹ ≤ (2 ^ k : ℝ)⁻¹ :=
  inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) h)

private lemma inv_four_pow_eq_sq (n : ℕ) : (4 ^ n : ℝ)⁻¹ = ((2 ^ n : ℝ)⁻¹) ^ 2 := by
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [h4, mul_pow, mul_inv, sq]

private def splitComplSubsetEquiv {N : ℕ} {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    ({q // q ∉ A} → Bool) ≃ ({q // q ∈ B \ A} → Bool) × ({q // q ∉ B} → Bool) where
  toFun zO :=
    (fun q => zO ⟨q.val, (Finset.mem_sdiff.mp q.property).2⟩,
     fun q => zO ⟨q.val, fun ht => q.property (hAB ht)⟩)
  invFun p q :=
    if h : q.val ∈ B then p.1 ⟨q.val, Finset.mem_sdiff.mpr ⟨h, q.property⟩⟩
    else p.2 ⟨q.val, h⟩
  left_inv zO := funext fun q => by by_cases h : q.val ∈ B <;> simp [h]
  right_inv := fun ⟨_, _⟩ => Prod.ext
    (funext fun q => by
      have hq : q.val ∈ B := (Finset.mem_sdiff.mp q.property).1
      simp [hq])
    (funext fun q => by
      have hq : q.val ∉ B := q.property
      simp [hq])

/-- Elementary `2 × 2` variational projector bound (zero matrix square-root needed). -/
private lemma variational_two_by_two_bound {p q r c s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr1 : r ^ 2 ≤ p * q) (hr2 : r ^ 2 ≤ (1 - p) * (1 - q))
    (hs0 : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) :
    |s ^ 2 * (q - p) + 2 * c * s * r| ≤ s := by
  have h4r : (q - p) ^ 2 + 4 * r ^ 2 ≤ 1 := by by_cases h : p + q ≤ 1 <;> nlinarith
  have hsq : (s * (q - p) + 2 * c * r) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (s * (2 * r) - c * (q - p))]
  have habs : |s * (q - p) + 2 * c * r| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [show s ^ 2 * (q - p) + 2 * c * s * r = s * (s * (q - p) + 2 * c * r) by ring,
    abs_mul, abs_of_nonneg hs0]
  nlinarith

end VariationalHelpers

/-! ### 2. Left-side variational upper bound on `case2ProbT` -/

section LeftAverage

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private noncomputable abbrev targetVec (bStar : Bool) (y : Fin n → Bool)
    (zT : {q // q ∈ targetSet n a} → Bool) : ℂ :=
  ∏ q : {q // q ∈ targetSet n a}, rhsAlpha C y bStar q.val (zT q)

private noncomputable def case2ProbT (bStar : Bool) (y : Fin n → Bool) (b : Bool) : ℝ :=
  ∑ zOff : {q // q ∉ targetSet n a} → Bool,
    ‖∑ zT : {q // q ∈ targetSet n a} → Bool,
      star (targetVec C bStar y zT) *
        (phiIn C y b ((splitSubEquiv (targetSet n a)).symm (zT, zOff)) *
          phiOut C y ((splitSubEquiv (targetSet n a)).symm (zT, zOff)))‖ ^ 2

private lemma targetSet_subset_erase_ctrl
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C) :
    targetSet n a ⊆ ctrlBlock1Rest C := fun _ hq => by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact inWire_mem_erase_ctrl (hallS1 i)

private noncomputable def case2OffEquiv
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C) :
    ({q // q ∉ targetSet n a} → Bool) ≃
      (Bool × ({q // q ∈ ctrlBlock1Rest C \ targetSet n a} → Bool)) ×
      ({q // q ∉ ctrlBlock1 C} → Bool) :=
  let S₁ := ctrlBlock1 C
  let hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  { toFun := fun zO =>
      ((zO ⟨ctrlWire n a, ctrlWire_notMem_targetSet n a⟩,
        fun q => zO ⟨q.val, (Finset.mem_sdiff.mp q.property).2⟩),
       fun q => zO ⟨q.val, fun ht => q.property (Finset.mem_of_mem_erase (hT_sub_S1' ht))⟩)
    invFun := fun ⟨⟨bc, zR⟩, zO⟩ q =>
      if h1 : q.val = ctrlWire n a then bc
      else if h2 : q.val ∈ S₁ then zR ⟨q.val, Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨h1, h2⟩, q.property⟩⟩
      else zO ⟨q.val, h2⟩
    left_inv := fun zO => funext fun q => by
      by_cases h1 : q.val = ctrlWire n a
      · simp only [h1, ↓reduceDIte]
        exact congrArg zO (Subtype.ext h1.symm)
      · by_cases h2 : q.val ∈ S₁ <;> simp [h1, h2]
    right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext (by simp)
      (funext fun q => by
        have hne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp q.property).1).1
        have hS : q.val ∈ S₁ := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp q.property).1
        simp [hne, hS]))
      (funext fun q => by
        have hqnot : q.val ∉ S₁ := q.property
        have hne : q.val ≠ ctrlWire n a :=
          fun h => hqnot (h.symm ▸ mem_blockOf C.l1 (ctrlWire n a))
        simp [hne, hqnot]) }

private noncomputable def case2Qproj
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool)
    (v : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ)
    (zR : {q // q ∈ ctrlBlock1Rest C \ targetSet n a} → Bool) : ℂ :=
  cInner (targetVec C bStar y)
    (fun zT => v ((splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm (zT, zR)))

private noncomputable def case2PS1
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool)
    (v : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ) : ℝ :=
  cNormSq (case2Qproj C hallS1 bStar y v)

private lemma case2ProbT_inner_split
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) (b : Bool) (bc : Bool)
    (zR : {q // q ∈ ctrlBlock1Rest C \ targetSet n a} → Bool)
    (zO : {q // q ∉ ctrlBlock1 C} → Bool)
    (zT : {q // q ∈ targetSet n a} → Bool) :
    star (targetVec C bStar y zT) *
      (phiIn C y b ((splitSubEquiv (targetSet n a)).symm
          (zT, (case2OffEquiv C hallS1).symm ((bc, zR), zO))) *
        phiOut C y ((splitSubEquiv (targetSet n a)).symm
          (zT, (case2OffEquiv C hallS1).symm ((bc, zR), zO)))) =
    phiOut C y (fun q => if h : q ∉ ctrlBlock1 C then zO ⟨q, h⟩ else false) *
      (gate1Entry (C.w2 (ctrlWire n a)) bc false *
        (gate1Entry (C.w1 (ctrlWire n a)) false b *
          (star (targetVec C bStar y zT) *
            lhsV0 C y ((splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm (zT, zR)))) +
       gate1Entry (C.w2 (ctrlWire n a)) bc true *
        (gate1Entry (C.w1 (ctrlWire n a)) true b *
          (star (targetVec C bStar y zT) *
            lhsV1 C y
              ((splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm (zT, zR))))) := by
  classical
  let hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  let zz := (splitSubEquiv (targetSet n a)).symm (zT, (case2OffEquiv C hallS1).symm ((bc, zR), zO))
  have hOut_eq : phiOut C y zz =
      phiOut C y (fun q => if h : q ∉ ctrlBlock1 C then zO ⟨q, h⟩ else false) :=
    phiOut_congr C y fun q hq => by
      have hqT : q ∉ targetSet n a := fun ht => hq (Finset.mem_of_mem_erase (hT_sub_S1' ht))
      have hne : q ≠ ctrlWire n a := fun h => hq (h ▸ mem_blockOf C.l1 (ctrlWire n a))
      simp [zz, splitSubEquiv, hqT, case2OffEquiv, hne, hq]
  have hc_eq : zz (ctrlWire n a) = bc := by
    simp [zz, splitSubEquiv, ctrlWire_notMem_targetSet n a, case2OffEquiv]
  have hS1'_eq : (fun q : {q // q ∈ ctrlBlock1Rest C} => zz q.val) =
      (splitSubsetEquiv hT_sub_S1').symm (zT, zR) := funext fun q => by
    have ⟨hne, hS⟩ := Finset.mem_erase.mp q.property
    by_cases hqT : q.val ∈ targetSet n a <;>
      simp [zz, splitSubEquiv, hqT, case2OffEquiv, hne, hS, splitSubsetEquiv]
  change star (targetVec C bStar y zT) * (phiIn C y b zz * phiOut C y zz) = _
  rw [hOut_eq, phiIn_split_ctrl_eq C y b zz, hc_eq, hS1'_eq]
  ring

private lemma case2ProbT_eq_ctrl_convex
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) (b : Bool) :
    case2ProbT C bStar y b =
      ‖gate1Entry (C.w1 (ctrlWire n a)) false b‖ ^ 2 * case2PS1 C hallS1 bStar y (lhsV0 C y) +
      ‖gate1Entry (C.w1 (ctrlWire n a)) true b‖ ^ 2 * case2PS1 C hallS1 bStar y (lhsV1 C y) := by
  unfold case2ProbT
  rw [← (case2OffEquiv C hallS1).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type, case2ProbT_inner_split, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, norm_mul, mul_pow, ← Finset.mul_sum,
    ← Finset.sum_mul, phiOut_norm_sq, one_mul]
  rw [Finset.sum_comm]
  simp_rw [parseval_gate1_single, Finset.sum_add_distrib, norm_mul, mul_pow, ← Finset.mul_sum]
  rfl

private lemma case2_diff_le_abs_PS1
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar) ≤
      |case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)| := by
  rw [case2ProbT_eq_ctrl_convex C hallS1, case2ProbT_eq_ctrl_convex C hallS1]
  have h1 := gate1_unit_vec (C.w1 (ctrlWire n a)) bStar
  have h2 := gate1_unit_vec (C.w1 (ctrlWire n a)) (!bStar)
  have hrew : (‖gate1Entry (C.w1 (ctrlWire n a)) false bStar‖ ^ 2 *
        case2PS1 C hallS1 bStar y (lhsV0 C y) +
      ‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 *
        case2PS1 C hallS1 bStar y (lhsV1 C y)) -
    (‖gate1Entry (C.w1 (ctrlWire n a)) false (!bStar)‖ ^ 2 *
        case2PS1 C hallS1 bStar y (lhsV0 C y) +
      ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2 *
        case2PS1 C hallS1 bStar y (lhsV1 C y)) =
    (‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 -
      ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2) *
    (case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)) := by
    linear_combination case2PS1 C hallS1 bStar y (lhsV0 C y) * h1 -
      case2PS1 C hallS1 bStar y (lhsV0 C y) * h2
  rw [hrew]
  have h00 := sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) false bStar‖
  have h01 := sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖
  have h10 := sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) false (!bStar)‖
  have h11 := sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖
  rcases abs_cases (case2PS1 C hallS1 bStar y (lhsV1 C y) -
    case2PS1 C hallS1 bStar y (lhsV0 C y)) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith

private lemma case2PS1_le_cNormSq
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) (v : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ) :
    case2PS1 C hallS1 bStar y v ≤ cNormSq v := by
  have hη : cNormSq (targetVec C bStar y) = 1 :=
    prod_norm_sq_unit (targetSet n a) (rhsAlpha C y bStar) fun q _ => rhsAlpha_unit C y bStar q
  dsimp only [case2PS1, case2Qproj, cNormSq]
  rw [← (splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun zR _ => ?_
  have hcs := cInner_norm_sq_le (targetVec C bStar y)
    (fun zT => v ((splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm (zT, zR)))
  rw [hη, one_mul] at hcs
  exact hcs

private lemma case2PS1_linComb
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) (e0 e1 : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ)
    (a0 a1 : ℝ) :
    case2PS1 C hallS1 bStar y (fun u => (a0 : ℂ) * e0 u + (a1 : ℂ) * e1 u) =
      a0 ^ 2 * case2PS1 C hallS1 bStar y e0 + a1 ^ 2 * case2PS1 C hallS1 bStar y e1 +
        2 * a0 * a1 *
          (cInner (case2Qproj C hallS1 bStar y e0) (case2Qproj C hallS1 bStar y e1)).re := by
  have hQp : case2Qproj C hallS1 bStar y (fun u => (a0 : ℂ) * e0 u + (a1 : ℂ) * e1 u) =
      fun zR => (a0 : ℂ) * case2Qproj C hallS1 bStar y e0 zR +
        (a1 : ℂ) * case2Qproj C hallS1 bStar y e1 zR :=
    funext fun _ => by sum_ring [case2Qproj, cInner]
  simp only [case2PS1, hQp, cNormSq_linComb]

private lemma case2_PS1_diff_le_s
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) {c s : ℝ}
    (hs0 : 0 ≤ s) (hs_ne : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1)
    (hc_def : c = 1 - 2 * lhsDelta C y)
    (hdiff_norm : cNormSq (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) = s ^ 2) :
    |case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)| ≤ s := by
  let e0 := lhsV0 C y
  let e1 : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ :=
    fun u => ((s⁻¹ : ℝ) : ℂ) * (lhsV1 C y u - (c : ℂ) * e0 u)
  have hv1_decomp : lhsV1 C y = fun u => (c : ℂ) * e0 u + (s : ℂ) * e1 u := funext fun u => by
    dsimp only [e1]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_ne, Complex.ofReal_one, one_mul]
    ring
  have he0_norm : cNormSq e0 = 1 := lhsV0_norm_sq C y
  have he1_norm : cNormSq e1 = 1 := by
    have hsc : cNormSq e1 = (s⁻¹) ^ 2 * cNormSq (fun u => lhsV1 C y u - (c : ℂ) * e0 u) := by
      simp only [cNormSq, e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.mul_sum]
    rw [hsc, hdiff_norm, ← mul_pow, inv_mul_cancel₀ hs_ne, one_pow]
  have he0_e1_orth : cInner e0 e1 = 0 := by
    have hlin : cInner e0 e1 = ((s⁻¹ : ℝ) : ℂ) * (cInner e0 (lhsV1 C y) - (c : ℂ) * cInner e0 e0) :=
      by sum_ring [cInner, e1]
    rw [hlin, hc_def, lhsV0_inner_self C y,
      show cInner e0 (lhsV1 C y) = _ from lhsV0_inner_lhsV1 C y]
    ring
  let p : ℝ := case2PS1 C hallS1 bStar y e0
  let q : ℝ := case2PS1 C hallS1 bStar y e1
  let r : ℝ := (cInner (case2Qproj C hallS1 bStar y e0) (case2Qproj C hallS1 bStar y e1)).re
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp1 : p ≤ 1 := (case2PS1_le_cNormSq C hallS1 bStar y e0).trans he0_norm.le
  have hq1 : q ≤ 1 := (case2PS1_le_cNormSq C hallS1 bStar y e1).trans he1_norm.le
  have hr1 : r ^ 2 ≤ p * q := sq_le_mul_of_quad_nonneg hp0 fun t => by
    have hnn : 0 ≤ case2PS1 C hallS1 bStar y (fun u => (t : ℂ) * e0 u + ((1 : ℝ) : ℂ) * e1 u) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [case2PS1_linComb] at hnn
    linarith
  have hr2 : r ^ 2 ≤ (1 - p) * (1 - q) := by
    simpa using sq_le_mul_of_quad_nonneg (a := 1 - p) (b := 1 - q) (r := -r) (by linarith)
      fun t => by
      have hb := case2PS1_le_cNormSq C hallS1 bStar y
        (fun u => (t : ℂ) * e0 u + ((1 : ℝ) : ℂ) * e1 u)
      rw [case2PS1_linComb, cNormSq_linComb, he0_norm, he1_norm, he0_e1_orth, Complex.zero_re] at hb
      linarith
  have hdiff_eq : case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y) =
      s ^ 2 * (q - p) + 2 * c * s * r := by
    rw [hv1_decomp, case2PS1_linComb]
    linear_combination p * hcs
  rw [hdiff_eq]
  exact variational_two_by_two_bound hp0 hp1 hq0 hq1 hr1 hr2 hs0 hcs

private lemma case2_left_pt
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar) ≤
      2 * Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) := by
  have hdiff_le := case2_diff_le_abs_PS1 C hallS1 bStar y
  let δ : ℝ := lhsDelta C y
  have hδ := lhsDelta_mem_Icc C y
  let c : ℝ := 1 - 2 * δ
  let s : ℝ := 2 * Real.sqrt (δ * (1 - δ))
  have hs0 : 0 ≤ s := by positivity
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hδ.1 (by linarith [hδ.2]))]
    ring
  have hdiff_norm : cNormSq (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) = s ^ 2 := by
    have heq : (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) =
        (fun u => ((1 : ℝ) : ℂ) * lhsV1 C y u + ((-c : ℝ) : ℂ) * lhsV0 C y u) := funext fun _ => by
      push_cast
      ring
    rw [heq, cNormSq_linComb, show cNormSq (lhsV0 C y) = 1 from lhsV0_norm_sq C y,
      show cNormSq (lhsV1 C y) = 1 from lhsV1_norm_sq C y, lhsV1_inner_lhsV0, Complex.ofReal_re]
    linarith
  by_cases hs_zero : s = 0
  · have hv_eq : lhsV1 C y = fun u => (c : ℂ) * lhsV0 C y u + ((0 : ℝ) : ℂ) * lhsV0 C y u := by
      rw [hs_zero, zero_pow two_ne_zero, cNormSq,
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at hdiff_norm
      funext u
      have h0 := sub_eq_zero.mp
        (norm_eq_zero.mp (sq_eq_zero_iff.mp (hdiff_norm u (Finset.mem_univ u))))
      simp [h0]
    have hc_sq : c ^ 2 = 1 := by nlinarith
    rw [hv_eq, case2PS1_linComb] at hdiff_le
    simp only [hc_sq, one_mul, zero_pow two_ne_zero, zero_mul, mul_zero, add_zero,
      sub_self, abs_zero] at hdiff_le
    linarith
  · exact hdiff_le.trans (case2_PS1_diff_le_s C hallS1 bStar y hs0 hs_zero hcs rfl hdiff_norm)

private lemma prod_targetSet {M : Type*} [CommMonoid M] (f : Fin (n + 1 + a) → M) :
    ∏ q ∈ targetSet n a, f q = ∏ i : Fin n, f (inWire (a := a) i) :=
  Finset.prod_image fun _ _ _ _ h => inWire_injective h

private lemma sum_prod_gate1_true_sq (W : Fin n → Gate 1) (b : Bool) :
    ∑ y : Fin n → Bool, ∏ i : Fin n, ‖gate1Entry (W i) true (y i ^^ b)‖ ^ 2 = 1 := by
  rw [← Fintype.prod_sum (fun i c => ‖gate1Entry (W i) true (c ^^ b)‖ ^ 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  cases b <;> simpa [Fintype.sum_bool, add_comm] using gate1_true_sq_sum (W i)

private lemma sum_lhsDelta_le_one
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (hS1_mem : ctrlBlock1 C ∈ C.l1.blocks) :
    ∑ y : Fin n → Bool, lhsDelta C y ≤ 1 := by
  classical
  have hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  have hterm : ∀ y : Fin n → Bool,
      lhsDelta C y =
        (∏ i : Fin n, ‖gate1Entry (C.w1 (inWire (a := a) i)) true (y i ^^ false)‖ ^ 2) *
        (∏ q ∈ ctrlBlock1Rest C \ targetSet n a,
          ‖gate1Entry (C.w1 q) true false‖ ^ 2) := fun y => by
    rw [lhsDelta, ite_eq_left hS1_mem, ← Finset.prod_sdiff hT_sub_S1', mul_comm, prod_targetSet]
    refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun q hq => ?_)
    have hnotlt : ¬ q.val < n := fun h => (Finset.mem_sdiff.mp hq).2 (mem_targetSet_iff.mpr h)
    have hval : q.val ≠ n := fun h =>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).1 (Fin.ext h)
    simp [parityInput, hnotlt, hval]
  simp_rw [hterm, ← Finset.sum_mul, sum_prod_gate1_true_sq, one_mul]
  exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => gate1_norm_sq_le_one _ _ _

private lemma sum_lhsDelta_quad_le (hn : 3 ≤ n)
    (hsum_delta_le : ∑ y : Fin n → Bool, lhsDelta C y ≤ 1) :
    ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) ≤ 1 - (2 ^ n : ℝ)⁻¹ := by
  let S := ∑ y : Fin n → Bool, lhsDelta C y
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => (lhsDelta_mem_Icc C y).1
  have hrew : ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) =
      S - ∑ y : Fin n → Bool, lhsDelta C y ^ 2 := by sum_ring [S]
  have hcs := sum_sq_ge_inv_two_pow_mul_sq (lhsDelta C)
  have hinv : (2 ^ n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    simpa using inv_two_pow_le (k := 1) (by omega : 1 ≤ n)
  nlinarith [mul_nonneg (show 0 ≤ 1 - S by linarith)
    (show 0 ≤ 1 - (1 + S) * (2 ^ n : ℝ)⁻¹ by nlinarith)]

private lemma case2_left_avg (hn : 3 ≤ n)
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (hS1_mem : ctrlBlock1 C ∈ C.l1.blocks) (bStar : Bool) :
    ((2 ^ n : ℝ)⁻¹) * ∑ y : Fin n → Bool,
      (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) ≤
      2 * Real.sqrt ((2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹)) := by
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h1 : ∑ y : Fin n → Bool, (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) ≤
      2 * ∑ y : Fin n → Bool, Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => case2_left_pt C hallS1 bStar y
  have hcs := sum_sq_ge_inv_two_pow_mul_sq fun y => Real.sqrt (lhsDelta C y * (1 - lhsDelta C y))
  have hsq : ∀ y, Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) ^ 2 =
      lhsDelta C y * (1 - lhsDelta C y) := fun y =>
    Real.sq_sqrt (mul_nonneg (lhsDelta_mem_Icc C y).1 (by linarith [(lhsDelta_mem_Icc C y).2]))
  simp only [hsq] at hcs
  have hquad := sum_lhsDelta_quad_le C hn (sum_lhsDelta_le_one C hallS1 hS1_mem)
  have hinv1 : (2 ^ n : ℝ)⁻¹ ≤ 1 := by simpa using inv_two_pow_le (k := 0) (Nat.zero_le n)
  have hsqrt_le : (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → Bool,
      Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) ≤
      Real.sqrt ((2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹)) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (by linarith)), mul_pow, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcs.trans hquad) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2n_pos.le)]

end LeftAverage

/-! ### 3. Right-side averaging lower bound and Case 2 contradiction -/

section RightAverage

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private noncomputable abbrev ctrlBlock2NonTarget : Finset (Fin (n + 1 + a)) :=
  ctrlBlock2 C \ targetSet n a

private noncomputable def targetTrueWeight (y : Fin n → Bool) (b : Bool) : ℝ :=
  ∏ q ∈ targetSet n a, ‖rhsAlpha C y b q true‖ ^ 2

private noncomputable def nonTargetTrueWeight (b : Bool) : ℝ :=
  ∏ q ∈ ctrlBlock2NonTarget C, ‖rhsAlpha C (fun _ => false) b q true‖ ^ 2

private noncomputable def case2ZExtRef (zExt : {q // q ∉ ctrlBlock2 C} → Bool) :
    Fin (n + 1 + a) → Bool :=
  fun q => if h : q ∉ ctrlBlock2 C then zExt ⟨q, h⟩ else false

private noncomputable def case2SExt (zExt : {q // q ∉ ctrlBlock2 C} → Bool) : ℂ :=
  ∏ B ∈ C.l2.blocks.filter (· ≠ ctrlBlock2 C), czSign B (case2ZExtRef C zExt)

private lemma targetSet_subset_Dc
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C) :
    targetSet n a ⊆ ctrlBlock2 C := fun _ hq => by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact hallDc i

private lemma case2_probT_rhs_inner (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks)
    (bStar : Bool) (y : Fin n → Bool) (b : Bool)
    (zR : {q // q ∈ ctrlBlock2NonTarget C} → Bool)
    (zExt : {q // q ∉ ctrlBlock2 C} → Bool)
    (zT : {q // q ∈ targetSet n a} → Bool) :
    star (targetVec C bStar y zT) *
      (phiIn C y b ((splitSubEquiv (targetSet n a)).symm
          (zT, (splitComplSubsetEquiv (targetSet_subset_Dc C hallDc)).symm (zR, zExt))) *
        phiOut C y ((splitSubEquiv (targetSet n a)).symm
          (zT, (splitComplSubsetEquiv (targetSet_subset_Dc C hallDc)).symm (zR, zExt)))) =
    (case2SExt C zExt * ∏ q : {q // q ∉ ctrlBlock2 C}, rhsAlpha C y b q.val (zExt q)) *
      ((∏ q : {q // q ∈ ctrlBlock2NonTarget C}, rhsAlpha C y b q.val (zR q)) *
        (star (targetVec C bStar y zT) *
          ((if (∀ q : {q // q ∈ targetSet n a}, zT q = true) ∧
              (∀ q : {q // q ∈ ctrlBlock2NonTarget C}, zR q = true)
            then (-1 : ℂ) else 1) * targetVec C b y zT))) := by
  classical
  let Dc := ctrlBlock2 C
  let Tset := targetSet n a
  let R := ctrlBlock2NonTarget C
  have hT_sub_Dc := targetSet_subset_Dc C hallDc
  let zz := (splitSubEquiv Tset).symm (zT, (splitComplSubsetEquiv hT_sub_Dc).symm (zR, zExt))
  have hzzT : ∀ q : {q // q ∈ Tset}, zz q.val = zT q := fun q => by
    simp [zz, splitSubEquiv, q.property]
  have hzzR : ∀ q : {q // q ∈ R}, zz q.val = zR q := fun q => by
    have ⟨hD, hT⟩ := Finset.mem_sdiff.mp q.property
    simp [zz, splitSubEquiv, splitComplSubsetEquiv, Tset, hD, hT]
  have hzzE : ∀ q : {q // q ∉ Dc}, zz q.val = zExt q := fun q => by
    have hT : q.val ∉ Tset := fun ht => q.property (hT_sub_Dc ht)
    simp [zz, splitSubEquiv, splitComplSubsetEquiv, Tset, Dc, hT, q.property]
  rw [phiIn_mul_phiOut_eq_rhs C hC y b zz]
  have hzz_eq : zz = mergeSub Dc zz (case2ZExtRef C zExt) := funext fun q => by
    by_cases hqD : q ∈ Dc
    · simp [mergeSub, hqD]
    · simp [mergeSub, hqD, case2ZExtRef, Dc, hzzE ⟨q, hqD⟩]
  have hbl : (∏ B ∈ C.l2.blocks, czSign B zz) =
      (if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
        then (-1 : ℂ) else 1) * case2SExt C zExt := by
    conv_lhs => rw [hzz_eq]
    rw [l2_blocks_split C.l2 (ctrlWire n a) zz (case2ZExtRef C zExt), ite_eq_left hDc_mem]
    refine congrArg (· * case2SExt C zExt) (if_congr ⟨fun hall => ⟨fun q =>
      hzzT q ▸ hall q.val (hT_sub_Dc q.property),
      fun q => hzzR q ▸ hall q.val (Finset.mem_sdiff.mp q.property).1⟩, ?_⟩ rfl rfl)
    rintro ⟨h1, h2⟩ q hqD
    by_cases hqT : q ∈ Tset
    · exact hzzT ⟨q, hqT⟩ ▸ h1 ⟨q, hqT⟩
    · exact hzzR ⟨q, Finset.mem_sdiff.mpr ⟨hqD, hqT⟩⟩ ▸ h2 ⟨q, Finset.mem_sdiff.mpr ⟨hqD, hqT⟩⟩
  have hpr : (∏ q : Fin (n + 1 + a), rhsAlpha C y b q (zz q)) =
      targetVec C b y zT * (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)) *
        (∏ q : {q // q ∉ Dc}, rhsAlpha C y b q.val (zExt q)) := by
    rw [prod_split_sub Dc (fun q => rhsAlpha C y b q (zz q))]
    have hDc_part : (∏ q : {q // q ∈ Dc}, rhsAlpha C y b q.val (zz q.val)) =
        targetVec C b y zT * (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)) := by
      rw [Finset.prod_coe_sort Dc (fun q => rhsAlpha C y b q (zz q)),
        ← Finset.prod_sdiff hT_sub_Dc, mul_comm,
        ← Finset.prod_coe_sort Tset, ← Finset.prod_coe_sort R]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun q _ => by rw [hzzT q])
        (Finset.prod_congr rfl fun q _ => by rw [hzzR q])
    rw [hDc_part]
    exact congrArg _ (Finset.prod_congr rfl fun q _ => by rw [hzzE q])
  rw [hbl, hpr]
  ring

private lemma case2_probT_rhs (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks) (bStar : Bool) (y : Fin n → Bool) (b : Bool) :
    case2ProbT C bStar y b =
      ‖cInner (targetVec C bStar y) (targetVec C b y)‖ ^ 2 +
        nonTargetTrueWeight C b *
          (‖cInner (targetVec C bStar y) (targetVec C b y) -
              2 * (star (targetVec C bStar y (fun _ => true)) *
                targetVec C b y (fun _ => true))‖ ^ 2 -
            ‖cInner (targetVec C bStar y) (targetVec C b y)‖ ^ 2) := by
  classical
  let Dc := ctrlBlock2 C
  let Tset := targetSet n a
  let R := ctrlBlock2NonTarget C
  let I := cInner (targetVec C bStar y) (targetVec C b y)
  let T := star (targetVec C bStar y (fun _ => true)) * targetVec C b y (fun _ => true)
  unfold case2ProbT
  rw [← (splitComplSubsetEquiv (targetSet_subset_Dc C hallDc)).symm.sum_comp, Fintype.sum_prod_type]
  have hsExt_norm : ∀ zExt, ‖case2SExt C zExt‖ = 1 := fun _ => by
    rw [case2SExt, norm_prod]
    exact Finset.prod_eq_one fun _ _ => norm_czSign _ _
  simp_rw [case2_probT_rhs_inner C hC hallDc hDc_mem, ← Finset.mul_sum, norm_mul, hsExt_norm,
    one_mul, mul_pow]
  rw [Finset.sum_comm]
  have hsum_ext : ∑ zExt : {q // q ∉ Dc} → Bool,
      ‖∏ q : {q // q ∉ Dc}, rhsAlpha C y b q.val (zExt q)‖ ^ 2 = 1 := by
    let e : {q // q ∉ Dc} ≃ {q // q ∈ Dcᶜ} :=
      Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm
    rw [← (Equiv.arrowCongr e (Equiv.refl Bool)).symm.sum_comp]
    refine (Finset.sum_congr rfl fun u _ => congrArg (‖·‖ ^ 2)
      (e.prod_comp fun q => rhsAlpha C y b q.val (u q))).trans
      (prod_norm_sq_unit Dcᶜ (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q)
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum_ext, one_mul]
  have hzT_eval : ∀ zR : {q // q ∈ R} → Bool,
      ‖∑ zT : {q // q ∈ Tset} → Bool, star (targetVec C bStar y zT) *
        ((if (∀ q, zT q = true) ∧ (∀ q, zR q = true) then (-1 : ℂ) else 1) *
          targetVec C b y zT)‖ ^ 2 =
      ‖I‖ ^ 2 + if ∀ q, zR q = true then ‖I - 2 * T‖ ^ 2 - ‖I‖ ^ 2 else 0 := fun zR => by
    have hsplit : ∀ zT : {q // q ∈ Tset} → Bool,
        star (targetVec C bStar y zT) *
          ((if (∀ q, zT q = true) ∧ (∀ q, zR q = true) then (-1 : ℂ) else 1) *
            targetVec C b y zT) =
        star (targetVec C bStar y zT) * targetVec C b y zT +
          if (∀ q, zT q = true) ∧ (∀ q, zR q = true) then
            (-2 : ℂ) * (star (targetVec C bStar y zT) * targetVec C b y zT) else 0 :=
      fun _ => by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    by_cases hzR : ∀ q : {q // q ∈ R}, zR q = true
    · simp only [eq_true hzR, and_true, ↓reduceIte, sum_ite_all_true]
      have : I + (-2 : ℂ) * T = I - 2 * T := by ring
      rw [show (∑ zT, star (targetVec C bStar y zT) * targetVec C b y zT) = I from rfl, this]
      ring
    · simp only [eq_false hzR, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
      rfl
  refine (Finset.sum_congr rfl fun zR _ => congrArg (_ * ·) (hzT_eval zR)).trans ?_
  simp_rw [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [prod_norm_sq_unit R (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q, one_mul,
    sum_ite_all_true]
  dsimp only
  rw [prod_coe_sort_norm_sq R (fun q => rhsAlpha C y b q true)]
  have hsEq : (∏ q ∈ R, ‖rhsAlpha C y b q true‖ ^ 2) = nonTargetTrueWeight C b :=
    Finset.prod_congr rfl fun _ hq => by rw [rhsAlpha_indep_y C y b true (Finset.mem_sdiff.mp hq).2]
  rw [hsEq]

private lemma case2_probT_bStar_eq (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks) (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y bStar =
      1 - 4 * nonTargetTrueWeight C bStar * targetTrueWeight C y bStar *
        (1 - targetTrueWeight C y bStar) := by
  rw [case2_probT_rhs C hC hallDc hDc_mem]
  have hI : cInner (targetVec C bStar y) (targetVec C bStar y) = 1 := by
    rw [cInner_self, cNormSq, prod_norm_sq_unit _ _ fun q _ => rhsAlpha_unit C y bStar q,
      Complex.ofReal_one]
  have hT : star (targetVec C bStar y (fun _ => true)) * targetVec C bStar y (fun _ => true) =
      (targetTrueWeight C y bStar : ℂ) := by
    rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_pow, targetVec,
      prod_coe_sort_norm_sq (targetSet n a) (fun q => rhsAlpha C y bStar q true)]
    rfl
  have hC : (1 : ℂ) - 2 * (targetTrueWeight C y bStar : ℂ) =
      ((1 - 2 * targetTrueWeight C y bStar : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hI, hT, norm_one, one_pow, hC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

private lemma case2_qT_mul_not_le (bStar : Bool) (y : Fin n → Bool) :
    targetTrueWeight C y bStar * targetTrueWeight C y (!bStar) ≤ (4 ^ n : ℝ)⁻¹ := by
  rw [targetTrueWeight, targetTrueWeight, ← Finset.prod_mul_distrib, prod_targetSet]
  calc (∏ i : Fin n, ‖rhsAlpha C y bStar (inWire (a := a) i) true‖ ^ 2 *
          ‖rhsAlpha C y (!bStar) (inWire (a := a) i) true‖ ^ 2)
      ≤ ∏ _i : Fin n, (4 : ℝ)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
          have hsum := rhsAlpha_true_sq_sum C y bStar (q := inWire (a := a) i) (Nat.le_of_lt i.isLt)
          nlinarith [sq_nonneg (‖rhsAlpha C y bStar (inWire (a := a) i) true‖ ^ 2 -
            ‖rhsAlpha C y (!bStar) (inWire (a := a) i) true‖ ^ 2)]
    _ = (4 ^ n : ℝ)⁻¹ := by simp

private lemma case2_probT_not_le (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks) (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y (!bStar) ≤ 4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹ := by
  rw [case2_probT_rhs C hC hallDc hDc_mem]
  have h0T : inWire (a := a) ⟨0, by omega⟩ ∈ targetSet n a :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hI : cInner (targetVec C bStar y) (targetVec C (!bStar) y) = 0 :=
    orth_prod_V C h0T y bStar
  rw [hI, norm_zero, zero_pow two_ne_zero, zero_sub, norm_neg, norm_mul, norm_mul, norm_star,
    Complex.norm_ofNat, mul_pow, mul_pow, targetVec, targetVec,
    prod_coe_sort_norm_sq (targetSet n a) (fun q => rhsAlpha C y bStar q true),
    prod_coe_sort_norm_sq (targetSet n a) (fun q => rhsAlpha C y (!bStar) q true),
    zero_add, sub_zero]
  change nonTargetTrueWeight C (!bStar) *
      (2 ^ 2 * (targetTrueWeight C y bStar * targetTrueWeight C y (!bStar))) ≤ _
  have hs0 : 0 ≤ nonTargetTrueWeight C (!bStar) := Finset.prod_nonneg fun _ _ => sq_nonneg _
  nlinarith [case2_qT_mul_not_le C bStar y]

private lemma case2_sR_sum_le_one :
    nonTargetTrueWeight C false + nonTargetTrueWeight C true ≤ 1 := by
  classical
  have hctrl_R : ctrlWire n a ∈ ctrlBlock2NonTarget C :=
    Finset.mem_sdiff.mpr ⟨mem_blockOf C.l2 _, ctrlWire_notMem_targetSet n a⟩
  have hle : ∀ b : Bool,
      nonTargetTrueWeight C b ≤
        ‖rhsAlpha C (fun _ => false) b (ctrlWire n a) true‖ ^ 2 := fun b => by
    rw [nonTargetTrueWeight, ← Finset.mul_prod_erase _ _ hctrl_R]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => rhsAlpha_norm_sq_le_one _ _ _ _ _)
  have hsum1 := rhsAlpha_true_sq_sum C (fun _ => false) false (q := ctrlWire n a) (le_refl n)
  simp only [Bool.not_false] at hsum1
  linarith [hle false, hle true]

private lemma case2_sum_qT_eq_one (bStar : Bool) :
    ∑ y : Fin n → Bool, targetTrueWeight C y bStar = 1 := by
  have heq : ∀ y : Fin n → Bool, targetTrueWeight C y bStar =
      ∏ i : Fin n,
        ‖gate1Entry (star (C.w3 (inWire (a := a) i))) true (y i ^^ bStar)‖ ^ 2 := fun y => by
    simp [targetTrueWeight, prod_targetSet, rhsAlpha]
  simp_rw [heq]
  exact sum_prod_gate1_true_sq (fun i => star (C.w3 (inWire (a := a) i))) bStar

private lemma case2_right_avg_alg (hn : 3 ≤ n) {s0 s1 q2 : ℝ}
    (hs0_nonneg : 0 ≤ s0) (hs0_le : s0 ≤ (2 : ℝ)⁻¹) (hs1_le : s1 ≤ 1 - s0)
    (hq2_ge : (2 ^ n : ℝ)⁻¹ ≤ q2) :
    1 - 2 * (2 ^ n : ℝ)⁻¹ - 2 * (4 ^ n : ℝ)⁻¹ ≤
      1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - q2) - 4 * s1 * (4 ^ n : ℝ)⁻¹ := by
  have hx0 : 0 ≤ (2 ^ n : ℝ)⁻¹ := by positivity
  have hx : (2 ^ n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    simpa using inv_two_pow_le (k := 1) (by omega : 1 ≤ n)
  rw [inv_four_pow_eq_sq]
  nlinarith [mul_nonneg (mul_nonneg hx0 (show 0 ≤ 1 - 2 * (2 ^ n : ℝ)⁻¹ by linarith))
      (show 0 ≤ 1 - 2 * s0 by linarith),
    mul_nonneg (mul_nonneg hs0_nonneg hx0) (show 0 ≤ q2 - (2 ^ n : ℝ)⁻¹ by linarith),
    mul_nonneg (sq_nonneg ((2 ^ n : ℝ)⁻¹)) (show 0 ≤ 1 - s0 - s1 by linarith)]

private lemma case2_right_avg (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks) :
    ∃ bStar : Bool,
      1 - 2 * (2 ^ n : ℝ)⁻¹ - 2 * (4 ^ n : ℝ)⁻¹ ≤
        ((2 ^ n : ℝ)⁻¹) * ∑ y : Fin n → Bool,
          (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) := by
  classical
  have hsR_sum_le := case2_sR_sum_le_one C
  let bStar : Bool := if nonTargetTrueWeight C false ≤ (2 : ℝ)⁻¹ then false else true
  have hsStar_le : nonTargetTrueWeight C bStar ≤ (2 : ℝ)⁻¹ := by
    dsimp only [bStar]
    split_ifs with h
    · exact h
    · linarith
  have hsb : nonTargetTrueWeight C (!bStar) ≤ 1 - nonTargetTrueWeight C bStar := by
    cases bStar <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
  refine ⟨bStar, ?_⟩
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsum_q := case2_sum_qT_eq_one C bStar
  have hsum_q2 : (2 ^ n : ℝ)⁻¹ ≤ ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2 := by
    simpa only [hsum_q, one_pow, mul_one] using
      sum_sq_ge_inv_two_pow_mul_sq (fun y => targetTrueWeight C y bStar)
  have hsum_ge : ∑ y : Fin n → Bool,
      (1 - 4 * nonTargetTrueWeight C bStar * targetTrueWeight C y bStar *
          (1 - targetTrueWeight C y bStar) -
        4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹) ≤
      ∑ y : Fin n → Bool, (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) :=
    Finset.sum_le_sum fun y _ => by
      linarith [case2_probT_bStar_eq C hC hallDc hDc_mem bStar y,
        case2_probT_not_le C hn hC hallDc hDc_mem bStar y]
  have havg_eval : (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → Bool,
      (1 - 4 * nonTargetTrueWeight C bStar * targetTrueWeight C y bStar *
          (1 - targetTrueWeight C y bStar) -
        4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹) =
      1 - 4 * nonTargetTrueWeight C bStar * (2 ^ n : ℝ)⁻¹ *
          (1 - ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2) -
        4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹ := by
    have hraw : ∑ y : Fin n → Bool,
        (1 - 4 * nonTargetTrueWeight C bStar * targetTrueWeight C y bStar *
            (1 - targetTrueWeight C y bStar) -
          4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹) =
        (2 ^ n : ℝ) - 4 * nonTargetTrueWeight C bStar *
            ((∑ y, targetTrueWeight C y bStar) - ∑ y, targetTrueWeight C y bStar ^ 2) -
          (2 ^ n : ℝ) * (4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹) := by
      sum_ring [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [hraw, hsum_q]
    field_simp
  exact (case2_right_avg_alg hn (Finset.prod_nonneg fun _ _ => sq_nonneg _) hsStar_le hsb
    hsum_q2).trans (havg_eval ▸ mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr h2n_pos.le))

/-- Step 5 of PFGT (Case 2): combining `case2_left_avg` and `case2_right_avg` yields
`(1 - 2x - 2x²)² ≤ 4x(1 - x)` for `x = 2⁻ⁿ ≤ 1/8`, a contradiction for all `n ≥ 3`. -/
theorem fanout_case2_contradiction (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C)
    (htargets : TargetsInCtrlBlocks C) : False := by
  classical
  have hmem_ctrl : ∀ (L : QACLayer (n + 1 + a)),
      (∀ i : Fin n, inWire (a := a) i ∈ blockOf L (ctrlWire n a)) →
      blockOf L (ctrlWire n a) ∈ L.blocks := fun L hall =>
    blockOf_mem_blocks_of_card_gt_one L <| Finset.one_lt_card.mpr
      ⟨ctrlWire n a, mem_blockOf L _, inWire (a := a) ⟨0, by omega⟩, hall _,
        (inWire_ne_ctrlWire _).symm⟩
  obtain ⟨bStar, hRight⟩ :=
    case2_right_avg C hn hC htargets.mem_ctrlBlock2 (hmem_ctrl C.l2 htargets.mem_ctrlBlock2)
  have hLeft :=
    case2_left_avg C hn htargets.mem_ctrlBlock1 (hmem_ctrl C.l1 htargets.mem_ctrlBlock1) bStar
  let x : ℝ := (2 ^ n : ℝ)⁻¹
  have hx0 : 0 < x := by positivity
  have hx_le : x ≤ (8 : ℝ)⁻¹ :=
    (inv_two_pow_le (k := 3) hn).trans_eq (by norm_num)
  rw [inv_four_pow_eq_sq] at hRight
  have havg_sq : (1 - 2 * x - 2 * x ^ 2) ^ 2 ≤ (2 * Real.sqrt (x * (1 - x))) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith) (hRight.trans hLeft) 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hx0.le (by linarith))] at havg_sq
  nlinarith [sq_nonneg x]

end RightAverage

end Cslib.Quantum.QAC0Depth2Parity
