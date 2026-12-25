/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Matching
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate

/-!
# Zero-threshold maximality of the Gaussian matched-pair cost

For any four unit vectors `u : Fin 4 → E` in a finite-dimensional real inner product space `E`,
the expected two-vertex threshold cost of `(⟪u 0, x⟫, ⟪u 1, x⟫, ⟪u 2, x⟫, ⟪u 3, x⟫)` under
`x ~ stdGaussian E` is maximized at threshold `t = 0` (`pairCost_le_zero`).

The proof avoids derivatives and singular covariance limits:

1. **Submodularity and complement symmetry (`maskCost_submodular`, `maskCost_compl`).** Viewing
   `twoVertexCost` as a function `maskCost : Finset (Fin 4) → ℕ` of the below-threshold coordinate
   set `{k | ⟪u k, x⟫ < t}`, complementation preserves `maskCost` and enlarging the background set
   `T ⊆ Fin 4 \ B` can only decrease every block jump `maskCost (T ∪ B) - maskCost T`.
2. **Reflection `t ↦ -t`.** Negating `x ↦ -x` sends `{k | ⟪u k, -x⟫ < -t}` to
   `Finset.univ \ {k | ⟪u k, x⟫ < t}` outside the null hyperplane union `⋃ k, {x | ⟪u k, x⟫ = t}`,
   so `pairCost u (-t) = pairCost u t`.
3. **Finite step-jump telescoping and reflection in a line (`pairCost_le_zero_of_nonneg`).** For
   `t ≥ 0`, grouping equal vectors into equivalence blocks `B i = {k | u k = u i}` telescopes
   `maskCost {k | ⟪u k, x⟫ < t} - maskCost {k | ⟪u k, x⟫ < 0}` almost surely over block
   representatives `i` with `0 < ⟪u i, x⟫ < t`. Reflection in the line spanned by `u i` preserves
   Gaussian measure and the coordinate `z = ⟪u i, x⟫`. For a vector outside the block, its scores
   at the two reflected samples sum to `2 z ⟪u j, u i⟫ < 2 z`. Thus at least one score lies
   below the block. Submodularity and complement symmetry make the two block jumps sum to at
   most zero.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.anyStradSet`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.bothStradSet`: threshold straddling events in `E`
  for a `4`-tuple of vectors `u : Fin 4 → E`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost`: expected two-vertex matched-pair cost at
  threshold `t` under `stdGaussian E`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost_le_zero`: `pairCost u t ≤ pairCost u 0`
  whenever `∀ i, ‖u i‖ = 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Gaussian.PairBound

/-! ### Boolean submodularity and complement symmetry on `Finset (Fin 4)` -/

/-- Set-indexed two-vertex cut cost on subsets of `Fin 4`, pairing `{0, 1}` and `{2, 3}`. -/
private def maskCost (S : Finset (Fin 4)) : ℕ :=
  twoVertexCost (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))

private theorem maskCost_compl (S : Finset (Fin 4)) :
    maskCost (Finset.univ \ S) = maskCost S := by
  have h : ∀ b0 b1 b2 b3 : Bool,
      twoVertexCost (!b0) (!b1) (!b2) (!b3) = twoVertexCost b0 b1 b2 b3 := by decide
  simpa [maskCost, Finset.mem_sdiff, Finset.mem_univ, true_and] using
    h (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))

private def codeAt (c0 c1 c2 c3 : Fin 4) : Fin 4 → Fin 4
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3

/-- Encoding of `(B, T₁, T₂)` with `T₁ ⊆ T₂` and `Disjoint T₂ B` as `Fin 4 → Fin 4` (`0`: in `B`,
`1`: in `T₁`, `2`: in `T₂ \ T₁`, `3`: outside) for fast kernel `decide`. -/
private def codeCheck (c0 c1 c2 c3 : Fin 4) : Bool :=
  let c := codeAt c0 c1 c2 c3
  let t1 (k : Fin 4) : Bool := c k == 1
  let t2 (k : Fin 4) : Bool := (c k == 1) || (c k == 2)
  let t1B (k : Fin 4) : Bool := (c k == 1) || (c k == 0)
  let t2B (k : Fin 4) : Bool := (c k == 1) || (c k == 2) || (c k == 0)
  decide ((twoVertexCost (t2B 0) (t2B 1) (t2B 2) (t2B 3) : ℤ) -
      twoVertexCost (t2 0) (t2 1) (t2 2) (t2 3) ≤
    (twoVertexCost (t1B 0) (t1B 1) (t1B 2) (t1B 3) : ℤ) -
      twoVertexCost (t1 0) (t1 1) (t1 2) (t1 3))

private theorem codeCheck_all : ∀ c0 c1 c2 c3 : Fin 4, codeCheck c0 c1 c2 c3 = true := by
  decide

private theorem maskCost_submodular {B T₁ T₂ : Finset (Fin 4)} (hsub : T₁ ⊆ T₂)
    (hdisj : Disjoint T₂ B) :
    (maskCost (T₂ ∪ B) : ℝ) - maskCost T₂ ≤ (maskCost (T₁ ∪ B) : ℝ) - maskCost T₁ := by
  let c (k : Fin 4) : Fin 4 := if k ∈ B then 0 else if k ∈ T₁ then 1 else if k ∈ T₂ then 2 else 3
  have hc := of_decide_eq_true (codeCheck_all (c 0) (c 1) (c 2) (c 3))
  have hcode (k : Fin 4) : codeAt (c 0) (c 1) (c 2) (c 3) k = c k := by fin_cases k <;> rfl
  have hmem (k : Fin 4) :
      ((c k == 1) || (c k == 2) || (c k == 0)) = decide (k ∈ T₂ ∪ B) ∧
      ((c k == 1) || (c k == 0)) = decide (k ∈ T₁ ∪ B) ∧
      ((c k == 1) || (c k == 2)) = decide (k ∈ T₂) ∧ (c k == 1) = decide (k ∈ T₁) := by
    have := @hsub k
    have : k ∈ T₂ → k ∉ B := fun hk => Finset.disjoint_left.mp hdisj hk
    dsimp only [c]
    split_ifs <;> simp_all
  simp_rw [hcode, (hmem _).1, (hmem _).2.1, (hmem _).2.2.1, (hmem _).2.2.2] at hc
  exact_mod_cast
    (hc : (maskCost (T₂ ∪ B) : ℤ) - maskCost T₂ ≤ (maskCost (T₁ ∪ B) : ℤ) - maskCost T₁)

/-! ### Equivalence blocks of `u : Fin 4 → α` -/

private noncomputable def eqBlock {α : Type*} (u : Fin 4 → α) (i : Fin 4) : Finset (Fin 4) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun k => u k = u i

private noncomputable def eqReps {α : Type*} (u : Fin 4 → α) : Finset (Fin 4) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun i => ∀ k : Fin 4, u k = u i → i ≤ k

private theorem mem_eqReps_min {α : Type*} (u : Fin 4 → α) (k : Fin 4) :
    ∃ i ∈ eqReps u, u k = u i := by
  classical
  have hne : (eqBlock u k).Nonempty := ⟨k, by simp [eqBlock]⟩
  have hmin : u ((eqBlock u k).min' hne) = u k := by
    simpa [eqBlock] using (eqBlock u k).min'_mem hne
  exact ⟨(eqBlock u k).min' hne, by
    simp only [eqReps, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj => (eqBlock u k).min'_le j (by simp [eqBlock, hj.trans hmin]), hmin.symm⟩

private theorem eq_of_mem_eqReps {α : Type*} {u : Fin 4 → α} {i j : Fin 4}
    (hi : i ∈ eqReps u) (hj : j ∈ eqReps u) (h : u i = u j) : i = j := by
  simp only [eqReps, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact le_antisymm (hi j h.symm) (hj i h)

/-! ### Connection between `maskCost` and straddling indicators -/

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Event in `E` that `(⟪u 0, x⟫, ..., ⟪u 3, x⟫)` straddles threshold `t`. -/
@[expose] def anyStradSet (u : Fin 4 → E) (t : ℝ) : Set E :=
  {x | StraddlesOn (fun i : Fin 4 => ⟪u i, x⟫) t univ}

/-- Event in `E` that both `{0, 1}` and `{2, 3}` straddle threshold `t`. -/
@[expose] def bothStradSet (u : Fin 4 → E) (t : ℝ) : Set E :=
  {x | StraddlesOn (fun i : Fin 4 => ⟪u i, x⟫) t {0, 1} ∧
       StraddlesOn (fun i : Fin 4 => ⟪u i, x⟫) t {2, 3}}

/-- Expected matched-pair two-vertex cost of `u : Fin 4 → E` at threshold `t` under
`stdGaussian E`. -/
@[expose] noncomputable def pairCost (u : Fin 4 → E) (t : ℝ) : ℝ :=
  (stdGaussian E).real (anyStradSet u t) + (stdGaussian E).real (bothStradSet u t)

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_straddlesOn_inner (u : Fin 4 → E) (t : ℝ) (S : Set (Fin 4)) :
    MeasurableSet {x : E | StraddlesOn (fun i => ⟪u i, x⟫) t S} :=
  (show {x : E | StraddlesOn (fun i => ⟪u i, x⟫) t S} =
      (⋃ i ∈ S, {x | ⟪u i, x⟫ < t}) ∩ (⋃ i ∈ S, {x | t ≤ ⟪u i, x⟫}) from
    Set.ext fun _ => by simp [StraddlesOn]) ▸
  ((toFinite S).measurableSet_biUnion fun _ _ =>
    measurableSet_lt (by fun_prop) measurable_const).inter
    ((toFinite S).measurableSet_biUnion fun _ _ =>
      measurableSet_le measurable_const (by fun_prop))

omit [FiniteDimensional ℝ E] in
theorem measurableSet_anyStradSet (u : Fin 4 → E) (t : ℝ) : MeasurableSet (anyStradSet u t) :=
  measurableSet_straddlesOn_inner u t univ

omit [FiniteDimensional ℝ E] in
theorem measurableSet_bothStradSet (u : Fin 4 → E) (t : ℝ) : MeasurableSet (bothStradSet u t) :=
  (measurableSet_straddlesOn_inner u t {0, 1}).inter (measurableSet_straddlesOn_inner u t {2, 3})

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem indicator_sum_eq_maskCost (u : Fin 4 → E) (t : ℝ) (x : E) :
    (anyStradSet u t).indicator (1 : E → ℝ) x + (bothStradSet u t).indicator (1 : E → ℝ) x =
      (maskCost (Finset.univ.filter fun k : Fin 4 => ⟪u k, x⟫ < t) : ℝ) := by
  classical
  let b (k : Fin 4) : Bool := decide (⟪u k, x⟫ < t)
  have hbool : ∀ b0 b1 b2 b3 : Bool,
      (if (b0 || b1 || b2 || b3) && !(b0 && b1 && b2 && b3) then (1 : ℕ) else 0) +
      (if (b0 != b1) && (b2 != b3) then 1 else 0) = twoVertexCost b0 b1 b2 b3 := by decide
  have hany : x ∈ anyStradSet u t ↔
      ((b 0 || b 1 || b 2 || b 3) && !(b 0 && b 1 && b 2 && b 3)) = true := by
    simp only [anyStradSet, mem_ofPred_eq, StraddlesOn, mem_univ, true_and, ← not_lt,
      Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, b]
    grind
  have hboth : x ∈ bothStradSet u t ↔ ((b 0 != b 1) && (b 2 != b 3)) = true := by
    simp only [bothStradSet, mem_ofPred_eq, StraddlesOn, mem_insert_iff, mem_singleton_iff,
      ← not_lt, b]
    grind
  simpa only [indicator_apply, Pi.one_apply, hany, hboth, maskCost, Finset.mem_filter,
    Finset.mem_univ, true_and, b, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
    congrArg ((↑) : ℕ → ℝ) (hbool (b 0) (b 1) (b 2) (b 3))

private theorem pairCost_eq_integral_maskCost (u : Fin 4 → E) (t : ℝ) :
    pairCost u t = ∫ x, (maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < t) : ℝ)
      ∂stdGaussian E := by
  have hi {s : Set E} (hs : MeasurableSet s) :
      Integrable (s.indicator (1 : E → ℝ)) (stdGaussian E) := (integrable_const 1).indicator hs
  rw [pairCost, ← integral_indicator_one (measurableSet_anyStradSet u t),
    ← integral_indicator_one (measurableSet_bothStradSet u t),
    ← integral_add (hi (measurableSet_anyStradSet u t)) (hi (measurableSet_bothStradSet u t))]
  exact integral_congr_ae (ae_of_all _ (indicator_sum_eq_maskCost u t))

private theorem integrable_maskCost (u : Fin 4 → E) (t : ℝ) :
    Integrable (fun x => (maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < t) : ℝ))
      (stdGaussian E) :=
  (((integrable_const (1 : ℝ)).indicator (measurableSet_anyStradSet u t)).add
    ((integrable_const (1 : ℝ)).indicator (measurableSet_bothStradSet u t))).congr
    (ae_of_all _ (indicator_sum_eq_maskCost u t))

/-- Integral representation of `pairCost` via `twoVertexCost`. -/
theorem pairCost_eq_integral_twoVertexCost (u : Fin 4 → E) (t : ℝ) :
    pairCost u t = ∫ x, (twoVertexCost (decide (⟪u 0, x⟫ < t)) (decide (⟪u 1, x⟫ < t))
      (decide (⟪u 2, x⟫ < t)) (decide (⟪u 3, x⟫ < t)) : ℝ) ∂stdGaussian E := by
  rw [pairCost_eq_integral_maskCost]
  congr with x
  simp [maskCost]

/-- Integrability of the pointwise `twoVertexCost` threshold indicator under `stdGaussian E`. -/
theorem integrable_twoVertexCost (u : Fin 4 → E) (t : ℝ) :
    Integrable (fun x => (twoVertexCost (decide (⟪u 0, x⟫ < t)) (decide (⟪u 1, x⟫ < t))
      (decide (⟪u 2, x⟫ < t)) (decide (⟪u 3, x⟫ < t)) : ℝ)) (stdGaussian E) := by
  simpa [maskCost] using integrable_maskCost u t

private theorem stdGaussian_inner_ne_const_ae {v : E} (hv : v ≠ 0) (c : ℝ) :
    ∀ᵐ x ∂stdGaussian E, ⟪v, x⟫ ≠ c := by
  rw [ae_iff]
  simpa only [not_ne_iff, ← Set.mem_singleton_iff, Real.volume_singleton, mul_zero,
    nonpos_iff_eq_zero] using stdGaussian_inner_mem_le hv (measurableSet_singleton c)

/-- **Reflection symmetry `t ↦ -t`.** For nonzero vectors `u`, `pairCost u (-t) = pairCost u t`. -/
private theorem pairCost_neg {u : Fin 4 → E} (hu : ∀ i, u i ≠ 0) (t : ℝ) :
    pairCost u (-t) = pairCost u t := by
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  rw [pairCost_eq_integral_maskCost, pairCost_eq_integral_maskCost,
    ← (⟨f.continuous.measurable, stdGaussian_map f⟩ :
      MeasurePreserving f (stdGaussian E) (stdGaussian E)).integral_comp
      f.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae
    ((eventually_all.mpr fun k => stdGaussian_inner_ne_const_ae (hu k) t).mono fun x hx => ?_)
  dsimp only
  rw [show (Finset.univ.filter fun k : Fin 4 => ⟪u k, f x⟫ < -t) =
      Finset.univ \ (Finset.univ.filter fun k : Fin 4 => ⟪u k, x⟫ < t) from Finset.ext fun k => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          show f x = -x from rfl, inner_neg_right, neg_lt_neg_iff, not_lt]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hx k).symm⟩, maskCost_compl]

/-! ### Finite step-jump telescoping for `0 ≤ t` -/

open Classical in
/-- Coordinates strictly below the block of equal vectors containing `i`. -/
private noncomputable def beforeBlock (u : Fin 4 → E) (i : Fin 4) (x : E) : Finset (Fin 4) :=
  Finset.univ.filter fun j => u j ≠ u i ∧ ⟪u j, x⟫ < ⟪u i, x⟫

/-- Contribution from crossing the block at `i` between thresholds `0` and `t`. -/
private noncomputable def blockJump (u : Fin 4 → E) (i : Fin 4) (t : ℝ) (x : E) : ℝ :=
  if 0 < ⟪u i, x⟫ ∧ ⟪u i, x⟫ < t then
    (maskCost (beforeBlock u i x ∪ eqBlock u i) : ℝ) - maskCost (beforeBlock u i x)
  else 0

open Classical in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem maskCost_telescope {u : Fin 4 → E} {x : E} {t : ℝ} (ht : 0 ≤ t)
    (h0 : ∀ k, ⟪u k, x⟫ ≠ 0) (hne : ∀ i j, u i ≠ u j → ⟪u i, x⟫ ≠ ⟪u j, x⟫) :
    (maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < t) : ℝ) -
        maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < 0) =
      ∑ i ∈ eqReps u, blockJump u i t x := by
  let A (c : ℝ) : Finset (Fin 4) := (eqReps u).filter fun i => 0 < ⟪u i, x⟫ ∧ ⟪u i, x⟫ < c
  suffices ∀ (n : ℕ) (c : ℝ), 0 ≤ c → (A c).card = n →
      (maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < c) : ℝ) -
        maskCost (Finset.univ.filter fun k => ⟪u k, x⟫ < 0) =
      ∑ i ∈ A c, ((maskCost (beforeBlock u i x ∪ eqBlock u i) : ℝ) -
        maskCost (beforeBlock u i x)) by
    simpa only [blockJump, ← Finset.sum_filter] using this (A t).card t ht rfl
  intro n
  induction n with
  | zero =>
    intro c hc hcard
    have hA0 := Finset.card_eq_zero.mp hcard
    rw [show (Finset.univ.filter fun k => ⟪u k, x⟫ < c) =
        Finset.univ.filter fun k => ⟪u k, x⟫ < 0 from Finset.ext fun k => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hkc => lt_of_le_of_ne (not_lt.mp fun hkpos =>
            let ⟨i, hi, hki⟩ := mem_eqReps_min u k
            Finset.notMem_empty i (hA0 ▸ Finset.mem_filter.mpr ⟨hi, hki ▸ hkpos, hki ▸ hkc⟩))
            (h0 k), (·.trans_le hc)⟩, hA0, sub_self, Finset.sum_empty]
  | succ n ih =>
    intro c _ hcard
    obtain ⟨im, himA, hmax⟩ := (A c).exists_max_image (fun i => ⟪u i, x⟫)
      (Finset.card_pos.mp (by omega))
    obtain ⟨him_rep, him_pos, him_lt⟩ := Finset.mem_filter.mp himA
    have hA_erase : A ⟪u im, x⟫ = (A c).erase im := Finset.ext fun j => by
      simp only [A, Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hj, hp, hl⟩ => ⟨fun h => (h ▸ hl).false, hj, hp, hl.trans him_lt⟩,
        fun ⟨hjne, hj, hp, hl⟩ => ⟨hj, hp, lt_of_le_of_ne (hmax j (Finset.mem_filter.mpr
          ⟨hj, hp, hl⟩)) (hne j im fun h => hjne (eq_of_mem_eqReps hj him_rep h))⟩⟩
    have hih := ih ⟪u im, x⟫ him_pos.le (by
      rw [hA_erase, Finset.card_erase_of_mem himA, hcard]
      omega)
    rw [hA_erase, show (Finset.univ.filter fun k => ⟪u k, x⟫ < ⟪u im, x⟫) = beforeBlock u im x from
      Finset.ext fun k => by
        simp only [beforeBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨fun heq => (heq ▸ h).false, h⟩, And.right⟩] at hih
    rw [← Finset.sum_erase_add _ _ himA, ← hih, show (Finset.univ.filter fun k => ⟪u k, x⟫ < c) =
      beforeBlock u im x ∪ eqBlock u im from Finset.ext fun k => by
        simp only [beforeBlock, eqBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨fun hkc => ?_, fun h => h.elim (·.2.trans him_lt) (· ▸ him_lt)⟩
        rcases lt_trichotomy ⟪u k, x⟫ ⟪u im, x⟫ with hlt | heq | hgt
        · exact .inl ⟨fun h => (h ▸ hlt).false, hlt⟩
        · exact .inr (by_contra fun h => hne k im h heq)
        · obtain ⟨j, hj, hkj⟩ := mem_eqReps_min u k
          exact absurd (hmax j (Finset.mem_filter.mpr ⟨hj, hkj ▸ him_pos.trans hgt, hkj ▸ hkc⟩))
            (not_le.mpr (hkj ▸ hgt))]
    ring

/-! ### Reflection and nonpositivity of each block jump -/

private theorem integrable_blockJump (u : Fin 4 → E) (i : Fin 4) (t : ℝ) :
    Integrable (blockJump u i t) (stdGaussian E) := by
  classical
  have hm : Measurable (beforeBlock u i) := measurable_finset_iff.mpr fun j => by
    simp only [beforeBlock, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_setOfPred.mp ((MeasurableSet.const _).inter
      (measurableSet_lt (by fun_prop : Measurable fun x : E => ⟪u j, x⟫) (by fun_prop)))
  let d := SimpleFunc.ofFinite fun T : Finset (Fin 4) =>
    (maskCost (T ∪ eqBlock u i) : ℝ) - maskCost T
  exact (((d.comp _ hm).integrable_of_isFiniteMeasure (μ := stdGaussian E)).indicator
    ((by fun_prop : Measurable fun x : E => ⟪u i, x⟫) (measurableSet_Ioo (a := (0 : ℝ)) (b := t))))
    |>.congr (ae_of_all _ fun x => by
      by_cases hx : 0 < ⟪u i, x⟫ ∧ ⟪u i, x⟫ < t <;> simp [blockJump, hx, d, SimpleFunc.ofFinite])

private theorem jump_integral_nonpos {u : Fin 4 → E} (hu : ∀ k, ‖u k‖ = 1) {t : ℝ} (i : Fin 4) :
    ∫ x, blockJump u i t x ∂stdGaussian E ≤ 0 := by
  classical
  let R := (ℝ ∙ u i).reflection
  have hcoord (x : E) : ⟪u i, R x⟫ = ⟪u i, x⟫ := by
    have hfix : R (u i) = u i :=
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
    simpa only [hfix] using R.inner_map_map (u i) x
  have hpair (x : E) : blockJump u i t x + blockJump u i t (R x) ≤ 0 := by
    simp only [blockJump, hcoord]
    split_ifs with hz
    · have hsub : Finset.univ \ (beforeBlock u i (R x) ∪ eqBlock u i) ⊆
          beforeBlock u i x := fun j hj => by
        have hj' := (Finset.mem_sdiff.mp hj).2
        simp only [Finset.mem_union, beforeBlock, eqBlock, Finset.mem_filter, Finset.mem_univ,
          true_and, hcoord, not_or] at hj'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.2, by
          nlinarith only [le_of_not_gt fun h => hj'.1 ⟨hj'.2, h⟩,
            show ⟪u j, R x⟫ = 2 * ⟪u i, x⟫ * ⟪u j, u i⟫ - ⟪u j, x⟫ by
              simp only [R, Submodule.reflection_singleton_apply, hu, RCLike.ofReal_one, one_pow,
                two_smul, inner_sub_right, inner_add_right, real_inner_smul_right]
              ring,
            mul_lt_mul_of_pos_left ((inner_lt_one_iff_real_of_norm_eq_one (hu j) (hu i)).2 hj'.2)
              hz.1]⟩
      have hle := maskCost_submodular (B := eqBlock u i) hsub (Finset.disjoint_left.mpr fun j hj
        hB => (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hB).2)
      rw [show (Finset.univ \ (beforeBlock u i (R x) ∪ eqBlock u i)) ∪ eqBlock u i =
          Finset.univ \ beforeBlock u i (R x) from Finset.ext fun j => by
            have : j ∈ beforeBlock u i (R x) → j ∉ eqBlock u i := fun h1 h2 =>
              (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
            tauto, maskCost_compl, maskCost_compl] at hle
      linarith only [hle]
    · simp
  have hmp : MeasurePreserving R (stdGaussian E) (stdGaussian E) :=
    ⟨R.continuous.measurable, stdGaussian_map R⟩
  have hsum := integral_nonpos (μ := stdGaussian E) hpair
  rw [integral_add (integrable_blockJump u i t) (show Integrable (fun x => blockJump u i t (R x)) _
        from (hmp.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mpr
          (integrable_blockJump u i t)),
    hmp.integral_comp R.toHomeomorph.measurableEmbedding] at hsum
  linarith

open Classical in
private theorem pairCost_le_zero_of_nonneg {u : Fin 4 → E} (hu : ∀ k, ‖u k‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) : pairCost u t ≤ pairCost u 0 := by
  have hae0 := eventually_all.mpr fun k : Fin 4 =>
    stdGaussian_inner_ne_const_ae (norm_ne_zero_iff.mp (hu k ▸ one_ne_zero)) 0
  have hae_ne : ∀ᵐ x ∂stdGaussian E, ∀ i j : Fin 4, u i ≠ u j → ⟪u i, x⟫ ≠ ⟪u j, x⟫ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (eq_or_ne (u i) (u j)).elim
      (fun hij => ae_of_all _ fun _ h => (h hij).elim) fun hij =>
        (stdGaussian_inner_ne_const_ae (sub_ne_zero.mpr hij) 0).mono fun _ hx _ => by
          rwa [inner_sub_left, sub_ne_zero] at hx
  rw [pairCost_eq_integral_maskCost, pairCost_eq_integral_maskCost, ← sub_nonpos,
    ← integral_sub (integrable_maskCost u t) (integrable_maskCost u 0),
    integral_congr_ae ((hae0.and hae_ne).mono fun _ ⟨h0, hne⟩ => maskCost_telescope ht h0 hne),
    integral_finsetSum _ fun i _ => integrable_blockJump u i t]
  exact Finset.sum_nonpos fun i _ => jump_integral_nonpos hu i

/-- **Zero-threshold maximality.** For any four unit vectors `u : Fin 4 → E` and any threshold
`t : ℝ`, `pairCost u t ≤ pairCost u 0`. -/
theorem pairCost_le_zero {u : Fin 4 → E} (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) :
    pairCost u t ≤ pairCost u 0 :=
  (le_total 0 t).elim (pairCost_le_zero_of_nonneg hu) fun ht =>
    (neg_neg t).symm ▸ pairCost_neg (fun i => norm_ne_zero_iff.mp (hu i ▸ one_ne_zero)) (-t) ▸
      pairCost_le_zero_of_nonneg hu (neg_nonneg.mpr ht)

end Space

end Cslib.Circuits.Frontier.Gaussian.PairBound
