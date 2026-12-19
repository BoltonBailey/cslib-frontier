/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.JuknaUpper
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.JuknaPermFlip
import CslibFrontier.Foundations.Combinatorics.Bregman
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brégman–Minc rectangle capacity envelope and Jukna's separation theorem

Proves `outDegOneHamMatrix_semantic_vs_syntactic_separation` (Jukna 1988; Krause, Meinel, and
Waack 1991; [Brégman][Bregman1973]; [Schrijver][Schrijver1978]; [Jukna, Chapter 16][Jukna2012]):
combines the smooth concave Brégman–Jensen matching bound
`card_matchings_eq_zero_or_log_le_bregmanPsi`, the exact-half permutation-rectangle envelope
`ncard_permRect_bound`, and convexity/rational certificates for `n ≥ 36` to yield both the explicit
`2 ^ (n / 2)` (`n ≥ 36`) and asymptotic
`2 ^ ((Real.binEntropy (1 - 1 / √2) / Real.log 2 - ε) * n)` syntactic read-once `NBP` wire lower
bounds against `outDegOneHam_upper_bound`.

## References

* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [A. Schrijver, *A short proof of Minc's conjecture*][Schrijver1978]
-/

public section

open scoped BigOperators

namespace Cslib.BranchingPrograms

open Finset JuknaInternal

/-! ### Smooth Brégman–Jensen matching envelope and permutation-rectangle bound -/

section BregmanEnvelope

private noncomputable def bregmanPsi (x : ℝ) : ℝ :=
  Real.log x - 1 + (1 / 2 * Real.log x + 1) / x

private theorem log_factorial_eq_stirling {d : ℕ} (hd : 1 ≤ d) :
    Real.log (d.factorial : ℝ) =
      ((d : ℝ) + 1 / 2) * Real.log d - d + Real.log (Stirling.stirlingSeq d) +
        1 / 2 * Real.log 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  real_log [Stirling.log_stirlingSeq_formula d]

private theorem log_stirlingSeq_anti {k d : ℕ} (hk : 1 ≤ k) (hd : k ≤ d) :
    Real.log (Stirling.stirlingSeq d) ≤ Real.log (Stirling.stirlingSeq k) := by
  simpa only [Function.comp_apply, Nat.succ_eq_add_one, show d - 1 + 1 = d by omega,
    show k - 1 + 1 = k by omega] using
    Stirling.log_stirlingSeq'_antitone (by omega : k - 1 ≤ d - 1)

private theorem log_factorial_div_le_bregmanPsi {d : ℕ} (hd : 1 ≤ d) :
    Real.log (d.factorial : ℝ) / (d : ℝ) ≤ bregmanPsi d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs1 : Real.log (Stirling.stirlingSeq 1) = 1 - 1 / 2 * Real.log 2 := by
    rw [Stirling.stirlingSeq_one]
    real_log
  rw [div_le_iff₀ hd_pos, show bregmanPsi d * d = ((d : ℝ) + 1 / 2) * Real.log d - d + 1 by
    unfold bregmanPsi
    field_simp [hd_pos.ne']
    ring]
  linarith [log_factorial_eq_stirling hd, log_stirlingSeq_anti le_rfl hd]

private theorem hasDerivAt_bregmanPsi {x : ℝ} (hx : 0 < x) :
    HasDerivAt bregmanPsi ((2 * x - 1 - Real.log x) / (2 * x ^ 2)) x := by
  refine (((Real.hasDerivAt_log hx.ne').sub_const 1).add
    ((((Real.hasDerivAt_log hx.ne').const_mul (1 / 2)).add_const 1).div (hasDerivAt_id x)
      hx.ne')).congr_deriv ?_
  dsimp only [id]
  field_simp [hx.ne']
  ring

private theorem continuousOn_bregmanPsi : ContinuousOn bregmanPsi (Set.Ici (1 : ℝ)) :=
  fun _ hx => (hasDerivAt_bregmanPsi (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt

private theorem monotoneOn_bregmanPsi : MonotoneOn bregmanPsi (Set.Ici (1 : ℝ)) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) continuousOn_bregmanPsi
    (f' := fun x => (2 * x - 1 - Real.log x) / (2 * x ^ 2))
    (fun _ hx => by
      rw [interior_Ici] at hx
      exact (hasDerivAt_bregmanPsi (lt_trans one_pos hx)).hasDerivWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans one_pos hx
      exact div_nonneg (by linarith [Real.log_le_sub_one_of_pos hx_pos]) (by positivity))

private theorem concaveOn_bregmanPsi : ConcaveOn ℝ (Set.Ici (1 : ℝ)) bregmanPsi := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 1) continuousOn_bregmanPsi
    (f' := fun x => (2 * x - 1 - Real.log x) / (2 * x ^ 2))
    (f'' := fun x => (Real.log x - x + 1 / 2) / x ^ 3)
    (fun _ hx => by
      rw [interior_Ici] at hx
      exact (hasDerivAt_bregmanPsi (lt_trans one_pos hx)).hasDerivWithinAt)
    (fun x hx => ?_)
    (fun x hx => by
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans one_pos hx
      exact div_nonpos_of_nonpos_of_nonneg
        (by linarith [Real.log_le_sub_one_of_pos hx_pos]) (by positivity))
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := lt_trans one_pos hx
  have hnum : HasDerivAt (fun t : ℝ => 2 * t - 1 - Real.log t) (2 - x⁻¹) x :=
    ((((hasDerivAt_id x).const_mul 2).sub_const 1).sub
      (Real.hasDerivAt_log hx_pos.ne')).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * x) x :=
    ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by ring)
  refine ((hnum.div hden (by positivity)).congr_deriv ?_).hasDerivWithinAt
  field_simp [hx_pos.ne']
  ring

private theorem card_matchings_eq_zero_or_log_le_bregmanPsi {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Rel : α → β → Prop) [DecidableRel Rel]
    {m : ℕ} (hm_card : Fintype.card α = m) (hm_pos : 1 ≤ m)
    {E : ℝ} (hsum_le : (∑ a : α, (#{b : β | Rel a b} : ℝ)) ≤ E) :
    #{e : α ≃ β | ∀ a, Rel a (e a)} = 0 ∨
      Real.log (#{e : α ≃ β | ∀ a, Rel a (e a)} : ℝ) ≤ (m : ℝ) * bregmanPsi (E / m) := by
  rcases Nat.eq_zero_or_pos #{e : α ≃ β | ∀ a, Rel a (e a)} with h0 | hpos
  · exact Or.inl h0
  right
  obtain ⟨e₀, he₀⟩ := card_pos.mp hpos
  have hd1 (a : α) : 1 ≤ #{b : β | Rel a b} :=
    card_pos.mpr ⟨e₀ a, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he₀).2 a⟩⟩
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set avg : ℝ := (∑ a : α, (#{b : β | Rel a b} : ℝ)) / m
  have havg1 : 1 ≤ avg := (one_le_div hm_r).mpr <|
    (by simp [hm_card] : (m : ℝ) = ∑ _a : α, (1 : ℝ)).trans_le <|
      sum_le_sum fun a _ => by exact_mod_cast hd1 a
  have havg_le : avg ≤ E / m := div_le_div_of_nonneg_right hsum_le hm_r.le
  have hjensen := concaveOn_bregmanPsi.le_map_sum (t := univ)
    (w := fun _ : α => 1 / (m : ℝ)) (p := fun a : α => (#{b : β | Rel a b} : ℝ))
    (fun _ _ => by positivity) (by simp [hm_card, hm_r.ne'])
    (fun a _ => Set.mem_Ici.mpr (by exact_mod_cast hd1 a))
  simp only [smul_eq_mul] at hjensen
  rw [← mul_sum, ← mul_sum, one_div_mul_eq_div, one_div_mul_eq_div] at hjensen
  calc Real.log (#{e : α ≃ β | ∀ a, Rel a (e a)} : ℝ)
      ≤ ∑ a : α, Real.log (#{b : β | Rel a b} : ℕ).factorial / (#{b : β | Rel a b} : ℝ) :=
          Equiv.log_card_filter_forall_rel_le_sum Rel
    _ ≤ ∑ a : α, bregmanPsi (#{b : β | Rel a b} : ℝ) :=
          sum_le_sum fun a _ => log_factorial_div_le_bregmanPsi (hd1 a)
    _ ≤ (m : ℝ) * bregmanPsi avg := (div_le_iff₀' hm_r).mp hjensen
    _ ≤ (m : ℝ) * bregmanPsi (E / m) := mul_le_mul_of_nonneg_left
          (monotoneOn_bregmanPsi havg1 (havg1.trans havg_le) havg_le) hm_r.le

private def juknaCellEmb (n : ℕ) : Fin n × Fin n ↪ Fin (n * n) where
  toFun p := juknaCell p.1.val p.2.val p.1.isLt p.2.isLt
  inj' p₁ p₂ h := Prod.ext (Fin.ext (by grind)) (Fin.ext (by grind))

private def activeRows {n : ℕ} (π₀ : Equiv.Perm (Fin n)) (S : Finset (Fin (n * n))) :
    Finset (Fin n) :=
  univ.filter fun i => juknaCellEmb n (i, π₀ i) ∈ S

private def PermRectLogBound (n rcard : ℕ) : Prop :=
  ∃ k : ℕ, 2 * k ≤ n ∧
    ((2 * (n - k) ^ 2 ≤ n ^ 2 + 1 ∧ rcard ≤ k.factorial * (n - k).factorial) ∨
     (n ^ 2 + 1 < 2 * (n - k) ^ 2 ∧
       Real.log (rcard : ℝ) ≤
         Real.log (k.factorial : ℝ) +
           ((n - k : ℕ) : ℝ) * bregmanPsi (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ)))))

private theorem permRect_slice_perm_props {n : ℕ} {R' : Set (Fin (n * n) → Bool)}
    (hsub : R' ⊆ Set.range (permMatrixOf (n := n)))
    {π₀ : Equiv.Perm (Fin n)} {x₀ : Fin (n * n) → Bool} (hx₀_eq : permMatrixOf π₀ = x₀)
    (S : Finset (Fin (n * n))) {u : Fin (n * n) → Bool} (hu : u ∈ coordSlice x₀ R' S) :
    ∃ σ : Equiv.Perm (Fin n), u = permMatrixOf σ ∧
      (∀ i ∉ activeRows π₀ S, σ i = π₀ i) ∧
      (∀ i ∈ activeRows π₀ S, juknaCellEmb n (i, σ i) ∈ S) := by
  classical
  obtain ⟨hu_out, huR⟩ := (mem_filter.mp hu).2
  obtain ⟨σ, rfl⟩ := hsub huR
  have heq (i j : Fin n) (hnotS : juknaCellEmb n (i, j) ∉ S) :
      decide (σ i = j) = decide (π₀ i = j) := by
    have h1 : permMatrixOf σ (juknaCell i.val j.val i.isLt j.isLt) =
        permMatrixOf π₀ (juknaCell i.val j.val i.isLt j.isLt) :=
      (hu_out _ hnotS).trans (congrFun hx₀_eq.symm _)
    rwa [permMatrixOf_cell, permMatrixOf_cell] at h1
  refine ⟨σ, rfl, fun i hi_not => ?_, fun i hi_in => ?_⟩
  · simpa using heq i (π₀ i) fun h => hi_not (mem_filter.mpr ⟨mem_univ i, h⟩)
  · by_contra hnotS
    have hπσ : π₀ i = σ i := by simpa using (heq i (σ i) hnotS).symm
    exact hnotS (hπσ ▸ (mem_filter.mp hi_in).2)

private theorem permRect_slice_matching_bound {n : ℕ} {R' : Set (Fin (n * n) → Bool)}
    (hsub : R' ⊆ Set.range (permMatrixOf (n := n)))
    {π₀ : Equiv.Perm (Fin n)} {x₀ : Fin (n * n) → Bool} (hx₀_eq : permMatrixOf π₀ = x₀)
    (S : Finset (Fin (n * n))) :
    let RS := activeRows π₀ S
    let CS := RS.image π₀
    let RelS : ↥RS → ↥CS → Prop := fun a b => juknaCellEmb n (a.val, b.val) ∈ S
    (coordSlice x₀ R' S).card ≤ #{e : ↥RS ≃ ↥CS | ∀ a, RelS a (e a)} ∧
    (∑ a : ↥RS, (#{b : ↥CS | RelS a b} : ℝ)) ≤ S.card := by
  classical
  intro RS CS RelS
  choose σOf hσ_eq hσ_out hσ_in using
    fun u (hu : u ∈ coordSlice x₀ R' S) => permRect_slice_perm_props hsub hx₀_eq S hu
  have hmaps_CS (u : ↥(coordSlice x₀ R' S)) (a : ↥RS) : σOf u.val u.property a.val ∈ CS := by
    obtain ⟨j, hj_eq⟩ := π₀.surjective (σOf u.val u.property a.val)
    by_cases hjRS : j ∈ RS
    · exact mem_image.mpr ⟨j, hjRS, hj_eq⟩
    · exact absurd
        ((σOf u.val u.property).injective
          ((hσ_out u.val u.property j hjRS).trans hj_eq) ▸ a.property)
        hjRS
  let toEquiv (u : ↥(coordSlice x₀ R' S)) : ↥RS ≃ ↥CS :=
    Equiv.ofBijective (fun a => ⟨σOf u.val u.property a.val, hmaps_CS u a⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => Subtype.ext ((σOf u.val u.property).injective (congrArg Subtype.val h)),
         by simp only [Fintype.card_coe, CS, card_image_of_injective _ π₀.injective]⟩)
  refine ⟨?_, ?_⟩
  · rw [← Fintype.card_coe]
    have hinj : Function.Injective (fun u : ↥(coordSlice x₀ R' S) =>
        (⟨toEquiv u, mem_filter.mpr ⟨mem_univ _,
          fun a => hσ_in u.val u.property a.val a.property⟩⟩ :
          ↥({e : ↥RS ≃ ↥CS | ∀ a, RelS a (e a)} : Finset _))) := fun u₁ u₂ heq => by
      have hfeq : toEquiv u₁ = toEquiv u₂ := congrArg Subtype.val heq
      have hσ : σOf u₁.val u₁.property = σOf u₂.val u₂.property := Equiv.ext fun i => by
        by_cases hi : i ∈ RS
        · exact congrArg Subtype.val (Equiv.congr_fun hfeq ⟨i, hi⟩)
        · exact (hσ_out u₁.val u₁.property i hi).trans (hσ_out u₂.val u₂.property i hi).symm
      exact Subtype.ext ((hσ_eq u₁.val u₁.property).trans (hσ ▸ (hσ_eq u₂.val u₂.property).symm))
    exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe _)
  · norm_cast
    have hsum_prod : ∑ a : ↥RS, #{b : ↥CS | RelS a b} =
        ((RS ×ˢ CS).filter fun p => juknaCellEmb n p ∈ S).card := by
      rw [card_filter, sum_product, ← sum_coe_sort RS]
      refine sum_congr rfl fun a _ => ?_
      rw [card_filter, ← sum_coe_sort CS]
    rw [hsum_prod, ← card_map (juknaCellEmb n)]
    refine card_le_card fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hp).2

private theorem card_equiv_image_perm {n : ℕ} (π₀ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) :
    (univ : Finset (↥R ≃ ↥(R.image π₀))).card = R.card.factorial := by
  have eqv : ↥R ≃ ↥(R.image π₀) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe, Fintype.card_coe, card_image_of_injective _ π₀.injective])
  rw [card_univ, Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥R) eqv.symm),
    Fintype.card_perm, Fintype.card_coe]

private theorem permRect_of_slice_pair {n : ℕ} {R' : Set (Fin (n * n) → Bool)}
    (hR_ne : R'.Nonempty) (hsub : R' ⊆ Set.range (permMatrixOf (n := n)))
    {π₀ : Equiv.Perm (Fin n)} {x₀ : Fin (n * n) → Bool} (hx₀_eq : permMatrixOf π₀ = x₀)
    (S₁ S₂ : Finset (Fin (n * n)))
    (hprod : R'.ncard ≤ (coordSlice x₀ R' S₁).card * (coordSlice x₀ R' S₂).card)
    (hk2 : 2 * (activeRows π₀ S₁).card ≤ n)
    (hm_eq : (activeRows π₀ S₂).card = n - (activeRows π₀ S₁).card)
    (hS₂_le : (S₂.card : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) / 2) :
    PermRectLogBound n R'.ncard := by
  classical
  set k := (activeRows π₀ S₁).card
  obtain ⟨hU₁_m, _⟩ := permRect_slice_matching_bound hsub hx₀_eq S₁
  obtain ⟨hU₂_m, hdeg₂⟩ := permRect_slice_matching_bound hsub hx₀_eq S₂
  have hU₁_fact : (coordSlice x₀ R' S₁).card ≤ k.factorial :=
    hU₁_m.trans ((card_le_univ _).trans_eq (card_equiv_image_perm π₀ _))
  refine ⟨k, hk2, ?_⟩
  by_cases hsubcase : 2 * (n - k) ^ 2 ≤ n ^ 2 + 1
  · exact Or.inl ⟨hsubcase, hprod.trans (Nat.mul_le_mul hU₁_fact
      (hU₂_m.trans ((card_le_univ _).trans_eq (hm_eq ▸ card_equiv_image_perm π₀ _))))⟩
  · push Not at hsubcase
    have hm_pos : 1 ≤ n - k := Nat.pos_of_ne_zero fun h => by
      rw [h] at hsubcase
      norm_num at hsubcase
    have hR_pos : 0 < R'.ncard := (Set.ncard_pos (Set.toFinite R')).mpr hR_ne
    set M := #{e : ↥(activeRows π₀ S₂) ≃ ↥((activeRows π₀ S₂).image π₀) |
      ∀ a, juknaCellEmb n (a.val, (e a).val) ∈ S₂}
    have hM_ne : M ≠ 0 := fun hM0 => by
      have hU₂0 : (coordSlice x₀ R' S₂).card = 0 := Nat.eq_zero_of_le_zero (hM0 ▸ hU₂_m)
      rw [hU₂0, mul_zero] at hprod
      exact hR_pos.ne' (Nat.eq_zero_of_le_zero hprod)
    have hlog_m := (card_matchings_eq_zero_or_log_le_bregmanPsi
      (fun (a : ↥(activeRows π₀ S₂)) (b : ↥((activeRows π₀ S₂).image π₀)) =>
        juknaCellEmb n (a.val, b.val) ∈ S₂)
      (by rw [Fintype.card_coe, hm_eq]) hm_pos (hdeg₂.trans hS₂_le)).resolve_left hM_ne
    rw [show (((n ^ 2 + 1 : ℕ) : ℝ) / 2) / ((n - k : ℕ) : ℝ) =
      ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ)) by ring] at hlog_m
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
    have hprod_r : (R'.ncard : ℝ) ≤ (k.factorial : ℝ) * (M : ℝ) := by
      exact_mod_cast hprod.trans (Nat.mul_le_mul hU₁_fact hU₂_m)
    refine Or.inr ⟨hsubcase, ?_⟩
    real_log [hprod_r, hlog_m]

private theorem ncard_permRect_bound {n : ℕ} (A : Finset (Fin (n * n)))
    (hA_card : A.card = n * n / 2) {R' : Set (Fin (n * n) → Bool)}
    (hrect : IsCoordRect A R') (hsub : R' ⊆ Set.range (permMatrixOf (n := n))) :
    R'.ncard = 0 ∨ PermRectLogBound n R'.ncard := by
  classical
  rcases R'.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀R⟩
  · exact Or.inl (Set.ncard_empty _)
  right
  obtain ⟨π₀, hx₀_eq⟩ := hsub hx₀R
  have hR_le_prod := ncard_coordRect_le_slice_prod A hrect hx₀R
  have hA_le_n : (activeRows π₀ A).card ≤ n := by finset_card [activeRows π₀ A]
  have hcompl_card : (activeRows π₀ Aᶜ).card = n - (activeRows π₀ A).card := by
    have hcompl_R : activeRows π₀ Aᶜ = (activeRows π₀ A)ᶜ := by
      ext i
      simp [activeRows]
    rw [hcompl_R]
    finset_card [activeRows π₀ A]
  have hA_le : (A.card : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) / 2 := by
    have h2 : 2 * A.card ≤ n ^ 2 + 1 := by
      rw [hA_card, sq]
      omega
    cast_linarith [h2]
  have hAc_le : ((Aᶜ : Finset (Fin (n * n))).card : ℝ) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) / 2 := by
    have h2 : 2 * (Aᶜ : Finset (Fin (n * n))).card ≤ n * n + 1 := by finset_card [A]
    have h2' : 2 * (Aᶜ : Finset (Fin (n * n))).card ≤ n ^ 2 + 1 := by simpa only [sq] using h2
    cast_linarith [h2']
  by_cases hkA : 2 * (activeRows π₀ A).card ≤ n
  · exact permRect_of_slice_pair ⟨x₀, hx₀R⟩ hsub hx₀_eq A Aᶜ hR_le_prod hkA hcompl_card hAc_le
  · exact permRect_of_slice_pair ⟨x₀, hx₀R⟩ hsub hx₀_eq Aᶜ A
      (hR_le_prod.trans_eq (Nat.mul_comm _ _)) (by omega) (by omega) hA_le

end BregmanEnvelope

/-! ### Convexity on `[0, 1 / 2]`, rational certificates, and finite/asymptotic wire lower bounds -/

section BregmanCertificatesAndBounds

private noncomputable def juknaRatio (n : ℕ) : ℝ :=
  ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2)

private noncomputable def juknaAlpha (n : ℕ) : ℝ :=
  1 - Real.sqrt (juknaRatio n)

private noncomputable def juknaBErr (n : ℕ) : ℝ :=
  Real.log n - 11 / 32 + 2

private noncomputable def juknaKErr (n : ℕ) : ℝ :=
  1 / 2 * Real.log n - 3 / 5 + 19 / 20

private noncomputable def juknaUb2a (n : ℕ) : ℝ :=
  -(n : ℝ) * Real.binEntropy (juknaAlpha n) + Real.log (n / 2 : ℝ) + 15 / 8

private noncomputable def juknaF0 (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (juknaRatio n) + juknaBErr n

private noncomputable def juknaFan (n : ℕ) : ℝ :=
  -(n : ℝ) * Real.binEntropy (juknaAlpha n) + juknaRatio n * juknaBErr n

private noncomputable def juknaUb2b (n : ℕ) : ℝ :=
  max (juknaF0 n) (juknaFan n) + juknaKErr n

private noncomputable def juknaGapLower (n : ℕ) : ℝ :=
  (-3 / 2 * Real.log n + (1 / 2 * Real.log (2 * Real.pi) - 1 / 2380)) -
    max (juknaUb2a n) (juknaUb2b n)

private theorem convex_endpoint_max {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hconv : ConvexOn ℝ (Set.Icc 0 b) f) {x : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    f x ≤ max (f 0) (f b) := by
  let t : ℝ := x / b
  have ht0 : 0 ≤ t := div_nonneg hx0 hb.le
  have ht1 : t ≤ 1 := (div_le_one hb).mpr hxb
  have hle := hconv.2 (Set.left_mem_Icc.mpr hb.le) (Set.right_mem_Icc.mpr hb.le)
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, t, div_mul_cancel₀ x hb.ne'] at hle
  nlinarith [le_max_left (f 0) (f b), le_max_right (f 0) (f b)]

private theorem cert_log_lt_div {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q) (hp : 0 < p)
    (hnum : x ^ q < (271828 / 100000 : ℝ) ^ p) : Real.log x < (p : ℝ) / q := by
  have hpow : x ^ q < (Real.exp 1) ^ p :=
    hnum.trans (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) hp.ne')
  real_log [hpow]

private theorem cert_log_div_lt_neg_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p q : ℕ}
    (hq : 0 < q) (hp : 0 < p) (hnum : (2719 / 1000 : ℝ) ^ p < (b / a) ^ q) :
    Real.log (a / b) < -(p : ℝ) / q := by
  have hpow : (Real.exp 1) ^ p < (b / a) ^ q :=
    (pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le hp.ne').trans hnum
  real_log [hpow]

private theorem cert_half_log_two_pi : (11 / 12 : ℝ) < 1 / 2 * Real.log (2 * Real.pi) := by
  have hpow : (Real.exp 1) ^ 11 < (2 * Real.pi) ^ 6 :=
    ((pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le
      (by decide)).trans (by norm_num : (2719 / 1000 : ℝ) ^ 11 < (6283 / 1000 : ℝ) ^ 6)).trans
      (pow_lt_pow_left₀ (by linarith [Real.pi_gt_d4]) (by norm_num) (by decide))
  real_log [hpow]

private theorem cert_log_two_bounds : (11 / 16 : ℝ) < Real.log 2 ∧ Real.log 2 < 52 / 75 := by
  refine ⟨?_, ?_⟩
  · have h := cert_log_div_lt_neg_div (a := 1) (b := 2) (p := 11) (q := 16)
      (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    real_log [h]
  · simpa using cert_log_lt_div (x := 2) (p := 52) (q := 75)
      (by norm_num) (by decide) (by decide) (by norm_num)

private theorem cert_binEntropy_19_65_gt : (157 / 260 : ℝ) < Real.binEntropy (19 / 65) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    show (1 : ℝ) - 19 / 65 = 46 / 65 by norm_num]
  have hpow : (Real.exp 1) ^ 157 < ((65 : ℝ) ^ 65 / ((19 : ℝ) ^ 19 * (46 : ℝ) ^ 46)) ^ 4 :=
    (pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 27183 / 10000)
      (Real.exp_pos 1).le (by decide)).trans (by norm_num)
  real_log [hpow]

private theorem cert_stirling_ub_of_base {k m ePow kPow : ℕ} {c : ℝ}
    (hk : 1 ≤ k) (hm : 0 < m) (hePow : 0 < ePow)
    (heq : (m : ℝ) * (k : ℝ) - (m : ℝ) * c = ePow)
    (hpowEq : (m : ℝ) * ((k : ℝ) + 1 / 2) = kPow)
    (hnum : (k.factorial : ℝ) ^ m * (2719 / 1000 : ℝ) ^ ePow < (k : ℝ) ^ kPow)
    {d : ℕ} (hd : k ≤ d) :
    Real.log (d.factorial : ℝ) ≤ ((d : ℝ) + 1 / 2) * Real.log d - d + c := by
  have hpow : (k.factorial : ℝ) ^ m * (Real.exp 1) ^ ePow < (k : ℝ) ^ kPow :=
    (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le hePow.ne')
      (by positivity)).trans hnum
  have hlog : (m : ℝ) * Real.log (k.factorial : ℝ) + (ePow : ℝ) < (kPow : ℝ) * Real.log k := by
    real_log [hpow]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [← heq, ← hpowEq] at hlog
  have hbase : Real.log (k.factorial : ℝ) - ((k : ℝ) + 1 / 2) * Real.log k + k < c := by
    nlinarith only [hlog, hm_pos]
  linarith [log_stirlingSeq_anti hk hd, log_factorial_eq_stirling (by omega : 1 ≤ d),
    log_factorial_eq_stirling hk]

private theorem juknaBErr_nonneg {n : ℕ} (hn : 36 ≤ n) : 0 ≤ juknaBErr n := by
  unfold juknaBErr
  linarith [Real.log_le_log (by norm_num) (by cast_linarith [hn] : (2 : ℝ) ≤ n),
    cert_log_two_bounds.1]

private theorem km_sub_div {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum := Nat.add_sub_of_le hk
  field_simp [hn_pos.ne']
  cast_linarith [hsum]

private theorem juknaRatio_alpha_bounds {n : ℕ} (hn : 36 ≤ n) :
    1 / 2 < juknaRatio n ∧ juknaRatio n ≤ 1297 / 2592 ∧
      Real.sqrt (juknaRatio n) ≤ 46 / 65 ∧
      19 / 65 ≤ juknaAlpha n ∧ juknaAlpha n < 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hr_gt : 1 / 2 < juknaRatio n := by
    unfold juknaRatio
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    cast_nlinarith only [hn]
  have hr_le : juknaRatio n ≤ 1297 / 2592 := by
    unfold juknaRatio
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_nlinarith only [hn]
  have hsqrt_le : Real.sqrt (juknaRatio n) ≤ 46 / 65 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsqrt_gt : 1 / 2 < Real.sqrt (juknaRatio n) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold juknaAlpha
  exact ⟨hr_gt, hr_le, hsqrt_le, by linarith, by linarith⟩

private theorem log_factorial_sub_two_lb {n : ℕ} (hn : 36 ≤ n) :
    (n : ℝ) * Real.log n - n +
      (-3 / 2 * Real.log n + (1 / 2 * Real.log (2 * Real.pi) - 1 / 2380)) ≤
      Real.log ((n - 2).factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by cast_linarith [hn]
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by cast_linarith [hn]
  have hcast_n2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hst := hcast_n2 ▸ Stirling.le_log_factorial_stirling (n := n - 2) (by omega)
  have hlog_step {a : ℝ} (ha : 0 < a) (ha1 : 0 < a - 1) : Real.log (a / (a - 1)) ≤ 1 / (a - 1) :=
    (Real.log_le_sub_one_of_pos (div_pos ha ha1)).trans_eq (by
      field_simp [ha1.ne']
      ring)
  have hlog_diff : Real.log n - Real.log ((n : ℝ) - 2) ≤
      1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 2) := by
    real_log [hlog_step hn_pos hn1_pos,
      show Real.log (((n : ℝ) - 1) / ((n : ℝ) - 2)) ≤ 1 / ((n : ℝ) - 2) by
        simpa only [sub_sub, show (1 : ℝ) + 1 = 2 by norm_num] using
          hlog_step hn1_pos (by linarith only [hn2_pos])]
  have hrem : ((n : ℝ) - 3 / 2) * (1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 2)) ≤ 2 + 1 / 2380 := by
    rw [show ((n : ℝ) - 3 / 2) * (1 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 2)) =
        2 + 1 / (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) by
      field_simp [hn1_pos.ne', hn2_pos.ne']
      ring]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2380)
      (by cast_nlinarith only [hn] : (2380 : ℝ) ≤ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2))]
  linarith [(mul_le_mul_of_nonneg_left hlog_diff (by cast_linarith [hn])).trans hrem]

private theorem permRect_subcase_2a {n k rcard : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n)
    (hsub2a : 2 * (n - k) ^ 2 ≤ n ^ 2 + 1) (hne : 0 < rcard)
    (hR_fact : rcard ≤ k.factorial * (n - k).factorial) :
    Real.log (rcard : ℝ) ≤ (n : ℝ) * Real.log n - n + juknaUb2a n := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  obtain ⟨_, _, _, hαn_lo, hαn_hi⟩ := juknaRatio_alpha_bounds hn
  set m := n - k
  have hsum_km : (k : ℝ) + m = n := by exact_mod_cast Nat.add_sub_of_le (by omega)
  let α : ℝ := (k : ℝ) / n
  have h1_sub_α : 1 - α = (m : ℝ) / n := km_sub_div (by omega) (by omega)
  have hα_le_half : α ≤ 1 / 2 :=
    (div_le_div_iff₀ hn_pos (by norm_num)).mpr (by cast_linarith [hk2])
  have hk_ge_10 : 10 ≤ k := by
    by_contra hlt10
    have h2 : 2 * (n - 9) ^ 2 ≤ n ^ 2 + 1 :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)).trans hsub2a
    zify [show 9 ≤ n by omega] at h2
    have hn_z : (36 : ℤ) ≤ n := by omega
    nlinarith only [h2, hn_z]
  have hα_ge_αn : juknaAlpha n ≤ α := by
    have hsq : (1 - α) ^ 2 ≤ juknaRatio n := by
      rw [h1_sub_α, div_pow, juknaRatio, div_le_div_iff₀ (by positivity) (by positivity)]
      cast_nlinarith only [hsub2a]
    have := Real.le_sqrt_of_sq_le hsq
    unfold juknaAlpha
    linarith
  have hH_mono : Real.binEntropy (juknaAlpha n) ≤ Real.binEntropy α :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hα_ge_αn
  have hst10 : ∀ {d : ℕ}, 10 ≤ d →
      Real.log (d.factorial : ℝ) ≤ ((d : ℝ) + 1 / 2) * Real.log d - d + 15 / 16 := fun hd =>
    cert_stirling_ub_of_base (k := 10) (m := 16) (ePow := 145) (kPow := 168) (c := 15 / 16)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by
        rw [show ((10 : ℕ).factorial : ℝ) = 3628800 by norm_num]
        norm_num) hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hhalf_logs : 1 / 2 * Real.log k + 1 / 2 * Real.log m ≤ Real.log (n / 2 : ℝ) := by
    have hprod : (k : ℝ) * m ≤ (n / 2 : ℝ) ^ 2 := by
      nlinarith only [hsum_km, sq_nonneg ((k : ℝ) - m)]
    real_log [hprod]
  have hmain_ent : (k : ℝ) * Real.log k + (m : ℝ) * Real.log m =
      (n : ℝ) * Real.log n - (n : ℝ) * Real.binEntropy α := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      Real.log_div hk_pos.ne' hn_pos.ne', h1_sub_α, Real.log_div hm_pos.ne' hn_pos.ne']
    dsimp only [α]
    field_simp [hn_pos.ne']
    rw [← hsum_km]
    ring
  have hlog_R : Real.log (rcard : ℝ) ≤
      Real.log (k.factorial : ℝ) + Real.log (m.factorial : ℝ) := by
    real_log [show (rcard : ℝ) ≤ (k.factorial : ℝ) * (m.factorial : ℝ) by exact_mod_cast hR_fact]
  unfold juknaUb2a
  linarith [hst10 hk_ge_10, hst10 (by omega : 10 ≤ m), mul_le_mul_of_nonneg_left hH_mono hn_pos.le]

private theorem permRect_subcase_2b_convex {n : ℕ} (hn : 36 ≤ n) {α : ℝ}
    (hα_nonneg : 0 ≤ α) (hα_le_αn : α ≤ juknaAlpha n) :
    (n : ℝ) * (-Real.negMulLog α + Real.negMulLog (1 - α) + (1 - α) * Real.log (juknaRatio n)) +
      juknaBErr n * (1 - α) ^ 2 ≤ max (juknaF0 n) (juknaFan n) := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  obtain ⟨hr_gt, _, _, hαn_lo, hαn_hi⟩ := juknaRatio_alpha_bounds hn
  have h1_sub_αn_sq : (1 - juknaAlpha n) ^ 2 = juknaRatio n := by
    unfold juknaAlpha
    simpa only [sub_sub_cancel] using Real.sq_sqrt (by linarith)
  let g : ℝ → ℝ := fun t =>
    (n : ℝ) * (-Real.negMulLog t + Real.negMulLog (1 - t) + (1 - t) * Real.log (juknaRatio n)) +
      juknaBErr n * (1 - t) ^ 2
  have hg_conv : ConvexOn ℝ (Set.Icc 0 (juknaAlpha n)) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (by fun_prop)
      (f' := fun t => (n : ℝ) * (Real.log t + Real.log (1 - t) + 2 - Real.log (juknaRatio n)) -
        2 * juknaBErr n * (1 - t))
      (f'' := fun t => (n : ℝ) * (t⁻¹ - (1 - t)⁻¹) + 2 * juknaBErr n)
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      obtain ⟨h0, h1⟩ := ht
      have hsub := (hasDerivAt_id t).const_sub 1
      have h1t : 1 - t ≠ 0 := by linarith
      exact ((((((Real.hasDerivAt_negMulLog h0.ne').neg.add
        ((Real.hasDerivAt_negMulLog h1t).comp t hsub)).add
        (hsub.mul_const _)).const_mul (n : ℝ)).add
        (((hasDerivAt_pow 2 (1 - t)).comp t hsub).const_mul (juknaBErr n))).congr_deriv
        (by ring)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨h0, h1⟩ := ht
      have h1t : 1 - t ≠ 0 := by linarith
      exact (((((Real.hasDerivAt_log h0.ne').add
        ((Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_sub 1))).add_const 2
        |>.sub_const (Real.log (juknaRatio n))).const_mul (n : ℝ)).sub
        (((hasDerivAt_id t).const_sub 1).const_mul (2 * juknaBErr n)) |>.congr_deriv
        (by ring)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨h0, h1⟩ := ht
      have hinv : (1 - t)⁻¹ ≤ t⁻¹ := (inv_le_inv₀ (by linarith) h0).mpr (by linarith)
      nlinarith [juknaBErr_nonneg hn]
  have hg_le := convex_endpoint_max (by linarith) hg_conv hα_nonneg hα_le_αn
  have hg0 : g 0 = juknaF0 n := by simp [g, juknaF0, Real.negMulLog]
  have hgan : g (juknaAlpha n) = juknaFan n := by
    have hlog_rn : Real.log (juknaRatio n) = 2 * Real.log (1 - juknaAlpha n) := by
      rw [← h1_sub_αn_sq, Real.log_pow]
      norm_num
    dsimp only [g]
    unfold juknaFan
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      hlog_rn, h1_sub_αn_sq]
    ring
  rwa [hg0, hgan] at hg_le

private theorem permRect_subcase_2b_k_fac_ub {n k : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n)
    (hsub2b : n ^ 2 + 1 < 2 * (n - k) ^ 2) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log k - k + juknaKErr n := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  set m := n - k
  have hsum_km : (k : ℝ) + m = n := by exact_mod_cast Nat.add_sub_of_le (by omega)
  have hk_le_310 : (k : ℝ) ≤ (3 / 10 : ℝ) * n := by
    by_contra hgt
    have hm_lt : (m : ℝ) < (7 / 10 : ℝ) * n := by linarith
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    cast_nlinarith only [hsub2b, hm_lt, hm_nn]
  have hkErr_ge : (39 / 20 : ℝ) < juknaKErr n := by
    unfold juknaKErr
    have h32 : (2 : ℝ) ^ 5 ≤ n := by
      norm_num
      cast_linarith [hn]
    real_log [cert_log_two_bounds.1, h32]
  rcases k with _ | _ | _ | k'
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero, zero_mul, sub_zero]
    linarith
  · norm_num
    linarith
  · change Real.log ((2 : ℕ).factorial : ℝ) ≤ (2 : ℝ) * Real.log 2 - 2 + juknaKErr n
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
    linarith [cert_log_two_bounds.1, hkErr_ge]
  · have hub3 := cert_stirling_ub_of_base (k := 3) (m := 20) (ePow := 41) (kPow := 70)
      (c := 19 / 20) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by
        rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]
        norm_num) (by omega : 3 ≤ k' + 3)
    have hlog310 : Real.log (3 / 10 : ℝ) < -6 / 5 := by
      simpa using cert_log_div_lt_neg_div (a := 3) (b := 10) (p := 6) (q := 5)
        (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    have hk_pos : (0 : ℝ) < (k' + 3 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog_k_le : Real.log (k' + 3 : ℕ) ≤ Real.log n - 6 / 5 := by real_log [hk_le_310, hlog310]
    unfold juknaKErr
    linarith

private theorem permRect_subcase_2b_main_id {n k : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n) :
    let m := n - k
    let α : ℝ := (k : ℝ) / n
    let X : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
    (k : ℝ) * Real.log k - k + (m : ℝ) * (Real.log X - 1) =
      (n : ℝ) * Real.log n - n +
        (n : ℝ) * (-Real.negMulLog α + Real.negMulLog (1 - α) +
          (1 - α) * Real.log (juknaRatio n)) := by
  intro m α X
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hrn_pos : 0 < juknaRatio n := lt_trans (by norm_num) (juknaRatio_alpha_bounds hn).1
  have h1_sub_α : 1 - α = (m : ℝ) / n := km_sub_div (by omega) (by omega)
  have hm_eq : (m : ℝ) = (1 - α) * n := by rw [h1_sub_α, div_mul_cancel₀ _ hn_pos.ne']
  have hk_eq : (k : ℝ) = α * n := by
    dsimp only [α]
    rw [div_mul_cancel₀ _ hn_pos.ne']
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1α_pos : 0 < 1 - α := by
    rw [h1_sub_α]
    positivity
  have hlog_X : Real.log X = Real.log (juknaRatio n) + Real.log n - Real.log (1 - α) := by
    real_log [show X = juknaRatio n * n / (1 - α) by
      dsimp only [X]
      unfold juknaRatio
      rw [hm_eq]
      field_simp [hn_pos.ne', h1α_pos.ne']]
  rw [Real.negMulLog, Real.negMulLog, hlog_X]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_mul, sub_zero, α, zero_div, neg_zero, zero_add, m, Nat.sub_zero]
    ring
  · have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hn_pos
    rw [show Real.log k = Real.log α + Real.log n by
      rw [hk_eq, Real.log_mul hα_pos.ne' hn_pos.ne'], hk_eq, hm_eq]
    ring

private theorem permRect_subcase_2b_psi_err {n k : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n)
    (hsub2b : n ^ 2 + 1 < 2 * (n - k) ^ 2) :
    let m := n - k
    let X : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
    (m : ℝ) * ((1 / 2 * Real.log X + 1) / X) ≤ juknaBErr n * (1 - (k : ℝ) / n) ^ 2 := by
  intro m X
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  obtain ⟨hr_gt, _, hsqrt_le, _, _⟩ := juknaRatio_alpha_bounds hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1_sub_α : 1 - (k : ℝ) / n = (m : ℝ) / n := km_sub_div (by omega) (by omega)
  have hX_pos : 0 < X := by positivity
  have hX_le : X ≤ (17 / 24 : ℝ) * n := by
    have hsq : X ^ 2 ≤ juknaRatio n * (n : ℝ) ^ 2 := by
      dsimp only [X]
      unfold juknaRatio
      rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hc_pos : (0 : ℝ) < ((n ^ 2 + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by positivity
      cast_nlinarith only [hsub2b, hc_pos]
    exact (Real.le_sqrt_of_sq_le hsq).trans <| by
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hn_pos.le]
      exact mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
  have hlog17 : Real.log (17 / 24 : ℝ) < -11 / 32 := by
    simpa using cert_log_div_lt_neg_div (a := 17) (b := 24) (p := 11) (q := 32)
      (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  have hlog_X_le : Real.log X ≤ Real.log n - 11 / 32 := by real_log [hX_le, hlog17]
  have hm_div_X : (m : ℝ) / X ≤ 2 * (1 - (k : ℝ) / n) ^ 2 := by
    dsimp only [X]
    rw [h1_sub_α, div_pow, div_div_eq_mul_div, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    cast_nlinarith only [sq_nonneg (m : ℝ)]
  have hnum_le : 1 / 2 * Real.log X + 1 ≤ 1 / 2 * juknaBErr n := by
    unfold juknaBErr
    linarith
  by_cases hnum_pos : 0 ≤ 1 / 2 * Real.log X + 1
  · nlinarith [mul_le_mul hm_div_X hnum_le hnum_pos (by positivity),
      show (m : ℝ) * ((1 / 2 * Real.log X + 1) / X) = ((m : ℝ) / X) * (1 / 2 * Real.log X + 1) by
        ring]
  · exact (mul_nonpos_of_nonneg_of_nonpos hm_pos.le
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hX_pos.le)).trans
      (mul_nonneg (juknaBErr_nonneg hn) (sq_nonneg _))

private theorem permRect_subcase_2b {n k rcard : ℕ} (hn : 36 ≤ n) (hk2 : 2 * k ≤ n)
    (hsub2b : n ^ 2 + 1 < 2 * (n - k) ^ 2)
    (hR_psi : Real.log (rcard : ℝ) ≤
      Real.log (k.factorial : ℝ) +
        ((n - k : ℕ) : ℝ) * bregmanPsi (((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n - k : ℕ)))) :
    Real.log (rcard : ℝ) ≤ (n : ℝ) * Real.log n - n + juknaUb2b n := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  set m := n - k
  let α : ℝ := (k : ℝ) / n
  have h1_sub_α : 1 - α = (m : ℝ) / n := km_sub_div (by omega) (by omega)
  have hα_le_αn : α ≤ juknaAlpha n := by
    have hsq : juknaRatio n ≤ (1 - α) ^ 2 := by
      rw [h1_sub_α, div_pow, juknaRatio, div_le_div_iff₀ (by positivity) (by positivity)]
      cast_nlinarith only [hsub2b]
    unfold juknaAlpha
    have h1α_nn : 0 ≤ 1 - α := h1_sub_α ▸ by positivity
    linarith [Real.sqrt_le_iff.mpr ⟨h1α_nn, hsq⟩]
  set X : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
  have hpsi_split : (m : ℝ) * bregmanPsi X =
      (m : ℝ) * (Real.log X - 1) + (m : ℝ) * ((1 / 2 * Real.log X + 1) / X) := by
    unfold bregmanPsi
    ring
  have hpsi_err : (m : ℝ) * ((1 / 2 * Real.log X + 1) / X) ≤ juknaBErr n * (1 - α) ^ 2 :=
    permRect_subcase_2b_psi_err hn hk2 hsub2b
  have hmain_id : (k : ℝ) * Real.log k - k + (m : ℝ) * (Real.log X - 1) =
      (n : ℝ) * Real.log n - n +
        (n : ℝ) * (-Real.negMulLog α + Real.negMulLog (1 - α) +
          (1 - α) * Real.log (juknaRatio n)) := permRect_subcase_2b_main_id hn hk2
  have hconv := permRect_subcase_2b_convex hn (div_nonneg (Nat.cast_nonneg k) hn_pos.le) hα_le_αn
  unfold juknaUb2b
  linarith [permRect_subcase_2b_k_fac_ub hn hk2 hsub2b]

private theorem log_half_plus_inv_sq_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (juknaRatio n) ≤ -Real.log 2 + 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show juknaRatio n = (2 : ℝ)⁻¹ * (1 + 1 / (n : ℝ) ^ 2) by
      unfold juknaRatio
      push_cast
      field_simp [hn_pos.ne'],
    Real.log_mul (by norm_num) (by positivity), Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ) ^ 2)]

private theorem exp_juknaGapLower_le_wireCount {n s : ℕ} (hn : 36 ≤ n)
    (P : NBP (Fin (n * n)) Bool s) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) :
    Real.exp (juknaGapLower n) ≤ P.wireCount := by
  obtain ⟨t, A, R', ht_le, hA_card, hrect, hsub, hW_union⟩ :=
    exists_permMatrix_rect_cover_of_outDegOneHam (by omega) P hread hcomp
  let W : Set (Fin (n * n) → Bool) := {x | outDegOneHamMatrix n x = true}
  have hW_pos : 0 < W.ncard :=
    lt_of_lt_of_le (Nat.factorial_pos (n - 2)) (factorial_sub_two_le_ncard_outDegOneHam (by omega))
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    simp only [univ_eq_empty, sum_empty] at hW_union
    change W.ncard ≤ 0 at hW_union
    omega
  obtain ⟨r_max, _, hrmax⟩ :=
    exists_max_image univ (fun r : Fin t => (R' r).ncard) ⟨⟨0, ht_pos⟩, mem_univ _⟩
  have hW_le_mul : W.ncard ≤ t * (R' r_max).ncard :=
    hW_union.trans ((sum_le_sum fun r hr => hrmax r hr).trans_eq (by simp))
  have hrmax_pos : 0 < (R' r_max).ncard := Nat.pos_of_ne_zero fun hz => by
    rw [hz, mul_zero] at hW_le_mul
    omega
  obtain ⟨k, hk2, hcases⟩ :=
    (ncard_permRect_bound (A r_max) (hA_card r_max) (hrect r_max) (hsub r_max)).resolve_left
      hrmax_pos.ne'
  have hR_ub : Real.log ((R' r_max).ncard : ℝ) ≤
      (n : ℝ) * Real.log n - n + max (juknaUb2a n) (juknaUb2b n) := by
    rcases hcases with ⟨hsub2a, hR_fact⟩ | ⟨hsub2b, hR_psi⟩
    · linarith [permRect_subcase_2a hn hk2 hsub2a hrmax_pos hR_fact,
        le_max_left (juknaUb2a n) (juknaUb2b n)]
    · linarith [permRect_subcase_2b hn hk2 hsub2b hR_psi,
        le_max_right (juknaUb2a n) (juknaUb2b n)]
  have hpw_pos : (0 : ℝ) < P.wireCount := Nat.cast_pos.mpr (lt_of_lt_of_le ht_pos ht_le)
  have hfac_le : ((n - 2).factorial : ℝ) ≤ (P.wireCount : ℝ) * ((R' r_max).ncard : ℝ) := by
    exact_mod_cast (factorial_sub_two_le_ncard_outDegOneHam (by omega)).trans
      (hW_le_mul.trans (Nat.mul_le_mul_right _ ht_le))
  have h1 : Real.log ((n - 2).factorial : ℝ) ≤
      Real.log (P.wireCount : ℝ) + Real.log ((R' r_max).ncard : ℝ) := by real_log [hfac_le]
  have hgap : juknaGapLower n ≤ Real.log (P.wireCount : ℝ) := by
    unfold juknaGapLower
    linarith [log_factorial_sub_two_lb hn]
  exact (Real.exp_le_exp.mpr hgap).trans_eq (Real.exp_log hpw_pos)

private theorem two_pow_half_gap_le {n : ℕ} (hn : 36 ≤ n) :
    ((n / 2 : ℕ) : ℝ) * Real.log 2 ≤ juknaGapLower n := by
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  obtain ⟨_, hrn_le_36, _, hαn_ge, hαn_hi⟩ := juknaRatio_alpha_bounds hn
  have hH_gt : (157 / 260 : ℝ) < Real.binEntropy (juknaAlpha n) :=
    lt_of_lt_of_le cert_binEntropy_19_65_gt
      (Real.binEntropy_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩ hαn_ge)
  have hlog36 : Real.log 36 < 115 / 32 := by
    simpa using cert_log_lt_div (x := 36) (p := 115) (q := 32)
      (by norm_num) (by decide) (by decide) (by norm_num)
  have hlog_n_lt : Real.log n < 83 / 32 + (n : ℝ) / 36 := by
    have hdiv := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 36)
    rw [Real.log_div hn_pos.ne' (by norm_num)] at hdiv
    linarith
  have hlog_rn_le : Real.log (juknaRatio n) ≤ -11 / 16 + 1 / 1296 := by
    linarith [log_half_plus_inv_sq_le (by omega : 1 ≤ n), cert_log_two_bounds.1,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1296)
        (by cast_nlinarith only [hn] : (1296 : ℝ) ≤ (n : ℝ) ^ 2)]
  have hn_H : (157 / 260 : ℝ) * n < (n : ℝ) * Real.binEntropy (juknaAlpha n) := by
    linarith [mul_lt_mul_of_pos_left hH_gt hn_pos]
  have hmax_lt : max (juknaUb2a n) (juknaUb2b n) <
      -3 / 2 * (83 / 32 + (n : ℝ) / 36) + (11 / 12 - 1 / 2380) - ((n : ℝ) / 2) * (52 / 75) := by
    apply max_lt
    · unfold juknaUb2a
      rw [Real.log_div hn_pos.ne' two_ne_zero]
      cast_linarith only [hn, hn_H, hlog_n_lt, cert_log_two_bounds.1]
    · unfold juknaUb2b juknaKErr
      have hbe : juknaBErr n ≤ 83 / 32 + (n : ℝ) / 36 + 53 / 32 := by
        unfold juknaBErr
        linarith
      have hm2 : max (juknaF0 n) (juknaFan n) <
          -(157 / 260) * n + (1297 / 2592) * (83 / 32 + (n : ℝ) / 36 + 53 / 32) := by
        apply max_lt
        · unfold juknaF0
          cast_linarith only [hn, hbe, mul_le_mul_of_nonneg_left hlog_rn_le hn_pos.le]
        · unfold juknaFan
          linarith [mul_le_mul hrn_le_36 hbe (juknaBErr_nonneg hn) (by norm_num)]
      cast_linarith only [hn, hm2, hlog_n_lt]
  have hprod_le : ((n / 2 : ℕ) : ℝ) * Real.log 2 ≤ ((n : ℝ) / 2) * (52 / 75) :=
    mul_le_mul (by cast_linarith only [Nat.mul_div_le n 2]) cert_log_two_bounds.2.le
      (Real.log_nonneg (by norm_num)) (by positivity)
  unfold juknaGapLower
  linarith [cert_half_log_two_pi]

private theorem two_pow_half_le_wireCount_outDegOneHam {n s : ℕ} (hn : 36 ≤ n)
    (P : NBP (Fin (n * n)) Bool s) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) :
    2 ^ (n / 2) ≤ P.wireCount := by
  have hexp := (Real.exp_le_exp.mpr (two_pow_half_gap_le hn)).trans
    (exp_juknaGapLower_le_wireCount hn P hread hcomp)
  rw [Real.exp_natCast_mul, Real.exp_log two_pos] at hexp
  exact_mod_cast hexp

private theorem bregman_asymp_dist_alpha {n : ℕ} (hn : 1 ≤ n) :
    |juknaAlpha n - (1 - 1 / Real.sqrt 2)| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : (1 - 1 / Real.sqrt 2) - juknaAlpha n =
      Real.sqrt (1 / 2 + 1 / (2 * (n : ℝ) ^ 2)) - Real.sqrt (1 / 2) := by
    unfold juknaAlpha juknaRatio
    rw [show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one],
      show ((n ^ 2 + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2) = 1 / 2 + 1 / (2 * (n : ℝ) ^ 2) by
        push_cast
        field_simp [hn_pos.ne']]
    ring
  rw [abs_sub_comm, hdiff,
    abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))))]
  have hsq : 1 / 2 + 1 / (2 * (n : ℝ) ^ 2) ≤ (Real.sqrt (1 / 2) + 1 / (n : ℝ)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (by norm_num), one_div_pow]
    have h1 : 0 ≤ 2 * Real.sqrt (1 / 2) * (1 / (n : ℝ)) := by positivity
    have h2 : (0 : ℝ) ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
    linarith [show 1 / (n : ℝ) ^ 2 = 2 * (1 / (2 * (n : ℝ) ^ 2)) by ring]
  linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩]

private theorem bregman_asymp_gap_le {n : ℕ} {η : ℝ} (hn : 36 ≤ n) (hη_pos : 0 < η)
    (hη_ub : η ≤ (Real.log 2 - Real.binEntropy (1 - 1 / Real.sqrt 2)) / 2)
    (hH_close : Real.binEntropy (1 - 1 / Real.sqrt 2) - η < Real.binEntropy (juknaAlpha n))
    (hsqrt_small : 60 * Real.sqrt n < η * n) :
    (Real.binEntropy (1 - 1 / Real.sqrt 2) - 2 * η) * n ≤ juknaGapLower n := by
  set αs : ℝ := 1 - 1 / Real.sqrt 2
  have hn_pos : (0 : ℝ) < n := by cast_linarith [hn]
  have hlog_le_sqrt : Real.log n ≤ 2 * Real.sqrt n := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    rw [Real.log_sqrt hn_pos.le] at h1
    linarith
  have h1_le_sqrt : (6 : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) hn_pos.le).mpr (by cast_linarith [hn])
  have hrn_le_1 : juknaRatio n ≤ 1 := by linarith [(juknaRatio_alpha_bounds hn).2.1]
  have h1n_le : (n : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    cast_nlinarith only [hn]
  have hlog_n_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by cast_linarith only [hn])
  have hn_Hclose := mul_lt_mul_of_pos_left hH_close hn_pos
  have hn_logrn : (n : ℝ) * Real.log (juknaRatio n) ≤ -(n : ℝ) * Real.log 2 + 1 := by
    linarith [mul_le_mul_of_nonneg_left (log_half_plus_inv_sq_le (by omega : 1 ≤ n)) hn_pos.le]
  have hn_eta_gap : -(n : ℝ) * Real.log 2 ≤ -(n : ℝ) * (Real.binEntropy αs - η) := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : Real.binEntropy αs - η ≤ Real.log 2)
      hn_pos.le]
  have hm_ub : max (juknaUb2a n) (juknaUb2b n) ≤
      -(n : ℝ) * (Real.binEntropy αs - η) + 4 * Real.log n + 6 := by
    apply max_le
    · unfold juknaUb2a
      rw [Real.log_div hn_pos.ne' two_ne_zero]
      linarith [Real.log_pos one_lt_two]
    · unfold juknaUb2b juknaKErr
      have hm_inner : max (juknaF0 n) (juknaFan n) ≤
          -(n : ℝ) * (Real.binEntropy αs - η) + Real.log n + 3 :=
        max_le (by
          unfold juknaF0 juknaBErr
          linarith) (by
          unfold juknaFan
          have hp := mul_le_of_le_one_left (juknaBErr_nonneg hn) hrn_le_1
          unfold juknaBErr at hp ⊢
          linarith)
      linarith
  unfold juknaGapLower
  linarith [cert_half_log_two_pi]

private theorem exists_bregman_asymp_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧ 2 * η ≤ ε * Real.log 2 ∧
      η ≤ (Real.log 2 - Real.binEntropy (1 - 1 / Real.sqrt 2)) / 2 ∧
      ∀ n : ℕ, N₀ ≤ n → 36 ≤ n ∧
        Real.binEntropy (1 - 1 / Real.sqrt 2) - η < Real.binEntropy (juknaAlpha n) ∧
        60 * Real.sqrt n < η * n := by
  set αs : ℝ := 1 - 1 / Real.sqrt 2
  have hαs_ne_half : αs ≠ 2⁻¹ := fun h => by
    have h2 : (1 : ℝ) / Real.sqrt 2 = 1 / 2 := by
      dsimp only [αs] at h
      linarith
    have h1 : Real.sqrt 2 = 2 := by
      field_simp at h2
      linarith
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hH_lt_log2 := Real.binEntropy_lt_log_two.mpr hαs_ne_half
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set η : ℝ := min (ε * Real.log 2 / 2) ((Real.log 2 - Real.binEntropy αs) / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp (Real.binEntropy_continuous.continuousAt (x := αs)) η hη_pos
  refine ⟨η, max 36 (max (Nat.ceil (1 / δ) + 1) (Nat.ceil ((60 / η) ^ 2) + 1)), hη_pos,
    by linarith [min_le_left (ε * Real.log 2 / 2) ((Real.log 2 - Real.binEntropy αs) / 2)],
    min_le_right _ _, fun n hn => ?_⟩
  have hn36 : 36 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨hn36, ?_, ?_⟩
  · have h1 : Nat.ceil (1 / δ) + 1 ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hinv_lt : 1 / (n : ℝ) < δ := (div_lt_iff₀ hn_pos).mpr <| by
      linarith [(div_lt_iff₀ hδ_pos).mp (by cast_linarith [h1, Nat.le_ceil (1 / δ)] : 1 / δ < n)]
    have hd := hδ_cont ((bregman_asymp_dist_alpha (by omega)).trans_lt hinv_lt)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  · have h1 : Nat.ceil ((60 / η) ^ 2) + 1 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have h4 := (div_lt_iff₀ hη_pos).mp ((Real.lt_sqrt (by positivity)).mpr
      (by cast_linarith [h1, Nat.le_ceil ((60 / η) ^ 2)] : (60 / η) ^ 2 < n))
    nlinarith [mul_lt_mul_of_pos_right h4 (Real.sqrt_pos.mpr hn_pos),
      Real.mul_self_sqrt hn_pos.le]

private theorem eventually_bregman_wireCount_outDegOneHam {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {s : ℕ} (P : NBP (Fin (n * n)) Bool s),
      P.IsReadK 1 → (∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) →
      (2 : ℝ) ^ ((Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - ε) * n) ≤ P.wireCount := by
  obtain ⟨η, N₀, hη_pos, hη_eps, hη_ub, hN₀⟩ := exists_bregman_asymp_threshold hε
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn s P hread hcomp => ?_⟩
  obtain ⟨hn36, hH_close, hsqrt_small⟩ := hN₀ n hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgap := bregman_asymp_gap_le hn36 hη_pos hη_ub hH_close hsqrt_small
  have hL : Real.log 2 * ((Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - ε) * n) ≤
      juknaGapLower n := by
    have hsub_le : (Real.binEntropy (1 - 1 / Real.sqrt 2) - ε * Real.log 2) * n ≤
        (Real.binEntropy (1 - 1 / Real.sqrt 2) - 2 * η) * n :=
      mul_le_mul_of_nonneg_right (by linarith only [hη_eps]) (Nat.cast_nonneg n)
    have hmul : Real.log 2 * ((Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - ε) * n) =
        (Real.binEntropy (1 - 1 / Real.sqrt 2) - ε * Real.log 2) * n := by
      field_simp [hlog2.ne']
    linarith
  rw [Real.rpow_def_of_pos two_pos]
  exact (Real.exp_le_exp.mpr hL).trans (exp_juknaGapLower_le_wireCount hn36 P hread hcomp)

end BregmanCertificatesAndBounds

/-- **Jukna's semantic-vs.-syntactic read-once separation** via Brégman–Minc (Jukna 1988;
Krause, Meinel, and Waack 1991; [Brégman][Bregman1973]; [Jukna, Chapter 16][Jukna2012]):
* for every `n ≥ 36`, `outDegOneHamMatrix n` is computed in time `n ^ 2` by a deterministic
  branching program `Q` of size `Q.size ≤ n ^ 4 + 2` that queries every coordinate at most once on
  every accepting input (`Q.IsAcceptSemanticReadK 1`), while every syntactic read-once `NBP`
  recognizing `outDegOneHamMatrix n` has at least `2 ^ (n / 2)` wires;
* for every `ε > 0`, eventually every syntactic read-once `NBP` recognizing `outDegOneHamMatrix n`
  has at least `(2 : ℝ) ^ ((Real.binEntropy (1 - 1 / √2) / Real.log 2 - ε) * n)` wires. -/
theorem outDegOneHamMatrix_semantic_vs_syntactic_separation :
    (∀ n : ℕ, 36 ≤ n →
      (∃ Q : BranchingProgram (Fin (n * n)) Bool,
        Q.IsAcceptSemanticReadK 1 ∧ Q.RunsInTime (n * n) ∧ Q.size ≤ n ^ 4 + 2 ∧
        ∀ x, Q.eval x = outDegOneHamMatrix n x) ∧
      (∀ {s : ℕ} (P : NBP (Fin (n * n)) Bool s), P.IsReadK 1 →
        (∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) → 2 ^ (n / 2) ≤ P.wireCount)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ {s : ℕ} (P : NBP (Fin (n * n)) Bool s),
      P.IsReadK 1 → (∀ x, P.Accepts x ↔ outDegOneHamMatrix n x = true) →
      (2 : ℝ) ^ ((Real.binEntropy (1 - 1 / Real.sqrt 2) / Real.log 2 - ε) * n) ≤ P.wireCount) :=
  ⟨fun n hn => ⟨outDegOneHam_upper_bound (by omega),
      fun P hread hcomp => two_pow_half_le_wireCount_outDegOneHam hn P hread hcomp⟩,
    fun hε => eventually_bregman_wireCount_outDegOneHam hε⟩

end Cslib.BranchingPrograms

end
