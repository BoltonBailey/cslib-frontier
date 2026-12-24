/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.MappedNash
public import CslibFrontier.GameTheory.Extensive.RestrictInfoSet
public import CslibFrontier.GameTheory.Extensive.SequenceForm
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Positivity

/-!
# Two-player sequence-form equilibria, best-response LP duality, and zero-sum games

This module develops two-player equilibrium and linear-programming theory in sequence form for
extensive-form games with perfect recall ([vonStengel2007], Sections 3.10–3.11):

* **Sequence-form dual feasibility and LP strong duality** (`exists_seqMat_transpose_mulVec_ge`,
  `exists_isGreatest_isLeast_seqLP`): under `PerfectRecall T i`, any payoff vector
  `b : SeqVar T i → ℝ` is upper-bounded by `(seqMat T i)ᵀ *ᵥ p` for a bounded dual vector `p`, so
  maximizing `b ⬝ᵥ x` over `T.IsRealizationPlan i x` and minimizing `seqRhs T i ⬝ᵥ p`
  (= `p none`) over `b ≤ (seqMat T i)ᵀ *ᵥ p` attain equal optima.
* **Best-response duality & LCP complementarity** (`isSeqBestResponseFalse_iff_dual`,
  `isSeqBestResponseTrue_iff_dual`, `isSeqNash_iff_complementarity`): a realization plan is a
  sequence-form best response iff it satisfies dual feasibility and complementary slackness with an
  information-set multiplier vector, yielding the bilinear sequence-form complementarity / LCP
  characterization of Nash equilibria ([vonStengel2007], Theorem 3.14, Section 3.11, p. 74).
* **Equivalence with mixed and behavioral Nash equilibria** (`isMixedNash_toCostGame_iff_isSeqNash`,
  `isBehaviorNash_iff_isSeqNash`, `exists_isSeqNash`, `exists_isBehaviorNash`): under perfect
  recall for both players, mixed Nash equilibria of `T.toCostGame` and behavioral Nash equilibria
  (`IsBehaviorNash`) match bilinear sequence-form equilibria (`IsSeqNash`) without requiring
  positive chance probabilities. Under perfect recall, behavioral Nash equilibria exist for
  player and information-set types of any size (`exists_isBehaviorNash`). This
  is the identity case of `exists_isBehaviorNash_map`.
* **Two-player zero-sum sequence-form LP minimax theorem**
  (`ExtensiveTree.IsZeroSum.isSeqNash_of_seq_lp_eq`,
  `ExtensiveTree.IsZeroSum.exists_seq_lp_minimax`,
  `ExtensiveTree.IsZeroSum.isSeqNash_iff_exists_seq_lp_optimal`, [vonStengel2007], Theorem 3.13,
  Section 3.11, p. 73): in a two-player zero-sum extensive-form game with perfect recall, applying
  linear-programming strong duality directly to the sequence-form LP pair proves primal and dual
  attain a common optimal value `v`, any optimal primal-dual solutions `(x*, q*)`, `(y*, p*)` form
  a sequence-form Nash equilibrium with payoff `v`, and conversely every sequence-form Nash
  equilibrium extends to optimal LP solutions, together with induced minimax behavioral strategies
  via Kuhn's theorem (`ExtensiveTree.IsZeroSum.exists_behavior_minimax`).

## Main definitions

* `Cslib.GameTheory.Extensive.ExtensiveTree.IsSeqBestResponseFalse`,
  `Cslib.GameTheory.Extensive.ExtensiveTree.IsSeqBestResponseTrue`: best-response realization
  plans in a two-player extensive game.
* `Cslib.GameTheory.Extensive.ExtensiveTree.IsSeqNash`: two-player sequence-form Nash equilibrium.
* `Cslib.GameTheory.Extensive.ExtensiveTree.IsZeroSum`: two-player extensive games whose leaf
  payoffs sum to zero.

## Main results

* `Cslib.GameTheory.Extensive.exists_seqMat_transpose_mulVec_ge`: unconstrained dual feasibility for
  `seqMat`.
* `Cslib.GameTheory.Extensive.exists_isGreatest_isLeast_seqLP`: strong LP duality over
  realization plans.
* `Cslib.GameTheory.Extensive.isSeqBestResponseFalse_iff_dual`,
  `Cslib.GameTheory.Extensive.isSeqBestResponseTrue_iff_dual`: best-response KKT / complementarity
  characterization.
* `Cslib.GameTheory.Extensive.isSeqNash_iff_complementarity`: **Theorem 3.14**
  ([vonStengel2007], Section 3.11, p. 74) — sequence-form LCP / complementarity characterization of
  two-player Nash equilibria.
* `Cslib.GameTheory.Extensive.ExtensiveTree.isBehaviorNash_restrictInfoSet_iff`: restricting the
  information-set types preserves behavioral Nash equilibria.
* `Cslib.GameTheory.Extensive.isMixedNash_toCostGame_iff_isSeqNash`,
  `Cslib.GameTheory.Extensive.isBehaviorNash_iff_isSeqNash`,
  `Cslib.GameTheory.Extensive.exists_isSeqNash`,
  `Cslib.GameTheory.Extensive.exists_isBehaviorNash`: equivalence and existence of sequence-form
  and behavioral Nash equilibria.
* `Cslib.GameTheory.Extensive.ExtensiveTree.IsZeroSum.isSeqNash_of_seq_lp_eq`,
  `Cslib.GameTheory.Extensive.ExtensiveTree.IsZeroSum.exists_seq_lp_minimax`,
  `Cslib.GameTheory.Extensive.ExtensiveTree.IsZeroSum.isSeqNash_iff_exists_seq_lp_optimal`,
  `Cslib.GameTheory.Extensive.ExtensiveTree.IsZeroSum.exists_behavior_minimax`: **Theorem 3.13**
  ([vonStengel2007], Section 3.11, p. 73): zero-sum extensive-form minimax equilibrium
  construction and characterization directly from sequence-form LP duality.

## References

* [B. von Stengel, *Equilibrium Computation for Two-Player Games in Strategic and Extensive
  Form*][vonStengel2007], Sections 3.10–3.11 (pp. 72–74), Theorem 3.13 (p. 73), and
  Theorem 3.14 (p. 74).
-/

public section

namespace Cslib.GameTheory.Extensive

open Finset Matrix

universe u v

section SequenceLP

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}

open Classical in
/-- Under perfect recall, every objective `b : SeqVar T i → ℝ` admits a dual multiplier vector
`p` satisfying `b ≤ (seqMat T i)ᵀ *ᵥ p` ([vonStengel2007], Section 3.10). -/
theorem exists_seqMat_transpose_mulVec_ge [DecidableEq ι] [∀ j h, Finite (Act j h)]
    [∀ j h, Nonempty (Act j h)] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    (hpr : T.PerfectRecall i) (b : SeqVar T i → ℝ) :
    ∃ p : Option {h : H i // T.OccursInfoSet i h} → ℝ, b ≤ (seqMat T i)ᵀ *ᵥ p := by
  classical
  let _ : ∀ j h, Fintype (Act j h) := fun j h => Fintype.ofFinite (Act j h)
  let S := {h : H i // T.OccursInfoSet i h}
  let maxLen : ℕ := (occursSeqFinset T i).sup List.length
  let r : ℝ := (Fintype.card S : ℝ) + 1
  let M : ℝ := ∑ σ : SeqVar T i, max (b σ) 0
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ => le_max_right _ _
  have hbM : ∀ σ : SeqVar T i, b σ ≤ M := fun σ =>
    (le_max_left (b σ) 0).trans (single_le_sum (fun τ _ => le_max_right (b τ) 0) (mem_univ σ))
  have hr1 : 1 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card S)]
  let p : Option S → ℝ
    | none => M * r ^ maxLen
    | some h => M * r ^ (maxLen - ((T.infoSeq i h.val).length + 1))
  have hpow_ge : ∀ k : ℕ, M ≤ M * r ^ k := fun k => le_mul_of_one_le_right hM0 (one_le_pow₀ hr1)
  have hdiff : ∀ k : ℕ, k + 1 ≤ maxLen →
      M * r ^ (maxLen - k) - (Fintype.card S : ℝ) * (M * r ^ (maxLen - (k + 1))) =
        M * r ^ (maxLen - (k + 1)) := fun k hk => by
    rw [show maxLen - k = (maxLen - (k + 1)) + 1 by omega, pow_succ]
    dsimp only [r]
    ring
  have hsome_no_ext : ∀ (σ : SeqVar T i) (h : S),
      (∀ a : Act i h.val, SeqVar.infoSeqExt hpr h.property a ≠ σ) →
      (seqMat T i *ᵥ Pi.single σ (1 : ℝ)) (some h) =
        if T.infoSeq i h.val = σ.val then -1 else 0 := fun σ h hno => by
    rw [seqMat_mulVec_some hpr h, sum_eq_zero fun a _ => Pi.single_eq_of_ne (hno a) _, add_zero]
    by_cases hi : T.infoSeq i h.val = σ.val
    · simp [hi,
        show SeqVar.infoSeq hpr h.property = σ from Subtype.ext (by rw [SeqVar.infoSeq_val, hi])]
    · have hne : SeqVar.infoSeq hpr h.property ≠ σ := fun heq =>
        hi (by simpa [SeqVar.infoSeq_val] using congrArg Subtype.val heq)
      simp [hi, hne]
  have hbound : ∀ (σ : SeqVar T i) (U : Finset S),
      b σ ≤ M * r ^ (maxLen - σ.val.length) +
        ∑ h ∈ U, p (some h) * (if T.infoSeq i h.val = σ.val then (-1 : ℝ) else 0) := fun σ U => by
    by_cases hex : ∃ h₁ ∈ U, T.infoSeq i h₁.val = σ.val
    · obtain ⟨h₁, _, hh₁⟩ := hex
      let k := σ.val.length
      have hlen1 : k + 1 ≤ maxLen := by
        let τ := SeqVar.infoSeqExt hpr h₁.property (Classical.arbitrary (Act i h₁.val))
        have hle := Finset.le_sup (f := List.length) (mem_occursSeqFinset.2 τ.property)
        have hlenτ : τ.val.length = k + 1 := by
          dsimp [τ, k]
          rw [SeqVar.infoSeqExt_val, hh₁, List.length_append, List.length_singleton]
        omega
      have hterm : ∀ h ∈ U, -(M * r ^ (maxLen - (k + 1))) ≤
          p (some h) * (if T.infoSeq i h.val = σ.val then (-1 : ℝ) else 0) := fun h _ => by
        split_ifs with h1
        · simp [p, k, ← h1]
        · rw [mul_zero]; linarith [show 0 ≤ M * r ^ (maxLen - (k + 1)) by positivity]
      have hsum_lb : -((U.card : ℝ) * (M * r ^ (maxLen - (k + 1)))) ≤
          ∑ h ∈ U, p (some h) * (if T.infoSeq i h.val = σ.val then (-1 : ℝ) else 0) := by
        simpa using sum_le_sum hterm
      have hcard : (U.card : ℝ) ≤ Fintype.card S := by exact_mod_cast card_le_univ U
      have hmul := mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ M * r ^ (maxLen - (k + 1)) by positivity)
      calc b σ
          ≤ M * r ^ (maxLen - (k + 1)) := (hbM σ).trans (hpow_ge (maxLen - (k + 1)))
        _ = M * r ^ (maxLen - k) - (Fintype.card S : ℝ) * (M * r ^ (maxLen - (k + 1))) :=
            (hdiff k hlen1).symm
        _ ≤ M * r ^ (maxLen - k) +
              ∑ h ∈ U, p (some h) * (if T.infoSeq i h.val = σ.val then (-1 : ℝ) else 0) := by
            linarith
    · push Not at hex
      rw [sum_eq_zero fun h hh => by simp [hex h hh], add_zero]
      exact (hbM σ).trans (hpow_ge _)
  refine ⟨p, fun σ => ?_⟩
  have hrow : ((seqMat T i)ᵀ *ᵥ p) σ =
      p none * (seqMat T i *ᵥ Pi.single σ (1 : ℝ)) none +
        ∑ h : S, p (some h) * (seqMat T i *ᵥ Pi.single σ (1 : ℝ)) (some h) := by
    have hdot : ((seqMat T i)ᵀ *ᵥ p) σ = ((seqMat T i)ᵀ *ᵥ p) ⬝ᵥ Pi.single σ (1 : ℝ) := by
      rw [dotProduct, sum_eq_single σ (fun τ _ h => by simp [h]) (fun h => absurd (mem_univ σ) h)]
      simp
    rw [hdot, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct, Fintype.sum_option]
  change b σ ≤ ((seqMat T i)ᵀ *ᵥ p) σ
  rw [hrow]
  by_cases hnil : σ.val = []
  · have hσ : σ = SeqVar.nil T i := Subtype.ext (by simp [hnil])
    calc b σ = b (SeqVar.nil T i) := congrArg b hσ
      _ ≤ M * r ^ (maxLen - (SeqVar.nil T i).val.length) +
            ∑ h : S, p (some h) *
              (if T.infoSeq i h.val = (SeqVar.nil T i).val then (-1 : ℝ) else 0) :=
          hbound (SeqVar.nil T i) univ
      _ = p none * (seqMat T i *ᵥ Pi.single σ (1 : ℝ)) none +
            ∑ h : S, p (some h) * (seqMat T i *ᵥ Pi.single σ (1 : ℝ)) (some h) := by
          rw [hσ, seqMat_mulVec_none, Pi.single_eq_same, mul_one]
          have hp0 : M * r ^ (maxLen - (SeqVar.nil T i).val.length) = p none := by simp [p]
          rw [hp0]
          refine congrArg (p none + ·) (sum_congr rfl fun h _ => congrArg (p (some h) * ·) ?_)
          exact (hsome_no_ext (SeqVar.nil T i) h fun a heq =>
            seqVar_infoSeqExt_ne_nil hpr h.property a
              (by simpa using congrArg Subtype.val heq)).symm
  · obtain ⟨h₀, a₀, rfl⟩ := exists_infoSeqExt_of_seqVar_ne_nil hpr σ hnil
    let σ₀ := SeqVar.infoSeqExt hpr h₀.property a₀
    have hnone : (seqMat T i *ᵥ Pi.single σ₀ (1 : ℝ)) none = 0 := by
      rw [seqMat_mulVec_none]
      exact Pi.single_eq_of_ne (fun heq => seqVar_infoSeqExt_ne_nil hpr h₀.property a₀
        (by simpa [σ₀] using (congrArg Subtype.val heq).symm)) _
    have hh₀_val : (seqMat T i *ᵥ Pi.single σ₀ (1 : ℝ)) (some h₀) = 1 := by
      rw [seqMat_mulVec_some hpr h₀, Pi.single_eq_of_ne (fun heq => by
        have hlen := congrArg (List.length ∘ Subtype.val) heq
        simp [σ₀, SeqVar.infoSeq_val, SeqVar.infoSeqExt_val] at hlen), neg_zero, zero_add,
        sum_eq_single a₀ (fun a _ hne => Pi.single_eq_of_ne (fun heq =>
          hne (eq_of_heq (Sigma.mk.inj_iff.1 (seqVar_infoSeqExt_inj hpr heq)).2)) _)
          (fun h => absurd (mem_univ a₀) h), Pi.single_eq_same]
    have hlen : σ₀.val.length = (T.infoSeq i h₀.val).length + 1 := by
      simp [σ₀, SeqVar.infoSeqExt_val]
    calc b σ₀
        ≤ M * r ^ (maxLen - σ₀.val.length) +
            ∑ h ∈ univ.erase h₀,
              p (some h) * (if T.infoSeq i h.val = σ₀.val then (-1 : ℝ) else 0) :=
          hbound σ₀ (univ.erase h₀)
      _ = p none * (seqMat T i *ᵥ Pi.single σ₀ (1 : ℝ)) none +
            ∑ h : S, p (some h) * (seqMat T i *ᵥ Pi.single σ₀ (1 : ℝ)) (some h) := by
          rw [hnone, mul_zero, zero_add, ← add_sum_erase univ _ (mem_univ h₀), hh₀_val, mul_one]
          have hp0 : M * r ^ (maxLen - σ₀.val.length) = p (some h₀) := by simp [p, hlen]
          rw [hp0]
          refine congrArg (p (some h₀) + ·) (sum_congr rfl fun h hh => congrArg (p (some h) * ·) ?_)
          exact (hsome_no_ext σ₀ h fun a heq => (ne_of_mem_erase hh) <| by
            simpa only [Sigma.ext_iff] using
              (Sigma.mk.inj_iff.1 (seqVar_infoSeqExt_inj hpr heq)).1).symm

@[simp]
theorem seqRhs_dotProduct (T : ExtensiveTree ι H Act) (i : ι)
    [Fintype {h : H i // T.OccursInfoSet i h}]
    (q : Option {h : H i // T.OccursInfoSet i h} → ℝ) :
    seqRhs T i ⬝ᵥ q = q none := by
  simp [dotProduct]

@[simp]
theorem dotProduct_seqRhs (T : ExtensiveTree ι H Act) (i : ι)
    [Fintype {h : H i // T.OccursInfoSet i h}]
    (q : Option {h : H i // T.OccursInfoSet i h} → ℝ) :
    q ⬝ᵥ seqRhs T i = q none := by
  rw [dotProduct_comm, seqRhs_dotProduct]

open Classical in
/-- A realization plan `x` pays `q none` against the dual price vector `(seqMat T i)ᵀ *ᵥ q`. -/
private theorem ExtensiveTree.IsRealizationPlan.dotProduct_seqMat_transpose_mulVec [DecidableEq ι]
    [∀ j h, Fintype (Act j h)] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    {x : SeqVar T i → ℝ} (hx : T.IsRealizationPlan i x)
    (q : Option {h : H i // T.OccursInfoSet i h} → ℝ) :
    x ⬝ᵥ ((seqMat T i)ᵀ *ᵥ q) = q none := by
  rw [dotProduct_mulVec, vecMul_transpose, hx.2, seqRhs_dotProduct]

open Classical in
/-- **Sequence-form weak duality**: a payoff vector `c ≤ (seqMat T i)ᵀ *ᵥ q` pays a realization
plan at most `q none`. -/
theorem ExtensiveTree.IsRealizationPlan.dotProduct_le [DecidableEq ι]
    [∀ j h, Fintype (Act j h)] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    {x c : SeqVar T i → ℝ} {q : Option {h : H i // T.OccursInfoSet i h} → ℝ}
    (hx : T.IsRealizationPlan i x) (hq : c ≤ (seqMat T i)ᵀ *ᵥ q) : x ⬝ᵥ c ≤ q none :=
  hx.dotProduct_seqMat_transpose_mulVec q ▸ dotProduct_le_dotProduct_of_nonneg_left hq hx.1

open Classical in
/-- **Sequence-form weak duality**: a payoff vector `c ≥ (seqMat T i)ᵀ *ᵥ q` pays a realization
plan at least `q none`. -/
theorem ExtensiveTree.IsRealizationPlan.le_dotProduct [DecidableEq ι]
    [∀ j h, Fintype (Act j h)] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    {x c : SeqVar T i → ℝ} {q : Option {h : H i // T.OccursInfoSet i h} → ℝ}
    (hx : T.IsRealizationPlan i x) (hq : (seqMat T i)ᵀ *ᵥ q ≤ c) : q none ≤ x ⬝ᵥ c :=
  hx.dotProduct_seqMat_transpose_mulVec q ▸ dotProduct_le_dotProduct_of_nonneg_left hq hx.1

open Classical in
/-- The constraints `x ≥ 0`, `seqMat T i *ᵥ x ≤ seqRhs T i` and `-(seqMat T i *ᵥ x) ≤ -seqRhs T i`
of a realization plan, stacked as one inequality system `planMat T i *ᵥ x ≤ planRhs T i`. -/
private noncomputable def planMat [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι) :
    Matrix (SeqVar T i ⊕ Option {h : H i // T.OccursInfoSet i h} ⊕
      Option {h : H i // T.OccursInfoSet i h}) (SeqVar T i) ℝ :=
  fromRows (-1) (fromRows (seqMat T i) (-seqMat T i))

/-- The right-hand side of `planMat`. -/
private def planRhs [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι) :
    SeqVar T i ⊕ Option {h : H i // T.OccursInfoSet i h} ⊕
      Option {h : H i // T.OccursInfoSet i h} → ℝ :=
  Sum.elim 0 (Sum.elim (seqRhs T i) (-seqRhs T i))

open Classical in
private theorem planMat_mulVec_le_iff [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} {x : SeqVar T i → ℝ} :
    planMat T i *ᵥ x ≤ planRhs T i ↔ T.IsRealizationPlan i x := by
  rw [planMat, planRhs, fromRows_mulVec, fromRows_mulVec, Sum.elim_le_elim_iff,
    Sum.elim_le_elim_iff]
  simp only [neg_mulVec, one_mulVec, neg_le_neg_iff, neg_nonpos, ← le_antisymm_iff]
  rfl

open Classical in
/-- A nonnegative combination `w` of the realization-plan constraints is dominated by the dual price
vector `(seqMat T i)ᵀ *ᵥ q` of a multiplier `q` with `q none = w ⬝ᵥ planRhs T i`. -/
private theorem exists_vecMul_planMat_le [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] {w} (hw : 0 ≤ w) :
    ∃ q : Option {h : H i // T.OccursInfoSet i h} → ℝ,
      w ᵥ* planMat T i ≤ (seqMat T i)ᵀ *ᵥ q ∧ w ⬝ᵥ planRhs T i = q none := by
  obtain ⟨s, f, g, rfl⟩ : ∃ s f g, w = Sum.elim s (Sum.elim f g) :=
    ⟨w ∘ .inl, w ∘ .inr ∘ .inl, w ∘ .inr ∘ .inr, by ext (_ | _ | _) <;> rfl⟩
  refine ⟨f - g, fun σ => ?_, ?_⟩
  · simp only [planMat, sumElim_vecMul_fromRows, vecMul_neg, vecMul_one, mulVec_transpose,
      sub_vecMul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    linarith [show 0 ≤ s σ from hw (.inl σ)]
  · simp [planRhs, sumElim_dotProduct_sumElim, sub_eq_add_neg]

open Classical in
/-- **Sequence-form linear programming strong duality** ([vonStengel2007], Section 3.11, p. 73):
under perfect recall, maximizing `b ⬝ᵥ x` over `T.IsRealizationPlan i x` and minimizing
`seqRhs T i ⬝ᵥ q` (= `q none`) over dual multipliers `b ≤ (seqMat T i)ᵀ *ᵥ q` attain equal
optima. -/
theorem exists_isGreatest_isLeast_seqLP [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    (hpr : T.PerfectRecall i) (b : SeqVar T i → ℝ) :
    ∃ v, IsGreatest ((b ⬝ᵥ ·) '' {x | T.IsRealizationPlan i x}) v ∧
      IsLeast ((seqRhs T i ⬝ᵥ ·) '' {q | b ≤ (seqMat T i)ᵀ *ᵥ q}) v := by
  obtain ⟨q₀, hq₀⟩ := exists_seqMat_transpose_mulVec_ge hpr b
  obtain ⟨x, w, hx, hw, hwP, hwx⟩ := exists_dual_eq_of_bddAbove (planMat T i) (planRhs T i) b
    ⟨_, planMat_mulVec_le_iff.2 <|
      isRealizationPlan_pureToRealizationPlan hpr fun _ => Classical.arbitrary _⟩
    ⟨q₀ none, Set.forall_mem_image.2 fun x hx => by
      rw [dotProduct_comm]
      exact (planMat_mulVec_le_iff.1 hx).dotProduct_le hq₀⟩
  rw [planMat_mulVec_le_iff] at hx
  obtain ⟨q, hq, hwq⟩ := exists_vecMul_planMat_le hw
  rw [hwP] at hq
  rw [hwq] at hwx
  refine ⟨q none, ⟨⟨x, hx, hwx.symm⟩, Set.forall_mem_image.2 fun x' hx' => ?_⟩,
    ⟨⟨q, hq, seqRhs_dotProduct T i q⟩, Set.forall_mem_image.2 fun q' hq' => ?_⟩⟩
  · rw [dotProduct_comm]
    exact hx'.dotProduct_le hq
  · rw [seqRhs_dotProduct, hwx, dotProduct_comm]
    exact hx.dotProduct_le hq'

open Classical in
private theorem isRealizationPlan_max_iff_dual [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    (hpr : T.PerfectRecall i) (x c : SeqVar T i → ℝ) :
    (T.IsRealizationPlan i x ∧ ∀ x', T.IsRealizationPlan i x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x) ↔
      T.IsRealizationPlan i x ∧
        ∃ q : Option {h : H i // T.OccursInfoSet i h} → ℝ,
          c ≤ (seqMat T i)ᵀ *ᵥ q ∧ ∀ σ, x σ = 0 ∨ ((seqMat T i)ᵀ *ᵥ q) σ = c σ := by
  classical
  refine ⟨fun ⟨hx, hbest⟩ => ?_, fun ⟨hx, q, hq, hcs⟩ => ⟨hx, fun x' hx' => ?_⟩⟩
  · obtain ⟨v, ⟨⟨xMax, hxMax, hvx⟩, hmax⟩, ⟨⟨q, hq, hvq⟩, _⟩⟩ :=
      exists_isGreatest_isLeast_seqLP hpr c
    have hv_eq : c ⬝ᵥ x = v := le_antisymm (hmax ⟨x, hx, rfl⟩) (hvx ▸ hbest xMax hxMax)
    have hgap0 : x ⬝ᵥ ((seqMat T i)ᵀ *ᵥ q - c) = 0 := by
      dsimp only at hvq
      rw [seqRhs_dotProduct] at hvq
      rw [dotProduct_sub, hx.dotProduct_seqMat_transpose_mulVec, hvq, dotProduct_comm x c, hv_eq,
        sub_self]
    refine ⟨hx, q, hq, fun σ => ?_⟩
    have hz := (sum_eq_zero_iff_of_nonneg fun τ _ =>
      mul_nonneg (hx.1 τ) (sub_nonneg.2 (hq τ))).1 hgap0 σ (mem_univ σ)
    exact (mul_eq_zero.1 hz).imp_right sub_eq_zero.1
  · have hmatch : c ⬝ᵥ x = q none := by
      rw [← hx.dotProduct_seqMat_transpose_mulVec q, dotProduct_comm c x]
      exact sum_congr rfl fun σ _ => (hcs σ).elim (fun h0 => by simp [h0]) fun heq => by rw [heq]
    exact hmatch ▸ dotProduct_comm c x' ▸ hx'.dotProduct_le hq

end SequenceLP

section BehaviorNash

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}

/-- A profile is a behavior Nash equilibrium of `T` iff it is a behavior profile at every
information set and its restriction is a behavior Nash equilibrium of `T.restrictInfoSet P hP`. -/
theorem ExtensiveTree.isBehaviorNash_restrictInfoSet_iff [DecidableEq ι]
    [∀ i h, Fintype (Act i h)] {P : ∀ i, H i → Prop} {T : ExtensiveTree ι H Act}
    (hP : ∀ i h, T.OccursInfoSet i h → P i h) {β : ∀ i, ∀ h : H i, Act i h → ℝ} :
    T.IsBehaviorNash β ↔ (∀ i, IsBehaviorStrategy (β i)) ∧
      (T.restrictInfoSet P hP).IsBehaviorNash (fun i (h : {h : H i // P i h}) => β i h.val) := by
  have hupd (i : ι) (γ : ∀ h : H i, Act i h → ℝ) :
      (fun j (h : {h : H j // P j h}) => Function.update β i γ j h.val) =
        Function.update (fun j (h : {h : H j // P j h}) => β j h.val) i (fun h => γ h.val) :=
    funext fun j => Function.apply_update
      (fun j (x : ∀ h : H j, Act j h → ℝ) (h : {h : H j // P j h}) => x h.val) β i γ j
  refine ⟨fun hN => ⟨hN.1, fun i h => hN.1 i h.val, fun i γ hγ => ?_⟩,
    fun ⟨hbeh, hN⟩ => ⟨hbeh, fun i γ hγ => ?_⟩⟩
  · classical
    let δ : ∀ h : H i, Act i h → ℝ := fun h => if hh : P i h then γ ⟨h, hh⟩ else β i h
    have hδ : (fun h : {h : H i // P i h} => δ h.val) = γ := by
      funext h
      simp [δ, h.property]
    have hδbeh : IsBehaviorStrategy δ := fun h => by
      by_cases hh : P i h
      · simpa [δ, hh] using hγ ⟨h, hh⟩
      · simpa [δ, hh] using hN.1 i h
    rw [← hδ, ← hupd, T.evalBehavior_restrictInfoSet hP, T.evalBehavior_restrictInfoSet hP]
    exact hN.2 i δ hδbeh
  · rw [← T.evalBehavior_restrictInfoSet hP, ← T.evalBehavior_restrictInfoSet hP, hupd]
    exact hN.2 i _ fun h => hγ h.val

/-- Existence of a behavioral Nash equilibrium in any extensive game on a finite tree with perfect
recall. Neither the player type nor the information-set types need be finite: only finitely many
players move and only finitely many information sets occur. This is `exists_isBehaviorNash_map`
for the identity map. The proof uses Nash's theorem on a finite game of the players who move,
with pure strategies on the information sets that occur on terminal paths, and Kuhn's theorem. -/
theorem exists_isBehaviorNash [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    [∀ i h, Nonempty (Act i h)] {T : ExtensiveTree ι H Act} (hpr : ∀ i, T.PerfectRecall i) :
    ∃ β : ∀ i, ∀ h : H i, Act i h → ℝ, T.IsBehaviorNash β := by
  obtain ⟨β, hβ⟩ := exists_isBehaviorNash_map hpr (fun _ => id)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ => le_rfl)
  exact ⟨fun i => (β i).val, hβ⟩

end BehaviorNash

section TwoPlayerEquilibrium

variable {H : Bool → Type v} {Act : ∀ i, H i → Type}

open Classical in
/-- `x` is a **sequence-form best response** for player `false` to player `true`'s strategy `y`.
-/
@[expose] noncomputable def ExtensiveTree.IsSeqBestResponseFalse [∀ i h, Fintype (Act i h)]
    (T : ExtensiveTree Bool H Act) (x : SeqVar T false → ℝ) (y : SeqVar T true → ℝ) : Prop :=
  T.IsRealizationPlan false x ∧
    ∀ x', T.IsRealizationPlan false x' →
      x' ⬝ᵥ (T.seqPayoffMat false *ᵥ y) ≤ x ⬝ᵥ (T.seqPayoffMat false *ᵥ y)

open Classical in
/-- `y` is a **sequence-form best response** for player `true` to player `false`'s strategy `x`.
-/
@[expose] noncomputable def ExtensiveTree.IsSeqBestResponseTrue [∀ i h, Fintype (Act i h)]
    (T : ExtensiveTree Bool H Act) (y : SeqVar T true → ℝ) (x : SeqVar T false → ℝ) : Prop :=
  T.IsRealizationPlan true y ∧
    ∀ y', T.IsRealizationPlan true y' →
      x ⬝ᵥ (T.seqPayoffMat true *ᵥ y') ≤ x ⬝ᵥ (T.seqPayoffMat true *ᵥ y)

open Classical in
/-- A pair `(x, y)` of realization plans is a **sequence-form Nash equilibrium**
([vonStengel2007], Sections 3.10–3.11) if each plan maximizes its bilinear payoff against the
other. -/
@[expose] noncomputable def ExtensiveTree.IsSeqNash [∀ i h, Fintype (Act i h)]
    (T : ExtensiveTree Bool H Act) (x : SeqVar T false → ℝ) (y : SeqVar T true → ℝ) : Prop :=
  T.IsSeqBestResponseFalse x y ∧ T.IsSeqBestResponseTrue y x

open Classical in
/-- **Complementarity / KKT characterization of sequence-form best response** for player `false`
([vonStengel2007], Section 3.11, pp. 73–74): under perfect recall, `x` is a sequence-form best
response to `y` iff `x` is a valid realization plan and there exists an information-set multiplier
vector `q` satisfying dual feasibility `T.seqPayoffMat false *ᵥ y ≤ (seqMat T false)ᵀ *ᵥ q` and
complementary slackness. -/
theorem isSeqBestResponseFalse_iff_dual [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} [Fintype (H false)] (hpr : T.PerfectRecall false)
    (x : SeqVar T false → ℝ) (y : SeqVar T true → ℝ) :
    T.IsSeqBestResponseFalse x y ↔
      T.IsRealizationPlan false x ∧
        ∃ q : Option {h : H false // T.OccursInfoSet false h} → ℝ,
          T.seqPayoffMat false *ᵥ y ≤ (seqMat T false)ᵀ *ᵥ q ∧
            ∀ σ, x σ = 0 ∨ ((seqMat T false)ᵀ *ᵥ q) σ = (T.seqPayoffMat false *ᵥ y) σ := by
  have heq : T.IsSeqBestResponseFalse x y ↔
      (T.IsRealizationPlan false x ∧
        ∀ x', T.IsRealizationPlan false x' →
          (T.seqPayoffMat false *ᵥ y) ⬝ᵥ x' ≤ (T.seqPayoffMat false *ᵥ y) ⬝ᵥ x) := by
    simp [ExtensiveTree.IsSeqBestResponseFalse, dotProduct_comm]
  rw [heq]
  exact isRealizationPlan_max_iff_dual hpr x (T.seqPayoffMat false *ᵥ y)

open Classical in
/-- **Complementarity / KKT characterization of sequence-form best response** for player `true`
([vonStengel2007], Section 3.11, p. 74). -/
theorem isSeqBestResponseTrue_iff_dual [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} [Fintype (H true)] (hpr : T.PerfectRecall true)
    (y : SeqVar T true → ℝ) (x : SeqVar T false → ℝ) :
    T.IsSeqBestResponseTrue y x ↔
      T.IsRealizationPlan true y ∧
        ∃ p : Option {h : H true // T.OccursInfoSet true h} → ℝ,
          (T.seqPayoffMat true)ᵀ *ᵥ x ≤ (seqMat T true)ᵀ *ᵥ p ∧
            ∀ τ, y τ = 0 ∨ ((seqMat T true)ᵀ *ᵥ p) τ = ((T.seqPayoffMat true)ᵀ *ᵥ x) τ := by
  have hobj_eq : ∀ y' : SeqVar T true → ℝ,
      x ⬝ᵥ (T.seqPayoffMat true *ᵥ y') = ((T.seqPayoffMat true)ᵀ *ᵥ x) ⬝ᵥ y' := fun y' => by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have heq : T.IsSeqBestResponseTrue y x ↔
      (T.IsRealizationPlan true y ∧
        ∀ y', T.IsRealizationPlan true y' →
          ((T.seqPayoffMat true)ᵀ *ᵥ x) ⬝ᵥ y' ≤ ((T.seqPayoffMat true)ᵀ *ᵥ x) ⬝ᵥ y) := by
    simp only [ExtensiveTree.IsSeqBestResponseTrue, hobj_eq]
  rw [heq]
  exact isRealizationPlan_max_iff_dual hpr y ((T.seqPayoffMat true)ᵀ *ᵥ x)

open Classical in
/-- **Sequence-form complementarity / LCP characterization of two-player Nash equilibria**
([vonStengel2007], Theorem 3.14, Section 3.11, p. 74): `(x, y)` is a sequence-form Nash equilibrium
iff `(x, y)` are valid realization plans paired with dual multipliers `(q, p)` satisfying dual
feasibility and complementary slackness. -/
theorem isSeqNash_iff_complementarity [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} [Fintype (H false)] [Fintype (H true)]
    (hpr : ∀ i, T.PerfectRecall i) (x : SeqVar T false → ℝ) (y : SeqVar T true → ℝ) :
    T.IsSeqNash x y ↔
      T.IsRealizationPlan false x ∧ T.IsRealizationPlan true y ∧
        ∃ (q : Option {h : H false // T.OccursInfoSet false h} → ℝ)
          (p : Option {h : H true // T.OccursInfoSet true h} → ℝ),
          T.seqPayoffMat false *ᵥ y ≤ (seqMat T false)ᵀ *ᵥ q ∧
            (T.seqPayoffMat true)ᵀ *ᵥ x ≤ (seqMat T true)ᵀ *ᵥ p ∧
            (∀ σ, x σ = 0 ∨ ((seqMat T false)ᵀ *ᵥ q) σ = (T.seqPayoffMat false *ᵥ y) σ) ∧
            (∀ τ, y τ = 0 ∨ ((seqMat T true)ᵀ *ᵥ p) τ = ((T.seqPayoffMat true)ᵀ *ᵥ x) τ) := by
  rw [ExtensiveTree.IsSeqNash, isSeqBestResponseFalse_iff_dual (hpr false),
    isSeqBestResponseTrue_iff_dual (hpr true)]
  constructor
  · rintro ⟨⟨hx, q, hq, hcsx⟩, ⟨hy, p, hp, hcsy⟩⟩
    exact ⟨hx, hy, q, p, hq, hp, hcsx, hcsy⟩
  · rintro ⟨hx, hy, q, p, hq, hp, hcsx, hcsy⟩
    exact ⟨⟨hx, q, hq, hcsx⟩, ⟨hy, p, hp, hcsy⟩⟩

/-- **Mixed Nash equilibria equal sequence-form Nash equilibria** ([vonStengel2007], §3.10): under
perfect recall for both players, a mixed strategy profile `μ` is a mixed Nash equilibrium of
`T.toCostGame` iff its induced realization plans `(x, y)` form a sequence-form Nash equilibrium. -/
theorem isMixedNash_toCostGame_iff_isSeqNash [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)] {T : ExtensiveTree Bool H Act}
    (hpr : ∀ i, T.PerfectRecall i) (μ : ∀ i, PureStrategy H Act i → ℝ) :
    T.toCostGame.IsMixedNash μ ↔
      (∀ i, IsMixedStrategy (μ i)) ∧
        T.IsSeqNash (T.mixedToRealizationPlan false (μ false))
          (T.mixedToRealizationPlan true (μ true)) := by
  classical
  refine ⟨fun ⟨hmix, hopt⟩ => ⟨hmix, ?_⟩, fun ⟨hmix, hbr0, hbr1⟩ => ⟨hmix, fun i s => ?_⟩⟩
  · have hnash := CostGame.IsMixedNash.expectedCost_le_update ⟨hmix, hopt⟩
    refine ⟨⟨isRealizationPlan_mixedToRealizationPlan (hpr false) (hmix false), fun x' hx' => ?_⟩,
        ⟨isRealizationPlan_mixedToRealizationPlan (hpr true) (hmix true), fun y' hy' => ?_⟩⟩
    · obtain ⟨μ', hμ', hplan'⟩ := exists_mixed_of_isRealizationPlan (hpr false) hx'
      have hdev := hnash false hμ'
      rw [T.toCostGame_expectedCost, T.toCostGame_expectedCost, neg_le_neg_iff,
        evalMixed_eq_seqPayoffMat, evalMixed_eq_seqPayoffMat] at hdev
      update_simp using hplan' ▸ hdev
    · obtain ⟨μ', hμ', hplan'⟩ := exists_mixed_of_isRealizationPlan (hpr true) hy'
      have hdev := hnash true hμ'
      rw [T.toCostGame_expectedCost, T.toCostGame_expectedCost, neg_le_neg_iff,
        evalMixed_eq_seqPayoffMat, evalMixed_eq_seqPayoffMat] at hdev
      update_simp using hplan' ▸ hdev
  · have hsum_s : ∑ b, (Pi.single (M := fun _ => ℝ) s (1 : ℝ)) b = ∑ b, μ i b := by
      rw [sum_eq_single s (fun _ _ hb => Pi.single_eq_of_ne hb _) (fun h => absurd (mem_univ s) h),
        Pi.single_eq_same, (hmix i).sum_eq_one]
    have hupd_eval : T.toCostGame.deviationCost μ i s =
        T.toCostGame.expectedCost (Function.update μ i (Pi.single s (1 : ℝ))) i := by
      rw [← CostGame.sum_mul_deviationCost_eq_expectedCost T.toCostGame _
        (by rw [Function.update_self, hsum_s, (hmix i).sum_eq_one])]
      simp_rw [CostGame.deviationCost_update_self T.toCostGame μ hsum_s]
      simp [Function.update_self, Pi.single_apply]
    rw [hupd_eval, T.toCostGame_expectedCost, T.toCostGame_expectedCost, neg_le_neg_iff,
      evalMixed_eq_seqPayoffMat, evalMixed_eq_seqPayoffMat]
    cases i
    · simpa only [Function.update_self, Function.update_of_ne (by decide : (true : Bool) ≠ false)]
        using hbr0.2 _
          (isRealizationPlan_mixedToRealizationPlan (hpr false) (isMixedStrategy_single s))
    · simpa only [Function.update_self, Function.update_of_ne (by decide : (false : Bool) ≠ true)]
        using hbr1.2 _
          (isRealizationPlan_mixedToRealizationPlan (hpr true) (isMixedStrategy_single s))

/-- **Behavioral Nash equilibria equal sequence-form Nash equilibria** ([vonStengel2007], §3.10):
under perfect recall for both players, `β` is a behavioral Nash equilibrium iff its induced
realization plans form a sequence-form Nash equilibrium. -/
theorem isBehaviorNash_iff_isSeqNash [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} (hpr : ∀ i, T.PerfectRecall i)
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    T.IsBehaviorNash β ↔
      (∀ i, IsBehaviorStrategy (β i)) ∧
        T.IsSeqNash (T.behaviorToRealizationPlan false (β false))
          (T.behaviorToRealizationPlan true (β true)) := by
  classical
  refine ⟨fun ⟨hbeh, hopt⟩ => ⟨hbeh,
      ⟨⟨isRealizationPlan_behaviorToRealizationPlan (hpr false) (hbeh false), fun x' hx' => ?_⟩,
       ⟨isRealizationPlan_behaviorToRealizationPlan (hpr true) (hbeh true), fun y' hy' => ?_⟩⟩⟩,
    fun ⟨hbeh, hbr0, hbr1⟩ => ⟨hbeh, fun i β' hβ' => ?_⟩⟩
  · have hdev := hopt false _ (isBehaviorStrategy_realizationPlanToBehavior (hpr false) hx')
    simpa only [evalBehavior_eq_seqPayoffMat, Function.update_self,
      Function.update_of_ne (by decide : (true : Bool) ≠ false),
      behaviorToRealizationPlan_realizationPlanToBehavior (hpr false) hx'] using hdev
  · have hdev := hopt true _ (isBehaviorStrategy_realizationPlanToBehavior (hpr true) hy')
    simpa only [evalBehavior_eq_seqPayoffMat, Function.update_self,
      Function.update_of_ne (by decide : (false : Bool) ≠ true),
      behaviorToRealizationPlan_realizationPlanToBehavior (hpr true) hy'] using hdev
  · rw [evalBehavior_eq_seqPayoffMat, evalBehavior_eq_seqPayoffMat]
    cases i
    · simpa only [Function.update_self, Function.update_of_ne (by decide : (true : Bool) ≠ false)]
        using hbr0.2 _ (isRealizationPlan_behaviorToRealizationPlan (hpr false) hβ')
    · simpa only [Function.update_self, Function.update_of_ne (by decide : (false : Bool) ≠ true)]
        using hbr1.2 _ (isRealizationPlan_behaviorToRealizationPlan (hpr true) hβ')

/-- Existence of a sequence-form Nash equilibrium in any finite two-player extensive game with
perfect recall ([vonStengel2007], Sections 3.10–3.11). -/
theorem exists_isSeqNash [∀ i, Finite (H i)] [∀ i h, Fintype (Act i h)]
    [∀ i h, Nonempty (Act i h)] {T : ExtensiveTree Bool H Act}
    (hpr : ∀ i, T.PerfectRecall i) :
    ∃ x y, T.IsSeqNash x y := by
  classical
  let _ : ∀ i, Fintype (H i) := fun i => Fintype.ofFinite (H i)
  obtain ⟨μ, hμ⟩ := CostGame.exists_isMixedNash (G := T.toCostGame)
  exact ⟨_, _, ((isMixedNash_toCostGame_iff_isSeqNash hpr μ).1 hμ).2⟩

private theorem isBehaviorNash_of_isSeqNash [∀ i h, Fintype (Act i h)]
    [∀ i h, Nonempty (Act i h)] {T : ExtensiveTree Bool H Act} (hpr : ∀ i, T.PerfectRecall i)
    {x : SeqVar T false → ℝ} {y : SeqVar T true → ℝ} (hnash : T.IsSeqNash x y) :
    ∃ β : ∀ i, ∀ h : H i, Act i h → ℝ,
      T.IsBehaviorNash β ∧ T.evalBehavior β false = x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) := by
  let β : ∀ i, ∀ h : H i, Act i h → ℝ := fun
    | false => T.realizationPlanToBehavior false (hpr false) x
    | true => T.realizationPlanToBehavior true (hpr true) y
  have hbeh : ∀ i, IsBehaviorStrategy (β i) := fun
    | false => isBehaviorStrategy_realizationPlanToBehavior (hpr false) hnash.1.1
    | true => isBehaviorStrategy_realizationPlanToBehavior (hpr true) hnash.2.1
  have hx_eq : T.behaviorToRealizationPlan false (β false) = x :=
    behaviorToRealizationPlan_realizationPlanToBehavior (hpr false) hnash.1.1
  have hy_eq : T.behaviorToRealizationPlan true (β true) = y :=
    behaviorToRealizationPlan_realizationPlanToBehavior (hpr true) hnash.2.1
  refine ⟨β, (isBehaviorNash_iff_isSeqNash hpr β).2 ⟨hbeh, ?_⟩, ?_⟩
  · rw [hx_eq, hy_eq]
    exact hnash
  · rw [evalBehavior_eq_seqPayoffMat, hx_eq, hy_eq]

end TwoPlayerEquilibrium

section ZeroSumLP

variable {H : Bool → Type v} {Act : ∀ i, H i → Type}

/-- A two-player extensive-form game is **zero-sum** ([vonStengel2007], Section 3.11, p. 73) if the
players' payoffs sum to `0` at every terminal leaf. -/
@[expose] def ExtensiveTree.IsZeroSum (T : ExtensiveTree Bool H Act) : Prop :=
  ∀ z : Terminal T, z.payoff false + z.payoff true = 0

namespace ExtensiveTree.IsZeroSum

open Classical in
private theorem realizationProbBehavior_eq_one_of_forall {i : Bool}
    (β : ∀ h : H i, Act i h → ℝ) :
    ∀ {l : Seq H Act i}, (∀ p ∈ l, β p.1 p.2 = 1) → realizationProbBehavior β l = 1
  | [], _ => by simp
  | p :: l, hl => by
      rw [realizationProbBehavior_cons, hl p List.mem_cons_self, one_mul]
      exact realizationProbBehavior_eq_one_of_forall β fun q hq =>
        hl q (List.mem_cons_of_mem _ hq)

open Classical in
private theorem realizationProbBehavior_eq_zero_of_exists {i : Bool}
    (β : ∀ h : H i, Act i h → ℝ) :
    ∀ {l : Seq H Act i} {q : Choice H Act i},
      q ∈ l → β q.1 q.2 = 0 → realizationProbBehavior β l = 0
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | p :: l, q, hmem, hq0 => by
      rw [realizationProbBehavior_cons]
      rcases List.mem_cons.1 hmem with rfl | hmem'
      · rw [hq0, zero_mul]
      · rw [realizationProbBehavior_eq_zero_of_exists β hmem' hq0, mul_zero]

open Classical in
private theorem realizationProbBehavior_congr {i : Bool}
    (β₁ β₀ : ∀ h : H i, Act i h → ℝ) :
    ∀ {l : Seq H Act i},
      (∀ p ∈ l, β₁ p.1 p.2 = β₀ p.1 p.2) →
      realizationProbBehavior β₁ l = realizationProbBehavior β₀ l
  | [], _ => by simp
  | p :: l, h => by
      rw [realizationProbBehavior_cons, realizationProbBehavior_cons,
        h p List.mem_cons_self,
        realizationProbBehavior_congr β₁ β₀ fun q hq => h q (List.mem_cons_of_mem _ hq)]

open Classical in
private theorem exists_behavior_diff_eq_single [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} {i : Bool} (hpr : T.PerfectRecall i) (σ : SeqVar T i) :
    (σ.val = [] ∧ T.behaviorToRealizationPlan i (fun _ _ => 0) = Pi.single σ (1 : ℝ)) ∨
      ∃ β₁ β₀ : ∀ h : H i, Act i h → ℝ,
        T.behaviorToRealizationPlan i β₁ - T.behaviorToRealizationPlan i β₀ =
          Pi.single σ (1 : ℝ) := by
  by_cases hnil : σ.val = []
  · refine .inl ⟨hnil, funext fun τ => ?_⟩
    simp only [ExtensiveTree.behaviorToRealizationPlan_apply, Pi.single_apply]
    by_cases hτ : τ = σ
    · subst hτ
      simp [hnil]
    · cases ht : τ.val with
      | nil => exact absurd (Subtype.ext (ht.trans hnil.symm)) hτ
      | cons _ _ => simp [hτ]
  · obtain ⟨⟨h₀, hh₀⟩, a₀, rfl⟩ := exists_infoSeqExt_of_seqVar_ne_nil hpr σ hnil
    let target : Seq H Act i := T.infoSeq i h₀ ++ [⟨h₀, a₀⟩]
    let β₁ : ∀ h : H i, Act i h → ℝ := fun h a =>
      if (⟨h, a⟩ : Choice H Act i) ∈ target then 1 else 0
    let β₀ : ∀ h : H i, Act i h → ℝ := fun h a =>
      if (⟨h, a⟩ : Choice H Act i) ∈ target ∧ (⟨h, a⟩ : Choice H Act i) ≠ ⟨h₀, a₀⟩ then 1 else 0
    refine .inr ⟨β₁, β₀, funext fun τ => ?_⟩
    simp only [Pi.sub_apply, ExtensiveTree.behaviorToRealizationPlan_apply, Pi.single_apply]
    by_cases hτ : τ = SeqVar.infoSeqExt hpr hh₀ a₀
    · rw [hτ]
      simp only [↓reduceIte, SeqVar.infoSeqExt_val]
      change realizationProbBehavior β₁ target - realizationProbBehavior β₀ target = 1
      rw [realizationProbBehavior_eq_one_of_forall β₁ fun p hp => by simp [β₁, hp],
        realizationProbBehavior_eq_zero_of_exists β₀ (by simp [target] : ⟨h₀, a₀⟩ ∈ target)
          (by simp [β₀]), sub_zero]
    · simp only [hτ, ↓reduceIte]
      by_cases hall : ∀ p ∈ τ.val, p ∈ target
      · by_cases hmem : (⟨h₀, a₀⟩ : Choice H Act i) ∈ τ.val
        · exfalso
          obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.1 hmem
          obtain ⟨z, rem, hz⟩ := τ.property
          obtain ⟨v, hv, hpre⟩ := z.exists_node_of_seq_append pre (post ++ rem) h₀ a₀
            (by rw [← hz, hsplit, List.append_assoc, List.cons_append])
          have hpre_eq : pre = T.infoSeq i h₀ := hpre.symm.trans (hpr.playerSeq_eq_infoSeq hv)
          cases post with
          | nil => exact hτ (Subtype.ext (by rw [SeqVar.infoSeqExt_val, hsplit, hpre_eq]))
          | cons q post' =>
            have hq_mem : q ∈ τ.val := by
              rw [hsplit]
              simp
            have hq_fst : q.1 ∈ target.map Sigma.fst := List.mem_map.2 ⟨q, hall q hq_mem, rfl⟩
            have hzn := hpr.noRepeatedInfoSet z
            rw [← hz, List.map_append] at hzn
            have hnodup : (τ.val.map Sigma.fst).Nodup := List.Nodup.of_append_left hzn
            have hsplit' : τ.val = target ++ q :: post' := by
              rw [hsplit, hpre_eq]
              simp [target, List.append_assoc]
            rw [hsplit', List.map_append, List.nodup_append] at hnodup
            exact hnodup.2.2 q.1 hq_fst q.1 List.mem_cons_self rfl
        · rw [realizationProbBehavior_congr β₁ β₀ fun ⟨ph, pa⟩ hp => by
            have hne : (⟨ph, pa⟩ : Choice H Act i) ≠ ⟨h₀, a₀⟩ := fun h => hmem (h ▸ hp)
            dsimp only [β₁, β₀]
            exact if_congr (and_iff_left hne).symm rfl rfl, sub_self]
      · push Not at hall
        obtain ⟨q, hq_mem, hq_not⟩ := hall
        rw [realizationProbBehavior_eq_zero_of_exists β₁ hq_mem (by simp [β₁, hq_not]),
          realizationProbBehavior_eq_zero_of_exists β₀ hq_mem (by simp [β₀, hq_not]), sub_self]

theorem evalBehavior_true [∀ i h, Fintype (Act i h)] {T : ExtensiveTree Bool H Act}
    (hzs : T.IsZeroSum) (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    T.evalBehavior β true = -T.evalBehavior β false := by
  rw [T.evalBehavior_eq_sum_terminal β true, T.evalBehavior_eq_sum_terminal β false,
    ← sum_neg_distrib]
  exact sum_congr rfl fun z _ => by rw [eq_neg_of_add_eq_zero_right (hzs z), mul_neg]

theorem evalMixed_true [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [∀ i h, Fintype (Act i h)]
    {T : ExtensiveTree Bool H Act} (hzs : T.IsZeroSum) (μ : ∀ i, PureStrategy H Act i → ℝ) :
    T.evalMixed μ true = -T.evalMixed μ false := by
  rw [T.evalMixed_eq_sum_terminal μ true, T.evalMixed_eq_sum_terminal μ false, ← sum_neg_distrib]
  exact sum_congr rfl fun z _ => by rw [eq_neg_of_add_eq_zero_right (hzs z), mul_neg]

open Classical in
theorem seqPayoffMat_true_of_perfectRecall [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} (hpr : ∀ i, T.PerfectRecall i) (hzs : T.IsZeroSum) :
    T.seqPayoffMat true = -T.seqPayoffMat false := by
  let Smat := T.seqPayoffMat false + T.seqPayoffMat true
  have hbilin : ∀ (β₀ : ∀ h : H false, Act false h → ℝ) (β₁ : ∀ h : H true, Act true h → ℝ),
      (T.behaviorToRealizationPlan false β₀) ⬝ᵥ
        (Smat *ᵥ T.behaviorToRealizationPlan true β₁) = 0 := fun β₀ β₁ => by
    let β : ∀ i, ∀ h : H i, Act i h → ℝ := fun | false => β₀ | true => β₁
    have h0 := evalBehavior_eq_seqPayoffMat T β false
    have h1 := evalBehavior_eq_seqPayoffMat T β true
    have hsum := hzs.evalBehavior_true β
    dsimp [β] at h0 h1 hsum
    rw [add_mulVec, dotProduct_add]; linarith
  have hright : ∀ (β₀ : ∀ h : H false, Act false h → ℝ) (σ₁ : SeqVar T true),
      (T.behaviorToRealizationPlan false β₀) ⬝ᵥ (Smat *ᵥ Pi.single σ₁ (1 : ℝ)) = 0 :=
    fun β₀ σ₁ => by
      rcases exists_behavior_diff_eq_single (hpr true) σ₁ with ⟨_, h0⟩ | ⟨γ₁, γ₀, hdiff⟩
      · rw [← h0, hbilin β₀ (fun _ _ => 0)]
      · rw [← hdiff, mulVec_sub, dotProduct_sub, hbilin β₀ γ₁, hbilin β₀ γ₀, sub_zero]
  ext σ₀ σ₁
  have hzero : Smat σ₀ σ₁ = 0 := by
    rw [← show (Pi.single σ₀ (1 : ℝ)) ⬝ᵥ (Smat *ᵥ Pi.single σ₁ (1 : ℝ)) = Smat σ₀ σ₁ by simp]
    rcases exists_behavior_diff_eq_single (hpr false) σ₀ with ⟨_, h0⟩ | ⟨β₁, β₀, hdiff⟩
    · rw [← h0, hright _ σ₁]
    · rw [← hdiff, sub_dotProduct, hright β₁ σ₁, hright β₀ σ₁, sub_zero]
  simp only [Smat, Matrix.add_apply, Matrix.neg_apply] at hzero ⊢
  linarith

open Classical in
/-- One-sided lower weak duality for player `false`'s maximin sequence-form LP: any realization
plan `y` for player `true` satisfies `q none ≤ x ⬝ᵥ (T.seqPayoffMat false *ᵥ y)` whenever
`(seqMat T true)ᵀ *ᵥ q ≤ (T.seqPayoffMat false)ᵀ *ᵥ x`. -/
theorem seq_weak_duality_lower [∀ i h, Fintype (Act i h)] {T : ExtensiveTree Bool H Act}
    [Fintype (H true)]
    {x : SeqVar T false → ℝ} {y : SeqVar T true → ℝ}
    {q : Option {h : H true // T.OccursInfoSet true h} → ℝ}
    (hy : T.IsRealizationPlan true y)
    (hq : (seqMat T true)ᵀ *ᵥ q ≤ (T.seqPayoffMat false)ᵀ *ᵥ x) :
    q none ≤ x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  exact hy.le_dotProduct hq

open Classical in
/-- **Weak duality** between player `false`'s maximin sequence-form LP and player `true`'s
minimax sequence-form LP ([vonStengel2007], Section 3.11, p. 73). -/
theorem seq_weak_duality [∀ i h, Fintype (Act i h)] {T : ExtensiveTree Bool H Act}
    [Fintype (H false)] [Fintype (H true)]
    {x : SeqVar T false → ℝ} {y : SeqVar T true → ℝ}
    {q : Option {h : H true // T.OccursInfoSet true h} → ℝ}
    {p : Option {h : H false // T.OccursInfoSet false h} → ℝ}
    (hx : T.IsRealizationPlan false x) (hy : T.IsRealizationPlan true y)
    (hq : (seqMat T true)ᵀ *ᵥ q ≤ (T.seqPayoffMat false)ᵀ *ᵥ x)
    (hp : T.seqPayoffMat false *ᵥ y ≤ (seqMat T false)ᵀ *ᵥ p) :
    q none ≤ x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) ∧
      x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) ≤ p none :=
  ⟨seq_weak_duality_lower hy hq, hx.dotProduct_le hp⟩

open Classical in
/-- Any primal-feasible pair `(x, q)` and dual-feasible pair `(y, p)` of the zero-sum sequence-form
LP pair ([vonStengel2007], Theorem 3.13, Section 3.11, p. 73) with equal objective values
`q none = p none` form a sequence-form Nash equilibrium `(x, y)` with payoff
`x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) = q none`. -/
theorem isSeqNash_of_seq_lp_eq [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} [Fintype (H false)] [Fintype (H true)]
    (hpr : ∀ i, T.PerfectRecall i) (hzs : T.IsZeroSum)
    {x : SeqVar T false → ℝ} {y : SeqVar T true → ℝ}
    {q : Option {h : H true // T.OccursInfoSet true h} → ℝ}
    {p : Option {h : H false // T.OccursInfoSet false h} → ℝ}
    (hx : T.IsRealizationPlan false x) (hy : T.IsRealizationPlan true y)
    (hq : (seqMat T true)ᵀ *ᵥ q ≤ (T.seqPayoffMat false)ᵀ *ᵥ x)
    (hp : T.seqPayoffMat false *ᵥ y ≤ (seqMat T false)ᵀ *ᵥ p)
    (hqp : q none = p none) :
    T.IsSeqNash x y ∧ x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) = q none := by
  have hmid : x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) = q none :=
    le_antisymm (hqp ▸ hx.dotProduct_le hp) (seq_weak_duality_lower hy hq)
  refine ⟨⟨⟨hx, fun x' hx' => hmid ▸ hqp ▸ hx'.dotProduct_le hp⟩, ⟨hy, fun y' hy' => ?_⟩⟩, hmid⟩
  rw [hzs.seqPayoffMat_true_of_perfectRecall hpr, neg_mulVec, dotProduct_neg, neg_mulVec,
    dotProduct_neg, neg_le_neg_iff, hmid]
  exact seq_weak_duality_lower hy' hq

open Classical in
/-- **Zero-sum sequence-form LP minimax theorem** ([vonStengel2007], Theorem 3.13, Section 3.11,
p. 73): in a two-player zero-sum extensive-form game with perfect recall, the sequence-form LP pair
`max { q none | x ≥ 0, E₁ x = e₁, E₂ᵀ q ≤ Aᵀ x }` and
`min { p none | y ≥ 0, E₂ y = e₂, A y ≤ E₁ᵀ p }` attains a common optimal value `v`, and any
optimal solutions `(x*, q*)`, `(y*, p*)` form a sequence-form Nash equilibrium / minimax saddle
point with value `x* ⬝ᵥ A *ᵥ y* = v`. Proved directly from LP duality without fixed-point
theorems; see `isSeqNash_iff_exists_seq_lp_optimal` for the converse characterization. -/
theorem exists_seq_lp_minimax [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} [Fintype (H false)] [Fintype (H true)]
    (hpr : ∀ i, T.PerfectRecall i) (hzs : T.IsZeroSum) :
    ∃ v x y q p,
      T.IsRealizationPlan false x ∧ T.IsRealizationPlan true y ∧
      (seqMat T true)ᵀ *ᵥ q ≤ (T.seqPayoffMat false)ᵀ *ᵥ x ∧
      T.seqPayoffMat false *ᵥ y ≤ (seqMat T false)ᵀ *ᵥ p ∧
      x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) = v ∧ q none = v ∧ p none = v ∧
      T.IsSeqNash x y ∧
      IsGreatest
        ((fun u : (SeqVar T false → ℝ) × (Option {h : H true // T.OccursInfoSet true h} → ℝ) =>
          u.2 none) '' {u | T.IsRealizationPlan false u.1 ∧
            (seqMat T true)ᵀ *ᵥ u.2 ≤ (T.seqPayoffMat false)ᵀ *ᵥ u.1}) v ∧
      IsLeast
        ((fun w : (SeqVar T true → ℝ) × (Option {h : H false // T.OccursInfoSet false h} → ℝ) =>
          w.2 none) '' {w | T.IsRealizationPlan true w.1 ∧
            T.seqPayoffMat false *ᵥ w.1 ≤ (seqMat T false)ᵀ *ᵥ w.2}) v ∧
      (∀ x' y' q' p',
        T.IsRealizationPlan false x' → T.IsRealizationPlan true y' →
        (seqMat T true)ᵀ *ᵥ q' ≤ (T.seqPayoffMat false)ᵀ *ᵥ x' →
        T.seqPayoffMat false *ᵥ y' ≤ (seqMat T false)ᵀ *ᵥ p' →
        q' none = v → p' none = v →
        T.IsSeqNash x' y' ∧ x' ⬝ᵥ (T.seqPayoffMat false *ᵥ y') = v) := by
  classical
  let E₂ := seqMat T true
  let A₀ := T.seqPayoffMat false
  -- the maximin LP in the variables `(x, q)`: `x` is a realization plan and `E₂ᵀ q ≤ A₀ᵀ x`
  let M := fromRows (fromCols (planMat T false) 0) (fromCols (-A₀ᵀ) E₂ᵀ)
  have hM : ∀ x q, M *ᵥ Sum.elim x q ≤ Sum.elim (planRhs T false) 0 ↔
      T.IsRealizationPlan false x ∧ E₂ᵀ *ᵥ q ≤ A₀ᵀ *ᵥ x := fun x q => by
    simp only [M, fromRows_mulVec, fromCols_mulVec_sumElim, Sum.elim_le_elim_iff, zero_mulVec,
      add_zero, planMat_mulVec_le_iff, neg_mulVec, neg_add_nonpos_iff]
  have hobj : ∀ (x : SeqVar T false → ℝ) q, Sum.elim 0 (seqRhs T true) ⬝ᵥ Sum.elim x q = q none :=
      fun x q => by
    rw [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add, seqRhs_dotProduct]
  -- a feasible point `(x₀, -q₀)`, and a feasible point `(y₀, p₀)` of the minimax LP bounding it
  let x₀ := T.pureToRealizationPlan false fun _ => Classical.arbitrary _
  let y₀ := T.pureToRealizationPlan true fun _ => Classical.arbitrary _
  have hy₀ : T.IsRealizationPlan true y₀ := isRealizationPlan_pureToRealizationPlan (hpr true) _
  obtain ⟨q₀, hq₀⟩ := exists_seqMat_transpose_mulVec_ge (hpr true) (-(A₀ᵀ *ᵥ x₀))
  obtain ⟨p₀, hp₀⟩ := exists_seqMat_transpose_mulVec_ge (hpr false) (A₀ *ᵥ y₀)
  obtain ⟨u, w, hu, hw, hwM, hwu⟩ := exists_dual_eq_of_bddAbove M _ (Sum.elim 0 (seqRhs T true))
    ⟨Sum.elim x₀ (-q₀), (hM _ _).2 ⟨isRealizationPlan_pureToRealizationPlan (hpr false) _,
      by rw [mulVec_neg]; exact neg_le.1 hq₀⟩⟩
    ⟨p₀ none, Set.forall_mem_image.2 fun u hu => by
      obtain ⟨hx, hq⟩ := (hM _ _).1 (by rw [Sum.elim_comp_inl_inr]; exact hu)
      rw [← Sum.elim_comp_inl_inr u, hobj]
      exact (seq_weak_duality_lower hy₀ hq).trans (hx.dotProduct_le hp₀)⟩
  -- the optimal `u = (x, q)` and the optimal dual multipliers `w = (w₁, y)`
  obtain ⟨x, q, rfl⟩ : ∃ x q, u = Sum.elim x q := ⟨_, _, (Sum.elim_comp_inl_inr u).symm⟩
  obtain ⟨w₁, y, rfl⟩ : ∃ w₁ y, w = Sum.elim w₁ y := ⟨_, _, (Sum.elim_comp_inl_inr w).symm⟩
  rw [hM] at hu
  simp only [M, sumElim_vecMul_fromRows, vecMul_fromCols, vecMul_zero, vecMul_neg,
    vecMul_transpose, ← Sum.elim_add_add, Sum.elim_eq_iff, zero_add] at hwM
  have hy : T.IsRealizationPlan true y := ⟨fun τ => hw (.inr τ), hwM.2⟩
  obtain ⟨p, hp, hwp⟩ := exists_vecMul_planMat_le (w := w₁) fun r => hw (.inl r)
  rw [add_neg_eq_zero.1 hwM.1] at hp
  simp only [sumElim_dotProduct_sumElim, dotProduct_zero, add_zero, hwp, hobj] at hwu
  obtain ⟨hnash, hmid⟩ := hzs.isSeqNash_of_seq_lp_eq hpr hu.1 hy hu.2 hp hwu.symm
  refine ⟨q none, x, y, q, p, hu.1, hy, hu.2, hp, hmid, rfl, hwu, hnash,
    ⟨⟨(x, q), hu, rfl⟩, ?_⟩, ⟨⟨(y, p), ⟨hy, hp⟩, hwu⟩, ?_⟩,
    fun _ _ _ _ hx' hy' hq' hp' hqv hpv =>
      hqv ▸ hzs.isSeqNash_of_seq_lp_eq hpr hx' hy' hq' hp' (hqv.trans hpv.symm)⟩
  · rintro _ ⟨⟨x', q'⟩, hxq, rfl⟩
    exact ((seq_weak_duality_lower hy hxq.2).trans (hxq.1.dotProduct_le hp)).trans_eq hwu
  · rintro _ ⟨⟨y', p'⟩, ⟨hy', hp'⟩, rfl⟩
    exact (seq_weak_duality_lower hy' hu.2).trans (hu.1.dotProduct_le hp')

open Classical in
/-- **LP optimality characterization of zero-sum sequence-form Nash equilibria** ([vonStengel2007],
Theorem 3.13, Section 3.11, p. 73): in a two-player zero-sum extensive-form game with perfect
recall, `(x, y)` is a sequence-form Nash equilibrium iff `x` extends to an optimal solution
`(x, q)` of the maximin sequence-form LP and `y` extends to an optimal solution `(y, p)` of the
minimax sequence-form LP. -/
theorem isSeqNash_iff_exists_seq_lp_optimal [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} [Fintype (H false)] [Fintype (H true)]
    (hpr : ∀ i, T.PerfectRecall i) (hzs : T.IsZeroSum)
    (x : SeqVar T false → ℝ) (y : SeqVar T true → ℝ) :
    T.IsSeqNash x y ↔
      (∃ q : Option {h : H true // T.OccursInfoSet true h} → ℝ,
        T.IsRealizationPlan false x ∧
        (seqMat T true)ᵀ *ᵥ q ≤ (T.seqPayoffMat false)ᵀ *ᵥ x ∧
        IsGreatest
          ((fun u : (SeqVar T false → ℝ) × (Option {h : H true // T.OccursInfoSet true h} → ℝ) =>
            u.2 none) '' {u | T.IsRealizationPlan false u.1 ∧
              (seqMat T true)ᵀ *ᵥ u.2 ≤ (T.seqPayoffMat false)ᵀ *ᵥ u.1}) (q none)) ∧
      (∃ p : Option {h : H false // T.OccursInfoSet false h} → ℝ,
        T.IsRealizationPlan true y ∧
        T.seqPayoffMat false *ᵥ y ≤ (seqMat T false)ᵀ *ᵥ p ∧
        IsLeast
          ((fun w : (SeqVar T true → ℝ) × (Option {h : H false // T.OccursInfoSet false h} → ℝ) =>
            w.2 none) '' {w | T.IsRealizationPlan true w.1 ∧
              T.seqPayoffMat false *ᵥ w.1 ≤ (seqMat T false)ᵀ *ᵥ w.2}) (p none)) := by
  constructor
  · intro hnash
    obtain ⟨hx, hy, p, q', hp, hq', hcsx, hcsy⟩ := (isSeqNash_iff_complementarity hpr x y).1 hnash
    have hzsA : T.seqPayoffMat true = -T.seqPayoffMat false :=
      hzs.seqPayoffMat_true_of_perfectRecall hpr
    have hq : (seqMat T true)ᵀ *ᵥ (-q') ≤ (T.seqPayoffMat false)ᵀ *ᵥ x := by
      rw [hzsA, transpose_neg, neg_mulVec] at hq'
      rw [mulVec_neg]
      exact neg_le.1 hq'
    have hp_eq : x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) = p none := by
      rw [← hx.dotProduct_seqMat_transpose_mulVec p]
      exact sum_congr rfl fun σ _ => (hcsx σ).elim (fun h0 => by simp [h0]) fun heq => by rw [heq]
    have hq_eq : x ⬝ᵥ (T.seqPayoffMat false *ᵥ y) = (-q') none := by
      have h1 : y ⬝ᵥ ((seqMat T true)ᵀ *ᵥ q') = y ⬝ᵥ ((T.seqPayoffMat true)ᵀ *ᵥ x) :=
        sum_congr rfl fun τ _ => (hcsy τ).elim (fun h0 => by simp [h0]) fun heq => by rw [heq]
      rw [hy.dotProduct_seqMat_transpose_mulVec, hzsA, transpose_neg, neg_mulVec, dotProduct_neg,
        dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec] at h1
      simpa only [Pi.neg_apply, neg_neg] using congrArg Neg.neg h1.symm
    have hqp : (-q') none = p none := hq_eq.symm.trans hp_eq
    refine ⟨⟨-q', hx, hq, ⟨(x, -q'), ⟨hx, hq⟩, rfl⟩, ?_⟩,
      ⟨p, hy, hp, ⟨(y, p), ⟨hy, hp⟩, rfl⟩, ?_⟩⟩
    · rintro _ ⟨⟨x', q''⟩, ⟨hx', hq''⟩, rfl⟩
      exact ((seq_weak_duality_lower hy hq'').trans (hx'.dotProduct_le hp)).trans_eq hqp.symm
    · rintro _ ⟨⟨y', p'⟩, ⟨hy', hp'⟩, rfl⟩
      exact hqp.symm.trans_le ((seq_weak_duality_lower hy' hq).trans (hx.dotProduct_le hp'))
  · rintro ⟨⟨q, hx, hq, hmax⟩, ⟨p, hy, hp, hmin⟩⟩
    obtain ⟨v, _, _, _, _, _, _, _, _, _, _, _, _, hmaxV, hminV, hall⟩ :=
      hzs.exists_seq_lp_minimax hpr
    exact (hall x y q p hx hy hq hp (hmax.unique hmaxV) (hmin.unique hminV)).1

/-- In a zero-sum extensive-form game with perfect recall, LP strong duality also constructs an
explicit minimax behavioral Nash equilibrium profile `β` realizing the minimax game value. -/
theorem exists_behavior_minimax [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree Bool H Act} [Finite (H false)] [Finite (H true)]
    (hpr : ∀ i, T.PerfectRecall i) (hzs : T.IsZeroSum) :
    ∃ (v : ℝ) (β : ∀ i, ∀ h : H i, Act i h → ℝ),
      T.IsBehaviorNash β ∧ T.evalBehavior β false = v ∧ T.evalBehavior β true = -v := by
  classical
  let _ := Fintype.ofFinite (H false)
  let _ := Fintype.ofFinite (H true)
  obtain ⟨v, _, _, _, _, _, _, _, _, hmid, _, _, hnash, _, _, _⟩ := hzs.exists_seq_lp_minimax hpr
  obtain ⟨β, hβ_nash, hev⟩ := isBehaviorNash_of_isSeqNash hpr hnash
  have hev0 : T.evalBehavior β false = v := hev.trans hmid
  exact ⟨v, β, hβ_nash, hev0, by rw [hzs.evalBehavior_true, hev0]⟩

end ExtensiveTree.IsZeroSum

end ZeroSumLP

end Cslib.GameTheory.Extensive
