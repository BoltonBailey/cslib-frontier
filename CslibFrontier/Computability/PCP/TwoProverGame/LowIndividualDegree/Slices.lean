/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Last-coordinate slices of the low individual degree test

Fixing the last coordinate embeds a lower-dimensional point, line, and question into the
original game. When the chosen axis or prefix omits the last coordinate, the line question
lies in that slice. This section isolates the sampling step in the analysis of restricted
strategies in [Ji, Natarajan, Vidick, Wright and Yuen, Lemma 6.6][JNVWY2020LowIndividualDegree].
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Finset
open Cslib.Probability.PMF

variable {F : Type*} {m : ℕ}

/-- Append the fixed coordinate to a point. -/
def appendPoint (x : F) : Point F m ↪ Point F (m + 1) where
  toFun u := Fin.snoc (α := fun _ : Fin (m + 1) => F) u x
  inj' := fun _ _ h => by simpa only [Fin.init_snoc] using congrArg Fin.init h

/-- The slice embedding appends the chosen last coordinate. -/
theorem appendPoint_apply (x : F) (u : Point F m) :
    appendPoint x u = Fin.snoc u x := by
  rfl

@[simp] theorem appendPoint_apply_castSucc (x : F) (u : Point F m) (i : Fin m) :
    appendPoint x u i.castSucc = u i :=
  Fin.snoc_castSucc (α := fun _ : Fin (m + 1) => F) x u i

@[simp] theorem appendPoint_apply_last (x : F) (u : Point F m) :
    appendPoint x u (Fin.last m) = x :=
  Fin.snoc_last (α := fun _ : Fin (m + 1) => F) x u

/-- Append the fixed coordinate to every point on a geometric line. -/
def appendLine (x : F) (L : Finset (Point F m)) : Finset (Point F (m + 1)) :=
  L.map (appendPoint x)

/-- Expanding `appendLine` maps every point of `L` via `appendPoint x`. -/
theorem appendLine_eq (x : F) (L : Finset (Point F m)) :
    appendLine x L = L.map (appendPoint x) := by
  rfl

/-- Include a question in the larger game through a fixed last coordinate. -/
@[expose] def appendQuestion (x : F) : Question F m → Question F (m + 1)
  | .point u => .point (appendPoint x u)
  | .axis L => .axis (appendLine x L)
  | .diagonal L => .diagonal (appendLine x L)

variable [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
theorem appendPoint_affine (x t : F) (u v : Point F m) :
    appendPoint x (u + t • v) = appendPoint x u + t • appendPoint 0 v :=
  funext <| Fin.lastCases (by simp) fun _ => by simp

theorem appendLine_linePoints (x : F) (u v : Point F m) :
    appendLine x (linePoints u v) = linePoints (appendPoint x u) (appendPoint 0 v) := by
  simp [appendLine, linePoints, Finset.map_eq_image, Finset.image_image, Function.comp_def,
    appendPoint_affine]

omit [Fintype F] [DecidableEq F] in
theorem appendPoint_single (i : Fin m) :
    appendPoint (0 : F) (Pi.single i (1 : F)) = Pi.single i.castSucc (1 : F) :=
  funext <| Fin.lastCases (by simp) fun k => by simp [Pi.single_apply]

omit [Fintype F] [DecidableEq F] in
theorem appendPoint_prefixDirection (i : Fin m) (v : Fin (i.val + 1) → F) :
    appendPoint (0 : F) (prefixDirection i v) = prefixDirection i.castSucc v :=
  funext <| Fin.lastCases
    (by simp [prefixDirection, show ¬ m < i.val + 1 by omega])
    (fun _ => by simp [prefixDirection])

omit [DecidableEq F] in
/-- A uniform point is obtained by independently sampling its last coordinate and its prefix. -/
theorem uniformPoint_succ :
    (uniformOfFintype F).bind (fun x => (uniformOfFintype (Point F m)).map (appendPoint x)) =
      uniformOfFintype (Point F (m + 1)) := by
  simp only [← uniformOfFintype_map_equiv (Fin.snocEquiv fun _ : Fin (m + 1) => F),
    ← uniformOfFintype_prod, PMF.map_bind, PMF.map_comp]
  rfl

omit [DecidableEq F] in
/-- The score averaged over the self-consistency branch equals the average of its scores
on the slices. -/
theorem consistencyQuestions_slices
    (score : Question F (m + 1) × Question F (m + 1) → ℝ) :
    (∑ q, ((consistencyQuestions (F := F) (m := m + 1)) q).toReal * score q) =
      ∑ x, (uniformOfFintype F x).toReal *
        ∑ q, ((consistencyQuestions (F := F) (m := m)) q).toReal *
          score (appendQuestion x q.1, appendQuestion x q.2) := by
  simp only [consistencyQuestions, sum_map_mul, ← uniformPoint_succ, sum_bind_mul, appendQuestion]

omit [DecidableEq F] in
private theorem sum_point_index_slices_le {n : ℕ}
    (f : Point F (n + 2) → Fin (n + 2) → ℝ) (hf : ∀ u i, 0 ≤ f u i) :
    (n + 1 : ℝ) * (∑ x, (uniformOfFintype F x).toReal *
      ∑ u, (uniformOfFintype (Point F (n + 1)) u).toReal *
        ∑ i : Fin (n + 1), (uniformOfFintype (Fin (n + 1)) i).toReal *
          f (appendPoint x u) i.castSucc) ≤
    (n + 2 : ℝ) * (∑ u, (uniformOfFintype (Point F (n + 2)) u).toReal *
      ∑ i, (uniformOfFintype (Fin (n + 2)) i).toReal * f u i) := by
  rw [← uniformPoint_succ (m := n + 1), sum_bind_mul]
  simp only [sum_map_mul, sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← sum_div, mul_div_assoc',
    mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0),
    mul_div_cancel₀ _ (by positivity : (n : ℝ) + 2 ≠ 0)]
  gcongr with x _ u _
  rw [Fin.sum_univ_castSucc (f := f (appendPoint x u))]
  exact le_add_of_nonneg_right (hf _ _)

omit [Field F] [DecidableEq F] in
private theorem roleScore_append (x : F) (L u : Question F m)
    (score : Question F (m + 1) × Question F (m + 1) → ℝ) :
    (∑ q, (assignLineRoles L u q).toReal * score (appendQuestion x q.1, appendQuestion x q.2)) =
      ∑ q, (assignLineRoles (appendQuestion x L) (appendQuestion x u) q).toReal * score q := by
  simp only [assignLineRoles, sum_map_mul]
  exact sum_congr rfl fun r _ => by cases r <;> rfl

/-- The contribution from axes in the prefix equals the average of the corresponding slice
scores, weighted by their probability of being selected. For nonnegative scores it is
bounded by the full axis average. -/
theorem axisQuestions_slices_le {n : ℕ}
    (score : Question F (n + 2) × Question F (n + 2) → ℝ) (hscore : ∀ q, 0 ≤ score q) :
    (n + 1 : ℝ) * (∑ x, (uniformOfFintype F x).toReal *
      ∑ q, ((axisQuestions (F := F) n) q).toReal *
        score (appendQuestion x q.1, appendQuestion x q.2)) ≤
    (n + 2 : ℝ) * (∑ q, ((axisQuestions (F := F) (n + 1)) q).toReal * score q) := by
  simp only [axisQuestions, sum_bind_mul]
  simp_rw [roleScore_append, appendQuestion, appendLine_linePoints, appendPoint_single]
  exact sum_point_index_slices_le
    (fun u i => ∑ q, (assignLineRoles (.axis (linePoints u (Pi.single i (1 : F))))
      (.point u) q).toReal * score q)
    fun _ _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hscore _)

/-- The analogous score bound for diagonal prefixes that omit the last coordinate. It uses
the same degree-independent sampling law even when the sampled direction is zero. -/
theorem diagonalQuestions_slices_le {n : ℕ}
    (score : Question F (n + 2) × Question F (n + 2) → ℝ) (hscore : ∀ q, 0 ≤ score q) :
    (n + 1 : ℝ) * (∑ x, (uniformOfFintype F x).toReal *
      ∑ q, ((diagonalQuestions (F := F) n) q).toReal *
        score (appendQuestion x q.1, appendQuestion x q.2)) ≤
    (n + 2 : ℝ) * (∑ q, ((diagonalQuestions (F := F) (n + 1)) q).toReal * score q) := by
  simp only [diagonalQuestions, sum_bind_mul]
  simp_rw [roleScore_append, appendQuestion, appendLine_linePoints, appendPoint_prefixDirection]
  exact sum_point_index_slices_le
    (fun u i => ∑ v, (uniformOfFintype (Fin (i.val + 1) → F) v).toReal * ∑ q,
      (assignLineRoles (.diagonal (linePoints u (prefixDirection i v))) (.point u) q).toReal *
        score q)
    fun _ _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hscore _)

/-- The points of a line and its copy in a slice are in bijection. -/
noncomputable def appendLineEquiv (x : F) (L : Finset (Point F m)) : L ≃ appendLine x L :=
  L.equivMap (appendPoint x)

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp] theorem appendLineEquiv_val (x : F) (L : Finset (Point F m)) (u : L) :
    ((appendLineEquiv x L u).val) = appendPoint x u.val := by
  rfl

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp] theorem appendLineEquiv_symm_val (x : F) (L : Finset (Point F m)) (u : appendLine x L) :
    ((appendLineEquiv x L).symm u).val = Fin.init u.val := by
  ext i
  simpa only [appendLineEquiv_val, appendPoint_apply_castSucc, Fin.init] using
    congrFun (congrArg Subtype.val ((appendLineEquiv x L).apply_symm_apply u)) i.castSucc

/-- A line answer is transported by pulling its point values along the slice equivalence. -/
noncomputable def appendLineAnswer (x : F) (answer : Σ L : Finset (Point F m), L → F) :
    Σ L : Finset (Point F (m + 1)), L → F :=
  ⟨appendLine x answer.1, answer.2 ∘ (appendLineEquiv x answer.1).symm⟩

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Expanding `appendLineAnswer` transports the domain and values via `appendLineEquiv`. -/
theorem appendLineAnswer_eq (x : F) (answer : Σ L : Finset (Point F m), L → F) :
    appendLineAnswer x answer =
      ⟨appendLine x answer.1, answer.2 ∘ (appendLineEquiv x answer.1).symm⟩ := by
  rfl

/-- Appending a constant coordinate to an arbitrary line preserves the line degree bound. -/
theorem lineHasDegree_append (x : F) (L : Finset (Point F m)) (d : ℕ)
    (f : L → F) :
    LineHasDegree (f ∘ (appendLineEquiv x L).symm) d ↔ LineHasDegree f d := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, hL, p, hp, he⟩
    have hinit (t : F) : Fin.init (u + t • v) = Fin.init u + t • Fin.init v := rfl
    refine ⟨Fin.init u, Fin.init v, ?_, p, hp, fun t =>
      (congrArg f <| Subtype.ext <| by simp [hinit]).trans (he t)⟩
    simpa [appendLine, linePoints, map_eq_image, image_image, Function.comp_def,
      appendPoint_apply, hinit] using congrArg (Finset.image Fin.init) hL
  · rintro ⟨u, v, rfl, p, hp, he⟩
    exact ⟨appendPoint x u, appendPoint 0 v, (appendLine_linePoints x u v).symm, p, hp, fun t =>
      (congrArg f <| Subtype.ext <| funext fun _ => by simp [Fin.init]).trans (he t)⟩

/-- Transporting a line answer preserves its agreement with the point at the same degree cap. -/
theorem lineAgrees_appendLineAnswer_iff (x : F) (L : Finset (Point F m)) (w : Point F m)
    (d : ℕ) (answer : Σ K : Finset (Point F m), K → F) (a : F) :
    lineAgrees d (appendLine x L) (appendPoint x w) (appendLineAnswer x answer) a ↔
      lineAgrees d L w answer a := by
  obtain ⟨K, f⟩ := answer
  simp only [lineAgrees, appendLineAnswer, lineHasDegree_append, Function.comp_apply]
  simp only [appendLine, (Finset.map_injective (appendPoint x)).eq_iff, mem_map']
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun hw => ?_
  exact iff_of_eq <| congrArg (· = a) <| congrArg f <| Subtype.ext <|
    (appendLineEquiv_symm_val x K ⟨appendPoint x w, (mem_map' _).mpr hw⟩).trans
      (by simp [appendPoint_apply])

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Transporting line answers into a fixed coordinate slice is injective. -/
theorem appendLineAnswer_injective (x : F) :
    Function.Injective (appendLineAnswer (m := m) x) := by
  rintro ⟨L, f⟩ ⟨K, g⟩ h
  obtain rfl : L = K := Finset.map_injective (appendPoint x) (congrArg Sigma.fst h)
  exact Sigma.ext rfl (heq_of_eq <| funext fun u => by
    simpa using congrFun (eq_of_heq (Sigma.mk.inj h).2) (appendLineEquiv x L u))

private local instance [Nonempty F] : Nonempty (Σ L : Finset (Point F m), L → F) :=
  ⟨⟨∅, fun _ => Classical.choice inferInstance⟩⟩

omit [Fintype F] [DecidableEq F] in
/-- Restrict an answer to a fixed last coordinate. Point values are unchanged. On line
answers outside the slice the inverse can choose any line answer, since the larger verifier
already rejects those answers on the lifted questions. -/
noncomputable def restrictAnswer (x : F) : Answer F (m + 1) → Answer F m
  | .inl a => .inl a
  | .inr a => .inr (Function.invFun (appendLineAnswer x) a)

omit [Fintype F] [DecidableEq F] in
@[simp] theorem restrictAnswer_inl (x a : F) :
    restrictAnswer (m := m) x (.inl a) = .inl a := by
  rfl

omit [Fintype F] [DecidableEq F] in
/-- Line answers remain line answers under restriction. -/
theorem restrictAnswer_inr_exists (x : F) (a : Σ L : Finset (Point F (m + 1)), L → F) :
    ∃ b, restrictAnswer (m := m) x (.inr a) = .inr b := ⟨_, rfl⟩

omit [Fintype F] [DecidableEq F] in
@[simp] theorem restrictAnswer_inr_appendLineAnswer (x : F)
    (a : Σ L : Finset (Point F m), L → F) :
    restrictAnswer (m := m) x (.inr (appendLineAnswer x a)) = .inr a := by
  rw [restrictAnswer, Function.leftInverse_invFun (appendLineAnswer_injective x) a]

private theorem restrictAnswer_lineAgrees (x : F) (L : Finset (Point F m)) (u : Point F m)
    (d : ℕ) (g : Σ K : Finset (Point F (m + 1)), K → F) (a : F)
    (h : lineAgrees d (appendLine x L) (appendPoint x u) g a) :
    lineAgrees d L u (Function.invFun (appendLineAnswer x) g) a := by
  obtain ⟨_, f⟩ := g
  obtain rfl := h.1
  have hg : appendLineAnswer x ⟨L, f ∘ appendLineEquiv x L⟩ = ⟨appendLine x L, f⟩ := by
    simp [appendLineAnswer, Function.comp_assoc]
  rw [← hg, Function.leftInverse_invFun (appendLineAnswer_injective x)]
  exact (lineAgrees_appendLineAnswer_iff x L u d _ a).mp (hg ▸ h)

/-- Every accepted answer pair on two lifted questions remains accepted after restriction,
at unchanged axis and diagonal degree bounds. -/
theorem acceptsWithDiagonalCap_restrict (x : F) (d D : ℕ) (q₁ q₂ : Question F m)
    (a b : Answer F (m + 1))
    (h : acceptsWithDiagonalCap d D (appendQuestion x q₁) (appendQuestion x q₂) a b) :
    acceptsWithDiagonalCap d D q₁ q₂ (restrictAnswer x a) (restrictAnswer x b) := by
  cases q₁ <;> cases q₂ <;> cases a <;> cases b <;>
    simp only [appendQuestion, acceptsWithDiagonalCap, restrictAnswer] at h ⊢ <;>
    first | exact h | exact restrictAnswer_lineAgrees _ _ _ _ _ _ h

omit [Fintype F] [DecidableEq F] in
/-- Ask the lifted questions and restrict the two answers independently. -/
@[expose] noncomputable def restrictAnswerLaw (x : F)
    (ans : Question F (m + 1) → Question F (m + 1) →
      PMF (Answer F (m + 1) × Answer F (m + 1))) (q₁ q₂ : Question F m) :
    PMF (Answer F m × Answer F m) :=
  (ans (appendQuestion x q₁) (appendQuestion x q₂)).map
    (Prod.map (restrictAnswer x) (restrictAnswer x))

private noncomputable def lossAt (d D : ℕ)
    (ans : Question F m → Question F m → PMF (Answer F m × Answer F m))
    (q : Question F m × Question F m) : ℝ :=
  ((ans q.1 q.2).toOuterMeasure {a | ¬ acceptsWithDiagonalCap d D q.1 q.2 a.1 a.2}).toReal

private theorem branchLoss_eq_sum {n : ℕ} (d D : ℕ) (b : Branch)
    (ans : Question F (n + 1) → Question F (n + 1) →
      PMF (Answer F (n + 1) × Answer F (n + 1))) :
    1 - (branchGameWithDiagonalCap n d D b).answersWinProb ans =
      ∑ q, (branchQuestions n b q).toReal * lossAt d D ans q := by
  rw [TwoProverGame.answersWinProb_eq, ← eq_sub_of_add_eq' (toOuterMeasure_toReal_add_compl _ _),
    toOuterMeasure_bind_toReal, branchGameWithDiagonalCap_questions]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) <| congrArg ENNReal.toReal <| by
    simp only [PMF.toOuterMeasure_map_apply, TwoProverGame.acceptsRound_eq,
      branchGameWithDiagonalCap_accepts]
    rfl

/-- Averaged over the last coordinate, restriction at fixed degree caps does not increase
the consistency loss. In the axis and diagonal branches it increases the loss by at most
`(n + 2) / (n + 1)`, the inverse probability that the selected coordinate lies in the prefix. -/
theorem branchLoss_restrict_le (n d D : ℕ) (b : Branch)
    (ans : Question F (n + 2) → Question F (n + 2) →
      PMF (Answer F (n + 2) × Answer F (n + 2))) :
    (if b = .consistency then 1 else (n + 1 : ℝ)) *
        (∑ x, (uniformOfFintype F x).toReal *
          (1 - (branchGameWithDiagonalCap n d D b).answersWinProb (restrictAnswerLaw x ans))) ≤
      (if b = .consistency then 1 else (n + 2 : ℝ)) *
        (1 - (branchGameWithDiagonalCap (n + 1) d D b).answersWinProb ans) := by
  simp only [branchLoss_eq_sum]
  calc _ ≤ (if b = .consistency then 1 else (n + 1 : ℝ)) *
        ∑ x, (uniformOfFintype F x).toReal * ∑ q, (branchQuestions n b q).toReal *
          lossAt d D ans (appendQuestion x q.1, appendQuestion x q.2) := by
        have : 0 ≤ if b = .consistency then (1 : ℝ) else n + 1 := by split_ifs <;> positivity
        gcongr with x _ q _
        rw [lossAt, lossAt, restrictAnswerLaw, PMF.toOuterMeasure_map_apply]
        exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) <|
          (PMF.toOuterMeasure _).mono fun a ha h =>
            ha (acceptsWithDiagonalCap_restrict x d D q.1 q.2 a.1 a.2 h)
    _ ≤ _ := by
        cases b <;> simp only [branchQuestions_axis, branchQuestions_consistency,
          branchQuestions_diagonal, reduceCtorEq, ↓reduceIte, one_mul]
        · exact axisQuestions_slices_le _ fun _ => ENNReal.toReal_nonneg
        · exact (consistencyQuestions_slices _).ge
        · exact diagonalQuestions_slices_le _ fun _ => ENNReal.toReal_nonneg

end Cslib.PCP.LowIndividualDegree
