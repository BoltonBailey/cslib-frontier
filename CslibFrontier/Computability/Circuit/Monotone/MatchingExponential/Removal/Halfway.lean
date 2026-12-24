/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Contraction
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Property
public import CslibFrontier.Probability.PMF.ExactCoupling
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Covers
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.Divergence.Finite
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# The removal lemma

Let `R` be a law on the edges `(y, x)` of a bipartite graph, and let `z` be a random variable that
lies halfway between the
two ends of an edge. If every vertex cover of the edges between `A` and `B` is large, then some law
`Q` on these edges has
marginals that are not far from those of `R`. Resampling the two ends independently given `z` keeps
the marginals, and shrinks
the relative entropy from `Q` to `R` by a constant factor, up to an additive term. So the closest
such `Q` is not far from
`R`, and `R(A × B)` cannot be tiny.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open _root_.Finset _root_.Real Cslib.Probability InformationTheory

variable {X Y Z : Type} {μ : PMF Y} {C : Y → PMF X} {T : Y → X → PMF Z} {α β ζ : ℝ}

/-- The hypothesis of Lemma 3.4, for `y` drawn from `μ`, then `x` from `C y`, and then `z` from
`T y x`. -/
structure IsHalfway [Finite X] [Finite Y] [Finite Z] (μ : PMF Y) (C : Y → PMF X) (T : Y → X → PMF Z)
    (α β ζ : ℝ) : Prop where
  /-- Given `z`, the two ends are independent. -/
  indep : ∀ z, ∃ (a : Y → ℝ) (b : X → ℝ), ∀ y x,
      (μ y).toReal * (C y x).toReal * (T y x z).toReal = a y * b x
  /-- Given `x`, the variable `z` reveals a fraction `α` of the information about `y`, and `ζ`
  more. -/
  given_x : ∃ D, IsReverse μ C D ∧ ∀ x, Contracts (D x) (fun y => T y x) α ζ
  /-- Given `y`, it reveals a fraction `β` of the information about `x`. -/
  given_y : ∀ y, Contracts (C y) (T y) β 0

/-- It is enough to find a halfway variable in each coordinate of a product. -/
theorem IsHalfway.pi {V : Type} [Fintype V] {X Y Z : V → Type} [∀ u, Finite (X u)]
    [∀ u, Finite (Y u)] [∀ u, Finite (Z u)] {μ : ∀ u, PMF (Y u)} {C : ∀ u, Y u → PMF (X u)}
    {T : ∀ u, Y u → X u → PMF (Z u)} (h : ∀ u, IsHalfway (μ u) (C u) (T u) α β ζ) :
    IsHalfway (PMF.pi μ) (fun y => PMF.pi fun u => C u (y u))
      (fun y x => PMF.pi fun u => T u (y u) (x u)) α β (Fintype.card V * ζ) where
  indep z := by
    choose a b factors using fun u => (h u).indep (z u)
    exact ⟨fun y => ∏ u, a u (y u), fun x => ∏ u, b u (x u), fun y x => by
      simp only [PMF.pi_apply, ENNReal.toReal_prod, ← prod_mul_distrib, factors]⟩
  given_x := by
    choose D reverse contracts using fun u => (h u).given_x
    exact ⟨_, .pi reverse, fun x => .pi fun u => contracts u (x u)⟩
  given_y y := by simpa only [mul_zero] using Contracts.pi fun u => (h u).given_y (y u)

/-! ## Step 2: resampling -/

section Masses
variable {A B W : Type}

private theorem toReal_map_fst_fst [Finite A] [Finite B] [Fintype W] (J : PMF (A × (B × W)))
    (a : A) (b : B) :
    ((J.map fun w => (w.1, w.2.1)) (a, b)).toReal = ∑ c, (J (a, (b, c))).toReal := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  rw [PMF.map_apply_toReal]
  simp only [Prod.mk.injEq, ite_and, Fintype.sum_prod_type, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

private theorem toReal_map_fst_snd [Finite A] [Fintype B] [Finite W] (J : PMF (A × (B × W)))
    (a : A) (c : W) :
    ((J.map fun w => (w.1, w.2.2)) (a, c)).toReal = ∑ b, (J (a, (b, c))).toReal := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite W
  rw [PMF.map_apply_toReal]
  simp only [Prod.mk.injEq, ite_and, Fintype.sum_prod_type, sum_ite_irrel, sum_ite_eq, mem_univ,
    ↓reduceIte, sum_const_zero]

/-- If the masses of `(b, c)` given `a` factor, the two coordinates are independent given `a`. -/
private theorem conditionalSnd_eq_joint_of_factor [Finite A] [Finite B] [Finite W]
    (J : PMF (A × (B × W))) {a : A} (ha : a ∈ (J.map Prod.fst).support) (f : B → ℝ) (g : W → ℝ)
    (factor : ∀ b c, (J (a, (b, c))).toReal = f b * g c) :
    PMF.conditionalSnd J a = joint (PMF.conditionalSnd (J.map fun w => (w.1, w.2.1)) a)
      fun _ => PMF.conditionalSnd (J.map fun w => (w.1, w.2.2)) a := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite W
  have fst₁ : (J.map fun w => (w.1, w.2.1)).map Prod.fst = J.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have fst₂ : (J.map fun w => (w.1, w.2.2)).map Prod.fst = J.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hm : ((J.map Prod.fst) a).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ha) (PMF.apply_ne_top _ _)).ne'
  ext ⟨b, c⟩
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [joint_apply, PMF.conditionalSnd_apply _ _ ha, PMF.conditionalSnd_apply _ _ (fst₁ ▸ ha),
    PMF.conditionalSnd_apply _ _ (fst₂ ▸ ha), fst₁, fst₂]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div]
  rw [toReal_map_fst_fst, toReal_map_fst_snd]
  rw [PMF.map_fst_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _,
    Fintype.sum_prod_type] at hm ⊢
  simp only [factor, ← mul_sum, ← sum_mul] at hm ⊢
  field_simp

end Masses

/-- If `y` and `x` are independent given `z` under `R`, make them so under `Q` as well. The
marginals are kept, and the relative entropy of the pair becomes at most that of `(z, y)` plus that
of `(z, x)`. -/
private theorem exists_resampled [Finite Y] [Finite X] [Finite Z] {Ω : Type} [Finite Ω]
    {Q R : PMF Ω} {y : Ω → Y} {x : Ω → X} {z : Ω → Z}
    (indep : ∀ c ∈ (R.map z).support,
      PMF.conditionalSnd (R.map fun ω => (z ω, (y ω, x ω))) c =
        joint (PMF.conditionalSnd (R.map fun ω => (z ω, y ω)) c) fun _ =>
          PMF.conditionalSnd (R.map fun ω => (z ω, x ω)) c)
    (sub : Q.support ⊆ R.support) :
    ∃ Q' : PMF (Y × X), PMF.IsCoupling Q' (Q.map y) (Q.map x) ∧
      KLAtMost Q' (R.map fun ω => (y ω, x ω))
        (D[Q.map fun ω => (z ω, y ω), R.map fun ω => (z ω, y ω)] +
          D[Q.map fun ω => (z ω, x ω), R.map fun ω => (z ω, x ω)]) := by
  classical
  have := Fintype.ofFinite Z
  have := Fintype.ofFinite Ω
  let given (S : PMF Ω) (c : Z) : PMF (Y × X) :=
    joint (PMF.conditionalSnd (S.map fun ω => (z ω, y ω)) c) fun _ =>
      PMF.conditionalSnd (S.map fun ω => (z ω, x ω)) c
  have first {V : Type} (S : PMF Ω) (w : Ω → V) :
      (S.map fun ω => (z ω, w ω)).map Prod.fst = S.map z := by
    rw [PMF.map_comp]; rfl
  -- Drawing `z` and then the conditional law of `w` gives the law of `w`.
  have split {V : Type} (S : PMF Ω) (w : Ω → V) :
      (S.map z).bind (PMF.conditionalSnd (S.map fun ω => (z ω, w ω))) = S.map w :=
    (congrArg (PMF.bind (S.map z)) (funext fun c => (PMF.map_conditionalSnd_eq S z w c).symm)).trans
      (PMF.bind_pure_eq_bind_conditionalSnd_map S z fun _ => w).symm
  have conditional {V : Type} (w : Ω → V) (c) (hc : c ∈ (Q.map z).support) :
      (PMF.conditionalSnd (Q.map fun ω => (z ω, w ω)) c).support ⊆
        (PMF.conditionalSnd (R.map fun ω => (z ω, w ω)) c).support := fun b hb => by
    rw [PMF.mem_support_conditionalSnd_iff _ _ (by rwa [first])] at hb
    rw [PMF.mem_support_conditionalSnd_iff _ _ (by rw [first]; exact support_map_mono sub z hc)]
    exact support_map_mono sub _ hb
  -- The chain rule, for `z` followed by `w`.
  have chain {V : Type} [Finite V] (w : Ω → V) :
      D[Q.map fun ω => (z ω, w ω), R.map fun ω => (z ω, w ω)] = D[Q.map z, R.map z] +
        PMF.expect (Q.map z) fun c => D[PMF.conditionalSnd (Q.map fun ω => (z ω, w ω)) c,
          PMF.conditionalSnd (R.map fun ω => (z ω, w ω)) c] := by
    have eqQ := PMF.bind_conditionalSnd (Q.map fun ω => (z ω, w ω))
    have eqR := PMF.bind_conditionalSnd (R.map fun ω => (z ω, w ω))
    rw [first] at eqQ eqR
    calc _ = D[joint (Q.map z) (PMF.conditionalSnd (Q.map fun ω => (z ω, w ω))),
          joint (R.map z) (PMF.conditionalSnd (R.map fun ω => (z ω, w ω)))] := by
          simp only [joint, eqQ, eqR]
      _ = _ := klDiv_joint (by
          simp only [joint, eqQ, eqR]
          exact support_map_mono sub _)
  refine ⟨(Q.map z).bind (given Q), ⟨?_, ?_⟩, ?_⟩
  · rw [PMF.map_bind]
    simp only [given, joint_map_fst]
    exact split Q y
  · rw [PMF.map_bind]
    simp only [given, joint_map_snd, PMF.bind_const]
    exact split Q x
  have unchanged : (R.map z).bind (given R) = R.map fun ω => (y ω, x ω) := by
    rw [PMF.bind_congr_on_support _ _ _ fun c hc => (indep c hc).symm]
    exact split R fun ω => (y ω, x ω)
  have bound := KLAtMost.bind (f := given Q) (g := given R) ⟨support_map_mono sub z, le_rfl⟩
    fun c hc => KLAtMost.prod ⟨conditional y c hc, le_rfl⟩ ⟨conditional x c hc, le_rfl⟩
  refine unchanged ▸ bound.mono ?_
  rw [chain y, chain x, PMF.expect_add]
  linarith [ENNReal.toReal_nonneg (a := PMF.efDiv klFun ⊤ (Q.map z) (R.map z))]

/-- Given `z`, the two ends of a halfway experiment are independent. -/
private theorem IsHalfway.conditionalSnd_eq [Finite X] [Finite Y] [Finite Z]
    (h : IsHalfway μ C T α β ζ) (c : Z)
    (hc : c ∈ ((joint (joint μ C) fun e => T e.1 e.2).map Prod.snd).support) :
    PMF.conditionalSnd ((joint (joint μ C) fun e => T e.1 e.2).map fun ω => (ω.2, (ω.1.1, ω.1.2)))
        c =
      joint (PMF.conditionalSnd ((joint (joint μ C) fun e => T e.1 e.2).map fun ω =>
        (ω.2, ω.1.1)) c) fun _ =>
          PMF.conditionalSnd ((joint (joint μ C) fun e => T e.1 e.2).map fun ω =>
            (ω.2, ω.1.2)) c := by
  classical
  set R := joint (joint μ C) fun e => T e.1 e.2
  set J := R.map fun ω => (ω.2, (ω.1.1, ω.1.2))
  have injective : Function.Injective fun ω : (Y × X) × Z => (ω.2, (ω.1.1, ω.1.2)) :=
    fun _ _ e => by simp only [Prod.mk.injEq] at e; ext <;> simp [e]
  have hJ (y x) : J (c, (y, x)) = R ((y, x), c) :=
    PMF.map_apply_of_injective R injective ((y, x), c)
  have first : J.map Prod.fst = R.map Prod.snd := by rw [PMF.map_comp]; rfl
  have project₁ : J.map (fun w => (w.1, w.2.1)) = R.map fun ω => (ω.2, ω.1.1) := by
    rw [PMF.map_comp]; rfl
  have project₂ : J.map (fun w => (w.1, w.2.2)) = R.map fun ω => (ω.2, ω.1.2) := by
    rw [PMF.map_comp]; rfl
  obtain ⟨a, b, factors⟩ := h.indep c
  rw [← project₁, ← project₂]
  refine conditionalSnd_eq_joint_of_factor J (first ▸ hc) a b fun y x => ?_
  rw [hJ, joint_apply, joint_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, factors]

/-- The relative entropy of `z` together with one end of the edge. -/
private theorem klDiv_with_end_le [Finite X] [Finite Y] [Finite Z]
    (h : ∀ y, Contracts (C y) (T y) β ζ)
    (hβ : 0 ≤ β) {Q : PMF (Y × X)} (sub : Q.support ⊆ (joint μ C).support) :
    D[Q.bind fun e => (T e.1 e.2).map fun z => (z, e.1),
        (joint μ C).bind fun e => (T e.1 e.2).map fun z => (z, e.1)] ≤
      D[Q.map Prod.fst, μ] + β * D[Q, joint μ C] + ζ := by
  have := Fintype.ofFinite Y
  obtain ⟨μ', C', rfl⟩ : ∃ μ' C', Q = joint μ' C' := ⟨_, _, (PMF.bind_conditionalSnd Q).symm⟩
  obtain ⟨subFirst, subSecond⟩ := support_joint_subset sub
  have bound := KLAtMost.bind ⟨subFirst, le_rfl⟩ fun y hy =>
    KLAtMost.map ⟨support_bind_mono (subSecond y hy) fun _ _ => subset_rfl,
      h y _ (subSecond y hy)⟩ fun z => (z, y)
  have shape (ν : PMF Y) (D : Y → PMF X) : ((joint ν D).bind fun e =>
      (T e.1 e.2).map fun z => (z, e.1)) = ν.bind fun y => ((D y).bind (T y)).map fun z => (z, y) :=
    by simp only [joint, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.map_bind]
  rw [shape, shape]
  refine bound.2.trans ?_
  rw [joint_map_fst, klDiv_joint sub, PMF.expect_add, PMF.expect_const, PMF.expect_const_mul]
  linarith [mul_nonneg hβ (ENNReal.toReal_nonneg (a := PMF.efDiv klFun ⊤ μ' μ))]

/-- **Step 2 of Lemma 3.4.** Resampling shrinks the relative entropy by the factor `α + β`, up to an
additive term. -/
theorem IsHalfway.resample [Finite X] [Finite Y] [Finite Z] (h : IsHalfway μ C T α β ζ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {μ' : PMF Y} {ν' : PMF X} {Q : PMF (Y × X)}
    (coupling : PMF.IsCoupling Q μ' ν') (sub : Q.support ⊆ (joint μ C).support) :
    ∃ Q' : PMF (Y × X), PMF.IsCoupling Q' μ' ν' ∧
      KLAtMost Q' (joint μ C) (D[μ', μ] + D[ν', μ.bind C] + ζ + (α + β) * D[Q, joint μ C]) := by
  obtain ⟨rfl, rfl⟩ := coupling
  obtain ⟨Q', coupling, close⟩ := exists_resampled (Q := joint Q fun e => T e.1 e.2)
    (R := joint (joint μ C) fun e => T e.1 e.2) (y := fun ω => ω.1.1) (x := fun ω => ω.1.2)
    (z := Prod.snd) (h.conditionalSnd_eq) (support_bind_mono sub fun _ _ => subset_rfl)
  rw [show ((joint (joint μ C) fun e => T e.1 e.2).map fun ω => (ω.1.1, ω.1.2)) = joint μ C from
    joint_map_fst (joint μ C) _] at close
  have marginal {V : Type} (g : Y × X → V) :
      ((joint Q fun e => T e.1 e.2).map fun ω => g ω.1) = Q.map g := by
    rw [show (fun ω : (Y × X) × Z => g ω.1) = g ∘ Prod.fst from rfl, ← PMF.map_comp,
      joint_map_fst]
  refine ⟨Q', by rwa [marginal Prod.fst, marginal Prod.snd] at coupling, close.mono ?_⟩
  obtain ⟨D, reverse, contracts⟩ := h.given_x
  have withY := klDiv_with_end_le h.given_y hβ sub
  have withX := klDiv_with_end_le (μ := μ.bind C) contracts hα
    (reverse ▸ support_map_mono sub Prod.swap)
  rw [reverse, PMF.efDiv_map_of_injective _ _ _ _ Prod.swap_injective,
      show (Q.map Prod.swap).map Prod.fst = Q.map Prod.snd by rw [PMF.map_comp]; rfl]
    at withX
  -- The two ends of the output, as laws of their own.
  have endY (R : PMF (Y × X)) : ((joint R fun e => T e.1 e.2).map fun ω => (ω.2, ω.1.1)) =
      R.bind fun e => (T e.1 e.2).map fun z => (z, e.1) := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have endX (R : PMF (Y × X)) : ((joint R fun e => T e.1 e.2).map fun ω => (ω.2, ω.1.2)) =
      (R.map Prod.swap).bind fun e => (T e.2 e.1).map fun z => (z, e.1) := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map,
      Prod.fst_swap, Prod.snd_swap]
  rw [endY, endY, endX, endX]
  exact (add_le_add withY withX).trans_eq (by ring)

/-! ## The conclusion -/

/-- An event that is certain under `Q` is not too rare under `R`. -/
private theorem neg_log_pr_le_klDiv {Ω : Type} [Finite Ω] {Q R : PMF Ω}
    (sub : Q.support ⊆ R.support) {E : Set Ω} (certain : ∀ ω ∈ Q.support, ω ∈ E) :
    -log (R.toOuterMeasure E).toReal ≤ D[Q, R] := by
  classical
  have := Fintype.ofFinite Ω
  have bound := PMF.expect_log_le_toReal_efDiv_klFun_add_log sub
    (u := fun ω => if ω ∈ E then 1 else 0) (fun ω => by split <;> norm_num)
    fun ω hω => by simp [certain ω hω]
  have zero : (PMF.expect Q fun ω => log (if ω ∈ E then (1 : ℝ) else 0)) = 0 :=
    (PMF.sum_toReal_mul_congr_support Q (g := fun _ => 0) fun ω hω => by
      simp [certain ω hω]).trans (PMF.expect_const Q 0)
  have event : (R.toOuterMeasure E).toReal = PMF.expect R fun ω => if ω ∈ E then 1 else 0 :=
    PMF.toOuterMeasure_toReal_eq_sum_ite R E
  rw [zero, ← event] at bound
  linarith

/-- If a set contains with each `d` some number that is at most `c + s d`, then its infimum is at
most `c / (1 - s)`. -/
private theorem mul_le_of_shrinking {S : Set ℝ} {a c s : ℝ} (nonempty : S.Nonempty)
    (lower : ∀ d ∈ S, a ≤ d) (hs : s ≤ 1) (shrink : ∀ d ∈ S, ∃ d' ∈ S, d' ≤ c + s * d) :
    (1 - s) * a ≤ c := by
  refine (mul_le_mul_of_nonneg_left (le_csInf nonempty lower) (sub_nonneg.2 hs)).trans (not_lt.1
      fun large => ?_)
  obtain ⟨d, hd, near⟩ := exists_lt_of_csInf_lt nonempty (lt_add_of_pos_right _ (sub_pos.2 large))
  obtain ⟨d', hd', small⟩ := shrink d hd
  linarith [csInf_le ⟨a, lower⟩ hd', mul_le_mul_of_nonneg_left (csInf_le ⟨a,
      lower⟩ hd) (sub_nonneg.2 hs)]

/-- If a law on the edges between `A` and `B` has marginals close to those of `R`, then `R(A × B)`
is not tiny. -/
private theorem IsHalfway.neg_log_pr_le [Finite X] [Finite Y] [Finite Z] (h : IsHalfway μ C T α β ζ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) {A : Set X} {B : Set Y} {Q : PMF (Y × X)}
    (sub : Q.support ⊆ (joint μ C).support) (inside : ∀ e ∈ Q.support, e.2 ∈ A ∧ e.1 ∈ B) :
    (1 - (α + β)) * -log ((joint μ C).toOuterMeasure {e | e.2 ∈ A ∧ e.1 ∈ B}).toReal ≤
      D[Q.map Prod.fst, μ] + D[Q.map Prod.snd, μ.bind C] + ζ := by
  refine mul_le_of_shrinking
    (S := (fun Q' => D[Q', joint μ C]) '' {Q' |
        PMF.IsCoupling Q' (Q.map Prod.fst) (Q.map Prod.snd) ∧
          Q'.support ⊆ (joint μ C).support})
    ⟨_, Q, ⟨⟨rfl, rfl⟩, sub⟩, rfl⟩ ?_ hαβ ?_
  · -- A law with the same marginals also lives on `A × B`.
    rintro _ ⟨Q', ⟨coupling, sub'⟩, rfl⟩
    refine neg_log_pr_le_klDiv sub' fun e he => ?_
    obtain ⟨e₁, mem₁, same₁⟩ := (PMF.mem_support_map_iff _ _ _).1
      (coupling.1 ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨e, he, rfl⟩)
    obtain ⟨e₂, mem₂, same₂⟩ := (PMF.mem_support_map_iff _ _ _).1
      (coupling.2 ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨e, he, rfl⟩)
    exact ⟨same₂ ▸ (inside e₂ mem₂).1, same₁ ▸ (inside e₁ mem₁).2⟩
  · rintro _ ⟨Q', ⟨coupling, sub'⟩, rfl⟩
    obtain ⟨Q'', coupling'', close⟩ := h.resample hα hβ coupling sub'
    exact ⟨_, ⟨Q'', ⟨coupling'', close.1⟩, rfl⟩, close.2⟩

/-- **Lemma 3.4, the removal lemma.** -/
theorem IsHalfway.hasRemoval [Finite X] [Fintype Y] [Finite Z] (h : IsHalfway μ C T α β ζ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) :
    HasRemoval μ C (exp (ζ / 2)) ((1 - (α + β)) / 2) := by
  have := Fintype.ofFinite X
  intro A B
  -- Take a lightest cover of the edges between `A` and `B`, and let `γ` be its weight.
  let F (y : Y) (x : X) : Prop := (y, x) ∈ (joint μ C).support ∧ x ∈ A ∧ y ∈ B
  obtain ⟨⟨A₀, B₀⟩, covers, lightest⟩ := Set.exists_min_image {S : Set X × Set Y |
      ∀ y x, F y x → x ∈ S.1 ∨ y ∈ S.2}
    (fun S => ((μ.bind C).toOuterMeasure S.1).toReal + (μ.toOuterMeasure S.2).toReal)
    (Set.toFinite _) ⟨(A, B), fun _ _ edge => .inl edge.2.1⟩
  refine ⟨A₀, B₀, fun y hy x hx inA inB => covers y x ⟨mem_support_joint.2 ⟨hy, hx⟩, inA, inB⟩, ?_⟩
  rw [show (PMF.expect μ fun y => ((C y).toOuterMeasure {x | x ∈ A ∧ y ∈ B}).toReal) =
      ((joint μ C).toOuterMeasure {e | e.2 ∈ A ∧ e.1 ∈ B}).toReal by
    rw [joint, PMF.toOuterMeasure_bind_toReal]
    refine PMF.sum_toReal_mul_congr_support μ fun y _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    rfl]
  dsimp only at lightest
  generalize ((μ.bind C).toOuterMeasure A₀).toReal + (μ.toOuterMeasure B₀).toReal = γ
    at lightest ⊢
  obtain trivial | pos := le_or_gt γ 0
  · exact trivial.trans (mul_nonneg (exp_pos _).le (rpow_nonneg ENNReal.toReal_nonneg _))
  obtain ⟨Q, onEdges, left, right⟩ := exists_law_on_edges μ (μ.bind C) F pos fun A₁ B₁ =>
      lightest (A₁, B₁)
  have bound := h.neg_log_pr_le hα hβ hαβ (fun e he =>
      (onEdges e he).1) fun e he => (onEdges e he).2
  obtain ⟨e, he⟩ := Q.support_nonempty
  rw [rpow_def_of_pos ((PMF.toOuterMeasure_toReal_pos_iff _ _).2
      ⟨e, (onEdges e he).2, (onEdges e he).1⟩), ← exp_add, ← log_le_iff_le_exp pos]
  linarith [PMF.toReal_efDiv_klFun_le_log left, PMF.toReal_efDiv_klFun_le_log right, log_inv γ]

end MonotoneMatching.Removal

end Cslib.CryptoNotes
