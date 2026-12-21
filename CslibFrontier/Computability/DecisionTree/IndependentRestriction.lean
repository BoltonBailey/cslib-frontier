/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.PMF.KWiseIndependentCoords
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Decision trees under random restrictions of bounded independence

A random restriction (partial assignment) whose coordinates are `k`-wise independent
(`Cslib.Probability.PMF.IsKWiseIndependentCoords`) rarely leaves many of the variables queried by
a decision tree free. If every coordinate is free with probability at most `p` and the tree has
depth `m ≤ k`, then some input agreeing with the restriction makes the tree query more than `s`
free variables with probability at most `2 ^ s (m choose (s + 1)) p ^ (s + 1)`
(`Cslib.DecisionTree.toReal_toOuterMeasure_exists_lt_card_queries_inter_free_le`): the run of the
tree reads one new coordinate at a time, and a free coordinate can be answered in two ways.

Hence **an arbitrary function of shallow decision trees is shallow under such a restriction**
[Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam, Lemma 56, p. 70:35]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]: for `T` trees of depth at most `k > 0` and a
`k (s + 1)`-wise independent restriction leaving each variable free with probability at most
`1 / (T k²)`, any function of their outputs has decision tree complexity above `s` under the
restriction with probability at most `(2 e² / (k (s + 1))) ^ (s + 1)`
(`Cslib.DecisionTree.toReal_toOuterMeasure_lt_complexity_comp_fill_le`). The two values of a fixed
coordinate need not be equally likely.

## Main results

* `Cslib.DecisionTree.toReal_toOuterMeasure_exists_lt_card_queries_inter_free_le`: one tree.
* `Cslib.DecisionTree.toReal_toOuterMeasure_lt_complexity_comp_fill_le`: Lemma 56.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.DecisionTree

open Cslib.BitString Cslib.Probability Finset

variable {ι β γ : Type*} [Fintype ι] [DecidableEq ι] {μ : PMF (PartialAssignment ι)} {k : ℕ}

/-- The bound on the probability that a run of depth `m` meets `r` free coordinates. -/
private noncomputable def runBound (p : ℝ) (m r : ℕ) : ℝ :=
  if r = 0 then 1 else 2 ^ (r - 1) * m.choose r * p ^ r

private theorem runBound_mono {p : ℝ} (hp : 0 ≤ p) {m m' : ℕ} (h : m ≤ m') (r : ℕ) :
    runBound p m r ≤ runBound p m' r := by
  unfold runBound
  split_ifs <;> gcongr

/-- One query: it is fixed with probability `1 - q`, and the run goes on; it is free with
probability `q ≤ p`, and the run goes on with either answer, needing one free coordinate fewer. -/
private theorem runBound_step {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (m r : ℕ) :
    (1 - q) * runBound p m (r + 1) + (if r = 0 then q else 2 * q * runBound p m r) ≤
      runBound p (m + 1) (r + 1) := by
  have hp : 0 ≤ p := hq.trans hqp
  cases r with
  | zero =>
    simp only [runBound, zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, one_mul,
      Nat.choose_one_right, pow_one, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp]
  | succ r =>
    simp only [runBound, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.choose_succ_succ' m (r + 1), Nat.cast_add]
    have hq1 : 1 - q ≤ 1 := by linarith
    calc _ ≤ 1 * (2 ^ (r + 1) * (m.choose (r + 2) : ℝ) * p ^ (r + 2)) +
              2 * p * (2 ^ r * (m.choose (r + 1) : ℝ) * p ^ (r + 1)) := by gcongr
      _ = _ := by ring

/-- The restrictions agreeing with `v` on `A`. -/
private def cylinder (A : Finset ι) (v : PartialAssignment ι) : Set (PartialAssignment ι) :=
  {ρ | ∀ j ∈ A, ρ j = v j}

/-- The restrictions with an agreeing input, which reads `a` on `A`, on which `t` queries at least
`r` free variables outside `A`. -/
private def meets (t : DecisionTree ι β) (A : Finset ι) (a : ι → Bool) (r : ℕ) :
    Set (PartialAssignment ι) :=
  {ρ | ∃ y, ρ.Agrees y ∧ (∀ j ∈ A, y j = a j) ∧ r ≤ #((t.queries y ∩ ρ.free) \ A)}

omit [Fintype ι] [DecidableEq ι] in
/-- The values of one coordinate have total probability one. -/
private theorem sum_toReal_apply_eq (μ : PMF (PartialAssignment ι)) (i : ι) :
    (μ.toOuterMeasure {ρ | ρ i = none}).toReal +
      ((μ.toOuterMeasure {ρ | ρ i = some true}).toReal +
        (μ.toOuterMeasure {ρ | ρ i = some false}).toReal) = 1 := by
  have h := PMF.toOuterMeasure_biUnion_finset μ univ (B := fun o : Option Bool => {ρ | ρ i = o})
    fun _ _ _ _ hab => Set.disjoint_left.2 fun _ ha hb => hab (ha.symm.trans hb)
  rw [Set.eq_univ_of_forall fun ρ => Set.mem_iUnion₂.2 ⟨ρ i, mem_univ _, rfl⟩,
    (μ.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)] at h
  ennreal_to_real at h
  simpa [Fintype.sum_option] using h.symm

/-- A restriction on which a run of `node i t₀ t₁` meets `r + 1` free coordinates outside `A`
either fixes `i`, and the run of the corresponding subtree meets `r + 1`, or leaves `i` free, and
the run of one of the subtrees meets `r`. -/
private theorem exists_mem_meets_subtree {i : ι} {t₀ t₁ : DecisionTree ι β} {A : Finset ι}
    {v ρ : PartialAssignment ι} {a : ι → Bool} {r : ℕ}
    (h : ρ ∈ cylinder A v ∩ meets (node i t₀ t₁) A a (r + 1)) :
    let C (o : Option Bool) := cylinder (insert i A) (Function.update v i o)
    let E (o : Option Bool) (b : Bool) (r' : ℕ) :=
      C o ∩ meets (bif b then t₁ else t₀) (insert i A) (Function.update a i b) r'
    ρ ∈ E (some false) false (r + 1) ∪ E (some true) true (r + 1) ∨
      ρ ∈ if r = 0 then C none else E none false r ∪ E none true r := by
  obtain ⟨hv, y, hy, hya, hr⟩ := h
  have hcyl : ρ ∈ cylinder (insert i A) (Function.update v i (ρ i)) := fun j hj => by
    grind [cylinder]
  have hagree : ∀ j ∈ insert i A, y j = Function.update a i (y i) j := fun j hj => by grind
  have hq : (node i t₀ t₁).queries y = insert i ((bif y i then t₁ else t₀).queries y) := by
    cases hyi : y i <;> simp [hyi]
  have hsub : ((node i t₀ t₁).queries y ∩ ρ.free) \ A ⊆
      insert i (((bif y i then t₁ else t₀).queries y ∩ ρ.free) \ insert i A) := fun j hj => by
    grind
  cases hρ : ρ i with
  | some b =>
    have hyb : y i = b := hy i b hρ
    have hr' :=
      hr.trans (card_le_card ((subset_insert_iff_of_notMem (by simp [hρ])).1 (hyb ▸ hsub)))
    cases b
    · exact Or.inl (Or.inl ⟨hρ ▸ hcyl, y, hy, hyb ▸ hagree, hr'⟩)
    · exact Or.inl (Or.inr ⟨hρ ▸ hcyl, y, hy, hyb ▸ hagree, hr'⟩)
  | none =>
    refine Or.inr ?_
    split_ifs
    · exact hρ ▸ hcyl
    · have hr' := Nat.le_of_succ_le_succ ((hr.trans (card_le_card hsub)).trans (card_insert_le _ _))
      cases hyi : y i
      · exact Or.inl ⟨hρ ▸ hcyl, y, hy, hyi ▸ hagree, hyi ▸ hr'⟩
      · exact Or.inr ⟨hρ ▸ hcyl, y, hy, hyi ▸ hagree, hyi ▸ hr'⟩

/-- A run of a tree meets a query of a coordinate it has not read: the coordinate is fixed, and the
run goes on, or free, and the run goes on with either answer. -/
private theorem toReal_cylinder_inter_meets_node_le {p : ℝ}
    (hμ : PMF.IsKWiseIndependentCoords k μ)
    (hp : ∀ i, (μ.toOuterMeasure {ρ | ρ i = none}).toReal ≤ p) {i : ι}
    {t₀ t₁ : DecisionTree ι β} {A : Finset ι} (hi : i ∉ A) (hA : #A < k) (v : PartialAssignment ι)
    (a : ι → Bool) (r m : ℕ)
    (ih : ∀ (b : Bool) (o : Option Bool) (r' : ℕ),
      (μ.toOuterMeasure (cylinder (insert i A) (Function.update v i o) ∩
        meets (bif b then t₁ else t₀) (insert i A) (Function.update a i b) r')).toReal ≤
      (μ.toOuterMeasure (cylinder (insert i A) (Function.update v i o))).toReal *
        runBound p m r') :
    (μ.toOuterMeasure (cylinder A v ∩ meets (node i t₀ t₁) A a (r + 1))).toReal ≤
      (μ.toOuterMeasure (cylinder A v)).toReal * runBound p (m + 1) (r + 1) := by
  have hC (o : Option Bool) :
      (μ.toOuterMeasure (cylinder (insert i A) (Function.update v i o))).toReal =
        (μ.toOuterMeasure {ρ | ρ i = o}).toReal * (μ.toOuterMeasure (cylinder A v)).toReal := by
    ennreal_to_real using hμ.toOuterMeasure_insert hi hA v o
  have hstep := mul_le_mul_of_nonneg_left (runBound_step ENNReal.toReal_nonneg (hp i) m r)
    (ENNReal.toReal_nonneg (a := μ.toOuterMeasure (cylinder A v)))
  rw [← sum_toReal_apply_eq μ i] at hstep
  refine (PMF.toOuterMeasure_toReal_le_add μ fun _ => exists_mem_meets_subtree).trans ?_
  have hfixed := (PMF.toOuterMeasure_toReal_le_add μ (E := _ ∪ _) fun _ h => h).trans
    (add_le_add (ih false (some false) (r + 1)) (ih true (some true) (r + 1)))
  rw [hC, hC] at hfixed
  split_ifs at hstep ⊢
  · rw [hC]
    linarith
  · have hfree := (PMF.toOuterMeasure_toReal_le_add μ (E := _ ∪ _) fun _ h => h).trans
      (add_le_add (ih false none r) (ih true none r))
    rw [hC] at hfree
    linarith

/-- The run of a tree on a random restriction, from the coordinates `A` already read. -/
private theorem toReal_cylinder_inter_meets_le {p : ℝ} (hμ : PMF.IsKWiseIndependentCoords k μ)
    (hp : ∀ i, (μ.toOuterMeasure {ρ | ρ i = none}).toReal ≤ p) (t : DecisionTree ι β)
    (A : Finset ι) (v : PartialAssignment ι) (a : ι → Bool) (ht : t.depth + #A ≤ k) (r : ℕ) :
    (μ.toOuterMeasure (cylinder A v ∩ meets t A a r)).toReal ≤
      (μ.toOuterMeasure (cylinder A v)).toReal * runBound p t.depth r := by
  induction t generalizing A v a r with
  | leaf b =>
    rcases r with _ | r
    · simpa [runBound] using PMF.toOuterMeasure_toReal_mono μ Set.inter_subset_left
    · simp [meets, runBound]
  | node i t₀ t₁ ih₀ ih₁ =>
    rcases r with _ | r
    · simpa [runBound] using PMF.toOuterMeasure_toReal_mono μ Set.inter_subset_left
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg.trans (hp i)
    rw [depth_node] at ht ⊢
    have ih (b : Bool) (B : Finset ι) (w : PartialAssignment ι) (c : ι → Bool)
        (hB : max t₀.depth t₁.depth + #B ≤ k) (r' : ℕ) :
        (μ.toOuterMeasure (cylinder B w ∩ meets (bif b then t₁ else t₀) B c r')).toReal ≤
          (μ.toOuterMeasure (cylinder B w)).toReal *
            runBound p (max t₀.depth t₁.depth) r' := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (runBound_mono hp0 (m := (bif b then t₁ else t₀).depth) (by cases b <;> simp) r')
        ENNReal.toReal_nonneg)
      cases b
      · exact ih₀ B w c (by omega) r'
      · exact ih₁ B w c (by omega) r'
    by_cases hi : i ∈ A
    · refine (PMF.toOuterMeasure_toReal_mono μ ?_).trans <|
        (ih (a i) A v a (by omega) _).trans <|
          mul_le_mul_of_nonneg_left (runBound_mono hp0 (Nat.le_succ _) _) ENNReal.toReal_nonneg
      rintro ρ ⟨hv, y, hy, hya, hr⟩
      refine ⟨hv, y, hy, hya, hr.trans (card_le_card fun j hj => ?_)⟩
      have hq : (node i t₀ t₁).queries y = insert i ((bif a i then t₁ else t₀).queries y) := by
        cases ha : a i <;> simp [hya i hi, ha]
      grind
    · exact toReal_cylinder_inter_meets_node_le hμ hp hi (by omega) v a r _ fun b o r' =>
        ih b _ _ _ (by grind [card_insert_of_notMem]) r'

/-- **A decision tree meets few free variables of a random restriction.** If the coordinates of a
random restriction are `k`-wise independent, each free with probability at most `p`, and `t` has
depth at most `k`, then the probability that on some input agreeing with the restriction `t`
queries more than `s` free variables is at most `2 ^ s (t.depth choose (s + 1)) p ^ (s + 1)`. -/
theorem toReal_toOuterMeasure_exists_lt_card_queries_inter_free_le
    (hμ : PMF.IsKWiseIndependentCoords k μ) (t : DecisionTree ι β) (ht : t.depth ≤ k) {p : ℝ}
    (hp : ∀ i, (μ.toOuterMeasure {ρ | ρ i = none}).toReal ≤ p) (s : ℕ) :
    (μ.toOuterMeasure {ρ | ∃ x, s < #(t.queries (ρ.fill x) ∩ ρ.free)}).toReal ≤
      2 ^ s * t.depth.choose (s + 1) * p ^ (s + 1) := by
  have h := toReal_cylinder_inter_meets_le hμ hp t ∅ (fun _ => none) (fun _ => false)
    (by simpa using ht) (s + 1)
  have hcyl : cylinder (∅ : Finset ι) (fun _ => none) = Set.univ := by simp [cylinder]
  rw [hcyl, Set.univ_inter, (μ.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _),
    ENNReal.toReal_one, one_mul, runBound, ite_eq_right (Nat.succ_ne_zero s),
    Nat.add_sub_cancel] at h
  refine le_trans (PMF.toOuterMeasure_toReal_mono μ ?_) h
  rintro ρ ⟨x, hx⟩
  exact ⟨ρ.fill x, PartialAssignment.agrees_fill ρ x, by simp, by simpa using hx⟩

/-- The counting in Lemma 56: the choices of `min T (s + 1)` of the `T` trees, of the answers, and
of `s + 1` free queries among those of the chosen trees. -/
private theorem choose_mul_choose_mul_le {T k s : ℕ} (hT : 0 < T) (hk : 0 < k) :
    (T.choose (min T (s + 1)) : ℝ) *
        (2 ^ s * (min T (s + 1) * k).choose (s + 1) * ((T : ℝ) * k ^ 2)⁻¹ ^ (s + 1)) ≤
      (2 * Real.exp 1 ^ 2 / (k * (s + 1))) ^ (s + 1) := by
  set m := min T (s + 1)
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (lt_min hT (Nat.succ_pos s))
  have h1 : 1 ≤ Real.exp 1 * T / m := (one_le_div hm).2 <|
    (Nat.cast_le.2 (min_le_left T (s + 1))).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one))
  calc _ ≤ (Real.exp 1 * T / m) ^ (s + 1) * (2 ^ (s + 1) *
          (Real.exp 1 * (m * k : ℕ) / (s + 1 : ℕ)) ^ (s + 1) * ((T : ℝ) * k ^ 2)⁻¹ ^ (s + 1)) := by
        gcongr
        · exact (Nat.choose_le_exp_mul_div_pow T m).trans
            (pow_le_pow_right₀ h1 (min_le_right T (s + 1)))
        · norm_num
        · exact s.le_succ
        · exact Nat.choose_le_exp_mul_div_pow _ _
    _ = _ := by
        simp only [← mul_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        congr 1
        have hT' : (T : ℝ) ≠ 0 := by positivity
        have hk' : (k : ℝ) ≠ 0 := by positivity
        field_simp

/-- If a function of the outputs of the trees `D` is deep under `ρ`, then some `min T (s + 1)` of
the trees, run one after another, query more than `s` free variables on some input. -/
private theorem exists_powersetCard_lt_card_queries_inter_free {T s : ℕ}
    (D : Fin T → DecisionTree ι β) (O : (Fin T → β) → γ) {ρ : PartialAssignment ι}
    (hρ : s < complexity fun x => O fun j => (D j).eval (ρ.fill x)) :
    ∃ U ∈ powersetCard (min T (s + 1)) (univ : Finset (Fin T)),
      ∃ x, s < #((seqFin fun j : Fin #U => D (U.equivFin.symm j)).queries (ρ.fill x) ∩ ρ.free) := by
  obtain ⟨x, hx⟩ : ∃ x, s < #((seqFin D).queries (ρ.fill x) ∩ ρ.free) := by
    by_contra! h
    exact hρ.not_ge (by simpa only [Function.comp_def, eval_seqFin] using
      ((complexity_comp_le O (fun x => (seqFin D).eval (ρ.fill x))).trans
        (complexity_eval_fill_le _ ρ h)))
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hx)
  have hmem (i : S) : ∃ j, i.val ∈ (D j).queries (ρ.fill x) := by
    simpa only [queries_seqFin, mem_biUnion, mem_univ, true_and] using
      (mem_inter.1 (hS i.property)).1
  choose f hf using hmem
  obtain ⟨U, hfU, hU⟩ := exists_superset_card_eq
    (le_min ((card_le_univ (S.attach.image f)).trans_eq (Fintype.card_fin T))
      (card_image_le.trans_eq (card_attach.trans hScard)))
    ((min_le_left _ _).trans_eq (Fintype.card_fin T).symm)
  refine ⟨U, mem_powersetCard.2 ⟨subset_univ _, hU⟩, x,
    hScard.symm.trans_le (card_le_card fun i hi => mem_inter.2 ⟨?_, (mem_inter.1 (hS hi)).2⟩)⟩
  rw [queries_seqFin, mem_biUnion]
  exact ⟨U.equivFin ⟨f ⟨i, hi⟩, hfU (mem_image_of_mem f (mem_attach _ _))⟩, mem_univ _,
    by simpa using hf ⟨i, hi⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **An arbitrary function of shallow decision trees is shallow under a random restriction of
bounded independence** [Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam, Lemma 56, p. 70:35]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]. Let `D` be `T` decision trees of depth at most
`k > 0` and `O` any function of their outputs. If the coordinates of a random restriction are
`k (s + 1)`-wise independent and each is free with probability at most `1 / (T k²)` (stated as a
product, which is no condition when `T = 0`), then `O ∘ D` has decision tree complexity above `s`
under the restriction with probability at most `(2 e² / (k (s + 1))) ^ (s + 1)`. -/
theorem toReal_toOuterMeasure_lt_complexity_comp_fill_le [Finite ι] {T s : ℕ} (hk : 0 < k)
    (hμ : PMF.IsKWiseIndependentCoords (k * (s + 1)) μ) (D : Fin T → DecisionTree ι β)
    (hD : ∀ j, (D j).depth ≤ k) (O : (Fin T → β) → γ)
    (hfree : ∀ i, (μ.toOuterMeasure {ρ | ρ i = none}).toReal * ((T : ℝ) * k ^ 2) ≤ 1) :
    (μ.toOuterMeasure
        {ρ | s < complexity fun x => O fun j => (D j).eval (ρ.fill x)}).toReal ≤
      (2 * Real.exp 1 ^ 2 / (k * (s + 1))) ^ (s + 1) := by
  classical
  have := Fintype.ofFinite ι
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hconst (ρ : PartialAssignment ι) :
        complexity (fun x => O fun j => (D j).eval (ρ.fill x)) = 0 :=
      complexity_eq_zero_iff.2 fun _ _ => congrArg O (funext fun j => j.elim0)
    simp only [hconst, Nat.not_lt_zero, Set.ofPred_false, MeasureTheory.measure_empty,
      ENNReal.toReal_zero]
    positivity
  let run (U : Finset (Fin T)) := seqFin fun j : Fin #U => D (U.equivFin.symm j)
  refine (PMF.toOuterMeasure_toReal_le_card_mul μ (powersetCard (min T (s + 1)) univ)
    (fun U => {ρ | ∃ x, s < #((run U).queries (ρ.fill x) ∩ ρ.free)})
    (c := 2 ^ s * (min T (s + 1) * k).choose (s + 1) * ((T : ℝ) * k ^ 2)⁻¹ ^ (s + 1))
    (fun ρ hρ => exists_powersetCard_lt_card_queries_inter_free D O hρ) fun U hU => ?_).trans ?_
  · have hdepth : (run U).depth ≤ min T (s + 1) * k :=
      (mem_powersetCard.1 hU).2 ▸ depth_seqFin_le _ fun _ => hD _
    refine (toReal_toOuterMeasure_exists_lt_card_queries_inter_free_le hμ (run U)
      (hdepth.trans (by nlinarith [min_le_right T (s + 1)]))
      (p := ((T : ℝ) * k ^ 2)⁻¹)
      (fun i => by simpa only [one_div] using (le_div_iff₀ (by positivity)).2 (hfree i)) s).trans ?_
    gcongr
  · simpa only [card_powersetCard, card_univ, Fintype.card_fin] using choose_mul_choose_mul_le hT hk

end Cslib.DecisionTree
