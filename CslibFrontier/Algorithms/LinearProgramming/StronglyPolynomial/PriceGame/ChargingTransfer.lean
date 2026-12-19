/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.ChargingProbes
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Price-Game Expert Weight Transfer, Score Splitting, Reachable States, and Absolute Skeletons

This module develops the one-step skeleton weight transfer, local/deeper score decomposition,
finite reachable game states, and absolute skeleton alignment for Sections 4, 6, and 7 of
[OpenAI2026StronglyPolynomialLP].

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `Charging.Descendant`, `Charging.spread`, `Charging.slots`, `Charging.PivotChoice`,
  `Charging.pivotMass`, `Charging.expertWeight`, `Charging.PivotSite`, `Charging.parentPivot`,
  `Charging.childPivot`, `Charging.maskedMass`, `Charging.transitionMass`,
  `Charging.splitDescendant`, `Charging.pivotSite`, `Charging.reindexPivot`,
  `Charging.reindexedWeight`, `Charging.joinDescendant`, `Charging.joinPivot`:
  the expert-skeleton subprobability distribution and its reindexing across one duplication step.
* `Charging.ScoreFamily`, `Charging.scoreMass`, `Charging.deeperScoreMass`,
  `Charging.childScores`, `Charging.SelectedSkeleton`, `Charging.selectedWeight`,
  `Charging.childSelection`:
  global score families, child score transport, and pushforward weights on expert identifiers.
* `Charging.localTuple`, `Charging.activeLocalScores`, `Charging.DeeperSkeleton`,
  `Charging.deeperWeight`, `Charging.deeperScores`, `Charging.childDeeperWeight`:
  the exact active local/deeper decomposition of expert score mass.
* `States.FiniteState`, `States.Possible`:
  finite active-set states with ancestral pivot descriptors, state transitions, and reachability.
* `Charging.destination`, `Charging.absoluteVertex`, `Charging.absolutePivot`,
  `Charging.absoluteSkeleton`, `Charging.absoluteSelection`, `Charging.localSkeleton`,
  `Charging.rootWeight`, `Charging.rootSkeletonWeight`, `Charging.stateWeight`,
  `Charging.stateScores`:
  alignment of relative state-indexed skeletons with global public skeletons and root weights.

## Main results

* `Charging.sum_expertWeight_le_one`, `Charging.one_step_transfer`,
  `Charging.transition_expertWeight_le`, `Charging.reindexedWeight_transfer`,
  `Charging.sum_reindexedWeight_mul`:
  subprobability bound, Lemma 6.1 one-step transfer with factor `8 * 16 ^ (arity + 1)`, and exact
  transport of child weights onto parent pivot descriptors.
* `Charging.mixed_childScoreMass_le`, `Charging.child_failure_charge`,
  `Charging.selectedWeight_scores`, `Charging.selectedWeight_transfer`:
  integrated one-step transfer against nonnegative global scores and identifier pushforwards.
* `Charging.scoreMass_split_active`, `Charging.scoreMass_split_sums`,
  `Charging.sum_deeperWeight_le_one`, `Charging.sum_childDeeperWeight_scores`:
  exact local/deeper decomposition matching the trial charging inequality.
* `States.Possible.toReachable`, `States.Possible.exists_child`, `States.Possible.failed_child`,
  `States.Possible.probeTest_of_feedbackAll`, `States.Possible.leaf_wins`:
  oracle soundness, successor existence, probe-test construction, and terminal leaf success.
* `Charging.child_absoluteSelection`, `Charging.rootWeight_eq_skeleton_charge`,
  `Charging.sum_rootSkeletonWeight_le_one`, `Charging.child_stateScores`:
  invariance of selected global identifiers under child steps and fixed root skeleton charges.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 4, 6, and 7 (Lemma 6.1 and Section 6.2)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.{ChargingTransfer,ChargingTransferScores}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{ChargingTransferSplit,StatesReachable}`, and
  `OAI.Optimization.LinearProgramming.PriceGame.ChargingSkeleton`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

open scoped BigOperators

namespace Charging

/-! ## Subprobability on expert skeletons and one-step transfer -/

/-- A descendant after `n` duplications records its ancestor and the successive signs. -/
abbrev Descendant (V : Type*) (n : ℕ) := V × (Fin n → Bool)

/-- Uniform splitting between the two copies at every level. -/
@[expose] def spread (n : ℕ) (w : ℚ) : ℚ := (1 / 2 : ℚ) ^ n * w

private theorem spread_succ (n : ℕ) (w : ℚ) :
    spread (n + 1) w = (1 / 2 : ℚ) * spread n w := by
  simp only [spread, pow_succ]
  ring

/-- Uniform descendant splitting preserves the total vertex mass. -/
theorem sum_descendantMass {V : Type*} [Fintype V] (n : ℕ) (m : V → ℚ) :
    ∑ v : Descendant V n, spread n (m v.1) = ∑ i, m i := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [spread]

/-- Product weight for the ordered slots with repetitions. -/
@[expose] def slots {V : Type*} (arity : ℕ) (m : V → ℚ) (x : Fin arity → V) : ℚ :=
  ∏ c, m (x c)

/-- Summing product slot weights over all ordered `arity`-tuples gives `(∑ i, m i) ^ arity`. -/
theorem sum_slots {V : Type*} [Fintype V] (arity : ℕ) (m : V → ℚ) :
    ∑ x : Fin arity → V, slots arity m x = (∑ i, m i) ^ arity := by
  classical
  simpa [slots] using (Fintype.prod_sum (fun (_ : Fin arity) (v : V) => m v)).symm

private theorem sum_depthWeight (n : ℕ) :
    ∑ j : Fin n, (1 / 2 : ℚ) ^ (j.val + 1) = 1 - (1 / 2 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- Among the positive-weight descriptors, `none` is the state's current pivot
and `some (j, v)` is a later pivot. Other preceding descriptors have weight zero. -/
abbrev PivotChoice (V : Type*) (k : ℕ) := Option (Σ j : Fin k, Descendant V j.val)

/-- Weight assigned to a current (`none`) or future (`some ⟨j, v⟩`) pivot choice. -/
@[expose] def pivotMass {V : Type*} (m : V → ℚ) {k : ℕ} : PivotChoice V k → ℚ
  | none => 1 / 2
  | some ⟨j, v⟩ => (1 / 2 : ℚ) ^ (j.val + 2) * spread j.val (m v.1)

/-- Closed-form sum of `pivotMass` over all current and future pivot descriptors up to depth `k`. -/
theorem sum_pivotMass {V : Type*} [Fintype V] (m : V → ℚ) (k : ℕ) :
    ∑ ρ : PivotChoice V k, pivotMass m ρ =
      1 / 2 + (1 / 2 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) * ∑ i, m i := by
  classical
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [pivotMass]
  simp_rw [← Finset.mul_sum, sum_descendantMass]
  rw [← Finset.sum_mul]
  have h : ∑ j : Fin k, (1 / 2 : ℚ) ^ (j.val + 2) =
      (1 / 2 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) := by
    rw [← sum_depthWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show j.val + 2 = (j.val + 1) + 1 by omega, pow_succ]
    ring
  rw [h]

/-- The weight on one selected expert; `k` is the destination offset. -/
@[expose] def expertWeight {V : Type*} (m : V → ℚ) (arity k : ℕ)
    (x : Fin arity → Descendant V k) (ρ : PivotChoice V k) : ℚ :=
  (1 / 2 : ℚ) ^ (k + 1) * slots arity (fun v : Descendant V k => spread k (m v.1)) x *
    pivotMass m ρ

/-- Expert weights across all offsets below `levels` sum to at most `1` when `∑ i, m i ≤ 1`. -/
theorem sum_expertWeight_le_one {V : Type*} [Fintype V] (m : V → ℚ)
    (hm : ∀ i, 0 ≤ m i) (hM : ∑ i, m i ≤ 1) (arity levels : ℕ) :
    ∑ k : Fin levels, ∑ x : Fin arity → Descendant V k.val,
      ∑ ρ : PivotChoice V k.val, expertWeight m arity k.val x ρ ≤ 1 := by
  classical
  have hM0 : 0 ≤ ∑ i, m i := Finset.sum_nonneg (fun i _ => hm i)
  calc
    _ ≤ ∑ k : Fin levels, (1 / 2 : ℚ) ^ (k.val + 1) := by
      apply Finset.sum_le_sum
      intro k _
      simp_rw [expertWeight, ← Finset.mul_sum, sum_pivotMass, ← Finset.sum_mul,
        ← Finset.mul_sum, sum_slots, sum_descendantMass]
      have hP : 1 / 2 + (1 / 2 : ℚ) * (1 - (1 / 2 : ℚ) ^ k.val) * ∑ i, m i ≤ 1 := by
        nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) k.val) hM0]
      have hA : (∑ i, m i) ^ arity ≤ 1 := pow_le_one₀ hM0 hM
      have hn : 0 ≤ (1 / 2 : ℚ) ^ (k.val + 1) := by positivity
      calc
        _ ≤ (1 / 2 : ℚ) ^ (k.val + 1) * (∑ i, m i) ^ arity * 1 :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg hn (pow_nonneg hM0 _))
        _ ≤ (1 / 2 : ℚ) ^ (k.val + 1) := by simpa using mul_le_mul_of_nonneg_left hA hn
    _ ≤ 1 := by
      rw [sum_depthWeight]
      linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) levels]

/-- Where an expert's pivot lies relative to a fixed parent-child step.
For a future pivot only its child's ancestor affects its mass. -/
inductive PivotSite (V : Type*)
  /-- The parent state's current inherited pivot. -/
  | current
  /-- Any strictly earlier pivot distinct from the parent's current pivot. -/
  | otherPast
  /-- A new pivot chosen at parent vertex `i`. -/
  | atParent (i : V)
  /-- A future pivot `offset` levels below the child, descending from `i`. -/
  | later (offset : ℕ) (i : V × Bool)

/-- Parent-level pivot weight assigned to each relative `PivotSite`. -/
@[expose] def parentPivot {V : Type*} (m : V → ℚ) : PivotSite V → ℚ
  | .current => 1 / 2
  | .otherPast => 0
  | .atParent i => m i / 4
  | .later r i => (1 / 2 : ℚ) ^ (r + 3) * spread (r + 1) (m i.1)

/-- Child-level pivot weight for a transition choosing `newPivot` with child weights `w`. -/
@[expose] def childPivot {V : Type*} [DecidableEq V] (w : V × Bool → ℚ)
    (newPivot : Option V) : PivotSite V → ℚ
  | .current => if newPivot = none then 1 / 2 else 0
  | .otherPast => 0
  | .atParent i => if newPivot = some i then 1 / 2 else 0
  | .later r i => (1 / 2 : ℚ) ^ (r + 2) * spread r (w i)

private theorem childPivot_nonneg {V : Type*} [DecidableEq V] (w : V × Bool → ℚ)
    (hw : ∀ i, 0 ≤ w i) (pivot : Option V) (ρ : PivotSite V) :
    0 ≤ childPivot w pivot ρ := by
  cases ρ with
  | current =>
    simp only [childPivot]
    split_ifs <;> norm_num
  | otherPast => exact le_rfl
  | atParent _ =>
    simp only [childPivot]
    split_ifs <;> norm_num
  | later _ i =>
    simp only [childPivot, spread]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hw i))

/-- The signed duplication gives a factor of at most eight in mass; spreading the
child's mass over half as many descendants costs one additional factor of two. -/
theorem spread_le_sixteen (n : ℕ) {u v : ℚ} (h : v ≤ 8 * u) :
    spread n v ≤ 16 * spread (n + 1) u := by
  rw [spread_succ]
  unfold spread
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) n)
  linarith only [h']

/-- Averaging `childPivot` over any bounded-density pivot distribution is at most `64` times
`parentPivot`. -/
theorem sum_childPivot_le {V J : Type*} [DecidableEq V] [Fintype J]
    (p : J → ℚ) (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (w : J → V × Bool → ℚ)
    (hw : ∀ t i, w t i ≤ 8 * m i.1)
    (newPivot : J → Option V)
    (hnew : ∀ i, (∑ t, if newPivot t = some i then p t else 0) ≤ 32 * m i)
    (ρ : PivotSite V) :
    ∑ t, p t * childPivot (w t) (newPivot t) ρ ≤ 64 * parentPivot m ρ := by
  classical
  cases ρ with
  | otherPast => simp [parentPivot, childPivot]
  | current =>
    calc
      _ ≤ ∑ t, p t * (1 / 2 : ℚ) := by
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left _ (hp t)
        simp only [childPivot]
        split_ifs <;> norm_num
      _ ≤ _ := by
        rw [← Finset.sum_mul, hprob]
        norm_num [parentPivot]
  | atParent i =>
    calc
      _ = (∑ t, if newPivot t = some i then p t else 0) * (1 / 2 : ℚ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : newPivot t = some i <;> simp [h, childPivot]
      _ ≤ _ := by
        simp only [parentPivot]
        linarith [hnew i]
  | later r i =>
    have hv : ∀ t, childPivot (w t) (newPivot t) (.later r i) ≤
        64 * parentPivot m (.later r i) := by
      intro t
      simp only [childPivot, parentPivot]
      have h1 := spread_le_sixteen r (hw t i)
      have h2 := mul_le_mul_of_nonneg_left h1
        (pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) (r + 2))
      have h3 : 0 ≤ (1 / 2 : ℚ) ^ (r + 2) * spread (r + 1) (m i.1) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (hm _))
      rw [pow_succ (1 / 2 : ℚ) (r + 2)]
      linarith only [h2, h3]
    calc
      _ ≤ ∑ t, p t * (64 * parentPivot m (.later r i)) :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hv t) (hp t))
      _ = _ := by rw [← Finset.sum_mul, hprob, one_mul]

/-- One-step transfer, including a random pivot or a single inherited pivot.
The child weights may depend on the sampled transition. Each destination
tuple is specified by its ancestor at the child level; its later signs do
not affect its mass. The bound is the paper's `C₀` at `δ = 1 / 16`. -/
theorem one_step_transfer {V J : Type*} [DecidableEq V] [Fintype J]
    (p : J → ℚ) (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (w : J → V × Bool → ℚ)
    (hw₀ : ∀ t i, 0 ≤ w t i) (hw : ∀ t i, w t i ≤ 8 * m i.1)
    (newPivot : J → Option V)
    (hnew : ∀ i, (∑ t, if newPivot t = some i then p t else 0) ≤ 32 * m i)
    (arity r : ℕ) (x : Fin arity → V × Bool) (ρ : PivotSite V) :
    ∑ t, p t * ((1 / 2 : ℚ) ^ (r + 1) *
        slots arity (fun i => spread r (w t i)) x * childPivot (w t) (newPivot t) ρ) ≤
      8 * 16 ^ (arity + 1) * ((1 / 2 : ℚ) ^ (r + 2) *
        slots arity (fun i : V × Bool => spread (r + 1) (m i.1)) x * parentPivot m ρ) := by
  classical
  let a := slots arity (fun i : V × Bool => spread (r + 1) (m i.1)) x
  let b := fun t => slots arity (fun i => spread r (w t i)) x
  have ha : 0 ≤ a := Finset.prod_nonneg (fun c _ => mul_nonneg (by positivity) (hm _))
  have hb : ∀ t, b t ≤ 16 ^ arity * a := by
    intro t
    calc
      _ ≤ ∏ c, 16 * spread (r + 1) (m (x c).1) := by
        apply Finset.prod_le_prod₀
        · intro c _
          exact mul_nonneg (by positivity) (hw₀ t _)
        · intro c _
          exact spread_le_sixteen r (hw t _)
      _ = _ := by simp [a, slots, Finset.prod_mul_distrib]
  let D := (1 / 2 : ℚ) ^ (r + 1)
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hP := sum_childPivot_le p hp hprob m hm w hw newPivot hnew ρ
  calc
    _ ≤ ∑ t, (D * (16 ^ arity * a)) * (p t * childPivot (w t) (newPivot t) ρ) := by
      apply Finset.sum_le_sum
      intro t _
      calc
        _ ≤ p t * (D * (16 ^ arity * a) * childPivot (w t) (newPivot t) ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hb t) hD) (childPivot_nonneg _ (hw₀ t) _ _)) (hp t)
        _ = _ := by ring
    _ = D * (16 ^ arity * a) * (∑ t, p t * childPivot (w t) (newPivot t) ρ) := by
      rw [Finset.mul_sum]
    _ ≤ D * (16 ^ arity * a) * (64 * parentPivot m ρ) :=
      mul_le_mul_of_nonneg_left hP (mul_nonneg hD (mul_nonneg (by positivity) ha))
    _ = _ := by
      simp only [a, D, pow_succ]
      ring

/-- At the local depth, a tuple/pivot expert carries precisely `M ^ d / 4` times
its probability under `d` independent draws from normalized active mass. -/
theorem local_expertWeight {V : Type*} [Fintype V] (m : V → ℚ) (arity : ℕ)
    (x : Fin arity → Descendant V 0) (hM : ∑ i, m i ≠ 0) :
    expertWeight m arity 0 x none = ((∑ i, m i) ^ arity / 4) *
      slots arity (fun i : Descendant V 0 => m i.1 / (∑ j, m j)) x := by
  simp only [expertWeight, pivotMass, slots, spread, zero_add, pow_one, pow_zero, one_mul,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    (1 / 2 : ℚ) * (∏ c, m (x c).1) * (1 / 2)
      = (1 / 4 : ℚ) * (∏ c, m (x c).1) := by ring
    _ = ((∑ i, m i) ^ arity * ((∑ i, m i) ^ arity)⁻¹) *
        ((1 / 4 : ℚ) * (∏ c, m (x c).1)) := by
      rw [mul_inv_cancel₀ (pow_ne_zero arity hM), one_mul]
    _ = ((∑ i, m i) ^ arity / 4) * ((∏ c, m (x c).1) / (∑ j, m j) ^ arity) := by
      simp only [div_eq_mul_inv]
      ring

/-- Restrict the vertex masses to the active coordinates of a state. -/
@[expose] def maskedMass {V : Type*} [DecidableEq V] (S : Finset V) (m : V → ℚ) (i : V) : ℚ :=
  if i ∈ S then m i else 0

/-- Summing `maskedMass S m` over all vertices equals summing `m` over `S`. -/
theorem sum_maskedMass {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (m : V → ℚ) :
    ∑ i, maskedMass S m i = ∑ i ∈ S, m i := by
  simp [maskedMass]

/-- Masking a nonnegative mass function preserves nonnegativity. -/
theorem maskedMass_nonneg {V : Type*} [DecidableEq V] (S : Finset V) (m : V → ℚ)
    (hm : ∀ i, 0 ≤ m i) (i : V) : 0 ≤ maskedMass S m i := by
  unfold maskedMass
  split
  · exact hm i
  · exact le_rfl

/-- The child mass used in transfer is the actual mass of Section 4 with both
the parent's active set and its new pivot's set of strict violators applied. -/
@[expose] def transitionMass {V : Type*} [DecidableEq V] (h : Bool) (S U : Finset V)
    (m : V → ℚ) : V × Bool → ℚ :=
  maskedMass (States.Mass.childActive h S U) (fun i => States.Mass.factor h i.2 * m i.1)

/-- Each child copy weight under `transitionMass` is nonnegative and at most `8` times its
masked parent weight. -/
theorem transitionMass_bounds {V : Type*} [DecidableEq V] (h : Bool) (S U : Finset V)
    (hU : U ⊆ S) (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (v : V × Bool) :
    0 ≤ transitionMass h S U m v ∧ transitionMass h S U m v ≤ 8 * maskedMass S m v.1 := by
  have hf : 0 ≤ States.Mass.factor h v.2 ∧ States.Mass.factor h v.2 ≤ 8 := by
    unfold States.Mass.factor
    split <;> norm_num
  by_cases hv : v ∈ States.Mass.childActive h S U
  · have hi : v.1 ∈ S := by
      rcases Finset.mem_union.mp hv with h1 | h1
      · exact (Finset.mem_product.mp h1).1
      · exact hU (Finset.mem_product.mp h1).1
    simp only [transitionMass, maskedMass, ite_eq_left hv, ite_eq_left hi]
    exact ⟨mul_nonneg hf.1 (hm _), mul_le_mul_of_nonneg_right hf.2 (hm _)⟩
  · simp only [transitionMass, maskedMass, ite_eq_right hv]
    exact ⟨le_rfl, mul_nonneg (by norm_num) (maskedMass_nonneg S m hm v.1)⟩

/-- Section 6 one-step transfer specialized to the actual active vertex
weights of Section 4. Only the upper bound on new pivot probabilities remains
as a hypothesis on the distribution of legal transitions. -/
theorem transition_expertWeight_le {V J : Type*} [DecidableEq V] [Fintype J]
    (p : J → ℚ) (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (h : Bool) (S : Finset V) (U : J → Finset V) (hU : ∀ t, U t ⊆ S)
    (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (newPivot : J → Option V)
    (hnew : ∀ i, (∑ t, if newPivot t = some i then p t else 0) ≤ 32 * maskedMass S m i)
    (arity r : ℕ) (x : Fin arity → V × Bool) (ρ : PivotSite V) :
    let w := fun t => transitionMass h S (U t) m
    let a := maskedMass S m
    ∑ t, p t * ((1 / 2 : ℚ) ^ (r + 1) * slots arity (fun i => spread r (w t i)) x *
        childPivot (w t) (newPivot t) ρ) ≤ 8 * 16 ^ (arity + 1) *
      ((1 / 2 : ℚ) ^ (r + 2) * slots arity (fun i : V × Bool => spread (r + 1) (a i.1)) x *
        parentPivot a ρ) :=
  one_step_transfer p hp hprob (maskedMass S m) (maskedMass_nonneg _ _ hm)
    (fun t => transitionMass h S (U t) m)
    (fun t i => (transitionMass_bounds h S (U t) (hU t) m hm i).1)
    (fun t i => (transitionMass_bounds h S (U t) (hU t) m hm i).2)
    newPivot hnew arity r x ρ

/-- Read a descendant from the child level by peeling off its first sign. -/
@[expose] def splitDescendant {V : Type*} {r : ℕ} (v : Descendant V (r + 1)) :
    Descendant (V × Bool) r :=
  ((v.1, v.2 0), fun i => v.2 i.succ)

/-- Classify a parent's descriptor by its depth relative to this step. -/
@[expose] def pivotSite {V : Type*} {r : ℕ} : PivotChoice V (r + 1) → PivotSite V
  | none => .current
  | some ⟨⟨0, _⟩, v⟩ => .atParent v.1
  | some ⟨⟨j + 1, _⟩, v⟩ => .later j (splitDescendant v).1

private theorem parentPivot_site {V : Type*} {r : ℕ} (m : V → ℚ) (ρ : PivotChoice V (r + 1)) :
    parentPivot m (pivotSite ρ) = pivotMass m ρ := by
  cases ρ with
  | none => rfl
  | some ρ =>
    obtain ⟨⟨j, _⟩, v⟩ := ρ
    cases j with
    | zero =>
      simp only [pivotSite, parentPivot, pivotMass, spread, pow_zero, one_mul]
      ring
    | succ _ => rfl

/-- Read the same global descriptor in a child state. The outer option records
whether it became unavailable, and the inner one distinguishes current and future
pivots. -/
@[expose] def reindexPivot {V : Type*} [DecidableEq V] {r : ℕ} (newPivot : Option V) :
    PivotChoice V (r + 1) → Option (PivotChoice (V × Bool) r)
  | none => if newPivot = none then some none else none
  | some ⟨⟨0, _⟩, v⟩ => if newPivot = some v.1 then some none else none
  | some ⟨⟨j + 1, hj⟩, v⟩ =>
    some (some ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, splitDescendant v⟩)

private theorem childPivot_site {V : Type*} [DecidableEq V] {r : ℕ} (w : V × Bool → ℚ)
    (newPivot : Option V) (ρ : PivotChoice V (r + 1)) :
    (reindexPivot newPivot ρ).elim 0 (pivotMass w) = childPivot w newPivot (pivotSite ρ) := by
  cases ρ with
  | none =>
    by_cases h : newPivot = none <;> simp [reindexPivot, pivotSite, pivotMass, childPivot, h]
  | some ρ =>
    obtain ⟨⟨j, _⟩, v⟩ := ρ
    cases j with
    | zero =>
      by_cases h : newPivot = some v.1 <;>
        simp [reindexPivot, pivotSite, pivotMass, childPivot, h]
    | succ _ => rfl

/-- A child gives weight zero to a parent descriptor that the transition discarded. -/
@[expose] def reindexedWeight {V : Type*} [DecidableEq V] (w : V × Bool → ℚ)
    (newPivot : Option V) {arity r : ℕ} (x : Fin arity → Descendant V (r + 1))
    (ρ : PivotChoice V (r + 1)) : ℚ :=
  (reindexPivot newPivot ρ).elim 0 (expertWeight w arity r (fun j => splitDescendant (x j)))

private theorem reindexedWeight_eq {V : Type*} [DecidableEq V] (w : V × Bool → ℚ)
    (newPivot : Option V) {arity r : ℕ} (x : Fin arity → Descendant V (r + 1))
    (ρ : PivotChoice V (r + 1)) :
    reindexedWeight w newPivot x ρ = (1 / 2 : ℚ) ^ (r + 1) *
      slots arity (fun i => spread r (w i)) (fun c => (splitDescendant (x c)).1) *
        childPivot w newPivot (pivotSite ρ) := by
  rw [← childPivot_site, reindexedWeight]
  cases reindexPivot newPivot ρ with
  | none => simp
  | some _ => rfl

/-- One-step transfer on the same parent-indexed skeleton, using its actual
expert weight on both sides and the active set in each sampled transition. -/
theorem reindexedWeight_transfer {V J : Type*} [DecidableEq V] [Fintype J]
    (p : J → ℚ) (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (h : Bool) (S : Finset V) (U : J → Finset V) (hU : ∀ t, U t ⊆ S)
    (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (newPivot : J → Option V)
    (hnew : ∀ i, (∑ t, if newPivot t = some i then p t else 0) ≤ 32 * maskedMass S m i)
    {arity r : ℕ} (x : Fin arity → Descendant V (r + 1)) (ρ : PivotChoice V (r + 1)) :
    ∑ t, p t * reindexedWeight (transitionMass h S (U t) m) (newPivot t) x ρ ≤
      8 * 16 ^ (arity + 1) * expertWeight (maskedMass S m) arity (r + 1) x ρ := by
  simp_rw [reindexedWeight_eq]
  have hv := transition_expertWeight_le p hp hprob h S U hU m hm newPivot hnew arity r
    (fun c => (splitDescendant (x c)).1) (pivotSite ρ)
  simpa only [parentPivot_site, expertWeight, slots, splitDescendant] using hv

/-- Recover a parent-level descendant by restoring the first sign. -/
@[expose] def joinDescendant {V : Type*} {r : ℕ} :
    Descendant (V × Bool) r → Descendant V (r + 1)
  | ((v, b), rest) => (v, Fin.cons b rest)

/-- Peeling off the first sign after `joinDescendant` recovers the child descendant. -/
@[simp, scoped grind =]
theorem split_joinDescendant {V : Type*} {r : ℕ} (v : Descendant (V × Bool) r) :
    splitDescendant (joinDescendant v) = v := by
  obtain ⟨⟨_, _⟩, _⟩ := v
  simp [joinDescendant, splitDescendant]

/-- Restoring the first sign after `splitDescendant` recovers the parent descendant. -/
@[simp, scoped grind =]
theorem join_splitDescendant {V : Type*} {r : ℕ} (v : Descendant V (r + 1)) :
    joinDescendant (splitDescendant v) = v := by
  obtain ⟨_, _⟩ := v
  simp only [joinDescendant, splitDescendant, Prod.mk.injEq, true_and]
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j <;> simp

/-- Every active child descriptor has one parent descriptor, even when a new
pivot is installed instead of inheriting the old pivot. -/
@[expose] def joinPivot {V : Type*} (newPivot : Option V) {r : ℕ} :
    PivotChoice (V × Bool) r → PivotChoice V (r + 1)
  | none =>
    match newPivot with
    | none => none
    | some i => some ⟨⟨0, Nat.zero_lt_succ _⟩, i, Fin.elim0⟩
  | some ⟨j, v⟩ => some ⟨j.succ, joinDescendant v⟩

/-- Reindexing a parent descriptor built by `joinPivot` recovers `some ξ`. -/
@[simp, scoped grind =]
theorem reindex_joinPivot {V : Type*} [DecidableEq V] (newPivot : Option V)
    {r : ℕ} (ξ : PivotChoice (V × Bool) r) :
    reindexPivot newPivot (joinPivot newPivot ξ) = some ξ := by
  cases ξ with
  | none =>
    cases newPivot with
    | none => rfl
    | some i =>
      change (if some i = some i then some none else none) =
        (some none : Option (PivotChoice (V × Bool) r))
      simp
  | some ξ =>
    obtain ⟨⟨_, _⟩, _⟩ := ξ
    simp [joinPivot, reindexPivot]

/-- `joinPivot` is the left inverse of `reindexPivot` whenever reindexing succeeds. -/
theorem joinPivot_of_reindex {V : Type*} [DecidableEq V] {newPivot : Option V} {r : ℕ}
    {ρ : PivotChoice V (r + 1)} {ξ : PivotChoice (V × Bool) r}
    (hρ : reindexPivot newPivot ρ = some ξ) : joinPivot newPivot ξ = ρ := by
  cases ρ with
  | none =>
    cases newPivot with
    | none =>
      obtain rfl : (none : PivotChoice (V × Bool) r) = ξ := Option.some.inj hρ
      rfl
    | some _ => simp [reindexPivot] at hρ
  | some ρ =>
    obtain ⟨⟨j, _⟩, v⟩ := ρ
    cases j with
    | zero =>
      obtain ⟨i, bits⟩ := v
      cases newPivot with
      | none => simp [reindexPivot] at hρ
      | some i' =>
        by_cases hi : i' = i
        · subst i'
          simp only [reindexPivot, ↓reduceIte, Option.some.injEq] at hρ
          subst ξ
          have hbits : (Fin.elim0 : Fin 0 → Bool) = bits := Subsingleton.elim _ _
          simp [joinPivot, hbits]
        · simp [reindexPivot, hi] at hρ
    | succ _ =>
      simp only [reindexPivot, Option.some.injEq] at hρ
      subst ξ
      simp [joinPivot]

/-- Sum over the parent's complete list of pivot descriptors after transporting
child weights. Dropped past pivots make no contribution, and every child
descriptor contributes exactly once. The score function may be arbitrary. -/
theorem sum_reindexedWeight_mul {V : Type*} [Fintype V] [DecidableEq V]
    (w : V × Bool → ℚ) (newPivot : Option V) {arity r : ℕ}
    (x : Fin arity → Descendant V (r + 1)) (score : PivotChoice V (r + 1) → ℚ) :
    ∑ ρ, reindexedWeight w newPivot x ρ * score ρ =
      ∑ ξ, expertWeight w arity r (fun j => splitDescendant (x j)) ξ *
        score (joinPivot newPivot ξ) := by
  classical
  let v := expertWeight w arity r (fun j => splitDescendant (x j))
  have he (ρ : PivotChoice V (r + 1)) : reindexedWeight w newPivot x ρ =
      ∑ ξ : PivotChoice (V × Bool) r, if joinPivot newPivot ξ = ρ then v ξ else 0 := by
    cases hr : reindexPivot newPivot ρ with
    | none =>
      rw [reindexedWeight, hr, Option.elim_none]
      symm
      apply Finset.sum_eq_zero
      intro ξ _
      have hne : joinPivot newPivot ξ ≠ ρ := by
        rintro rfl
        rw [reindex_joinPivot] at hr
        contradiction
      simp [hne]
    | some ψ =>
      have hm (ξ : PivotChoice (V × Bool) r) : joinPivot newPivot ξ = ρ ↔ ξ = ψ := by
        constructor
        · rintro rfl
          simpa using hr
        · rintro rfl
          exact joinPivot_of_reindex hr
      simp [reindexedWeight, hr, hm, v]
  simp_rw [he, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ _
  simp_rw [ite_mul, zero_mul]
  simp [v]

/-! ## Transporting global score families and identifier pushforwards -/

/-- Scores on skeletons for the successive destinations in the remaining levels. -/
abbrev ScoreFamily (V : Type*) (arity levels : ℕ) :=
  (k : Fin levels) → (Fin arity → Descendant V k.val) → PivotChoice V k.val → ℚ

/-- The sum of weighted scores on all the active skeletons. -/
@[expose] def scoreMass {V : Type*} [Fintype V] {arity levels : ℕ} (m : V → ℚ)
    (s : ScoreFamily V arity levels) : ℚ :=
  ∑ k, ∑ x, ∑ ρ, expertWeight m arity k.val x ρ * s k x ρ

/-- Exclude the parent's local experts, retaining each deeper score once. -/
@[expose] def deeperScoreMass {V : Type*} [Fintype V] {arity levels : ℕ} (m : V → ℚ)
    (s : ScoreFamily V arity (levels + 1)) : ℚ :=
  ∑ k : Fin levels, ∑ x, ∑ ρ, expertWeight m arity (k.val + 1) x ρ * s k.succ x ρ

/-- Look up the parent's score of an expert described in child coordinates. -/
@[expose] def childScores {V : Type*} {arity levels : ℕ} (pivot : Option V)
    (s : ScoreFamily V arity (levels + 1)) : ScoreFamily (V × Bool) arity levels :=
  fun k x ρ => s k.succ (fun c => joinDescendant (x c)) (joinPivot pivot ρ)

private def descendantEquiv (V : Type*) (k : ℕ) :
    Descendant V (k + 1) ≃ Descendant (V × Bool) k where
  toFun := splitDescendant
  invFun := joinDescendant
  left_inv := join_splitDescendant
  right_inv := split_joinDescendant

/-- Exact change of variables in the child's induction charge. -/
theorem sum_reindexedWeight_all {V : Type*} [DecidableEq V] [Fintype V] {arity levels : ℕ}
    (w : V × Bool → ℚ) (pivot : Option V) (s : ScoreFamily V arity (levels + 1)) :
    ∑ k : Fin levels, ∑ x, ∑ ρ, reindexedWeight w pivot x ρ * s k.succ x ρ =
      scoreMass w (childScores pivot s) := by
  classical
  unfold scoreMass
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [sum_reindexedWeight_mul]
  let e := Equiv.piCongrRight (fun (_ : Fin arity) => descendantEquiv V k.val)
  let F := fun y : Fin arity → Descendant (V × Bool) k.val =>
    ∑ ρ, expertWeight w arity k.val y ρ * childScores pivot s k y ρ
  trans ∑ x, F (e x)
  · apply Finset.sum_congr rfl
    intro x _
    change (∑ ξ, expertWeight w arity k.val (fun j => splitDescendant (x j)) ξ *
      s k.succ x (joinPivot pivot ξ)) = ∑ ξ,
      expertWeight w arity k.val (fun j => splitDescendant (x j)) ξ *
        s k.succ (fun c => joinDescendant (splitDescendant (x c))) (joinPivot pivot ξ)
    simp only [join_splitDescendant]
  · exact e.sum_comp F

/-- Every skeleton expert weight is nonnegative whenever vertex masses are nonnegative. -/
theorem expertWeight_nonneg {V : Type*} (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (arity k : ℕ)
    (x : Fin arity → Descendant V k) (ρ : PivotChoice V k) : 0 ≤ expertWeight m arity k x ρ := by
  have hv (v : Descendant V k) : 0 ≤ spread k (m v.1) := mul_nonneg (by positivity) (hm _)
  have hs : 0 ≤ slots arity (fun v : Descendant V k => spread k (m v.1)) x :=
    Finset.prod_nonneg (fun j _ => hv _)
  have hρ : 0 ≤ pivotMass m ρ := by
    cases ρ with
    | none => norm_num [pivotMass]
    | some a =>
      obtain ⟨_, v⟩ := a
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hm v.1))
  exact mul_nonneg (mul_nonneg (by positivity) hs) hρ

/-- Dropping the depth-zero local experts can only decrease a nonnegative score mass. -/
theorem deeperScoreMass_le {V : Type*} [Fintype V] {arity levels : ℕ} (m : V → ℚ)
    (hm : ∀ i, 0 ≤ m i) (s : ScoreFamily V arity (levels + 1))
    (hs : ∀ k x ρ, 0 ≤ s k x ρ) : deeperScoreMass m s ≤ scoreMass m s := by
  unfold scoreMass deeperScoreMass
  rw [Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ρ _ =>
    mul_nonneg (expertWeight_nonneg m hm arity 0 x ρ) (hs 0 x ρ))

/-- The one-step transfer integrated against arbitrary nonnegative global
scores. Each sampled child may use a different pivot, hence a different
lookup of the same global score family. -/
theorem mixed_childScoreMass_le {V J : Type*} [DecidableEq V] [Fintype V] [Fintype J]
    (p : J → ℚ) (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (h : Bool) (S : Finset V) (U : J → Finset V) (hU : ∀ t, U t ⊆ S)
    (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (pivot : J → Option V)
    (hnew : ∀ i, (∑ t, if pivot t = some i then p t else 0) ≤ 32 * maskedMass S m i)
    {arity levels : ℕ} (s : ScoreFamily V arity (levels + 1))
    (hs : ∀ k x ρ, 0 ≤ s k x ρ) :
    ∑ t, p t * scoreMass (transitionMass h S (U t) m) (childScores (pivot t) s) ≤
      8 * 16 ^ (arity + 1) * deeperScoreMass (maskedMass S m) s := by
  classical
  let w := fun t => transitionMass h S (U t) m
  let c : ℚ := 8 * 16 ^ (arity + 1)
  simp_rw [← sum_reindexedWeight_all]
  calc
    _ = ∑ k : Fin levels, ∑ x, ∑ ρ,
        (∑ t, p t * reindexedWeight (w t) (pivot t) x ρ) * s k.succ x ρ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ρ _
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [w]
      ring
    _ ≤ ∑ k : Fin levels, ∑ x, ∑ ρ,
        c * expertWeight (maskedMass S m) arity (k.val + 1) x ρ * s k.succ x ρ := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro ρ _
      exact mul_le_mul_of_nonneg_right
        (reindexedWeight_transfer p hp hprob h S U hU m hm pivot hnew x ρ) (hs _ _ _)
    _ = _ := by simp only [deeperScoreMass, Finset.mul_sum, mul_assoc, c]

/-- If each positive-probability child state fails and incurs a unit charge,
the deeper parent experts carry at least `1 / C₀` units of score on this call. -/
theorem child_failure_charge {V J : Type*} [DecidableEq V] [Fintype V] [Fintype J]
    (p : J → ℚ) (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (h : Bool) (S : Finset V) (U : J → Finset V) (hU : ∀ t, U t ⊆ S)
    (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (pivot : J → Option V)
    (hnew : ∀ i, (∑ t, if pivot t = some i then p t else 0) ≤ 32 * maskedMass S m i)
    {arity levels : ℕ} (s : ScoreFamily V arity (levels + 1))
    (hs : ∀ k x ρ, 0 ≤ s k x ρ)
    (hfail : ∀ t, 0 < p t →
      1 ≤ scoreMass (transitionMass h S (U t) m) (childScores (pivot t) s)) :
    1 / (8 * 16 ^ (arity + 1)) ≤ deeperScoreMass (maskedMass S m) s := by
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 8 * 16 ^ (arity + 1))).mpr
  rw [mul_comm]
  apply le_trans _ (mixed_childScoreMass_le p hp hprob h S U hU m hm pivot hnew s hs)
  rw [← hprob]
  apply Finset.sum_le_sum
  intro t _
  rcases (hp t).eq_or_lt with ht | ht
  · simp [← ht]
  · simpa using mul_le_mul_of_nonneg_left (hfail t ht) (hp t)

/-- Relative skeletons with positive-weight pivot types, irrespective of their
chosen representative in the algorithm's full expert list. -/
abbrev SelectedSkeleton (V : Type*) (arity levels : ℕ) :=
  Σ k : Fin levels, (Fin arity → Descendant V k.val) × PivotChoice V k.val

/-- Push the fixed skeleton weights onto the actual expert identifiers.
All unselected identifiers automatically have zero weight. -/
@[expose] def selectedWeight {V E : Type*} [Fintype V] [DecidableEq E]
    {arity levels : ℕ} (m : V → ℚ) (select : SelectedSkeleton V arity levels → E) (e : E) : ℚ :=
  ∑ a : SelectedSkeleton V arity levels, match a with
    | ⟨k, x, ρ⟩ => if select ⟨k, x, ρ⟩ = e then expertWeight m arity k.val x ρ else 0

/-- Pushed-forward expert identifier weights are nonnegative. -/
theorem selectedWeight_nonneg {V E : Type*} [Fintype V] [DecidableEq E]
    {arity levels : ℕ} (m : V → ℚ) (hm : ∀ i, 0 ≤ m i)
    (select : SelectedSkeleton V arity levels → E) (e : E) : 0 ≤ selectedWeight m select e := by
  apply Finset.sum_nonneg
  rintro ⟨k, x, ρ⟩ _
  dsimp only
  split
  · exact expertWeight_nonneg m hm _ _ _ _
  · exact le_rfl

/-- Exact equality between charge on selected expert identifiers and the
native charge on the relative skeletons. This requires no injectivity
assumption on the identifier map. -/
theorem selectedWeight_scores {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    {arity levels : ℕ} (m : V → ℚ) (select : SelectedSkeleton V arity levels → E)
    (s : E → ℚ) : ∑ e, selectedWeight m select e * s e =
      scoreMass m (fun k x ρ => s (select ⟨k, x, ρ⟩)) := by
  classical
  unfold selectedWeight scoreMass
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_sigma,
    Fintype.sum_prod_type]

/-- Total pushed-forward expert weight is at most `1` when total vertex mass is at most `1`. -/
theorem sum_selectedWeight_le_one {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    {arity levels : ℕ} (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (hmass : ∑ i, m i ≤ 1)
    (select : SelectedSkeleton V arity levels → E) : ∑ e, selectedWeight m select e ≤ 1 := by
  have h := selectedWeight_scores m select (fun _ => 1)
  simp only [mul_one, scoreMass] at h
  rw [h]
  exact sum_expertWeight_le_one m hm hmass arity levels

/-- The same selected global expert identifier, expressed in child coordinates. -/
@[expose] def childSelection {V E : Type*} {arity levels : ℕ} (pivot : Option V)
    (select : SelectedSkeleton V arity (levels + 1) → E) :
    SelectedSkeleton (V × Bool) arity levels → E
  | ⟨k, x, ρ⟩ => select ⟨k.succ, (fun c => joinDescendant (x c)), joinPivot pivot ρ⟩

private theorem selectedWeight_occupancy {V E : Type*} [Fintype V] [DecidableEq E]
    {arity levels : ℕ} (m : V → ℚ) (select : SelectedSkeleton V arity levels → E) (e : E) :
    selectedWeight m select e =
      scoreMass m (fun k x ρ => if select ⟨k, x, ρ⟩ = e then 1 else 0) := by
  classical
  simp [selectedWeight, scoreMass, Fintype.sum_sigma, Fintype.sum_prod_type, mul_ite]

/-- Transfer on the actual list of expert identifiers, including unselected entries.
This also handles two skeletons that happen to choose the same identifier. -/
theorem selectedWeight_transfer {V J E : Type*} [DecidableEq V] [Fintype V] [Fintype J]
    [DecidableEq E] (p : J → ℚ) (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (h : Bool) (S : Finset V) (U : J → Finset V) (hU : ∀ t, U t ⊆ S)
    (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) (pivot : J → Option V)
    (hnew : ∀ i, (∑ t, if pivot t = some i then p t else 0) ≤ 32 * maskedMass S m i)
    {arity levels : ℕ} (select : SelectedSkeleton V arity (levels + 1) → E) (e : E) :
    ∑ t, p t * selectedWeight (transitionMass h S (U t) m) (childSelection (pivot t) select) e ≤
      8 * 16 ^ (arity + 1) * selectedWeight (maskedMass S m) select e := by
  let s : ScoreFamily V arity (levels + 1) := fun k x ρ => if select ⟨k, x, ρ⟩ = e then 1 else 0
  have hs (k) (x) (ρ) : 0 ≤ s k x ρ := by
    unfold s
    split <;> norm_num
  calc
    _ = ∑ t, p t * scoreMass (transitionMass h S (U t) m) (childScores (pivot t) s) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [selectedWeight_occupancy]
      rfl
    _ ≤ 8 * 16 ^ (arity + 1) * deeperScoreMass (maskedMass S m) s :=
      mixed_childScoreMass_le p hp hprob h S U hU m hm pivot hnew s hs
    _ ≤ 8 * 16 ^ (arity + 1) * scoreMass (maskedMass S m) s :=
      mul_le_mul_of_nonneg_left (deeperScoreMass_le _ (maskedMass_nonneg S m hm) s hs)
        (by positivity)
    _ = _ := by rw [selectedWeight_occupancy]

/-! ## Active local and deeper decomposition of expert score mass -/

/-- Identify a tuple of current vertices with the depth-zero descendants. -/
@[expose] def localTuple {V : Type*} {arity : ℕ} (x : Fin arity → V) :
    Fin arity → Descendant V 0 :=
  fun j => (x j, Fin.elim0)

private def localTupleEquiv (V : Type*) (arity : ℕ) :
    (Fin arity → V) ≃ (Fin arity → Descendant V 0) where
  toFun := localTuple
  invFun := fun x j => (x j).1
  left_inv _ := rfl
  right_inv _ := funext fun _ => Prod.ext rfl (Subsingleton.elim _ _)

/-- A tuple containing even one inactive vertex carries zero weight. -/
theorem slots_masked_zero {V : Type*} [DecidableEq V] (S : Finset V) (m : V → ℚ)
    {arity : ℕ} (x : Fin arity → V) (j : Fin arity) (hj : x j ∉ S) :
    slots arity (maskedMass S m) x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (by simp [maskedMass, hj])

/-- Summing the masked tuple weights is exactly summing over tuples of active
vertices; no positive mass is lost by replacing the type of slots by `S`. -/
theorem sum_masked_slots {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (m : V → ℚ) (arity : ℕ) (f : (Fin arity → V) → ℚ) :
    ∑ x, slots arity (maskedMass S m) x * f x =
      ∑ x : Fin arity → S, slots arity (fun i : S => m i) x * f (fun j => (x j : V)) := by
  classical
  let A := Fintype.piFinset (fun _ : Fin arity => S)
  calc
    _ = ∑ x ∈ A, slots arity (maskedMass S m) x * f x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ A)
      intro x _ hx
      have hn : ¬ ∀ j, x j ∈ S := fun ha => hx (Fintype.mem_piFinset.mpr ha)
      obtain ⟨j, hj⟩ := not_forall.mp hn
      rw [slots_masked_zero S m x j hj, zero_mul]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun x _ j => (x j : V))
      · intro x _
        exact Fintype.mem_piFinset.mpr (fun j => (x j).property)
      · intro x _ y _ h
        funext j
        exact Subtype.ext (congrFun h j)
      · intro x hx
        refine ⟨fun j => ⟨x j, (Fintype.mem_piFinset.mp hx) j⟩, Finset.mem_univ _, rfl⟩
      · intro x _
        simp [slots, maskedMass]

private theorem sum_local_pivots {V : Type*} [Fintype V] (m : V → ℚ) (arity : ℕ)
    (s : (Fin arity → Descendant V 0) → PivotChoice V 0 → ℚ) :
    ∑ x, ∑ ρ, expertWeight m arity 0 x ρ * s x ρ =
      (1 / 4 : ℚ) * ∑ x : Fin arity → V, slots arity m x * s (localTuple x) none := by
  classical
  let F := fun x : Fin arity → Descendant V 0 => ∑ ρ, expertWeight m arity 0 x ρ * s x ρ
  calc
    _ = ∑ x : Fin arity → V, F (localTuple x) := ((localTupleEquiv V arity).sum_comp F).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [F]
      rw [Fintype.sum_option, Fintype.sum_sigma, Fin.sum_univ_zero, add_zero]
      simp only [expertWeight, pivotMass, spread, slots, localTuple, zero_add, pow_one,
        pow_zero, one_mul]
      ring

/-- Scores on the active tuples at the state's own pivot. -/
@[expose] def activeLocalScores {V : Type*} {arity levels : ℕ} (S : Finset V)
    (s : ScoreFamily V arity (levels + 1)) (x : Fin arity → S) : ℚ :=
  s 0 (localTuple (fun j => (x j : V))) none

/-- Splitting the total into local and deeper scores, valid also at zero mass. -/
theorem scoreMass_split_active_raw {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (m : V → ℚ) {arity levels : ℕ} (s : ScoreFamily V arity (levels + 1)) :
    scoreMass (maskedMass S m) s =
      (1 / 4 : ℚ) * (∑ x : Fin arity → S, slots arity (fun i : S => m i) x *
        activeLocalScores S s x) + deeperScoreMass (maskedMass S m) s := by
  unfold scoreMass
  rw [Fin.sum_univ_succ]
  congr 1
  exact (sum_local_pivots (maskedMass S m) arity (s 0)).trans
    (congrArg (fun z : ℚ => (1 / 4 : ℚ) * z)
      (sum_masked_slots S m arity (fun x => s 0 (localTuple x) none)))

private theorem normalized_slots {V : Type*} [Fintype V] (m : V → ℚ) (hm : ∀ i, 0 ≤ m i)
    (arity : ℕ) (x : Fin arity → V) :
    slots arity m x = (∑ i, m i) ^ arity * drawWeight (fun i => m i / ∑ j, m j) x := by
  classical
  by_cases hM : ∑ i, m i = 0
  · have hz (i : V) : m i = 0 := by
      have h := Finset.single_le_sum (f := m) (fun j _ => hm j) (Finset.mem_univ i)
      exact le_antisymm (h.trans hM.le) (hm i)
    cases arity <;> simp [slots, drawWeight, hz]
  · simp only [slots, drawWeight, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact (mul_div_cancel₀ _ (pow_ne_zero arity hM)).symm

/-- The score mass equals the fixed local sampling weights used in Section 6
plus the deeper experts' mass. This identity covers empty active sets as well. -/
theorem scoreMass_split_active {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) {arity levels : ℕ}
    (s : ScoreFamily V arity (levels + 1)) :
    let M := ∑ i : S, m i
    scoreMass (maskedMass S m) s =
      (∑ x : Fin arity → S, (M ^ arity / 4) * drawWeight (fun i : S => m i / M) x *
        activeLocalScores S s x) + deeperScoreMass (maskedMass S m) s := by
  dsimp only
  rw [scoreMass_split_active_raw, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [normalized_slots (fun i : S => m i) (fun i => hm i) arity x]
  ring

/-- One finite type for all of the parent's deeper experts. -/
abbrev DeeperSkeleton (V : Type*) (arity levels : ℕ) :=
  Σ k : Fin levels, (Fin arity → Descendant V (k.val + 1)) × PivotChoice V (k.val + 1)

/-- Expert weight on a deeper skeleton at offset `k.val + 1`. -/
@[expose] def deeperWeight {V : Type*} {arity levels : ℕ} (m : V → ℚ) :
    DeeperSkeleton V arity levels → ℚ
  | ⟨k, x, ρ⟩ => expertWeight m arity (k.val + 1) x ρ

/-- Score lookup on a deeper skeleton within `s`. -/
@[expose] def deeperScores {V : Type*} {arity levels : ℕ}
    (s : ScoreFamily V arity (levels + 1)) : DeeperSkeleton V arity levels → ℚ
  | ⟨k, x, ρ⟩ => s k.succ x ρ

/-- Child-reindexed expert weight on a deeper parent skeleton. -/
@[expose] def childDeeperWeight {V : Type*} [DecidableEq V] {arity levels : ℕ}
    (w : V × Bool → ℚ) (pivot : Option V) : DeeperSkeleton V arity levels → ℚ
  | ⟨_, x, ρ⟩ => reindexedWeight w pivot x ρ

/-- `deeperScoreMass` equals the single sum over `DeeperSkeleton`. -/
theorem deeperScoreMass_eq_sum {V : Type*} [Fintype V] {arity levels : ℕ} (m : V → ℚ)
    (s : ScoreFamily V arity (levels + 1)) :
    deeperScoreMass m s = ∑ e, deeperWeight m e * deeperScores s e := by
  simp [deeperScoreMass, deeperWeight, deeperScores, Fintype.sum_sigma, Fintype.sum_prod_type]

/-- Every deeper skeleton weight is nonnegative when vertex masses are nonnegative. -/
theorem deeperWeight_nonneg {V : Type*} {arity levels : ℕ} (m : V → ℚ) (hm : ∀ i, 0 ≤ m i)
    (e : DeeperSkeleton V arity levels) : 0 ≤ deeperWeight m e :=
  expertWeight_nonneg m hm _ _ _ _

/-- Total deeper skeleton weight is at most `1` when total vertex mass is at most `1`. -/
theorem sum_deeperWeight_le_one {V : Type*} [Fintype V] (m : V → ℚ) (hm : ∀ i, 0 ≤ m i)
    (hM : ∑ i, m i ≤ 1) (arity levels : ℕ) :
    ∑ e : DeeperSkeleton V arity levels, deeperWeight m e ≤ 1 := by
  have h := deeperScoreMass_le m hm (arity := arity) (levels := levels) (fun _ _ _ => 1)
    (fun _ _ _ => zero_le_one)
  rw [deeperScoreMass_eq_sum] at h
  simp only [deeperScores, mul_one, scoreMass] at h
  exact h.trans (sum_expertWeight_le_one m hm hM arity (levels + 1))

/-- Pairing `childDeeperWeight` with `deeperScores` reproduces the child's `scoreMass`. -/
theorem sum_childDeeperWeight_scores {V : Type*} [DecidableEq V] [Fintype V] {arity levels : ℕ}
    (w : V × Bool → ℚ) (pivot : Option V) (s : ScoreFamily V arity (levels + 1)) :
    ∑ e, childDeeperWeight w pivot e * deeperScores s e = scoreMass w (childScores pivot s) := by
  simpa only [childDeeperWeight, deeperScores, Fintype.sum_sigma, Fintype.sum_prod_type] using
    sum_reindexedWeight_all w pivot s

/-- Exact total local mass, including zero active mass or arity zero. -/
theorem sum_local_samplingWeight {V : Type*} [Fintype V] (m : V → ℚ) (hm : ∀ i, 0 ≤ m i)
    (d : ℕ) :
    let M := ∑ i, m i
    ∑ x : Fin d → V, (M ^ d / 4) * drawWeight (fun i => m i / M) x = M ^ d / 4 := by
  dsimp only
  calc
    _ = (1 / 4 : ℚ) * ∑ x : Fin d → V, slots d m x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [normalized_slots m hm d x]
      ring
    _ = _ := by
      rw [sum_slots]
      ring

/-- Total local sampling weight is at most `1` whenever total mass is at most `1`. -/
theorem sum_local_samplingWeight_le_one {V : Type*} [Fintype V] (m : V → ℚ) (hm : ∀ i, 0 ≤ m i)
    (hM : ∑ i, m i ≤ 1) (d : ℕ) :
    let M := ∑ i, m i
    ∑ x : Fin d → V, (M ^ d / 4) * drawWeight (fun i => m i / M) x ≤ 1 := by
  dsimp only
  rw [sum_local_samplingWeight m hm d]
  have hp : (∑ i, m i) ^ d ≤ 1 := pow_le_one₀ (Finset.sum_nonneg (fun i _ => hm i)) hM
  linarith

/-- The form of the score-mass split with precisely the two finite index types
used by the trial charging inequality. -/
theorem scoreMass_split_sums {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (m : V → ℚ) (hm : ∀ i, 0 ≤ m i) {arity levels : ℕ} (s : ScoreFamily V arity (levels + 1)) :
    let M := ∑ i : S, m i
    scoreMass (maskedMass S m) s =
      (∑ x : Fin arity → S, (M ^ arity / 4) * drawWeight (fun i : S => m i / M) x *
        activeLocalScores S s x) +
      ∑ e : DeeperSkeleton V arity levels, deeperWeight (maskedMass S m) e * deeperScores s e := by
  rw [scoreMass_split_active S m hm s, deeperScoreMass_eq_sum]

end Charging

/-! ## Finite reachable states of the duplicated-coordinate game -/

namespace States

open Finset
open Mass (Vertex weight depth)

variable {N R k : ℕ} {anchor : Fin N}

/-- The descriptor and finite active set carried by the analysis of a node. The
same publicly queried history may admit several such states. -/
structure FiniteState (N k : ℕ) where
  /-- Ancestral pivot descriptor active at depth `k`. -/
  pivot : Pivot N k
  /-- Finite set of active duplicated vertices at depth `k`. -/
  active : Finset (Vertex N k)

namespace FiniteState

/-- Hidden priority value of a depth-`k` duplicated vertex, inherited from its root coordinate. -/
@[expose] def value (h : Hidden N R anchor) (k : ℕ) (i : Vertex N k) : ℚ :=
  priority h (rootVertex N k i)

/-- Decode an ancestral pivot descriptor against the public baseline history into a shift. -/
@[expose] def decode (h : Hidden N R anchor) (history : History N) : Pivot N k → ℚ
  | none => 0
  | some ⟨j, v⟩ => value h j v - signed h.positive (history j v)

/-- Current threshold shift determined by `s.pivot` and `history`. -/
@[expose] def shift (s : FiniteState N k) (h : Hidden N R anchor) (history : History N) : ℚ :=
  decode h history s.pivot

/-- Initial finite state at depth `0` with no pivot and the hidden active set. -/
@[expose] def root (h : Hidden N R anchor) : FiniteState N 0 := ⟨none, h.active⟩

/-- Promote an old pivot or designate a vertex at the current depth. -/
@[expose] def childPivot (p : Pivot N k) : Option (Vertex N k) → Pivot N (k + 1)
  | none => p.map (fun ⟨j, v⟩ => ⟨j.castSucc, v⟩)
  | some i => some ⟨Fin.last k, i⟩

/-- Next threshold shift induced by inheriting `s.shift` (`none`) or pivoting on `some i`. -/
@[expose] def nextShift (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) : Option (Vertex N k) → ℚ
  | none => s.shift h history
  | some i => value h k i - signed h.positive (y i)

/-- Active vertices whose baseline threshold strictly exceeds the proposed next shift. -/
@[expose] def strictSet (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (o : Option (Vertex N k)) : Finset (Vertex N k) :=
  Mass.violators s.active (fun i => value h k i - signed h.positive (y i))
    (s.nextShift h history y o)

/-- Child finite state obtained by pushing baseline `y` and choosing pivot option `o`. -/
@[expose] def child (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (o : Option (Vertex N k)) : FiniteState N (k + 1) :=
  ⟨childPivot s.pivot o, Mass.childActive h.positive s.active (s.strictSet h history y o)⟩

/-- Decoding the child state's pivot against the extended history yields `s.nextShift`. -/
theorem child_shift (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (o : Option (Vertex N k)) :
    (s.child h history y o).shift h (history.push k y) = s.nextShift h history y o := by
  cases o with
  | some _ => simp [shift, child, childPivot, nextShift, decode, History.push]
  | none =>
    simp only [shift, child, childPivot, nextShift]
    cases s.pivot with
    | none => rfl
    | some a =>
      obtain ⟨j, _⟩ := a
      simp [decode, History.push, Nat.ne_of_lt j.isLt]

/-- Membership in `(s.child ...).active` matches the predicate `States.childActive`. -/
theorem mem_child (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (o : Option (Vertex N k)) (v : Vertex N (k + 1)) :
    v ∈ (s.child h history y o).active ↔
      childActive (· ∈ s.active) (value h k) y h.positive (s.nextShift h history y o) v :=
  mem_childActive_iff _ _ _ _ _ _

/-- Strict violators always form a subset of the parent's active vertices. -/
theorem strictSet_subset (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (o : Option (Vertex N k)) :
    s.strictSet h history y o ⊆ s.active := filter_subset _ _

/-- Total vertex mass of the active coordinates of `s`. -/
@[expose] def totalMass (s : FiniteState N k) (h : Hidden N R anchor) : ℚ :=
  ∑ i ∈ s.active, weight N k h.positive i

/-- Ambient vertex mass function masked to the active set of `s`. -/
@[expose] def ambientMass (s : FiniteState N k) (h : Hidden N R anchor) (v : Vertex N k) : ℚ :=
  Charging.maskedMass s.active (weight N k h.positive) v

/-- The child state's ambient mass equals `Charging.transitionMass` applied to `s`. -/
theorem child_ambientMass (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (o : Option (Vertex N k)) :
    (s.child h history y o).ambientMass h =
      Charging.transitionMass h.positive s.active (s.strictSet h history y o)
        (weight N k h.positive) := by
  funext v
  rfl

/-- Actual successes for this finite set. -/
@[expose] def wins (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (x : Vertex N k → ℚ) : Prop :=
  Succeeds (· ∈ s.active) (value h k) x h.positive (s.shift h history)

/-- The test for a child run uses the same returned prices for every proposed
descriptor. A decreasing shift is ineligible, even if those prices happen to succeed. -/
@[expose] def testPass (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (x : Vertex N (k + 1) → ℚ) (o : Option s.active) : Prop :=
  (s.shift h history ≤ s.nextShift h history y (o.map Subtype.val)) ∧
    (s.child h history y (o.map Subtype.val)).wins h (history.push k y) x

/-- Winning in a child state unfolds directly to `Succeeds` on `States.childActive`. -/
theorem child_wins_iff (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (o : Option (Vertex N k)) (x : Vertex N (k + 1) → ℚ) :
    (s.child h history y o).wins h (history.push k y) x ↔
      Succeeds (childActive (· ∈ s.active) (value h k) y h.positive (s.nextShift h history y o))
        (fun v => value h k v.1) x h.positive (s.nextShift h history y o) := by
  simp only [wins, child_shift, Succeeds, mem_child]
  rfl

/-- `testPass` coincides with `Charging.actualSuccess` on the active subtype. -/
theorem testPass_iff_actualSuccess (s : FiniteState N k) (h : Hidden N R anchor)
    (history : History N) (y : Vertex N k → ℚ) (x : Vertex N (k + 1) → ℚ) (o : Option s.active) :
    s.testPass h history y x o ↔
      Charging.actualSuccess Subtype.val (· ∈ s.active) (value h k) y h.positive
        (s.shift h history) x o := by
  cases o with
  | none => exact and_congr Iff.rfl (s.child_wins_iff _ _ _ _ _)
  | some _ => exact and_congr Iff.rfl (s.child_wins_iff _ _ _ _ _)

/-- Signed baseline surplus of vertex `i` at state `s`. -/
@[expose] def surplus (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (i : Vertex N k) : ℚ :=
  value h k i - s.shift h history - signed h.positive (y i)

/-- Price threshold for vertex `i` expressed in the original price sign. -/
@[expose] def priceThreshold (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (i : Vertex N k) : ℚ := signed h.positive (value h k i - s.shift h history)

/-- Failing `s.wins` is equivalent to some active vertex missing its price threshold. -/
theorem fails_iff_exists_miss (s : FiniteState N k) (h : Hidden N R anchor)
    (history : History N) (x : Vertex N k → ℚ) :
    ¬ s.wins h history x ↔
      ∃ i : s.active, Charging.misses h.positive (s.priceThreshold h history i) (x i) = true := by
  simp only [wins, Succeeds, not_forall, not_le, exists_prop]
  constructor
  · rintro ⟨i, hi, hfail⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    apply (Charging.misses_iff_positive_surplus (value h k) x h.positive (s.shift h history) i).2
    unfold Charging.probeSurplus
    linarith
  · rintro ⟨i, hm⟩
    refine ⟨i.val, i.property, ?_⟩
    have hp := (Charging.misses_iff_positive_surplus (value h k) x h.positive
      (s.shift h history) i.val).1 hm
    unfold Charging.probeSurplus at hp
    linarith

/-- Positive-surplus mass on `s.active` equals the sign-adjusted violated mass. -/
theorem positiveMass_eq_violatedMass (s : FiniteState N k) (h : Hidden N R anchor)
    (history : History N) (y : Vertex N k → ℚ) :
    Charging.positiveMass (fun i : s.active => weight N k h.positive i.val)
      (fun i => s.surplus h history y i) =
    Charging.violatedMass (fun i : s.active => weight N k h.positive i.val) h.positive
      (fun i => s.priceThreshold h history i) (fun i => y i) :=
  Charging.positiveMass_eq_violatedMass (fun i : s.active => i.val)
    (fun i : s.active => weight N k h.positive i.val) (value h k) y h.positive (s.shift h history)

/-- Passing the inherited child test prevents `parentPrices` from missing on any active vertex. -/
theorem inherited_pass_mapped (s : FiniteState N k) (h : Hidden N R anchor)
    (history : History N) (y : Vertex N k → ℚ) (x : Vertex N (k + 1) → ℚ)
    (pass : s.testPass h history y x none) (i : s.active) :
    Charging.misses h.positive (s.priceThreshold h history i) (parentPrices y x i) = false :=
  Charging.inherited_mapped_prices_do_not_miss
    ((s.testPass_iff_actualSuccess _ _ _ _ _).1 pass).2 i.property

/-- A child transition preserves `totalMass ≤ 1` when strict violators have mass `≤ 1 / 16`. -/
theorem child_totalMass_le (s : FiniteState N k) (h : Hidden N R anchor) (history : History N)
    (y : Vertex N k → ℚ) (o : Option (Vertex N k)) (hs : s.totalMass h ≤ 1)
    (hu : ∑ i ∈ s.strictSet h history y o, weight N k h.positive i ≤ 1 / 16) :
    (s.child h history y o).totalMass h ≤ 1 :=
  Mass.child_mass_le_one _ _ _ _ hs hu

/-- Sampling uses just the active subtype; all sums are still the original unnormalised masses. -/
theorem sum_on_active (s : FiniteState N k) (h : Hidden N R anchor) :
    (∑ i : s.active, weight N k h.positive i.val) = s.totalMass h :=
  Finset.sum_coe_sort _ _

private theorem sum_strictSet (s : FiniteState N k) (h : Hidden N R anchor)
    (history : History N) (y : Vertex N k → ℚ) (o : Option (Vertex N k)) :
    (∑ i ∈ s.strictSet h history y o, weight N k h.positive i) =
      ∑ i : s.active, if s.nextShift h history y o < value h k i - signed h.positive (y i)
        then weight N k h.positive i else 0 := by
  unfold strictSet Mass.violators
  rw [Finset.sum_filter]
  exact (Finset.sum_coe_sort _ _).symm

/-- An admissible probe test gives a nondecreasing shift and strict-violator mass `≤ 1 / 16`. -/
theorem admissible_shift_and_mass (s : FiniteState N k) (h : Hidden N R anchor)
    (history : History N) (y : Vertex N k → ℚ) (o : Option s.active)
    (ha : Charging.admissibleTest (fun i : s.active => weight N k h.positive i.val)
      (fun i : s.active => s.surplus h history y i.val) o) :
    s.shift h history ≤ s.nextShift h history y (o.map Subtype.val) ∧
      (∑ i ∈ s.strictSet h history y (o.map Subtype.val), weight N k h.positive i) ≤ 1 / 16 := by
  cases o with
  | none =>
    refine ⟨le_rfl, ?_⟩
    rw [sum_strictSet]
    change (∑ i ∈ univ.filter (fun i : s.active => 0 < s.surplus h history y i),
      weight N k h.positive i.val) ≤ 1 / 16 at ha
    rw [Finset.sum_filter] at ha
    apply le_trans (le_of_eq ?_) ha
    apply Finset.sum_congr rfl
    intro i _
    have he : s.shift h history < value h k i - signed h.positive (y i) ↔
        0 < s.surplus h history y i := by
      unfold surplus
      constructor <;> intro hlt <;> linarith
    simp only [Option.map_none, nextShift, he]
  | some j =>
    change (0 < s.surplus h history y j.val ∧
      (∑ i ∈ univ.filter (fun i : s.active => s.surplus h history y j < s.surplus h history y i),
        weight N k h.positive i.val) ≤ 1 / 16) at ha
    obtain ⟨hj, ha⟩ := ha
    constructor
    · change s.shift h history ≤ value h k j - signed h.positive (y j)
      unfold surplus at hj
      linarith
    · rw [sum_strictSet]
      rw [Finset.sum_filter] at ha
      apply le_trans (le_of_eq ?_) ha
      apply Finset.sum_congr rfl
      intro i _
      have he : value h k j - signed h.positive (y j) < value h k i - signed h.positive (y i) ↔
          s.surplus h history y j < s.surplus h history y i := by
        unfold surplus
        constructor <;> intro hlt <;> linarith
      simp only [Option.map_some, nextShift, he]

/-- A matching-sign skeleton's threshold shift agrees with `FiniteState.decode`. -/
theorem expert_shift (s : Skeleton N) (h : Hidden N R anchor) (history : History N)
    (hs : s.positive = h.positive) :
    s.shift (priority h) history = decode h history s.pivot := by
  unfold Skeleton.shift
  cases s.pivot with
  | none => rfl
  | some a =>
    obtain ⟨_, _⟩ := a
    simp [decode, value, Skeleton.signed, signed, hs]

end FiniteState

/-- Paths and histories are public; a hidden state is possible precisely by a sequence
of active, nondecreasing and mass-admissible pivot choices from the root. -/
inductive Possible (h : Hidden N R anchor) :
    {k : ℕ} → History N → Path (Fin N) (Vertex N k) → FiniteState N k → Prop where
  /-- The root finite state at depth `0` is possible for any public history. -/
  | root (history : History N) : Possible h (k := 0) history .root (.root h)
  /-- Advancing by an active, nondecreasing, mass-admissible pivot yields a possible child state. -/
  | child {k : ℕ} {history : History N} {path : Path (Fin N) (Vertex N k)} {s : FiniteState N k}
      (previous : Possible h history path s) (level : k < depth N) (y : Vertex N k → ℚ)
      (o : Option (Vertex N k)) (live : ∀ i, o = some i → i ∈ s.active)
      (increases : s.shift h history ≤ s.nextShift h history y o)
      (budget : (s.child h history y o).totalMass h ≤ 1) :
      Possible h (k := k + 1) (history.push k y) (.extend path y (vertexDecidableEq N k))
        (s.child h history y o)

namespace Possible

variable {h : Hidden N R anchor} {history : History N} {path : Path (Fin N) (Vertex N k)}
    {s : FiniteState N k}

/-- Every possible state has duplication depth at most `depth N`. -/
theorem depth_le (p : Possible h history path s) : k ≤ depth N := by
  cases p with
  | root => omega
  | child _ level _ _ _ _ _ => omega

/-- Every possible state has total active mass at most `1`. -/
theorem mass_le (p : Possible h history path s) : s.totalMass h ≤ 1 := by
  cases p with
  | root => exact Mass.root_mass_le_one N (Nat.zero_lt_of_lt anchor.isLt) _ _
  | child _ _ _ _ _ _ budget => exact budget

/-- Every possible state has nonnegative threshold shift. -/
theorem shift_nonneg (p : Possible h history path s) : 0 ≤ s.shift h history := by
  induction p with
  | root => exact le_rfl
  | child _ _ _ _ _ increases _ ih =>
    rw [FiniteState.child_shift]
    exact ih.trans increases

/-- The finite-state construction meets the exact premises of the one-designated-label oracle. -/
theorem toReachable (p : Possible h history path s) :
    Reachable h.positive (priority h) (· ∈ h.active) path (FiniteState.value h k)
      (· ∈ s.active) (s.shift h history) := by
  induction p with
  | root => exact .root
  | @child k history _ s _ _ y o _ inc _ ih =>
    rw [FiniteState.child_shift]
    have ha : (fun v => v ∈ (s.child h history y o).active) =
        childActive (· ∈ s.active) (FiniteState.value h k) y h.positive
          (s.nextShift h history y o) :=
      funext fun v => propext (s.mem_child h history y o v)
    rw [ha]
    exact .extend ih y inc

/-- Every possible state has a nonempty active set. -/
theorem nonempty (p : Possible h history path s) : s.active.Nonempty := by
  induction p with
  | root => exact ⟨anchor, h.anchor_mem⟩
  | @child _ history _ s _ _ y o _ _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨(i, !h.positive), (s.mem_child h history y o _).2 ⟨hi, Or.inl rfl⟩⟩

/-- Every active vertex of a possible state projects back into `h.active`. -/
theorem active_root (p : Possible h history path s) {i : Vertex N k} (hi : i ∈ s.active) :
    rootVertex N k i ∈ h.active := by
  induction p with
  | root => exact hi
  | @child _ history _ s _ _ y o _ _ _ ih =>
    exact ih ((s.mem_child h history y o _).1 hi).1

/-- Every initially active coordinate survives at every depth along at least one copy. -/
theorem root_fiber (p : Possible h history path s) {a : Fin N} (ha : a ∈ h.active) :
    ∃ i ∈ s.active, rootVertex N k i = a := by
  induction p with
  | root => exact ⟨a, ha, rfl⟩
  | @child _ history _ s _ _ y o _ _ _ ih =>
    obtain ⟨i, hi, hai⟩ := ih
    exact ⟨(i, !h.positive), (s.mem_child h history y o _).2 ⟨hi, Or.inl rfl⟩, hai⟩

/-- The image of `s.active` under `rootVertex N k` is exactly `h.active`. -/
theorem image_root (p : Possible h history path s) :
    s.active.image (rootVertex N k) = h.active := by
  ext a
  simp only [mem_image]
  exact ⟨fun ⟨i, hi, eq⟩ => eq ▸ p.active_root hi, p.root_fiber⟩

/-- At every nonterminal node, for every public baseline, at least one legal
state reaches the child. If any threshold is above the shift, choose a maximizing
active vertex; otherwise the inherited descriptor has no expensive copies. -/
theorem exists_child (p : Possible h history path s) (level : k < depth N) (y : Vertex N k → ℚ) :
    ∃ o : Option (Vertex N k), Possible h (k := k + 1)
      (history.push k y) (.extend path y (vertexDecidableEq N k)) (s.child h history y o) := by
  let threshold := fun i => FiniteState.value h k i - signed h.positive (y i)
  by_cases above : ∃ i ∈ s.active, s.shift h history < threshold i
  · obtain ⟨i, hi, hh, _, hm⟩ := Mass.maximum_pivot_admissible (weight N k h.positive)
      h.positive s.active threshold (s.shift h history) p.mass_le above
    refine ⟨some i, p.child level y (some i) ?_ hh.le hm⟩
    intro j hji
    exact Option.some.inj hji ▸ hi
  · refine ⟨none, p.child level y none (fun _ he => by cases he) le_rfl ?_⟩
    apply s.child_totalMass_le _ _ _ _ p.mass_le
    have empty : s.strictSet h history y none = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact above ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
    simp [empty]

/-- Every duplicated vertex has strictly positive weight whenever `0 < N`. -/
theorem weight_pos (i : Vertex N k) : 0 < weight N k h.positive i := by
  rw [Mass.weight_dyadic]
  have hN : (0 : ℚ) < N := by exact_mod_cast Nat.zero_lt_of_lt anchor.isLt
  positivity

/-- Every possible state has strictly positive total active mass. -/
theorem mass_pos (p : Possible h history path s) : 0 < s.totalMass h := by
  obtain ⟨i, hi⟩ := p.nonempty
  exact lt_of_lt_of_le (weight_pos (h := h) i)
    (single_le_sum (fun j _ => Mass.weight_nonneg N k h.positive j) hi)

/-- Both the inherited test and every positive-probability pivot in the high test
give possible child states; this does not presuppose success of the child's prices. -/
theorem child_of_admissible (p : Possible h history path s) (level : k < depth N)
    (y : Vertex N k → ℚ) (o : Option s.active)
    (ha : Charging.admissibleTest (fun i : s.active => weight N k h.positive i.val)
      (fun i : s.active => s.surplus h history y i.val) o) :
    Possible h (k := k + 1) (history.push k y) (.extend path y (vertexDecidableEq N k))
      (s.child h history y (o.map Subtype.val)) := by
  obtain ⟨hinc, hsmall⟩ := s.admissible_shift_and_mass h history y o ha
  apply p.child level y (o.map Subtype.val) _ hinc
    (s.child_totalMass_le _ _ _ _ p.mass_le hsmall)
  intro i hi
  cases o with
  | none => simp at hi
  | some j =>
    obtain rfl : j.val = i := Option.some.inj hi
    exact j.property

/-- A failed admissible test gives an actual possible child state in which the
shared returned prices fail, as needed by induction on the trial height. -/
theorem failed_child (p : Possible h history path s) (level : k < depth N)
    (y : Vertex N k → ℚ) (x : Vertex N (k + 1) → ℚ) (o : Option s.active)
    (ha : Charging.admissibleTest (fun i : s.active => weight N k h.positive i.val)
      (fun i : s.active => s.surplus h history y i.val) o)
    (failed : ¬ s.testPass h history y x o) :
    Possible h (k := k + 1) (history.push k y) (.extend path y (vertexDecidableEq N k))
        (s.child h history y (o.map Subtype.val)) ∧
      ¬ (s.child h history y (o.map Subtype.val)).wins h (history.push k y) x :=
  ⟨p.child_of_admissible level y o ha, fun win =>
    failed ⟨(s.admissible_shift_and_mass h history y o ha).1, win⟩⟩

/-- Actual single-coordinate oracle execution yields the probe test used in charging.
No auxiliary callback supplying tie labels is assumed. -/
theorem probeTest_of_feedbackAll (p : Possible h history path s)
    (y : Vertex N k → ℚ) (x : Vertex N (k + 1) → ℚ) (labels : Vertex N k → Bool)
    (run : Computation.Reaches h (feedbackAll path y x) labels)
    (A : Charging.ProbeAllocation 64 (fun i : s.active => s.surplus h history y i.val)) :
    Nonempty (Charging.ProbeTest (fun i : s.active => weight N k h.positive i.val)
      (fun i : s.active => s.surplus h history y i.val) (s.testPass h history y x)
      (Charging.weighted
        (Charging.tupleDistribution (fun i : s.active => weight N k h.positive i.val))
        (Charging.probeGain A (fun i : s.active =>
          if labels i.val = h.positive then 1 else -1)))) := by
  apply Charging.exists_probe_test
  · exact fun i => Mass.weight_nonneg _ _ _ _
  · rw [s.sum_on_active]
    exact p.mass_pos
  · rw [s.sum_on_active]
    exact p.mass_le
  · intro _
    split <;> norm_num
  · rintro ⟨hshift, win⟩ i hpos
    have w := (s.child_wins_iff h history y _ x).1 win
    have eligible : signed h.positive (y i.val) ≤ FiniteState.value h k i.val -
        s.nextShift h history y (Option.map Subtype.val (none : Option s.active)) := by
      change signed h.positive (y i.val) ≤ FiniteState.value h k i.val - s.shift h history
      unfold FiniteState.surplus at hpos
      linarith
    have correct :=
      feedbackAll_correct h p.toReachable hshift x w labels run i.val i.property eligible
    simp [correct]
  · rintro j ⟨hshift, win⟩ i hlarge
    have w := (s.child_wins_iff h history y _ x).1 win
    have eligible : signed h.positive (y i.val) ≤ FiniteState.value h k i.val -
        s.nextShift h history y ((some j).map Subtype.val) := by
      change signed h.positive (y i.val) ≤
        FiniteState.value h k i.val - (FiniteState.value h k j.val - signed h.positive (y j.val))
      unfold FiniteState.surplus at hlarge
      linarith
    have correct :=
      feedbackAll_correct h p.toReachable hshift x w labels run i.val i.property eligible
    simp [correct]

/-- At truncation depth `depth N`, the sign-independent `leafPrice` succeeds on every possible
state. -/
theorem leaf_wins {history : History N} {path : Path (Fin N) (Vertex N (depth N))}
    {s : FiniteState N (depth N)} (p : Possible h history path s) :
    s.wins h history (Mass.leafPrice N (R + 1)) := by
  intro i hi
  apply Mass.leaf_succeeds N (Nat.zero_lt_of_lt anchor.isLt) _ _ _ _ _ p.mass_le _
    p.shift_nonneg i hi
  intro j _
  unfold FiniteState.value priority
  have : (0 : ℚ) ≤ ((h.cost (rootVertex N (depth N) j)).val : ℚ) := by positivity
  linarith

end Possible

end States

/-! ## Aligning relative state skeletons with global public skeletons -/

namespace Charging

open States.Mass

/-- Depth reached by following `count` copies from `level`. -/
@[expose] def destination : ℕ → ℕ → ℕ
  | 0, level => level
  | count + 1, level => destination count (level + 1)

/-- Following `count` duplication steps from `level` lands at depth `level + count`. -/
@[simp, scoped grind =]
theorem destination_eq (count level : ℕ) : destination count level = level + count := by
  induction count generalizing level with
  | zero => rfl
  | succ count ih =>
    rw [destination, ih]
    omega

/-- The absolute vertex obtained by following the stored copy signs. -/
@[expose] def absoluteVertex {N : ℕ} :
    (count level : ℕ) → Descendant (Vertex N level) count → Vertex N (destination count level)
  | 0, _, v => v.1
  | count + 1, level, v => absoluteVertex count (level + 1) (splitDescendant v)

/-- Joining a child descendant commutes with `absoluteVertex` by advancing the level. -/
@[simp]
theorem absoluteVertex_join {N : ℕ} (count level : ℕ)
    (v : Descendant (Vertex N (level + 1)) count) :
    absoluteVertex (count + 1) level (joinDescendant v) = absoluteVertex count (level + 1) v :=
  congrArg (absoluteVertex count (level + 1)) (split_joinDescendant (V := Vertex N level) v)

/-- Resolve an inherited or future pivot descriptor in the public history. -/
@[expose] def absolutePivot {N level : ℕ} (count : ℕ) (current : Pivot N level) :
    PivotChoice (Vertex N level) count → Pivot N (destination count level)
  | none =>
    current.map fun ⟨i, v⟩ =>
      ⟨⟨i.val, lt_of_lt_of_le i.isLt
        (le_of_le_of_eq (Nat.le_add_right level count) (destination_eq count level).symm)⟩, v⟩
  | some ⟨j, v⟩ =>
    some ⟨⟨destination j.val level,
      lt_of_eq_of_lt (destination_eq j.val level)
        (lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt level) (destination_eq count level).symm)⟩,
      absoluteVertex j.val level v⟩

/-- `absolutePivot` is preserved by moving from parent coordinates to child coordinates. -/
theorem absolutePivot_join {N level : ℕ} (count : ℕ) (current : Pivot N level)
    (o : Option (Vertex N level)) (p : PivotChoice (Vertex N (level + 1)) count) :
    absolutePivot (count + 1) current (joinPivot o p) =
      absolutePivot count (States.FiniteState.childPivot current o) p := by
  cases p with
  | none =>
    cases o with
    | none => cases current <;> rfl
    | some _ => rfl
  | some v =>
    obtain ⟨_, _⟩ := v
    simp only [joinPivot, absolutePivot, Fin.val_succ, absoluteVertex_join]
    rfl

/-- Convert a relative tuple/pivot record into the public absolute skeleton
at that depth for the fixed hidden sign. -/
@[expose] def absoluteSkeleton {N level levels : ℕ} (h : Bool) (current : Pivot N level)
    (bound : level + levels ≤ depth N) : SelectedSkeleton (Vertex N level) 64 levels → Skeleton N
  | ⟨k, x, ρ⟩ =>
    ⟨⟨destination k.val level,
      lt_of_eq_of_lt (destination_eq k.val level)
        (lt_of_lt_of_le (Nat.add_lt_add_left k.isLt level) bound)⟩,
      h, (fun j => absoluteVertex k.val level (x j)), absolutePivot k.val current ρ⟩

/-- Select once by global skeleton and use that identical identifier throughout
all child calls and pivot changes. -/
@[expose] def absoluteSelection {N level levels : ℕ} {E : Type*} (h : Bool)
    (current : Pivot N level) (bound : level + levels ≤ depth N) (select : Skeleton N → E)
    (a : SelectedSkeleton (Vertex N level) 64 levels) : E :=
  select (absoluteSkeleton h current bound a)

/-- Selected expert identifiers agree for every child tuple and descriptor,
including a new pivot, an inherited pivot, and deeper future pivots. -/
theorem child_absoluteSelection {N level levels : ℕ} {E : Type*} (h : Bool)
    (current : Pivot N level) (bound : level + (levels + 1) ≤ depth N) (select : Skeleton N → E)
    (o : Option (Vertex N level)) :
    childSelection o (absoluteSelection h current bound select) =
      absoluteSelection h (States.FiniteState.childPivot current o)
        (by omega : level + 1 + levels ≤ depth N) select := by
  funext a
  obtain ⟨k, x, p⟩ := a
  change select (⟨⟨destination (k.val + 1) level, _⟩, h,
      (fun j => absoluteVertex (k.val + 1) level
        (joinDescendant (V := Vertex N level) (x j))),
      absolutePivot (k.val + 1) current (joinPivot o p)⟩ : Skeleton N) =
    select (⟨⟨destination k.val (level + 1), _⟩, h,
      (fun j => absoluteVertex k.val (level + 1) (x j)),
      absolutePivot k.val (States.FiniteState.childPivot current o) p⟩ : Skeleton N)
  rw [show (fun j => absoluteVertex (k.val + 1) level
        (joinDescendant (V := Vertex N level) (x j))) =
      (fun j => absoluteVertex k.val (level + 1) (x j)) from
        funext fun j => absoluteVertex_join k.val level (x j)]
  rw [absolutePivot_join k.val current o p]
  rfl

/-- A current-level tuple is looked up at its original vertex coordinates and
at the actual current pivot, without dummy path data. -/
@[expose] def localSkeleton {N level : ℕ} (h : Bool) (current : Pivot N level)
    (lt : level < depth N) (x : Fin 64 → Vertex N level) : Skeleton N :=
  ⟨⟨level, lt⟩, h, x, current⟩

/-- At offset `0` with inherited pivot `none`, `absoluteSkeleton` reduces to `localSkeleton`. -/
theorem absoluteSkeleton_local {N level levels : ℕ} (h : Bool) (current : Pivot N level)
    (bound : level + (levels + 1) ≤ depth N) (x : Fin 64 → Descendant (Vertex N level) 0) :
    absoluteSkeleton h current bound ⟨0, x, none⟩ =
      localSkeleton h current (by omega) (fun j => (x j).1) := by
  cases current <;> rfl

/-- The root weights used for all comparison-preserving trials on an interval. -/
@[expose] def rootWeight {N R : ℕ} {anchor : Fin N} {E : Type*} [DecidableEq E]
    (h : Hidden N R anchor) (select : Skeleton N → E) (e : E) : ℚ :=
  selectedWeight (V := Vertex N 0) (maskedMass h.active (weight N 0 h.positive))
    (absoluteSelection h.positive none (Nat.le_of_eq (Nat.zero_add (depth N))) select) e

/-- Every root expert identifier weight is nonnegative. -/
theorem rootWeight_nonneg {N R : ℕ} {anchor : Fin N} {E : Type*} [DecidableEq E]
    (h : Hidden N R anchor) (select : Skeleton N → E) (e : E) : 0 ≤ rootWeight h select e :=
  selectedWeight_nonneg _ (maskedMass_nonneg _ _ (weight_nonneg N 0 h.positive)) _ _

/-- Root expert identifier weights sum to at most `1`. -/
theorem sum_rootWeight_le_one {N R : ℕ} {anchor : Fin N} {E : Type*} [DecidableEq E] [Fintype E]
    (h : Hidden N R anchor) (select : Skeleton N → E) : ∑ e, rootWeight h select e ≤ 1 := by
  apply sum_selectedWeight_le_one _ (maskedMass_nonneg _ _ (weight_nonneg N 0 h.positive))
  exact (sum_maskedMass h.active (weight N 0 h.positive)).trans_le
    (root_mass_le_one N (Nat.zero_lt_of_lt anchor.isLt) h.positive h.active)

/-- Weight on a root skeleton is independent both of the trial and the selected
expert identifier. -/
@[expose] def rootSkeletonWeight {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor) :
    SelectedSkeleton (Vertex N 0) 64 (depth N) → ℚ
  | ⟨k, x, ρ⟩ => expertWeight (maskedMass h.active (weight N 0 h.positive)) 64 k.val x ρ

/-- Every root skeleton weight is nonnegative. -/
theorem rootSkeletonWeight_nonneg {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (a : SelectedSkeleton (Vertex N 0) 64 (depth N)) : 0 ≤ rootSkeletonWeight h a :=
  expertWeight_nonneg _ (maskedMass_nonneg h.active _ (weight_nonneg N 0 h.positive)) _ _ _ _

/-- Pairing `rootWeight` with scores on identifiers equals pairing `rootSkeletonWeight` with
pulled-back skeleton scores. -/
theorem rootWeight_eq_skeleton_charge {N R : ℕ} {anchor : Fin N} {E : Type*} [Fintype E]
    [DecidableEq E] (h : Hidden N R anchor) (select : Skeleton N → E) (s : E → ℚ) :
    ∑ e, rootWeight h select e * s e = ∑ a, rootSkeletonWeight h a *
      s (select (absoluteSkeleton h.positive none (by simp : 0 + depth N ≤ depth N) a)) := by
  classical
  change (∑ e, selectedWeight _ _ e * s e) = _
  rw [selectedWeight_scores]
  simp only [rootSkeletonWeight, scoreMass, Fintype.sum_sigma, Fintype.sum_prod_type,
    absoluteSelection]
  rfl

/-- Total root skeleton weight is at most `1`. -/
theorem sum_rootSkeletonWeight_le_one {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor) :
    ∑ a, rootSkeletonWeight h a ≤ 1 := by
  have he := rootWeight_eq_skeleton_charge h (fun _ => ()) (fun _ => 1)
  simp only [mul_one] at he
  rw [← he]
  exact sum_rootWeight_le_one h _

/-- State-specific charging weights on the actual expert identifiers. -/
@[expose] def stateWeight {N R l L : ℕ} {anchor : Fin N} {E : Type*} [DecidableEq E]
    (h : Hidden N R anchor) (s : States.FiniteState N l) (bound : l + L ≤ depth N)
    (sel : Skeleton N → E) : E → ℚ :=
  selectedWeight (s.ambientMass h) (absoluteSelection h.positive s.pivot bound sel)

/-- The root state reproduces the fixed root weights. -/
theorem stateWeight_root {N R : ℕ} {anchor : Fin N} {E : Type*} [DecidableEq E]
    (h : Hidden N R anchor) (sel : Skeleton N → E) :
    stateWeight h (States.FiniteState.root h) (by simp : 0 + depth N ≤ depth N) sel =
      rootWeight h sel := rfl

/-- Lift an identifier-indexed score family to the relative expert indices. -/
@[expose] def stateScores {N R l L : ℕ} {anchor : Fin N} {E : Type*}
    (h : Hidden N R anchor) (s : States.FiniteState N l) (bound : l + L ≤ depth N)
    (sel : Skeleton N → E) (v : E → ℚ) : ScoreFamily (Vertex N l) 64 L :=
  fun k x ρ => v (absoluteSelection h.positive s.pivot bound sel ⟨k, x, ρ⟩)

/-- Pairing `stateWeight` with identifier scores equals `scoreMass` on `stateScores`. -/
theorem stateWeight_scores {N R l L : ℕ} {anchor : Fin N} {E : Type*} [DecidableEq E] [Fintype E]
    (h : Hidden N R anchor) (s : States.FiniteState N l) (bound : l + L ≤ depth N)
    (sel : Skeleton N → E) (v : E → ℚ) :
    ∑ e, stateWeight h s bound sel e * v e =
      scoreMass (s.ambientMass h) (stateScores h s bound sel v) :=
  selectedWeight_scores _ _ _

/-- Transporting `stateScores` to child coordinates produces the child state's `stateScores`. -/
theorem child_stateScores {N R l L : ℕ} {anchor : Fin N} {E : Type*}
    (h : Hidden N R anchor) (s : States.FiniteState N l) (bound : l + (L + 1) ≤ depth N)
    (sel : Skeleton N → E) (v : E → ℚ) (hist : History N) (y : Vertex N l → ℚ)
    (o : Option (Vertex N l)) :
    childScores o (stateScores h s bound sel v) =
      stateScores h (s.child h hist y o) (by omega : l + 1 + L ≤ depth N) sel v := by
  funext k x ρ
  exact congrArg v (congrFun (child_absoluteSelection h.positive s.pivot bound sel o) ⟨k, x, ρ⟩)

end Charging

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
