/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GenericGroup.Concrete
import CslibFrontier.Crypto.Models.GGM
import CslibFrontier.Probability.PMF.EmbeddingPerm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Generic Group Model Tests (BSGS, CDH, DLog, DDH, Linear Games, Recursive DLog, AGM Bridge)

Consolidated ordinary-import generic-group model regression tests covering oracle evaluation,
BSGS, CDH/DLog/DDH/linear-game bounds and counterexamples, recursive discrete-logarithm checks,
and GGM-to-AGM compilation completeness witnesses.
Concrete `import all` runs live in `CslibFrontierTests.Crypto.GenericGroupRuns`.
-/

set_option linter.privateModule false

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GenericGroup

open Cslib Cslib.Crypto.GenericGroup

/- ### The oracle of `ZMod 11` -/

example : groupAnswer 11 (1 : ZMod 11) (.op 3 5 2 4) = some (2 * 3 + 4 * 5) := by decide

example : groupAnswer 11 (1 : ZMod 11) (.label 7) = 7 := by decide

private theorem surjective_smul_one : Function.Surjective fun β : ZMod 11 => β • (1 : ZMod 11) :=
  fun β => ⟨β, by simp⟩

private theorem injective_smul_one : Function.Injective fun β : ZMod 11 => β • (1 : ZMod 11) :=
  fun β₁ β₂ h => by simpa using h

example : answer (fun β : ZMod 11 => 2 * β) (.label 3) = 6 := by
  rw [answer_label]
  decide

example : answer (id : ZMod 11 → ZMod 11) (.op 3 5 2 4) = some 4 := by
  rw [show (3 : ZMod 11) = id 3 from rfl, show (5 : ZMod 11) = id 5 from rfl,
    answer_op_label Function.injective_id]
  decide

/- ### Baby-step/giant-step in `ZMod 11` -/

example : (babyStepGiantStep 4 4 (1 : ZMod 11) 7).evalPure (groupAnswer 11 1) = 7 := by
  simpa using evalPure_groupAnswer_babyStepGiantStep injective_smul_one (m := 4) (n := 4)
    (by norm_num) 7

example (α : ZMod 11) :
    (babyStepGiantStep 4 4 (id 1) (id α)).evalPure (answer (id : ZMod 11 → ZMod 11)) = α ∧
      OracleComp.IsQueryBounded (babyStepGiantStep (q := 11) 4 4 (id 1) (id α)) 6 := by
  have h : Nat.sqrt 10 = 3 := Nat.sqrt_add_eq (a := 1) 3 (by norm_num)
  simpa only [h] using babyStepGiantStep_sqrt Function.injective_id α

example (g u : ZMod 11) :
    OracleComp.QueriesSatisfy GroupQuery.IsProduct (babyStepGiantStep (q := 11) 4 4 g u) ∧
      OracleComp.IsQueryBounded (babyStepGiantStep (q := 11) 4 4 g u) 6 :=
  ⟨queriesSatisfy_babyStepGiantStep 4 4 g u, isQueryBounded_babyStepGiantStep 4 4 g u⟩

/-- Brute force is the instance `m = 11`, `n = 1`, with at most `10` products. -/
example (α : ZMod 11) :
    (babyStepGiantStep 11 1 (1 : ZMod 11) (α • 1)).evalPure (groupAnswer 11 1) = α ∧
      OracleComp.IsQueryBounded (babyStepGiantStep (q := 11) 11 1 (1 : ZMod 11) (α • 1)) 10 :=
  ⟨evalPure_groupAnswer_babyStepGiantStep injective_smul_one (by norm_num) α,
    isQueryBounded_babyStepGiantStep 11 1 1 _⟩

/-- At the book's table size `Nat.sqrt (q - 1) + 1`, the product count `2 * Nat.sqrt (q - 1)` is
less than `2 * q^(1/2)`. -/
example (q : ℕ) (hq : 0 < q) : (2 * Nat.sqrt (q - 1)) ^ 2 < 4 * q := by
  have h := Nat.sqrt_le' (q - 1)
  have h₂ : (2 * Nat.sqrt (q - 1)) ^ 2 = 4 * Nat.sqrt (q - 1) ^ 2 := by ring
  omega

end CslibFrontierTests.Crypto.GenericGroup

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GenericGroupDiffieHellman

open Cslib Cslib.Crypto.GenericGroup
open scoped NNReal

local instance : Nonempty (ZMod 101 ↪ Fin 128) :=
  Function.Embedding.nonempty_iff_card_le.mpr (by simp [ZMod.card])

/- ### An adversary without queries -/

/-- Output the first challenge label; no query. -/
private def adv0 (_g u _v : Fin 128) : ProbOracleComp (GroupOracleSpec 101 (Fin 128)) (Fin 128) :=
  pure u

example : (cdhGame adv0).succProbability ≤ 8 / 101 := by
  refine (succProbability_cdhGame_le_choose (T := 0) (by norm_num)
    fun g u v => OracleComp.IsCostBounded.pure _ 0).trans_eq ?_
  norm_num [Nat.choose]

/- ### An adversary with one query -/

/-- Ask for the label of `α + β`, the group operation on the two challenge labels, and output it;
one query. -/
private def adv1 (g u v : Fin 128) : ProbOracleComp (GroupOracleSpec 101 (Fin 128)) (Fin 128) := do
  let r ← ProbOracleComp.query (spec := GroupOracleSpec 101 (Fin 128)) (.op u v 1 1)
  pure (r.getD g)

private theorem adv1_bounded (g u v : Fin 128) : (adv1 g u v).IsQueryBounded 1 :=
  ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
    (by norm_num)

example : (cdhGame adv1).succProbability ≤ 23 / 101 := by
  refine (succProbability_cdhGame_le_choose (T := 1) (by norm_num) adv1_bounded).trans_eq ?_
  norm_num [Nat.choose]

example : (cdhGame adv1).succProbability ≤ 53 / 202 := by
  refine (succProbability_cdhGame_le (T := 1) (by norm_num) adv1_bounded).trans_eq ?_
  norm_num

/-- With one query in a group of order `101`, success probability one half is out of reach. -/
example : ¬ (1 / 2 ≤ (cdhGame adv1).succProbability) := fun h => by
  have h' := le_of_half_le_succProbability_cdhGame (T := 1) (by norm_num) adv1_bounded h
  norm_num at h'

/- ### Where primality is used -/

/-- Over `ZMod 4`, which is not a field, `X Y = 0` has `8` solutions, more than `2 * 4 - 1`. -/
example : (Finset.univ.filter fun p : ZMod 4 × ZMod 4 =>
    p.1 * p.2 = 0 * p.1 + 0 * p.2 + 0).card = 8 := by
  decide

/-- Over `ZMod 5`, `X Y = 0` has `2 * 5 - 1 = 9` solutions: the count `2q - 1` is attained. -/
example : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
    p.1 * p.2 = 0 * p.1 + 0 * p.2 + 0).card = 9 := by
  decide

end CslibFrontierTests.Crypto.GenericGroupDiffieHellman

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GenericGroupDiscreteLog

open Cslib Cslib.Crypto.GenericGroup Cslib.Probability
open scoped NNReal

/- ### An adversary without queries -/

/-- Guess `1` when the generator and the challenge have the same label, `0` otherwise; no query. -/
private def guess (g u : ZMod 5) : ProbOracleComp (GroupOracleSpec 5 (ZMod 5)) (ZMod 5) :=
  pure (if g = u then 1 else 0)

private instance : Nonempty (ZMod 5 ↪ ZMod 5) := ⟨Function.Embedding.refl _⟩

example : (dlogGame guess).succProbability ≤ 2 / 5 := by
  refine (succProbability_dlogGame_le_choose (T := 0) Nat.prime_five
    fun g u => OracleComp.IsCostBounded.pure _ 0).trans_eq ?_
  norm_num [Nat.choose_self]

/- ### A querying adversary with more labels than group elements -/

/-- With labels in `Fin 128` for a group of order `101`, ask for the label of `u ^ 2 * g ^ 3` and
guess `100`, the solution of `2 * α + 3 = 1`, when the answer is the generator's label; one
query. -/
private def adv (g u : Fin 128) : ProbOracleComp (GroupOracleSpec 101 (Fin 128)) (ZMod 101) := do
  let r ← ProbOracleComp.query (spec := GroupOracleSpec 101 (Fin 128)) (.op u g 2 3)
  pure (if r = some g then 100 else 0)

private theorem adv_bounded (g u : Fin 128) : (adv g u).IsQueryBounded 1 :=
  ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
    (by norm_num)

local instance : Nonempty (ZMod 101 ↪ Fin 128) :=
  Function.Embedding.nonempty_iff_card_le.mpr (by simp [ZMod.card])

example : (dlogGame adv).succProbability ≤ 11 / 101 := by
  refine (succProbability_dlogGame_le_choose (T := 1) (by norm_num) adv_bounded).trans_eq ?_
  norm_num [Nat.choose]

example : (dlogGame adv).succProbability ≤ 27 / 202 := by
  refine (succProbability_dlogGame_le (T := 1) (by norm_num) adv_bounded).trans_eq ?_
  norm_num

/-- With one query in a group of order `101`, success probability one half is out of reach, since
`(3 + 2)² + 2 < 101`. -/
example : ¬ (1 / 2 ≤ (dlogGame adv).succProbability) := fun h => by
  have h' := le_of_half_le_succProbability_dlogGame (T := 1) (by norm_num) adv_bounded h
  norm_num at h'

/- ### Relabelling a concrete program -/

example (j : ZMod 5 ↪ Fin 8) :
    (relabel j
      (ProbOracleComp.query (spec := GroupOracleSpec 5 (Fin 8)) (.label 2))).IsQueryBounded 1 :=
  isQueryBounded_relabel j (ProbOracleComp.IsQueryBounded.query _)

example (j : ZMod 5 ↪ Fin 8) (σ : Equiv.Perm (ZMod 5)) :
    runLabeled (σ : ZMod 5 → ZMod 5)
        (relabel j (ProbOracleComp.query (spec := GroupOracleSpec 5 (Fin 8)) (.label 2))) =
      runLabeled (fun β => j (σ β))
        (ProbOracleComp.query (spec := GroupOracleSpec 5 (Fin 8)) (.label 2)) :=
  runLabeled_relabel j σ _

private instance : Nonempty (ZMod 2 ↪ Fin 3) := ⟨Fin.castLEEmb (by decide)⟩

/-- Precomposing a uniform embedding `ZMod 2 ↪ Fin 3` with an independent uniform permutation of
`ZMod 2` preserves the law of the image of `1`. -/
example : (PMF.uniformOfFintype (ZMod 2 ↪ Fin 3)).map (fun j => j 1) =
    (PMF.uniformOfFintype (ZMod 2 ↪ Fin 3)).bind fun j =>
      (PMF.uniformOfFintype (Equiv.Perm (ZMod 2))).map fun σ => j (σ 1) :=
  PMF.uniformOfFintype_embedding_bind_perm_trans fun j => PMF.pure (j 1)

/- ### `answer_op`: rejecting non-labels and computing preimages -/

/-- The labeling `ZMod 2 → Fin 3` sending `0 ↦ 0`, `1 ↦ 2`; `1 : Fin 3` is not a label. -/
private def L₂ : ZMod 2 → Fin 3 := fun β => if β = 0 then 0 else 2

private theorem partialInv_L₂_one : Function.partialInv L₂ 1 = none := by
  unfold Function.partialInv
  exact dite_eq_right (by decide)

/-- A group operation on a string that is not a label is rejected in the first argument. -/
example (ℓ₂ : Fin 3) (κ₁ κ₂ : ZMod 2) : answer L₂ (.op 1 ℓ₂ κ₁ κ₂) = none := by
  rw [answer_op, partialInv_L₂_one]
  rfl

/-- A group operation on a string that is not a label is rejected in the second argument. -/
example (κ₁ κ₂ : ZMod 2) : answer L₂ (.op (L₂ 1) 1 κ₁ κ₂) = none := by
  rw [answer_op, partialInv_L₂_one]
  cases Function.partialInv L₂ (L₂ 1) <;> rfl

private theorem injective_L₂ : Function.Injective L₂ := by decide

/-- `answer_op` with both preimages computed: `1 · 1 + 1 · 1 = 0` in `ZMod 2`. -/
example : answer L₂ (.op 2 2 1 1) = some 0 := by
  have h : Function.partialInv L₂ 2 = some 1 := Function.partialInv_left injective_L₂ 1
  rw [answer_op, h]
  decide

/- ### Hypotheses -/

/-- An injective labeling exists exactly when `S` has at least `q` elements. -/
example (q : ℕ) [NeZero q] {S : Type} [Fintype S] : Nonempty (ZMod q ↪ S) ↔ q ≤ Fintype.card S := by
  rw [Function.Embedding.nonempty_iff_card_le, ZMod.card]

/-- Over `ZMod 4` the distinct forms `2 X + 0` and `0 X + 0` agree at `0` and `2`; the proof of
the bound needs `q` prime exactly here. -/
example : (Finset.univ.filter fun α : ZMod 4 => 2 * α + 0 = 0 * α + 0).card = 2 := by
  decide

end CslibFrontierTests.Crypto.GenericGroupDiscreteLog

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GenericGroupLinearGame

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup
open scoped NNReal

variable {q : ℕ} {S : Type}

/- ### Square Diffie–Hellman -/

/-- Square Diffie–Hellman in the generic group model: the adversary gets the labels of `1` and of
a uniform `x`, and wins when it outputs the label of `x²`. -/
private noncomputable def sqdhGame [NeZero q] [Fintype S] [DecidableEq S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → ProbOracleComp (GroupOracleSpec q S) S) : Game :=
  linearGame (ι := Unit) (κ := Unit) (fun x _ v => decide (v () = x () * x ()))
    fun g u => (fun w => ((), fun _ => w)) <$> A g (u ())

/-- Over `ZMod q`, `q` prime, the equation `y² = a y + b` has at most two solutions: with one
solution `r`, every other is `a - r`. -/
private theorem card_filter_sq_eq_le [Fact q.Prime] (a b : ZMod q) :
    (Finset.univ.filter fun y : ZMod q => y * y = a * y + b).card ≤ 2 := by
  by_cases h : ∃ r : ZMod q, r * r = a * r + b
  · obtain ⟨r, hr⟩ := h
    refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_le_two (a := r) (b := a - r))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hy' : (y - r) * (y - (a - r)) = 0 := by linear_combination hy - hr
    rcases mul_eq_zero.mp hy' with hy' | hy'
    · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp hy'))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (sub_eq_zero.mp hy')))
  · simp [not_exists.mp h]

/-- **Square Diffie–Hellman in the generic group model.** For prime `q`, an adversary that makes
at most `T` queries outputs the label of `x²` with probability at most
`C(3T + 3, 2) / q + 2 / q`. -/
example [NeZero q] [Fintype S] [DecidableEq S] [Nonempty (ZMod q ↪ S)] (hq : q.Prime) {T : ℕ}
    {A : S → S → ProbOracleComp (GroupOracleSpec q S) S} (hA : ∀ g u, (A g u).IsQueryBounded T) :
    (sqdhGame A).succProbability ≤ ((3 * T + 3).choose 2 : ℕ) / q + 2 / q := by
  have : Fact q.Prime := ⟨hq⟩
  refine (succProbability_linearGame_le hq (fun x _ v => decide (v () = x () * x ()))
    (A := fun g u => (fun w => ((), fun _ => w)) <$> A g (u ()))
    (fun g u => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA g (u ()))) (2 / q)
    fun _ F => ?_).trans_eq ?_
  · rw [Fintype.card_unit, pow_one, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne_zero)]
    norm_cast
    refine (Finset.card_le_card_of_injOn (fun x : Unit → ZMod q => x ()) ?_ ?_).trans
      (card_filter_sq_eq_le ((F ()).1 ()) (F ()).2)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Fintype.sum_unique, decide_eq_true_eq] at hx ⊢
      exact hx.symm
    · intro x _ y _ hxy
      funext u
      exact hxy
  · rw [Fintype.card_unit]

/- ### Where primality is used -/

/-- Over `ZMod 4`, which is not a field, the distinct linear forms `2 X + 2 Y` and `0` in two
unknowns agree at `8` of the `16` points, where over a field of order `4` they would agree at no
more than `4`. -/
example : (Finset.univ.filter fun p : ZMod 4 × ZMod 4 =>
    2 * p.1 + 2 * p.2 + 0 = 0 * p.1 + 0 * p.2 + 0).card = 8 := by
  decide

/- ### The hypothesis on `W` cannot be dropped -/

/-- With `W` constantly true, no unknowns and no output labels, the adversary that returns at once
always wins. -/
private theorem succProbability_trivial [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] :
    (linearGame (q := q) (S := S) (ι := Empty) (κ := Empty) (γ := Unit) (fun _ _ _ => true)
      fun _ _ => pure ((), Empty.elim)).succProbability = 1 := by
  simp [linearGame, runLabeled, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, Game.succProbability]

/-- That adversary makes no query, and the conclusion of `succProbability_linearGame_le` with
`ε = 0` would bound its success probability by `C(1, 2) / q = 0`. -/
example [NeZero q] [Fintype S] [DecidableEq S] [Nonempty (ZMod q ↪ S)] :
    ¬ (linearGame (q := q) (S := S) (ι := Empty) (κ := Empty) (γ := Unit) (fun _ _ _ => true)
      fun _ _ => pure ((), Empty.elim)).succProbability ≤
      (((3 * 0 + Fintype.card Empty + 1 + Fintype.card Empty).choose 2 : ℕ) : ℝ≥0) / q + 0 := by
  rw [succProbability_trivial]
  simp

end CslibFrontierTests.Crypto.GenericGroupLinearGame

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GenericGroupRecursiveDlog

open Cslib Cslib.Crypto.GenericGroup

private theorem injective_smul_one_64 :
    Function.Injective fun β : ZMod 64 => β • (1 : ZMod 64) :=
  fun _ _ h => by simpa using h

/- ### Public `recursiveDlog`, `subgroupDlog`, and `power` clients -/

example (α : ZMod 64) :
    (recursiveDlog (subgroupDlog 2) 2 6 (1 : ZMod 64) (α • (1 : ZMod 64))).evalPure
      (groupAnswer 64 1) = α.val :=
  evalPure_groupAnswer_recursiveDlog injective_smul_one_64 (by norm_num) (by norm_num) α

example (α : ZMod 64) :
    OracleComp.IsQueryBounded
      (recursiveDlog (subgroupDlog (q := 64) 2) 2 6 (1 : ZMod 64) (α • (1 : ZMod 64))) 120 := by
  have hb : ∀ g u : ZMod 64,
      OracleComp.IsQueryBounded (subgroupDlog (q := 64) 2 g u) 2 :=
    fun g u => by simpa using isQueryBounded_subgroupDlog (q := 64) 2 g u
  have h := isQueryBounded_recursiveDlog hb (q := 2) (by omega) 6 (by omega) 1 (α • (1 : ZMod 64))
  rwa [show 6 * 2 + 6 * 6 * Nat.clog 2 6 * Nat.clog 2 2 = 120 by decide] at h

example (α : ZMod (2 ^ 4)) :
    (recursiveDlog (subgroupDlog 2) 2 4 (1 : ZMod (2 ^ 4)) α).evalPure (answer id) = α.val ∧
      OracleComp.IsQueryBounded
        (recursiveDlog (subgroupDlog (q := 2 ^ 4) 2) 2 4 (1 : ZMod (2 ^ 4)) α) 56 := by
  have h₄ : Nat.clog 2 4 = 2 := by decide
  simpa [h₄] using
    recursiveDlog_two_pow (by omega : 1 ≤ 4) (Function.injective_id : Function.Injective id) α

example (a : ℕ) (ha : a < 3) :
    (subgroupDlog (q := 12) 3 (4 : ZMod 12) (a * 4)).evalPure (answer id) = a := by
  have hO : ∀ β₁ β₂ : ZMod 12, answer id (.op β₁ β₂ 1 1) = some (β₁ + β₂) := fun β₁ β₂ => by
    change answer id (.op (id β₁) (id β₂) 1 1) = some (id (β₁ + β₂))
    rw [answer_op_label Function.injective_id, one_mul, one_mul]
  have hdvd : addOrderOf (4 : ZMod 12) ∣ 3 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by decide : (3 : ℕ) • (4 : ZMod 12) = 0)
  have ht : addOrderOf (4 : ZMod 12) = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · have h1 : (1 : ℕ) • (4 : ZMod 12) = 0 := h ▸ addOrderOf_nsmul_eq_zero (x := (4 : ZMod 12))
      exact absurd h1 (by decide)
    · exact h
  exact evalPure_subgroupDlog Function.injective_id hO ht ha

example (β : ZMod 11) :
    (power (n := 11) β 5).evalPure (answer id) = (5 : ZMod 11) * β ∧
      OracleComp.IsQueryBounded (power (n := 11) β 5) 4 ∧
      OracleComp.QueriesSatisfy GroupQuery.IsProduct (power (n := 11) β 5) := by
  have hO : ∀ β₁ β₂ : ZMod 11, answer id (.op β₁ β₂ 1 1) = some (β₁ + β₂) := fun β₁ β₂ => by
    change answer id (.op (id β₁) (id β₂) 1 1) = some (id (β₁ + β₂))
    rw [answer_op_label Function.injective_id, one_mul, one_mul]
  have hlog : Nat.log 2 5 = 2 := by decide
  refine ⟨evalPure_power hO β (by omega), ?_, queriesSatisfy_power β 5⟩
  simpa [hlog] using isQueryBounded_power (n := 11) β 5

/- ### Hypotheses are needed -/

/-- `Function.Injective L` is needed in `evalPure_subgroupDlog`: the constant labeling of `ZMod 4`
satisfies `hO` but collapses `α = 0` and `α = 1`, so no program, `subgroupDlog 4` included,
recovers every `α < 4` from the labels of `1` and `α`. `evalPure_recursiveDlog` has no
injectivity premise; under this labeling no `base` satisfies its premise `hbase` at `q = 4`. -/
example :
    ∃ (L : ZMod 4 → ℕ) (O : (q : GroupQuery 4 ℕ) → GroupOracleSpec 4 ℕ q),
      (∀ β₁ β₂, O (.op (L β₁) (L β₂) 1 1) = some (L (β₁ + β₂))) ∧
      (∀ prog : ℕ → ℕ → OracleComp (GroupOracleSpec 4 ℕ) ℕ,
        ¬ ((∀ α : ℕ, α < 4 → (prog (L 1) (L (α * 1))).evalPure O = α))) := by
  let O : (q : GroupQuery 4 ℕ) → GroupOracleSpec 4 ℕ q := fun q =>
    match q with | .op _ _ _ _ => some 0 | .label _ => 0
  refine ⟨fun _ => 0, O, fun _ _ => rfl, fun prog h => ?_⟩
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  exact absurd (h0.symm.trans h1) (by decide)

/-- `2 ≤ q` is needed in `isQueryBounded_recursiveDlog`: at `q = 1`, the bound formula vanishes. -/
example (e T : ℕ) : e * T + 6 * e * Nat.clog 2 e * Nat.clog 2 1 = e * T := by
  have h : Nat.clog 2 1 = 0 := by decide
  simp [h]

/-- `1 ≤ e` is needed in `isQueryBounded_recursiveDlog`: at `e = 0`, the bound formula vanishes. -/
example (q T : ℕ) : 0 * T + 6 * 0 * Nat.clog 2 0 * Nat.clog 2 q = 0 := by simp

/-- Ordinary external `module` clients can unfold all five concrete generic-group solver
definitions in `GenericGroup.Concrete` (`bsgsDlogAdversary`, `bsgsSqrtDlogAdversary`,
`bsgsCdhAdversary`, `bsgsSqrtCdhAdversary`, and `recursiveDlogAdversary`) by `rfl`. -/
example {q : ℕ} {S : Type} [DecidableEq S] (m n ℓ : ℕ) (g u v : S) :
    bsgsDlogAdversary (q := q) m n g u = OracleComp.liftRight (babyStepGiantStep m n g u) ∧
    bsgsSqrtDlogAdversary q g u =
      bsgsDlogAdversary (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u ∧
    bsgsCdhAdversary (q := q) m n g u v = OracleComp.liftRight (do
      let α ← babyStepGiantStep m n g u
      if α.val = 0 then OracleComp.query (GroupQuery.label 0) else power v α.val) ∧
    bsgsSqrtCdhAdversary q g u v =
      bsgsCdhAdversary (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u v ∧
    recursiveDlogAdversary ℓ g u =
      OracleComp.liftRight ((fun k => (k : ZMod (2 ^ ℓ))) <$>
        recursiveDlog (subgroupDlog 2) 2 ℓ g u) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.GenericGroupRecursiveDlog

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GenericGroupDDHAndAGM

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Crypto.Models.AGM Cslib.Crypto.Models.GGM
open Cslib.Probability
open scoped NNReal

local instance : Nonempty (ZMod 101 ↪ Fin 128) :=
  Function.Embedding.nonempty_iff_card_le.mpr (by simp [ZMod.card])

/-- Zero-query GGM DDH distinguisher returning `decide (w = u)`. -/
private def ddhAdv0 (_g u _v w : Fin 128) : ProbOracleComp (GroupOracleSpec 101 (Fin 128)) Bool :=
  pure (decide (w = u))

/-- One-query GGM DDH distinguisher querying `u + v` and comparing against `w`. -/
private def ddhAdv1 (_g u v w : Fin 128) : ProbOracleComp (GroupOracleSpec 101 (Fin 128)) Bool := do
  let r ← ProbOracleComp.query (spec := GroupOracleSpec 101 (Fin 128)) (.op u v 1 1)
  pure (decide (r = some w))

/-- Non-vacuity check: 0-query DDH advantage over `ZMod 101` is bounded by `18 / 101 < 1`. -/
example :
    Game.advantage (ggmDdhRealGame ddhAdv0) (ggmDdhRandomGame ddhAdv0) ≤ 18 / 101 ∧
      (18 : ℝ≥0) / 101 < 1 := by
  refine ⟨?_, by norm_num⟩
  refine (advantage_ggmDdh_le_choose (T := 0) (by norm_num)
    fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 0).trans_eq ?_
  norm_num [Nat.choose]

/-- Non-vacuity check: 1-query DDH advantage over `ZMod 101` is bounded by `63 / 101 < 1`. -/
example :
    Game.advantage (ggmDdhRealGame ddhAdv1) (ggmDdhRandomGame ddhAdv1) ≤ 63 / 101 ∧
      (63 : ℝ≥0) / 101 < 1 := by
  refine ⟨?_, by norm_num⟩
  have hbd : ∀ g u v w, (ddhAdv1 g u v w).IsQueryBounded 1 := fun _ _ _ _ =>
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
      (by norm_num)
  refine (advantage_ggmDdh_le_choose (T := 1) (by norm_num) hbd).trans_eq ?_
  norm_num [Nat.choose]

/-- Concrete 1-query tracked GGM program computing `2 • x + 3 • y` from received elements `(x, y)`.
-/
private def ggmLinProg (x y : ZMod 11) :
    ProbOracleComp (GroupOracleSpec 11 (ZMod 11)) (ZMod 11) := do
  let r ← ProbOracleComp.query (spec := GroupOracleSpec 11 (ZMod 11)) (.op x y 2 3)
  pure (r.getD 0)

/-- Ordinary external `module`-client witness for `compileGGMToAGM` completeness and soundness:
compiling `ggmLinProg 4 7` over basis `[1, 4, 7]` in `ZMod 11` places `(7, some coeffs)` in the
support with `IsValidAlgebraicRep coeffs [1, 4, 7] 7` (impossible for a `none`-returning stub). -/
example :
    ∃ coeffs,
      ((7 : ZMod 11), some coeffs) ∈
        (compileGGMToAGM (q := 11) (1 : ZMod 11) [4, 7] (ggmLinProg 4 7)).support ∧
      IsValidAlgebraicRep (q := 11) coeffs [(1 : ZMod 11), 4, 7] (7 : ZMod 11) := by
  have htrack : IsTrackedGGMProg (q := 11) (1 : ZMod 11)
      {x | x ∈ [(1 : ZMod 11), 4, 7]} (ggmLinProg 4 7) :=
    IsTrackedGGMProg.op (by simp) (by simp) (IsTrackedGGMProg.pure (Set.mem_insert _ _))
  have h7 : (7 : ZMod 11) ∈ (runGroupOracle (q := 11) (1 : ZMod 11) (ggmLinProg 4 7)).support := by
    simp only [runGroupOracle, ggmLinProg, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler, groupAnswer,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.mem_support_pure_iff]
    decide
  rw [← map_fst_compileGGMToAGM_eq_runGroupOracle 1 [4, 7], PMF.mem_support_map_iff] at h7
  obtain ⟨⟨z, rep⟩, hmem, rfl⟩ := h7
  obtain ⟨coeffs, rfl, hrep⟩ :=
    exists_some_isValidAlgebraicRep_of_mem_support_compileGGMToAGM 1 [4, 7] htrack hmem
  exact ⟨coeffs, hmem, hrep⟩

end CslibFrontierTests.Crypto.GenericGroupDDHAndAGM

end
