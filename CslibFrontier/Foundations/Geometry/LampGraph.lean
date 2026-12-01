/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin

/-!
# Lists as lamp reports

The graph of the proof of the pointwise certificate
[Anonymous, Theorem 17, "Lists as lamp reports"][Anonymous2026MonotoneCNF]. A *state* `(g, l)` is
an array `g : Fin J → Fin d` of digits and a label `l`, either a list label in `L` or the
reference label `none`, whose list is empty. Each list label `l` has a list `S_l` of sites. Two
distinct states are adjacent when one *move* leads from one to the other
(`Cslib.Placement.Lamp.Adj`): a label change, or, under a list label `l`, a change of one digit by
`± i` for some `i ∈ S_l` (`Cslib.Placement.Lamp.Admissible`, `Cslib.Placement.Lamp.applyMove`).
The budget of a label change is `c_rep` and that of a digit move `c_dig`
(`Cslib.Placement.Lamp.budget`).

* Moves are reversible: adjacency and budgets are symmetric (`Lamp.adj_symm`, `Lamp.budget_symm`).
* If the lists contain every increment, the graph is connected (`Lamp.reflTransGen_adj`).
* Every move changes the label or a single digit (`Lamp.adj_lamp`).
* **The prefix code with holds.** A hold costs one bit; if `(|L| + 1) 2^{-c_rep}` and
  `2 J t 2^{-c_dig}` are at most `1/4`, with lists of at most `t` sites, then
  `1/2 + ∑_{v ~ u} 2^{-c(u, v)} ≤ 1` at every state (`Lamp.kraft_hold`): describing each
  neighbour by a move to it costs at most its budget. The manuscript describes a hold, a label
  change or a digit move by a prefix code; the Kraft inequality is the condition for such a code.

## Main definitions

* `Cslib.Placement.Lamp.State`, `Cslib.Placement.Lamp.Move`, `Cslib.Placement.Lamp.applyMove`,
  `Cslib.Placement.Lamp.Admissible`, `Cslib.Placement.Lamp.Adj`, `Cslib.Placement.Lamp.budget`.

## Main results

* `Cslib.Placement.Lamp.adj_symm`, `Cslib.Placement.Lamp.reflTransGen_adj`,
  `Cslib.Placement.Lamp.adj_lamp`, `Cslib.Placement.Lamp.kraft_hold`.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 8][Anonymous2026MonotoneCNF]
-/

public section

open Finset

namespace Cslib.Placement.Lamp

variable {d J : ℕ} {L : Type}

/-- A *state*: an array of `J` digits in `Fin d` and a label, `none` for the reference label. -/
abbrev State (d J : ℕ) (L : Type) := (Fin J → Fin d) × Option L

/-- The *moves*: a new label `x`, or `+ i` (`true`) or `- i` (`false`) at digit `j`. -/
abbrev Move (d J : ℕ) (L : Type) := Option L ⊕ (Fin J × Fin d × Bool)

/-- The state a move leads to. -/
@[expose] def applyMove (u : State d J L) : Move d J L → State d J L
  | .inl x => (u.1, x)
  | .inr (j, i, b) => (Function.update u.1 j (if b then u.1 j + i else u.1 j - i), u.2)

/-- A move is *admissible* from `u`: a label change always is, and a digit move by `± i` when `i` is
in the list of the current list label. -/
@[expose] def Admissible (S : L → Finset (Fin d)) (u : State d J L) : Move d J L → Prop
  | .inl _ => True
  | .inr (_, i, _) => match u.2 with
    | some l => i ∈ S l
    | none => False

instance (S : L → Finset (Fin d)) (u : State d J L) : DecidablePred (Admissible S u) := fun m => by
  rcases m with x | ⟨j, i, b⟩ <;> rcases u with ⟨g, _ | l⟩ <;> unfold Admissible <;> infer_instance

/-- Two states are *adjacent* if they are distinct and an admissible move leads from one to the
other. Distinctness is explicit, so a zero increment or a change to the same label is no edge. -/
@[expose] def Adj (S : L → Finset (Fin d)) (u v : State d J L) : Prop :=
  u ≠ v ∧ ∃ m, Admissible S u m ∧ applyMove u m = v

/-- The *budget* of a pair: `c_dig` for a digit move (the same label), `c_rep` for a label
change. -/
@[expose] noncomputable def budget (crep cdig : ℝ) (u v : State d J L) : ℝ :=
  open Classical in if u.2 = v.2 then cdig else crep

theorem budget_symm (crep cdig : ℝ) (u v : State d J L) :
    budget crep cdig u v = budget crep cdig v u := by
  classical
  simp only [budget]
  exact if_congr eq_comm rfl rfl

variable [NeZero d] (S : L → Finset (Fin d))

private theorem update_add_sub (g : Fin J → Fin d) (j : Fin J) (i : Fin d) :
    Function.update (Function.update g j (g j + i)) j
      (Function.update g j (g j + i) j - i) = g := by
  simp

private theorem update_sub_add (g : Fin J → Fin d) (j : Fin J) (i : Fin d) :
    Function.update (Function.update g j (g j - i)) j
      (Function.update g j (g j - i) j + i) = g := by
  simp

/-- **Moves are reversible.** The opposite label change or the opposite digit move leads back,
and it is admissible from the new state. -/
theorem adj_symm {u v : State d J L} (h : Adj S u v) : Adj S v u := by
  obtain ⟨hne, m, hm, rfl⟩ := h
  refine ⟨Ne.symm hne, ?_⟩
  rcases m with x | ⟨j, i, b⟩
  · exact ⟨.inl u.2, trivial, rfl⟩
  · refine ⟨.inr (j, i, !b), hm, ?_⟩
    cases b
    · exact Prod.ext (update_sub_add u.1 j i) rfl
    · exact Prod.ext (update_add_sub u.1 j i) rfl

omit [NeZero d] in
/-- **One lamp per move.** A move changes the label only, or a single digit. -/
theorem adj_lamp {u v : State d J L} (h : Adj S u v) :
    u.1 = v.1 ∨ (u.2 = v.2 ∧ ∃ j, ∀ j', j' ≠ j → u.1 j' = v.1 j') := by
  obtain ⟨-, m, -, rfl⟩ := h
  rcases m with x | ⟨j, i, b⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, j, fun j' hj' => (Function.update_of_ne hj' _ _).symm⟩

omit [NeZero d] in
theorem budget_mem {crep cdig Smax : ℝ} (h1 : 1 ≤ crep) (h2 : 1 ≤ cdig) (h1' : crep ≤ Smax)
    (h2' : cdig ≤ Smax) (u v : State d J L) :
    1 ≤ budget crep cdig u v ∧ budget crep cdig u v ≤ Smax := by
  unfold budget
  split_ifs
  exacts [⟨h2, h2'⟩, ⟨h1, h1'⟩]

/-! ### Connectivity -/

/-- The arrays agreeing with `g'` on the first `k` digits and with `g` on the others. -/
private def mix (g g' : Fin J → Fin d) (k : ℕ) : Fin J → Fin d :=
  fun r => if r.val < k then g' r else g r

private theorem reflTransGen_mix (hall : ∀ δ : Fin d, ∃ l, δ ∈ S l) (g g' : Fin J → Fin d)
    (x : Option L) : ∀ k, ∃ x', Relation.ReflTransGen (Adj (J := J) S) (g, x) (mix g g' k, x') := by
  intro k
  induction k with
  | zero =>
    refine ⟨x, ?_⟩
    have : mix g g' 0 = g := funext fun r => by simp [mix]
    rw [this]
  | succ k ih =>
    obtain ⟨x', hx'⟩ := ih
    by_cases hk : k < J
    · set j : Fin J := ⟨k, hk⟩
      have hnext : mix g g' (k + 1) =
          Function.update (mix g g' k) j (mix g g' k j + (g' j - g j)) := by
        funext r
        by_cases hr : r = j
        · subst hr; simp [mix, j]
        · have : r.val ≠ k := fun h => hr (Fin.ext h)
          simp only [mix, Function.update_of_ne hr]
          split_ifs <;> first | rfl | omega
      by_cases hδ : g' j - g j = 0
      · refine ⟨x', ?_⟩
        rwa [hnext, hδ, add_zero, Function.update_eq_self]
      obtain ⟨l, hl⟩ := hall (g' j - g j)
      -- Change the label to `l`, then move the digit `j`.
      have h1 : Relation.ReflTransGen (Adj (J := J) S) (mix g g' k, x') (mix g g' k, some l) := by
        by_cases hxl : x' = some l
        · rw [hxl]
        · exact Relation.ReflTransGen.single
            ⟨fun h => hxl (congrArg Prod.snd h), .inl (some l), trivial, rfl⟩
      have h2 : Adj (J := J) S (mix g g' k, some l) (mix g g' (k + 1), some l) := by
        refine ⟨fun h => hδ ?_, .inr (j, g' j - g j, true), hl, ?_⟩
        swap
        · exact Prod.ext (by simp [applyMove, hnext]) rfl
        have := congrFun (congrArg Prod.fst h) j
        simp only [hnext, Function.update_self] at this
        simpa using this.symm
      exact ⟨some l, (hx'.trans h1).tail h2⟩
    · refine ⟨x', ?_⟩
      have : mix g g' (k + 1) = mix g g' k := funext fun r => by
        simp only [mix]; split_ifs <;> first | rfl | omega
      rwa [this]

/-- **The graph is connected** when the lists contain every increment: change the label to a list
holding the needed increment and move each digit in turn, then change the label. -/
theorem reflTransGen_adj (hall : ∀ δ : Fin d, ∃ l, δ ∈ S l) (u v : State d J L) :
    Relation.ReflTransGen (Adj S) u v := by
  obtain ⟨x', h1⟩ := reflTransGen_mix S hall u.1 v.1 u.2 J
  have hJ : mix u.1 v.1 J = v.1 := funext fun r => by simp [mix, r.isLt]
  rw [hJ] at h1
  change Relation.ReflTransGen (Adj S) (u.1, u.2) v
  by_cases h2 : x' = v.2
  · have : ((v.1, x') : State d J L) = v := Prod.ext rfl h2
    rwa [this] at h1
  · exact h1.tail ⟨fun h => h2 (by have := congrArg Prod.snd h; exact this), .inl v.2, trivial,
      rfl⟩

/-! ### The prefix code with holds -/

section Code

variable [Fintype L] [DecidableEq L] (crep cdig : ℝ)

instance : DecidableRel (Adj (d := d) (J := J) S) := fun u v => by
  unfold Adj
  infer_instance

/-- The cost of a move: `c_rep` for a label change and `c_dig` for a digit move. -/
@[expose] def moveCost : Move d J L → ℝ
  | .inl _ => crep
  | .inr _ => cdig

/-- The weight `2^{-c}` of an admissible move from `u`, and `0` for a move that is not. -/
@[expose] noncomputable def moveWeight (u : State d J L) (m : Move d J L) : ℝ :=
  if Admissible S u m then (2 : ℝ) ^ (-moveCost crep cdig m) else 0

omit [NeZero d] [Fintype L] [DecidableEq L] in
private theorem moveWeight_nonneg (u : State d J L) (m : Move d J L) :
    0 ≤ moveWeight S crep cdig u m := by
  unfold moveWeight
  split_ifs <;> positivity

omit [NeZero d] [Fintype L] [DecidableEq L] in
/-- The cost of a move to a different state is the budget of the pair. -/
private theorem moveCost_eq_budget {u : State d J L} {m : Move d J L} (hne : u ≠ applyMove u m) :
    moveCost crep cdig m = budget crep cdig u (applyMove u m) := by
  rcases m with x | ⟨j, i, b⟩
  · have : u.2 ≠ x := fun h => hne (Prod.ext rfl h)
    simp [moveCost, budget, applyMove, this]
  · simp [moveCost, budget, applyMove]

omit [NeZero d] in
/-- Each neighbour is reached by a move of weight `2^{-budget}`. -/
private theorem le_sum_fiber (u v : State d J L) :
    (if Adj S u v then (2 : ℝ) ^ (-budget crep cdig u v) else 0) ≤
      ∑ m ∈ univ.filter (fun m => applyMove u m = v), moveWeight S crep cdig u m := by
  classical
  have hle (x : ℝ) (m : Move d J L) (hm : applyMove u m = v)
      (hw : x ≤ moveWeight S crep cdig u m) :
      x ≤ ∑ m ∈ univ.filter (fun m => applyMove u m = v), moveWeight S crep cdig u m :=
    hw.trans (Finset.single_le_sum (fun m _ => moveWeight_nonneg S crep cdig u m)
      (by simpa using hm))
  split_ifs with hadj
  swap
  · exact Finset.sum_nonneg fun m _ => moveWeight_nonneg S crep cdig u m
  obtain ⟨hne, m, hm, rfl⟩ := hadj
  refine hle _ m rfl (le_of_eq ?_)
  rw [moveWeight, ite_eq_left_of_eq_true _ _ (eq_true hm), moveCost_eq_budget crep cdig hne]

omit [NeZero d] [Fintype L] [DecidableEq L] in
/-- The digit moves from a state weigh at most `2 J t 2^{-c_dig}`: none under the reference label,
and `2 J |S_l|` of weight `2^{-c_dig}` under a list label `l`. -/
private theorem sum_digit_le {t : ℕ} (hS : ∀ l, (S l).card ≤ t) (u : State d J L) :
    ∑ m : Fin J × Fin d × Bool, moveWeight S crep cdig u (.inr m) ≤
      2 * J * t * (2 : ℝ) ^ (-cdig) := by
  rcases u with ⟨g, _ | l⟩
  · simp only [moveWeight, Admissible, ↓reduceIte, Finset.sum_const_zero]
    positivity
  · have e2 : ∑ p : Fin d × Bool, (if p.1 ∈ S l then (2 : ℝ) ^ (-cdig) else 0) =
        2 * ((S l).card * (2 : ℝ) ^ (-cdig)) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← two_mul]
      rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [moveWeight, Admissible, moveCost]
    rw [Fintype.sum_prod_type]
    simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc : ((S l).card : ℝ) ≤ t := by exact_mod_cast hS l
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-cdig) := by positivity
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) J) h2) (sub_nonneg.2 hc)
    nlinarith

omit [NeZero d] in
/-- **The prefix code with holds.** If the label changes weigh at most `1/4` and the digit moves at
most `1/4`, a one-bit hold and the moves to the neighbours satisfy the Kraft inequality. -/
theorem kraft_hold {t : ℕ} (hS : ∀ l, (S l).card ≤ t)
    (h1 : ((Fintype.card L : ℝ) + 1) * (2 : ℝ) ^ (-crep) ≤ 1 / 4)
    (h2 : (2 * (J : ℝ) * t) * (2 : ℝ) ^ (-cdig) ≤ 1 / 4) (u : State d J L) :
    1 / 2 + ∑ v, (if Adj S u v then (2 : ℝ) ^ (-budget crep cdig u v) else 0) ≤ 1 := by
  classical
  have : ∑ v, (if Adj S u v then (2 : ℝ) ^ (-budget crep cdig u v) else 0) ≤ 1 / 4 + 1 / 4 :=
    calc ∑ v, (if Adj S u v then (2 : ℝ) ^ (-budget crep cdig u v) else 0)
        ≤ ∑ v, ∑ m ∈ univ.filter (fun m => applyMove u m = v), moveWeight S crep cdig u m :=
          Finset.sum_le_sum fun v _ => le_sum_fiber S crep cdig u v
      _ = ∑ m, moveWeight S crep cdig u m := Finset.sum_fiberwise univ (applyMove u) _
      _ = ((Fintype.card L : ℝ) + 1) * (2 : ℝ) ^ (-crep) +
            ∑ m : Fin J × Fin d × Bool, moveWeight S crep cdig u (.inr m) := by
          have hinl : ∑ x : Option L, moveWeight S crep cdig u (.inl x) =
              ((Fintype.card L : ℝ) + 1) * (2 : ℝ) ^ (-crep) := by
            simp [moveWeight, Admissible, moveCost, Fintype.card_option]
          rw [Fintype.sum_sum_type, hinl]
      _ ≤ 1 / 4 + 1 / 4 := by
          gcongr
          exact (sum_digit_le S crep cdig hS u).trans h2
  linarith

end Code

end Cslib.Placement.Lamp
