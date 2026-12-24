/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
import CslibFrontier.Tactic.PolyTime

/-!
# The last quantifier over a variable

A variable of a formula in prenex form can be quantified more than once. Then the last quantifier
gives it its value. With its position `TQBF.lastIdx`, membership in `TQBFCNF` is about a game in
which the players choose a list of truth values, which is how reductions from `TQBFCNF` use it.

## Main definitions

* `Cslib.Complexity.TQBF.lastIdx`: the position of the last quantifier over a variable.

## Main results

* `Cslib.Complexity.TQBF.updates_eq_getD_lastIdx`: a variable takes the value of its last
  quantifier.
* `Cslib.Complexity.mk_mem_TQBFCNF_iff_alternation`: a formula is in `TQBFCNF` if and only if it is
  closed and the existential player wins the game.
* `Cslib.Complexity.TQBF.computableInPolyTime_lastIdx`: the position is polynomial-time.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

namespace TQBF

/-- The position of the last quantifier over `x` in the list `xs` of quantified variables. It is `0`
if there is none. -/
def lastIdx (xs : List ℕ) (x : ℕ) : ℕ := xs.length - 1 - xs.reverse.idxOf x

/-- The position is that of an entry of a nonempty list. -/
theorem lastIdx_lt {xs : List ℕ} {x : ℕ} (hxs : xs ≠ []) : lastIdx xs x < xs.length := by
  have := List.length_pos_iff.mpr hxs
  unfold lastIdx
  omega

/-- A variable takes the value of its last update. -/
theorem updates_eq_getD_lastIdx (σ : ℕ → Bool) :
    ∀ (xs : List ℕ) (z : List Bool), z.length = xs.length → ∀ x ∈ xs,
      QBF.updates σ xs z x = z.getD (lastIdx xs x) false
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | _ :: _, [], hz, _, _ => absurd hz (by simp)
  | v :: vs, b :: bs, hz, x, hx => by
    rw [QBF.updates]
    by_cases hxs : x ∈ vs
    · have hlt : vs.reverse.idxOf x < vs.length := by
        simpa using List.idxOf_lt_length_of_mem (List.mem_reverse.2 hxs)
      rw [updates_eq_getD_lastIdx _ vs bs (Nat.succ.inj hz) x hxs, lastIdx, lastIdx,
        List.reverse_cons, List.idxOf_append_of_mem (List.mem_reverse.2 hxs), List.length_cons,
        show vs.length + 1 - 1 - vs.reverse.idxOf x = (vs.length - 1 - vs.reverse.idxOf x) + 1 by
          omega, List.getD_cons_succ]
    · obtain rfl : x = v := by simpa [hxs] using hx
      simp [QBF.updates_of_notMem hxs, lastIdx,
        List.idxOf_append_of_notMem (mt List.mem_reverse.1 hxs)]

end TQBF

/-- **Membership in `TQBFCNF` as a game**: the formula is closed, and the existential player wins if
the players choose the values of the quantified variables in turn. -/
theorem mk_mem_TQBFCNF_iff_alternation {ps : List (ℕ × ℕ)} {ψ : CNF ℕ} :
    (⟨ps, ψ⟩ : PrenexCNF) ∈ TQBFCNF ↔ (∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps) ∧
      Alternation true (List.replicate (2 * ps.length) 1)
        fun z => ψ.eval (fun x => z.getD (TQBF.lastIdx (QBF.roundVars ps) x) false) = true := by
  rw [← QBF.closed_rounds_ofCNF_iff, mk_mem_TQBFCNF]
  refine (and_iff_right_of_imp fun h => h.1).symm.trans (and_congr_right fun hc => ?_)
  rw [mem_TQBF_iff_of_closed hc (fun _ => false), QBF.eval_rounds_eq_true_iff]
  refine alternation_congr_of_length fun z hz => ?_
  rw [QBF.eval_ofCNF]
  refine Eq.congr_left (CNF.eval_congr fun v hv => ?_)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
  obtain ⟨c, hc', hlc⟩ := List.mem_flatten.1 hl
  exact TQBF.updates_eq_getD_lastIdx _ _ z (by rw [hz, sum_replicate_one, QBF.length_roundVars]) l.1
    ((QBF.closed_rounds_ofCNF_iff ps ψ).1 hc c hc' l hlc)

namespace TQBF

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The position of the last quantifier is polynomial-time, in unary. -/
@[fun_prop]
theorem computableInPolyTime_lastIdx {xs : γ → List ℕ} {v : γ → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => lastIdx (xs x) (v x)) encIn encUnary := by
  fun_prop [lastIdx]

end TQBF

end Cslib.Complexity
