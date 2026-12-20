/-
Copyright (c) 2026 Christian Reitwiessner, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Computability.RecursiveInClockedJoin
import Mathlib.Tactic.IntervalCases

/-! # Unbounded search and handlers in clocked oracle programs -/

set_option linter.privateModule false

namespace CslibFrontierTests.ClockedOracle

open Cslib

/-- Search for the least position at which the oracle answers `0`. -/
def firstZero : ClockedComp natOracleSpec ℕ :=
  ClockedComp.rfind fun i => (fun r => decide (r = 0)) <$> ClockedComp.query i

theorem eval_firstZero (g : ℕ →. ℕ) :
    ClockedComp.eval g firstZero = Nat.rfind fun i => (g i).map fun r => decide (r = 0) := by
  rw [firstZero, ClockedComp.eval_rfind g fun i => (ClockedComp.Stable.query i).map _]
  congr 1
  funext i
  rw [ClockedComp.eval_map g (.query i)]
  exact congrArg _ (ClockedComp.eval_query g i)

/-- Against an oracle that never answers `0`, the search diverges. -/
example : ClockedComp.eval (fun _ => Part.some 1 : ℕ →. ℕ) firstZero = Part.none := by
  refine (eval_firstZero _).trans (Part.eq_none_iff.2 fun n hn => ?_)
  simpa using Nat.rfind_spec hn

/-- Against an oracle answering `0` first at position `3`, the search returns `3`. -/
example :
    ClockedComp.eval (fun i => Part.some (if i = 3 then 0 else 1) : ℕ →. ℕ) firstZero =
      Part.some 3 := by
  refine (eval_firstZero _).trans
    (Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨by simp, fun {m} hm => ?_⟩))
  interval_cases m <;> simp

/-- If the oracle is undefined at position `1`, the search diverges even though the oracle
answers `0` at position `3`: earlier trials must return. -/
example :
    ClockedComp.eval
      (fun i => if i = 1 then Part.none else Part.some (if i = 3 then 0 else 1) : ℕ →. ℕ)
      firstZero = Part.none := by
  refine (eval_firstZero _).trans (Part.eq_none_iff.2 fun n hn => ?_)
  rcases Nat.lt_or_ge 1 n with h | h
  · obtain ⟨_, h1⟩ := (Part.mem_map_iff _).1 (Nat.rfind_min hn h)
    simp at h1
  · interval_cases n
    · simpa using Nat.rfind_spec hn
    · obtain ⟨_, h1⟩ := (Part.mem_map_iff _).1 (Nat.rfind_spec hn)
      simp at h1

/-- The compiled program of a code agrees with the code, here unbounded search for a zero of
the oracle. -/
example (g : ℕ →. ℕ) (n : ℕ) :
    ClockedComp.eval g
        (Cslib.ForMathlib.Nat.RecursiveIn.Code.toClocked (Nat.RecursiveIn.Code.rfind .oracle) n) =
      Nat.rfind fun i => (fun m => decide (m = 0)) <$> g (Nat.pair n i) := by
  rw [Cslib.ForMathlib.Nat.RecursiveIn.Code.eval_toClocked, Nat.RecursiveIn.Code.eval_rfind]
  rfl

/-- A partial oracle, undefined at `0`. -/
def holey : ℕ →. ℕ := fun n => if n = 0 then Part.none else Part.some n

/-- The characterization applies to the partial oracle `holey`: the oracle itself is computed by
a family of clocked programs with computable dialogue. -/
example : ∃ P : ℕ → ClockedComp natOracleSpec ℕ, Computable (ClockedComp.dialogue P) ∧
    ∀ n, ClockedComp.eval holey (P n) = holey n :=
  Cslib.ForMathlib.Nat.RecursiveIn.Code.recursiveIn_iff_exists_clockedComp.1
    (Nat.RecursiveIn.oracle _ rfl)

/-- The compiled program diverges where the oracle is undefined. -/
example : ClockedComp.eval holey
    (Cslib.ForMathlib.Nat.RecursiveIn.Code.toClocked Nat.RecursiveIn.Code.oracle 0) =
    Part.none := by
  rw [Cslib.ForMathlib.Nat.RecursiveIn.Code.eval_toClocked]
  rfl

end CslibFrontierTests.ClockedOracle

namespace CslibFrontierTests.ClockedHandlers

open Cslib
open scoped Cslib.ForMathlib.Partrec

/-- The doubling oracle. -/
def double : ℕ →. ℕ := fun i => Part.some (2 * i)

/-- Answer a query `q` by searching for the least `i` with `double i = q`: a handler that needs
unbounded search and diverges on odd queries. -/
def half (q : ℕ) : ClockedComp natOracleSpec ℕ :=
  ClockedComp.rfind fun i => (fun r => decide (r = q)) <$> ClockedComp.query i

theorem stable_half (q : ℕ) : ClockedComp.Stable double (half q) :=
  .rfind fun i => (ClockedComp.Stable.query i).map _

theorem eval_half (q : ℕ) :
    ClockedComp.eval double (half q) = Nat.rfind fun i => Part.some (decide (2 * i = q)) := by
  refine (ClockedComp.eval_rfind double fun i => (ClockedComp.Stable.query i).map _).trans ?_
  congr 1
  funext i
  exact (ClockedComp.eval_map double (.query i) _).trans
    (congrArg _ (ClockedComp.eval_query double i))

/-- The search handler answers `6` with `3` against the doubling oracle. -/
theorem eval_half_six : ClockedComp.eval double (half 6) = Part.some 3 := by
  rw [eval_half]
  refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨by simp, fun {m} hm => ?_⟩)
  interval_cases m <;> simp

/-- The search handler diverges on `7`. -/
theorem eval_half_seven : ClockedComp.eval double (half 7) = Part.none := by
  rw [eval_half]
  refine Part.eq_none_iff.2 fun n hn => ?_
  have := Nat.rfind_spec hn
  simp only [Part.mem_some_iff] at this
  have := of_decide_eq_true this.symm
  omega

/-- Substituting the search handler into a program querying `6` returns `3`. -/
example : ClockedComp.eval double
    ((ClockedComp.query (spec := natOracleSpec) 6).subst half) = Part.some 3 := by
  exact ((ClockedComp.eval_subst stable_half (.query 6)).trans
    (ClockedComp.eval_query _ 6)).trans eval_half_six

/-- Substitution propagates the divergence of the handler. -/
example : ClockedComp.eval double
    ((ClockedComp.query (spec := natOracleSpec) 7).subst half) = Part.none := by
  exact ((ClockedComp.eval_subst stable_half (.query 7)).trans
    (ClockedComp.eval_query _ 7)).trans eval_half_seven

/-- A program over two oracles: the sum of their values at `0`. -/
def sumAtZero : ClockedComp (natOracleSpec ⊕ₒ natOracleSpec) ℕ := do
  let a ← ClockedComp.query (spec := natOracleSpec ⊕ₒ natOracleSpec) (Sum.inl 0)
  let b ← ClockedComp.query (spec := natOracleSpec ⊕ₒ natOracleSpec) (Sum.inr 0)
  pure (a + b)

theorem eval_sumAtZero (p x : ℕ →. ℕ) :
    ClockedComp.Stable (OracleComp.sumHandler p x) sumAtZero ∧
      ClockedComp.eval (OracleComp.sumHandler p x) sumAtZero =
        (p 0).bind fun a => (x 0).map (a + ·) := by
  refine ⟨(ClockedComp.Stable.query _).bind fun _ => (ClockedComp.Stable.query _).bind
    fun _ => .pure _, ?_⟩
  rw [sumAtZero, ClockedComp.eval_bind _ (.query _) fun _ =>
    (ClockedComp.Stable.query _).bind fun _ => .pure _]
  simp only [ClockedComp.eval_bind _ (.query _) fun _ => .pure _, ClockedComp.eval_pure]
  rw [ClockedComp.eval_query (OracleComp.sumHandler (m := Part) p x)]
  refine congrArg _ (funext fun a => ?_)
  rw [ClockedComp.eval_query (OracleComp.sumHandler (m := Part) p x), Part.bind_some_eq_map]

/-- Run through `joinHandler` against the join of the constant oracles `1` and `2`, the
two-oracle program returns `3`. -/
example : ClockedComp.eval ((fun _ => Part.some 1 : ℕ →. ℕ) ⊕ (fun _ => Part.some 2))
    (sumAtZero.subst Cslib.ForMathlib.Nat.RecursiveIn.Code.joinHandler) = Part.some 3 := by
  refine (Cslib.ForMathlib.Nat.RecursiveIn.Code.eval_subst_joinHandler _ _
    (eval_sumAtZero _ _).1).trans (((eval_sumAtZero _ _).2).trans ?_)
  simp

/-- Run through `splitHandler` against the oracles `p` and `x`, a query `1` to the join reads
`x 0` and codes it as odd. -/
example (p x : ℕ →. ℕ) : ClockedComp.eval (OracleComp.sumHandler p x)
    ((ClockedComp.query (spec := natOracleSpec) 1).subst
      Cslib.ForMathlib.Nat.RecursiveIn.Code.splitHandler) =
      (x 0).map fun y => 2 * y + 1 := by
  refine (Cslib.ForMathlib.Nat.RecursiveIn.Code.eval_subst_splitHandler _ _ (.query 1)).trans
    ((ClockedComp.eval_query (p ⊕ x) 1).trans ?_)
  simp [Cslib.ForMathlib.Partrec.join]

end CslibFrontierTests.ClockedHandlers
