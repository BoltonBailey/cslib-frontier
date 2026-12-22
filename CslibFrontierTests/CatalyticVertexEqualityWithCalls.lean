/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Catalytic.VertexEqualityWithCalls
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsSpace
import Mathlib.Tactic.IntervalCases

/-!
# The catalytic vertex test with endpoints from the primitives of an instance

A counter program with calls compares the rewards of the vertices `0` and `1` of an instance of a
paired time-layer family by the catalytic vertex test (`Cslib.Catalytic.vertexEqBody`). Its
endpoints are values of the reward primitive (`PairedTimeLayerFamily.rewardPrim`). The restore law
`Cslib.Catalytic.vertexEqBody_triple` gives the value of the program, and
`Turing.CounterProgram.WithCalls.computableInLogSpace` gives logarithmic space.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CatalyticVertexEqualityWithCalls

open Turing MultiTapeTM ComputableInSpaceWithOutput CounterProgram WithCalls Cslib.Catalytic
  Cslib.Complexity PairedTimeLayerFamily

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)

/-- The procedure numbers of the test and its global registers from `0` on. -/
private def ix : VertexEqIndex := ⟨4, 1, 2, 3, 0⟩

/-- The endpoints: with side `0` (local register `1`) the reward of the vertex `u` (local register
`0`), with side `1` that of `u + 1`. -/
private def visitBody : Stmt :=
  .ite (.reg 1) (.const 1) (.prim 0 0 [.reg 0]) (.prim 0 0 [.add (.reg 0) (.const 1)])

/-- The vertex test (procedure `0`), its passes and key test, and the endpoints. -/
private noncomputable def prog : WithCalls where
  procs := [vertexEqBody ix, sweepBody ix.stage₁, sweepBody ix.stage₂, keyBody 4 3, visitBody]
  prims := [F.rewardPrim]

/-- The bits of a register: the bits of a catalytic state for endpoints of one bit, and one more. -/
private abbrev K : ℕ := vertexCatBits 1 1 + 1

/-- The reward of a vertex. -/
private noncomputable abbrev reward (w : List Bool) (v : ℕ) : ℕ := ((prog F).prim 0).f ([v], w)

private theorem reward_lt (z : List ℕ × α) (v : ℕ) : reward F (encListsInput enc z) v < 2 ^ 1 := by
  simp only [reward, WithCalls.prim, prog, List.getD_cons_zero, Prim.ofEnc_f]
  exact Bool.toNat_lt _

/-- The endpoints meet the specification of the visit of the test. -/
private theorem visit_triple (z : List ℕ × α) (T : VertexCatState 1 1) (s : ℕ) (hs : s < 2) :
    (prog F).Triple (encListsInput enc z) (14 * (2 * K + 1)) (12 * (2 * K + 1)) 0
      (· = ([] ++ (vertexBlock (vertexWidths 1 1) (.ofState T) 0 ++ []), [0, s]))
      ((prog F).body ix.visit) fun y =>
        y.1 = [] ++ (vertexBlock (vertexWidths 1 1) (.ofState T) 0 ++ []) ∧
          y.2.getD 0 0 =
            if s = 0 then reward F (encListsInput enc z) 0
            else reward F (encListsInput enc z) 1 := by
  rintro _ rfl
  have hK : vertexCatBits 1 1 < K := Nat.lt_succ_self _
  have hg : width ([] ++ (vertexBlock (vertexWidths 1 1) (.ofState T) 0 ++ [])) ≤
      12 * (2 * K + 1) :=
    Small.width_le ⟨by simp [vertexBlock], by
      simpa using vertexBlock_ofState_lt hK T (Nat.two_pow_pos K)⟩
  have h2K : 2 ≤ 2 ^ K := Nat.le_self_pow (by omega) 2
  have hfit (a b : ℕ) (ha : a < 2) (hb : b < 2) :
      Fits (14 * (2 * K + 1)) (12 * (2 * K + 1))
        ([] ++ (vertexBlock (vertexWidths 1 1) (.ofState T) 0 ++ []), [a, b]) :=
    ⟨hg, (Small.width_le (c := 2) (s := K) ⟨by simp, by simp; omega⟩).trans (by omega)⟩
  have h₀ := reward_lt F z 0
  have h₁ := reward_lt F z 1
  interval_cases s
  · exact ⟨_, .ite_lt (by simp) (.prim (hfit 0 0 (by omega) (by omega)) (hfit _ 0 h₀ (by omega))),
      rfl, rfl⟩
  · exact ⟨_, .ite_ge (by simp) (.prim (hfit 0 1 (by omega) (by omega)) (hfit _ 1 h₁ (by omega))),
      rfl, rfl⟩

/-- The program computes the equality of the rewards of the vertices `0` and `1`. -/
private theorem returns (z : List ℕ × α) :
    (prog F).Returns (encListsInput enc z) (14 * (2 * K + 1)) (12 * (2 * K + 1)) 0
      ([] ++ (vertexBlock (vertexWidths 1 1) (.ofState (0 : VertexCatState 1 1)) 0 ++ [])) [0]
      (width [0, 0, 1, 0] + 1 + 0)
      (if reward F (encListsInput enc z) 0 = reward F (encListsInput enc z) 1 then 1 else 0) := by
  obtain ⟨x, hx, -, hv⟩ := vertexEqBody_triple ix (pre := []) (post := []) rfl (Nat.lt_succ_self _)
    (by simp) (by simp) (by simp) le_rfl rfl rfl rfl (Nat.two_pow_pos K) (reward_lt F z 0)
    (reward_lt F z 1) (visit_triple F z) le_rfl 0 _ rfl
  exact ⟨x, hx, hv⟩

/-- A constant is in `O(log N)`. -/
private theorem const_bigOLe (c : ℕ) : (fun _ : List ℕ × α => c) ≼
    fun z => Nat.log2 (encListsInput enc z).length :=
  ⟨c, fun _ => Nat.le_mul_of_pos_right c (Nat.succ_pos _)⟩

example : ComputableInLogSpace (fun z : List ℕ × α =>
    if (F.acceptBool z.2 0).toNat = (F.acceptBool z.2 1).toNat then 1 else 0)
    (encListsInput enc) encNat := by
  have h := (prog F).computableInLogSpace 0 (by simpa [prog] using F.rewardPrim_inSpace)
    (budget_const _) (budget_const [0]) (returns F)
    (const_bigOLe 0) (const_bigOLe _) (const_bigOLe _) (const_bigOLe _)
  simp only [reward, WithCalls.prim, prog, List.getD_cons_zero, Prim.ofEnc_f] at h
  simpa using h

end CslibFrontierTests.CatalyticVertexEqualityWithCalls
