/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.HigherType.Type2PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Init

/-!
# Higher-Type Function Oracle Machine, Second-Order Poly, and Type-2 PolyTime Tests

Consolidated concrete function-oracle machine runs, second-order polynomial evaluations (+ axiom
guard), and Type-2 polytime tests.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.HigherType.FunctionOracleMachine

open Turing Turing.MultiTapeTM Cslib.Complexity.HigherType

/-- Concrete two-stage state `Bool × ℕ`: `(false, v)` queries the oracle on `v` and transitions to
`(true, f v)`, after which `(true, w)` halts with `w`. -/
def singleQueryMachine : FunctionOracleMachine (Bool × ℕ) where
  encState := encProd encBool encNat
  init x := (false, x)
  step s := if s.1 then .halt s.2 else .query s.2 (true, 0)
  resume _ ans := (true, ans)
  init_poly := (ComputableInPolyTime.const false).prod ComputableInPolyTime.id'
  step_poly :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.fst encBool encNat)
      (computableInPolyTime_oracleAction_halt (ComputableInPolyTime.snd encBool encNat))
      (computableInPolyTime_oracleAction_query
        (ComputableInPolyTime.snd encBool encNat)
        ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const 0)))
  resume_poly :=
    (ComputableInPolyTime.const true).prod
      (ComputableInPolyTime.snd (encProd encBool encNat) encNat)

/-- Second-order polynomial cost bound `4 · |f|(|x|) + 5 · |x| + 20` for `singleQueryMachine`. -/
def singleQueryBound : SecondOrderPoly :=
  .add (.add (.mul (.const 4) (.apply .var)) (.mul (.const 5) .var)) (.const 20)

/-- `singleQueryMachine` computes oracle application `(f, x) ↦ f x` within `singleQueryBound`. -/
theorem singleQueryMachine_computesInCost :
    singleQueryMachine.ComputesInCost (fun f x => f x) singleQueryBound := by
  intro f x
  refine ⟨2, ?_, ?_⟩
  · simp [FunctionOracleMachine.run, FunctionOracleMachine.runFrom,
      FunctionOracleMachine.initialRunState, FunctionOracleMachine.stepRunState,
      singleQueryMachine]
  · have hf : (f x).size ≤ oracleLength f x.size := size_apply_le_oracleLength f le_rfl
    have hbool : ∀ b : Bool, (encBool b).length = 1 := by decide
    simp only [FunctionOracleMachine.run, FunctionOracleMachine.runFrom, Function.iterate_succ,
      Function.iterate_zero, Function.id_def, Function.comp_apply,
      FunctionOracleMachine.initialRunState, FunctionOracleMachine.stepRunState,
      singleQueryMachine, ↓reduceIte, Bool.false_eq_true, length_encProd, hbool, encNat_apply,
      Nat.size_eq_bits_len, Nat.size_zero, singleQueryBound, SecondOrderPoly.eval]
    omega

/-- Concrete execution check: `singleQueryMachine` halts in 2 steps with query list `[5]` and
output `26` on `n ↦ n * n + 1`. -/
example :
    let f : ℕ → ℕ := fun n => n * n + 1
    (singleQueryMachine.run f 2 5).current = .inr 26 ∧
      (singleQueryMachine.run f 2 5).steps = 2 ∧
      (singleQueryMachine.run f 2 5).queries = [5] := by
  intro f
  have h1 : singleQueryMachine.run f 1 5 =
      singleQueryMachine.stepRunState f (singleQueryMachine.initialRunState 5) := rfl
  have h2 : singleQueryMachine.run f 2 5 =
      singleQueryMachine.stepRunState f (singleQueryMachine.run f 1 5) := rfl
  have hcur1 : (singleQueryMachine.run f 1 5).current = .inl (true, 26) := by
    rw [h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  have hcur2 : (singleQueryMachine.run f 2 5).current = .inr 26 := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl]
  have hsteps : (singleQueryMachine.run f 2 5).steps = 2 := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl,
      h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  have hq : (singleQueryMachine.run f 2 5).queries = [5] := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl,
      h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  exact ⟨hcur2, hsteps, hq⟩

/-- Dynamic bound and certified subroutine multi-tape Turing cost upper bound instantiate cleanly
on `singleQueryMachine`, extracting real `ComputableInTimeAndSpaceOfLength` witnesses for `init`,
`step`, and `resume` whose time bounds strictly exceed `id` (ruling out degenerate witnesses). -/
theorem singleQueryMachine_turingTime :
    (∃ c d : ℕ, ∀ f x fuel,
      let rs := singleQueryMachine.run f fuel x
      let maxAns := rs.queries.foldl (fun acc q => max acc (f q).size) 0
      rs.cost ≤ c * (max maxAns x.size + 1) ^ d) ∧
    (∃ (tInit sInit tStep sStep tResume sResume : ℕ → ℕ) (Q : SecondOrderPoly),
      ComputableInTimeAndSpaceOfLength singleQueryMachine.init encNat
        singleQueryMachine.encState tInit sInit ∧
      ComputableInTimeAndSpaceOfLength singleQueryMachine.step singleQueryMachine.encState
        (encOracleAction singleQueryMachine.encState) tStep sStep ∧
      ComputableInTimeAndSpaceOfLength
        (fun p : (Bool × ℕ) × ℕ => singleQueryMachine.resume p.1 p.2)
        (encProd singleQueryMachine.encState encNat) singleQueryMachine.encState tResume sResume ∧
      (∀ x : ℕ, x.size + 3 ≤ tInit x.size) ∧
      (∀ x : ℕ, 2 * x.size + 6 ≤ tStep (x.size + 3)) ∧
      (∀ ans : ℕ, ans.size + 3 ≤ tResume (ans.size + 7)) ∧
      ∀ f x,
        let B := singleQueryBound.eval (oracleLength f) x.size
        (singleQueryMachine.run f B x).current = .inr (f x) ∧
        (singleQueryMachine.run f B x).cost ≤
          singleQueryMachine.turingTotalCost tInit tStep tResume f B x ∧
        singleQueryMachine.turingTotalCost tInit tStep tResume f B x ≤
          Q.eval (oracleLength f) x.size) := by
  refine ⟨singleQueryMachine_computesInCost.dynamic_bound, ?_⟩
  obtain ⟨tInit, sInit, tStep, sStep, tResume, sResume, Q,
    _, _, _, _, _, _, hInit, hStep, hResume, hQ⟩ :=
    singleQueryMachine_computesInCost.exists_turingTime_secondOrderPoly
  have hbool : ∀ b : Bool, (encBool b).length = 1 := by decide
  refine ⟨tInit, sInit, tStep, sStep, tResume, sResume, Q, hInit, hStep, hResume, ?_, ?_, ?_, hQ⟩
  · intro x
    have hlen := hInit.length_le x
    simp only [singleQueryMachine, length_encProd, hbool, encNat_apply,
      Nat.size_eq_bits_len] at hlen
    omega
  · intro x
    have hlen := hStep.length_le (false, x)
    simp only [singleQueryMachine, Bool.false_eq_true, ↓reduceIte, encOracleAction_query,
      List.length_cons, length_encProd, hbool, encNat_apply, Nat.size_eq_bits_len,
      Nat.size_zero] at hlen
    have harg : 2 * 1 + 1 + x.size = x.size + 3 := by omega
    rw [harg] at hlen
    omega
  · intro ans
    have hlen := hResume.length_le ((true, 0), ans)
    simp only [singleQueryMachine, length_encProd, hbool, encNat_apply,
      Nat.size_eq_bits_len, Nat.size_zero] at hlen
    have harg : 2 * (2 * 1 + 1 + 0) + 1 + ans.size = ans.size + 7 := by omega
    rw [harg] at hlen
    omega

/-- Concrete three-stage machine exercising `.compute`, `.query`, and `.halt` transitions:
`(.inl false, x)` performs an internal `.compute` transition to `(.inl true, x)`, then queries `f`
on `x` and suspends in `(.inr false, 0)`, resumes into `(.inr true, f x)`, and finally halts. -/
def computeThenQueryMachine : FunctionOracleMachine ((Bool ⊕ Bool) × ℕ) where
  encState := encProd (encSum encBool encBool) encNat
  init x := (.inl false, x)
  step s := s.1.elim
    (fun queried => if queried then .query s.2 (.inr false, 0) else .compute (.inl true, s.2))
    (fun _ => .halt s.2)
  resume _ ans := (.inr true, ans)
  init_poly := (ComputableInPolyTime.const (Sum.inl false)).prod ComputableInPolyTime.id'
  step_poly := by
    let encS := encProd (encSum encBool encBool) encNat
    have hleft : ComputableInPolyTime
        (fun p : ((Bool ⊕ Bool) × ℕ) × Bool =>
          if p.2 then OracleAction.query p.1.2 (.inr false, 0)
          else .compute (.inl true, p.1.2))
        (encProd encS encBool) (encOracleAction encS) :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.snd encS encBool)
        (computableInPolyTime_oracleAction_query
          ((ComputableInPolyTime.snd (encSum encBool encBool) encNat).comp
            (ComputableInPolyTime.fst encS encBool))
          ((ComputableInPolyTime.const (Sum.inr false)).prod (ComputableInPolyTime.const 0)))
        (computableInPolyTime_oracleAction_compute
          ((ComputableInPolyTime.const (Sum.inl true)).prod
            ((ComputableInPolyTime.snd (encSum encBool encBool) encNat).comp
              (ComputableInPolyTime.fst encS encBool))))
    have hright : ComputableInPolyTime
        (fun p : ((Bool ⊕ Bool) × ℕ) × Bool =>
          OracleAction.halt (State := (Bool ⊕ Bool) × ℕ) p.1.2)
        (encProd encS encBool) (encOracleAction encS) :=
      computableInPolyTime_oracleAction_halt
        ((ComputableInPolyTime.snd (encSum encBool encBool) encNat).comp
          (ComputableInPolyTime.fst encS encBool))
    exact ComputableInPolyTime.sumElimWithInput
      (ComputableInPolyTime.fst (encSum encBool encBool) encNat) hleft hright
  resume_poly :=
    (ComputableInPolyTime.const (Sum.inr true)).prod
      (ComputableInPolyTime.snd (encProd (encSum encBool encBool) encNat) encNat)

-- External-`module` transparency checks: `encOracleAction`, `turingInitCharge`,
-- `turingStepCharge`, `turingCostFrom`, and `turingTotalCost` unfold definitionally without
-- `import all`, ruling out padded-codeword and identically-zero replacements.
example :
    encOracleAction encNat (.halt 5) = false :: encNat 5 ∧
    encOracleAction encNat (.compute 3) = true :: false :: encNat 3 ∧
    encOracleAction encNat (.query 2 4) = true :: true :: encProd encNat encNat (2, 4) :=
  ⟨rfl, rfl, rfl⟩

example {State : Type} (M : FunctionOracleMachine State) (tStep tResume f : ℕ → ℕ)
    (fuel : ℕ) (rs : RunState State) :
    M.turingCostFrom tStep tResume f 0 rs = 0 ∧
      M.turingCostFrom tStep tResume f (fuel + 1) rs =
        M.turingStepCharge tStep tResume f rs +
          M.turingCostFrom tStep tResume f fuel (M.stepRunState f rs) :=
  ⟨rfl, rfl⟩

-- Concrete macro-step subroutine cost checks with realistic non-trivial linear bounds:
-- exact values, stabilization after halting, operational-cost domination, query-size and
-- answer-size sensitivity, and `.compute` transition charging.
example :
    let tInit : ℕ → ℕ := fun n => 2 * n + 5
    let tStep : ℕ → ℕ := fun n => 3 * n + 6
    let tResume : ℕ → ℕ := fun n => 2 * n + 5
    let f : ℕ → ℕ := fun n => n * n + 1
    singleQueryMachine.turingCostFrom tStep tResume f 2 (singleQueryMachine.initialRunState 5) =
        133 ∧
      singleQueryMachine.turingTotalCost tInit tStep tResume f 2 5 = 154 ∧
      singleQueryMachine.turingTotalCost tInit tStep tResume f 3 5 = 154 ∧
      (singleQueryMachine.run f 2 5).cost <
        singleQueryMachine.turingTotalCost tInit tStep tResume f 2 5 ∧
      singleQueryMachine.turingStepCharge tStep tResume (fun _ => 0)
          (singleQueryMachine.initialRunState 5) <
        singleQueryMachine.turingStepCharge tStep tResume (fun _ => 0)
          (singleQueryMachine.initialRunState 17) ∧
      singleQueryMachine.turingStepCharge tStep tResume (fun _ => 0)
          (singleQueryMachine.initialRunState 5) <
        singleQueryMachine.turingStepCharge tStep tResume f
          (singleQueryMachine.initialRunState 5) ∧
      (computeThenQueryMachine.run f 3 5).current = .inr 26 ∧
      (computeThenQueryMachine.run f 3 5).cost ≤
        computeThenQueryMachine.turingTotalCost tInit tStep tResume f 3 5 ∧
      computeThenQueryMachine.turingTotalCost tInit tStep tResume f 4 5 =
        computeThenQueryMachine.turingTotalCost tInit tStep tResume f 3 5 := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl,
    computeThenQueryMachine.cost_le_turingTotalCost _ _ _ _ 3 5,
    computeThenQueryMachine.turingTotalCost_eq_of_halted _ _ _ _
      (fuel₁ := 3) (fuel₂ := 4) (out := 26) rfl (by decide)⟩

end CslibFrontierTests.Computability.Complexity.HigherType.FunctionOracleMachine

namespace CslibFrontierTests.Computability.Complexity.HigherType.SecondOrderPoly

open Cslib.Complexity.HigherType Cslib.Complexity.HigherType.SecondOrderPoly

-- Oracle length of identity, zero, and a `{0, 1}`-valued oracle.
example :
    oracleLength id 5 = 5 ∧
      oracleLength (fun _ => 0) 5 = 0 ∧
      oracleLength (fun x => x % 2) 5 ≤ 1 :=
  ⟨oracleLength_id 5, oracleLength_const_zero 5,
    oracleLength_le_one_of_le_one (fun x => Nat.le_of_lt_succ (Nat.mod_lt x (by decide))) 5⟩

-- Concrete evaluation, type-0 substitution, and type-1 substitution on `F(n + 1) * n`.
example :
    let P : SecondOrderPoly := .mul (.apply (.add .var (.const 1))) .var
    let Q : SecondOrderPoly := .add (.apply .var) (.const 2)
    P.depth = 1 ∧
      P.eval (· * 3) 4 = 60 ∧
      (P.substVar (.const 2)).eval (· + 10) 99 = 26 ∧
      (P.substOracle Q).eval (· * 2) 3 = 30 ∧
      (P.substOracle Q).depth ≤ P.depth * Q.depth := by
  refine ⟨rfl, rfl, by simp, by simp, depth_substOracle_le _ _⟩

-- Embedding univariate `Polynomial ℕ` at depth 0 and collapsing bounded oracles.
example (n : ℕ) :
    let p : Polynomial ℕ := Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
    let P : SecondOrderPoly := .add (.apply .var) .var
    (fromPoly p).depth = 0 ∧
      (fromPoly p).eval (fun m => 2 ^ m) n = n ^ 2 + 3 * n + 5 ∧
      P.eval (fun m => m % 3) n ≤ (P.collapseConst 2).eval n := by
  refine ⟨by simp, by simp, ?_⟩
  exact SecondOrderPoly.eval_le_collapseConst _
    (fun m => Nat.le_of_lt_succ (Nat.mod_lt m (by decide))) n

-- Strict asymptotic oracle-depth hierarchy: no depth-`≤ 2` expression dominates `iterApply 3`.
example (P : SecondOrderPoly) (hP : P.depth ≤ 2) :
    ¬ ∀ F : ℕ → ℕ, Monotone F → ∀ n, (iterApply 3).eval F n ≤ P.eval F n := fun h =>
  not_dominated_iterApply_of_depth_le 2 P hP fun F hF => ⟨0, fun n _ => h F hF n⟩

-- Guard axiom-minimality: `eval_substOracle` is purely constructive (`[propext]` only).
/--
info: 'Cslib.Complexity.HigherType.SecondOrderPoly.eval_substOracle' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms eval_substOracle

end CslibFrontierTests.Computability.Complexity.HigherType.SecondOrderPoly

namespace CslibFrontierTests.Computability.Complexity.HigherType.Type2PolyTime

open Cslib.Complexity.HigherType

-- Every fixed iterate `f^[k] x` is in `Type2PolyTime` (contrast with `not_type2PolyTime_iterOracle`
-- for `f^[x.size] x`), and type-2 oracle substitution composes `Φ(f, x) = f (f x)` with
-- `Ψ(f, y) = Nat.pair (f y) y`.
example (k : ℕ) : Type2PolyTime (fun f x => f^[k] x) := by
  induction k with
  | zero => exact Type2PolyTime.id
  | succ k ih =>
    exact (Type2PolyTime.oracleApply.comp ih).congr fun f x =>
      (Function.iterate_succ_apply' f k x).symm

example : Type2PolyTime (fun f x =>
    let g := fun y => Nat.pair (f y) y
    g (g x)) :=
  (Type2PolyTime.oracleApply.comp Type2PolyTime.oracleApply).compOracle
    (Type2PolyTime.oracleApply.pair Type2PolyTime.id)

-- Boolean-oracle collapse yields a uniform ordinary polynomial bound on cost and queries.
example :
    ∃ (State : Type) (M : FunctionOracleMachine State) (q : Polynomial ℕ),
      ∀ (ω : ℕ → Bool) (x : ℕ),
        let f := fun n => (ω n).toNat
        let B := q.eval x.size
        (M.run f B x).current = .inr (f (f x)) ∧
          (M.run f B x).cost ≤ B ∧
          (M.run f B x).queries.length ≤ B := by
  obtain ⟨State, M, q, hq⟩ :=
    (Type2PolyTime.oracleApply.comp Type2PolyTime.oracleApply).collapse_boolOracle
  exact ⟨State, M, q, fun ω x =>
    ⟨(hq ω x).1, (hq ω x).2.1, (hq ω x).2.2.2⟩⟩

-- Forward first-order equivalence derives polynomial-time computability of `x ↦ Nat.pair x x`
-- from type-2 closure, and `iterOracle` evaluates concretely while lying outside `Type2PolyTime`.
example :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x : ℕ => Nat.pair x x)
      Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  type2PolyTime_constOracle_iff_computableInPolyTime.mp
    (Type2PolyTime.id.pair Type2PolyTime.id)

example : iterOracle (· + 1) 5 = 8 ∧ ¬ Type2PolyTime iterOracle :=
  ⟨by decide, not_type2PolyTime_iterOracle⟩

end CslibFrontierTests.Computability.Complexity.HigherType.Type2PolyTime
