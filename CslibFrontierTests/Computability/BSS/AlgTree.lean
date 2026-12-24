/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BSS.OrderedTree
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Polynomial.Countable
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for algebraic computation trees, ordered trees, and BSS machines
-/

set_option linter.privateModule false

namespace CslibTests.BSS.AlgTree

open Cslib.BSS MvPolynomial

/-- Depth and evaluation of a depth-2 `AlgTree` over `ℚ` computing `(x₀ + x₁) * x₀`. -/
example :
    let T : AlgTree ℚ (Fin 2) (AlgArg ℚ (Fin 2)) EqBranch 0 :=
      .comp .add (.input 0) (.input 1) <|
        .comp .mul (.val 0) (.input 0) <|
          .leaf (.val 1)
    T.depth = 2 ∧ T.evalArg ![3, 4] = some 21 := by
  intro T
  refine ⟨rfl, ?_⟩
  simp only [T, AlgTree.evalArg, AlgTree.evalArgFrom_comp_add, AlgTree.evalArgFrom_comp_mul,
    AlgTree.evalArgFrom_leaf, AlgArg.eval_input, AlgArg.eval_val, Fin.snoc]
  norm_num

/-- Generic-path rational extraction produces a rational representation for `(x₀ + x₁) * x₀`. -/
example :
    ∃ N D : MvPolynomial (Fin 2) ℚ,
      D ≠ 0 ∧ ((X 0 + X 1) * X 0 : MvPolynomial (Fin 2) ℚ) * D = N ∧
      Cslib.Circuits.Arithmetic.HasCircuit N 13 ∧ Cslib.Circuits.Arithmetic.HasCircuit D 13 := by
  let T : AlgTree ℚ (Fin 2) (AlgArg ℚ (Fin 2)) EqBranch 0 :=
    .comp .add (.input 0) (.input 1) <|
      .comp .mul (.val 0) (.input 0) <|
        .leaf (.val 1)
  refine T.exists_rational_repr_of_infinite fun x => ?_
  simp [T, AlgTree.evalArg, Fin.snoc]

/-- A concrete uniform BSS machine that loads `x₀`, adds `1`, and halts unrolls soundly. -/
example :
    let M : BSSMachine ℚ :=
      { numWork := 2
        numIdx := 2
        prog := [.idxZero 1, .load 0 1, .constLoad 1 1, .arith .add 0 0 1, .halt 0] }
    M.run 5 ![3] = .halted 4 ∧
      (M.unroll 1 5).evalArg ![3] = some 4 ∧
      (M.unroll 1 5).depth ≤ 5 := by
  intro M
  have hrun : M.run 5 ![3] = .halted 4 := by
    dsimp [M, BSSMachine.run, BSSMachine.runFrom, BSSMachine.step, BSSMachine.initState,
      BSSInstr.exec]
    norm_num [Function.update]
  exact ⟨hrun, M.evalArg_unroll_of_halted hrun, M.depth_unroll_le 1 5⟩

/-- Exponential-size polynomial-depth tree collapse (`ADT_poly`): every Boolean-slice predicate
family over `ℚ` lies in `ADT_poly ℚ` via depth-`≤ 3 * n` `AlgTree`s. -/
example :
    ∀ S : ∀ n, (Fin n → Bool) → Prop,
      ({ inputDim := fun n => n
         mem := fun n => { x : Fin n → ℚ | ∃ b : Fin n → Bool, x = boolToField b ∧ S n b } } :
        AlgLanguage ℚ) ∈ ADT_poly ℚ := by
  classical
  intro S
  refine ⟨Cslib.PolynomiallyBounded.id, fun n => 3 * n,
    (Cslib.PolynomiallyBounded.const 3).mul Cslib.PolynomiallyBounded.id, fun N => ?_⟩
  have hbuild : ∀ (m k : ℕ) (hk : k ≤ N) (_ : m = N - k)
      (pref : (i : Fin N) → i.val < k → Bool) (nextVal : ℕ),
      ∃ T : AlgTree ℚ (Fin N) (fun _ => Bool) EqBranch nextVal, T.depth ≤ 3 * m ∧
        ∀ (x : Fin N → ℚ) (vals : Fin nextVal → ℚ),
          (∀ i (hi : i.val < k), x i = if pref i hi then 1 else 0) →
          T.evalFrom x vals = some (decide (∃ b : Fin N → Bool, x = boolToField b ∧ S N b)) := by
    intro m
    induction m with
    | zero =>
      intro k hk hm pref nextVal
      have hk_eq : k = N := by omega
      let b₀ : Fin N → Bool := fun i => pref i (hk_eq ▸ i.isLt)
      refine ⟨.leaf (decide (S N b₀)), by simp, fun x vals hpref => ?_⟩
      have hx_eq : x = boolToField b₀ := funext fun i => hpref i (hk_eq ▸ i.isLt)
      have heq_prop : (∃ b : Fin N → Bool, x = boolToField b ∧ S N b) ↔ S N b₀ := by
        refine ⟨?_, fun hS => ⟨b₀, hx_eq, hS⟩⟩
        rintro ⟨b, hb, hSb⟩
        have hb_eq : b = b₀ := funext fun i => by
          have hcomp := congrFun (hb.symm.trans hx_eq) i
          cases h1 : b i <;> cases h2 : b₀ i <;> simp [boolToField, h1, h2] at hcomp <;> rfl
        exact hb_eq ▸ hSb
      simp [heq_prop]
    | succ m ih =>
      intro k hk hm pref nextVal
      have hlt : k < N := by omega
      let extPref (b : Bool) : (i : Fin N) → i.val < k + 1 → Bool :=
        fun i hi => if heq : i.val = k then b else pref i (by omega)
      obtain ⟨T0, h0d, h0ev⟩ := ih (k + 1) hlt (by omega) (extPref false) nextVal
      obtain ⟨T1, h1d, h1ev⟩ := ih (k + 1) hlt (by omega) (extPref true) (nextVal + 1)
      refine ⟨.branch .zero (.input ⟨k, hlt⟩) T0
        (.comp .sub (.input ⟨k, hlt⟩) (.const 1)
          (.branch .zero (.val (Fin.last nextVal)) T1 (.leaf false))),
        ?_, fun x vals hpref => ?_⟩
      · simp only [AlgTree.depth_branch, AlgTree.depth_comp, AlgTree.depth_leaf]; omega
      · have hstep (b : Bool) (hxb : x ⟨k, hlt⟩ = if b then 1 else 0) :
            ∀ i (hi : i.val < k + 1), x i = if extPref b i hi then 1 else 0 := fun i hi => by
          by_cases heq : i.val = k
          · have hi_eq : i = ⟨k, hlt⟩ := Fin.ext heq
            simp [extPref, hi_eq, hxb]
          · simp [extPref, heq, hpref i (by omega)]
        rw [AlgTree.evalFrom_branch]
        split_ifs with hxk
        · simp only [branchPred_zero, AlgArg.eval_input] at hxk
          exact h0ev x vals (hstep false (by simpa using hxk))
        · simp only [branchPred_zero, AlgArg.eval_input] at hxk
          rw [AlgTree.evalFrom_comp_sub, AlgTree.evalFrom_branch]
          split_ifs with hxk1
          · simp only [branchPred_zero, AlgArg.eval_val, AlgArg.eval_input, AlgArg.eval_const,
              Fin.snoc_last] at hxk1
            exact h1ev x _ (hstep true (by simpa using sub_eq_zero.mp hxk1))
          · simp only [branchPred_zero, AlgArg.eval_val, AlgArg.eval_input, AlgArg.eval_const,
              Fin.snoc_last] at hxk1
            rw [AlgTree.evalFrom_leaf]
            congr 1; symm; rw [decide_eq_false_iff_not]
            rintro ⟨b, rfl, _⟩
            cases hbk : b ⟨k, hlt⟩ <;> simp [boolToField, hbk] at hxk hxk1
  obtain ⟨T, hTd, hTev⟩ :=
    hbuild N 0 (Nat.zero_le N) (Nat.sub_zero N) (fun _ h => absurd h (Nat.not_lt_zero _)) 0
  exact ⟨T, hTd, fun x =>
    have h := hTev x Fin.elim0 (fun _ h => absurd h (Nat.not_lt_zero _))
    ⟨fun hx => h.trans (congrArg some (decide_eq_true hx)),
     fun hx => h.trans (congrArg some (decide_eq_false hx))⟩⟩

private theorem sumLoop_reachIn {prog : List (BSSInstr ℚ 2 2 EqBranch)} {base exit : ℕ}
    (hp0 : prog[base]? = some (.idxBranchEq 1 0 exit))
    (hp1 : prog[base + 1]? = some (.load 1 1))
    (hp2 : prog[base + 2]? = some (.arith .add 0 0 1))
    (hp3 : prog[base + 3]? = some (.idxInc 1))
    (hp4 : prog[base + 4]? = some (.goto base))
    (n : ℕ) (tape : ℕ → ℚ) :
    ∀ k ≤ n, ∀ (work : Fin 2 → ℚ) (idx : Fin 2 → ℕ), idx 0 = n → idx 1 = k →
      ∃ (work' : Fin 2 → ℚ) (idx' : Fin 2 → ℕ),
        work' 0 = work 0 + ∑ i ∈ Finset.Ico k n, tape i ∧
        (⟨2, 2, prog⟩ : BSSMachine ℚ).ReachIn (5 * (n - k) + 1)
          ⟨base, work, tape, idx⟩ ⟨exit, work', tape, idx'⟩ := by
  intro k hk
  induction hrem : n - k generalizing k with
  | zero =>
    intro work idx h0 h1
    have hkn : k = n := by omega
    subst hkn
    refine ⟨work, idx, by simp, ⟨exit, work, tape, idx⟩, ?_, rfl⟩
    exact BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, h0, h1])
  | succ r ih =>
    intro work idx h0 h1
    have hne : k ≠ n := by omega
    set w1 := Function.update work 1 (tape k)
    set w2 := Function.update w1 0 (work 0 + tape k)
    set idx1 := Function.update idx 1 (k + 1)
    have hstep : (⟨2, 2, prog⟩ : BSSMachine ℚ).ReachIn 5
        ⟨base, work, tape, idx⟩ ⟨base, w2, tape, idx1⟩ :=
      ⟨⟨base + 1, work, tape, idx⟩,
        BSSMachine.step_of_eq hp0 (by simp [BSSInstr.exec, h0, h1, hne]),
       ⟨base + 2, w1, tape, idx⟩,
        BSSMachine.step_of_eq hp1 (by simp [BSSInstr.exec, w1, h1]),
       ⟨base + 3, w2, tape, idx⟩,
        BSSMachine.step_of_eq hp2 (by simp [BSSInstr.exec, w2, w1]),
       ⟨base + 4, w2, tape, idx1⟩,
        BSSMachine.step_of_eq hp3 (by simp [BSSInstr.exec, idx1, h1]),
       ⟨base, w2, tape, idx1⟩, BSSMachine.step_of_eq hp4 rfl, rfl⟩
    obtain ⟨work', idx', hw0, hrest⟩ := ih (k + 1) (by omega) (by omega) w2 idx1
      (by simp [idx1, h0]) (by simp [idx1])
    refine ⟨work', idx', ?_, ?_⟩
    · rw [hw0, ← Finset.insert_Ico_succ_left_eq_Ico (by omega : k < n), Order.succ_eq_add_one,
        Finset.sum_insert (by simp), ← add_assoc]
      simp [w2]
    · rw [show 5 * (r + 1) + 1 = 5 + (5 * r + 1) by omega]
      exact hstep.trans hrest

private theorem advSum_reachIn {prog : List (BSSInstr ℚ 2 2 EqBranch)}
    (h0 : prog[0]? = some (.idxDec 0)) (h1 : prog[1]? = some (.load 0 0))
    (hp0 : prog[2]? = some (.idxBranchEq 1 0 7)) (hp1 : prog[3]? = some (.load 1 1))
    (hp2 : prog[4]? = some (.arith .add 0 0 1)) (hp3 : prog[5]? = some (.idxInc 1))
    (hp4 : prog[6]? = some (.goto 2))
    (n : ℕ) (x : Fin n → ℚ) (val : ℚ) :
    ∃ (w' : Fin 2 → ℚ) (idx' : Fin 2 → ℕ),
      w' 0 = val + ∑ i : Fin n, x i ∧
      (⟨2, 2, prog⟩ : BSSMachine ℚ).ReachIn (5 * n + 3)
        ((⟨2, 2, prog⟩ : BSSMachine ℚ).initState (Fin.append x (fun _ : Fin 1 => val)))
        ⟨7, w', ((⟨2, 2, prog⟩ : BSSMachine ℚ).initState
          (Fin.append x (fun _ : Fin 1 => val))).tape, idx'⟩ := by
  set inp : Fin (n + 1) → ℚ := Fin.append x (fun _ : Fin 1 => val)
  set st0 := (⟨2, 2, prog⟩ : BSSMachine ℚ).initState inp
  set idx1 := Function.update st0.idx 0 n
  set w1 := Function.update st0.work 0 (st0.tape n)
  have hpre : (⟨2, 2, prog⟩ : BSSMachine ℚ).ReachIn 2 st0 ⟨2, w1, st0.tape, idx1⟩ :=
    ⟨⟨1, st0.work, st0.tape, idx1⟩,
      BSSMachine.step_of_eq h0 (by simp [st0, BSSMachine.initState, BSSInstr.exec, idx1]),
     ⟨2, w1, st0.tape, idx1⟩,
      BSSMachine.step_of_eq h1 (by simp [BSSInstr.exec, w1, idx1]), rfl⟩
  obtain ⟨w', idx', hw0, hloop⟩ := sumLoop_reachIn (prog := prog) (base := 2) (exit := 7)
    hp0 hp1 hp2 hp3 hp4 n st0.tape 0 (Nat.zero_le n) w1 idx1
    (by simp [idx1]) (by simp [idx1, st0, BSSMachine.initState])
  refine ⟨w', idx', ?_, ?_⟩
  · have htn : st0.tape n = val := by
      have heq : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.natAdd n 0 := by ext; simp
      simp [st0, BSSMachine.initState, heq, inp]
    rw [hw0, show w1 0 = st0.tape n from by simp [w1], htn, Nat.Ico_zero_eq_range,
      ← Fin.sum_univ_eq_sum_range (fun i => st0.tape i) n]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : (⟨i.val, by omega⟩ : Fin (n + 1)) = Fin.castAdd 1 i := rfl
    simp [st0, BSSMachine.initState, heq, inp]
  · rw [show 5 * n + 3 = 2 + (5 * (n - 0) + 1) by omega]
    exact hpre.trans hloop

/-- Non-trivial input-reading witness for `FP_BSS ℚ` and `FP_OrdBSS ℚ`: a 6-instruction uniform
BSS machine summing all `n` input coordinates `∑ i : Fin n, x i` in `5 * n + 2` steps. -/
example :
    let f : FieldFuncFamily ℚ := ⟨id, fun n x => ∑ i : Fin n, x i⟩
    f ∈ FP_BSS ℚ ∧ f ∈ FP_OrdBSS ℚ := by
  intro f
  let prog : List (BSSInstr ℚ 2 2 EqBranch) :=
    [.idxBranchEq 1 0 5, .load 1 1, .arith .add 0 0 1, .idxInc 1, .goto 0, .halt 0]
  let M : BSSMachine ℚ := ⟨2, 2, prog⟩
  have hmem : f ∈ FP_BSS ℚ := by
    refine ⟨Cslib.PolynomiallyBounded.id, M, fun m => 5 * m + 2,
      ((Cslib.PolynomiallyBounded.const 5).mul Cslib.PolynomiallyBounded.id).add
        (Cslib.PolynomiallyBounded.const 2), fun n x => ?_⟩
    dsimp only [f, id] at x ⊢
    set st0 := M.initState x
    obtain ⟨w', idx', hw0, hreach⟩ := sumLoop_reachIn (prog := prog) (base := 0) (exit := 5)
      rfl rfl rfl rfl rfl n st0.tape 0 (Nat.zero_le n) st0.work st0.idx
      (by simp [st0, BSSMachine.initState]) (by simp [st0, BSSMachine.initState])
    have hrun : M.runFrom ((5 * n + 1) + 1) st0 = .halted (w' 0) := by
      have hreach' : M.ReachIn (5 * n + 1) ⟨0, st0.work, st0.tape, st0.idx⟩
          ⟨5, w', st0.tape, idx'⟩ := by
        simpa only [Nat.sub_zero] using hreach
      rw [show st0 = ⟨0, st0.work, st0.tape, st0.idx⟩ from rfl,
        BSSMachine.runFrom_add_of_reachIn hreach',
        BSSMachine.runFrom, BSSMachine.step_of_eq_halted (prog := prog) rfl rfl]
    have hval : w' 0 = ∑ i : Fin n, x i := by
      rw [hw0, Nat.Ico_zero_eq_range, show st0.work 0 = 0 from rfl, zero_add,
        ← Fin.sum_univ_eq_sum_range (fun i => st0.tape i) n]
      exact Finset.sum_congr rfl fun i _ => by simp [st0, BSSMachine.initState]
    simpa only [BSSMachine.run, hval] using hrun
  exact ⟨hmem, FP_BSS_subset_FP_OrdBSS ℚ hmem⟩

/-- Non-trivial linear-time input- and advice-reading witness for `P_BSS_poly ℚ`, `FP_BSS_poly ℚ`,
`FP_OrdBSS_poly ℚ`, `SumFP_BSS_poly ℚ`, and `SumFP_OrdBSS_poly ℚ`: for an arbitrary sequence
`c : ℕ → ℚ`, `f n x = c n + ∑ i : Fin n, x i` lies in all four function/counting advice classes
and `L n = {x | ∑ i : Fin n, x i = c n}` lies in `P_BSS_poly ℚ` (and `ADT_poly ℚ`,
`P_BSS_poly ℚ PosBranch`, and `ADT_poly ℚ PosBranch`). -/
example (c : ℕ → ℚ) :
    let f : FieldFuncFamily ℚ := ⟨id, fun n x => c n + ∑ i : Fin n, x i⟩
    let L : AlgLanguage ℚ := ⟨id, fun n => {x | ∑ i : Fin n, x i = c n}⟩
    f ∈ FP_BSS_poly ℚ ∧ f ∈ FP_OrdBSS_poly ℚ ∧ f ∈ SumFP_BSS_poly ℚ ∧
      f ∈ SumFP_OrdBSS_poly ℚ ∧ L ∈ P_BSS_poly ℚ ∧ L ∈ ADT_poly ℚ ∧
      L ∈ P_BSS_poly ℚ PosBranch ∧ L ∈ ADT_poly ℚ PosBranch := by
  intro f L
  have hf : f ∈ FP_BSS_poly ℚ := by
    let prog : List (BSSInstr ℚ 2 2 EqBranch) :=
      [.idxDec 0, .load 0 0, .idxBranchEq 1 0 7, .load 1 1, .arith .add 0 0 1,
        .idxInc 1, .goto 2, .halt 0]
    let M : BSSMachine ℚ := ⟨2, 2, prog⟩
    refine ⟨Cslib.PolynomiallyBounded.id, M, fun _ => 1, fun m => 5 * m + 4, fun m _ => c m,
      Cslib.PolynomiallyBounded.const 1,
      ((Cslib.PolynomiallyBounded.const 5).mul Cslib.PolynomiallyBounded.id).add
        (Cslib.PolynomiallyBounded.const 4), fun n x => ?_⟩
    dsimp only [f, id] at x ⊢
    obtain ⟨w', idx', hw0, hreach⟩ := advSum_reachIn (prog := prog)
      rfl rfl rfl rfl rfl rfl rfl n x (c n)
    have hrun : M.runFrom ((5 * n + 3) + 1) (M.initState (Fin.append x (fun _ : Fin 1 => c n))) =
        .halted (w' 0) := by
      rw [BSSMachine.runFrom_add_of_reachIn hreach, BSSMachine.runFrom,
        BSSMachine.step_of_eq_halted (prog := prog) rfl rfl]
    simpa only [BSSMachine.run, hw0] using hrun
  have hL : L ∈ P_BSS_poly ℚ := by
    let prog : List (BSSInstr ℚ 2 2 EqBranch) :=
      [.idxDec 0, .load 0 0, .idxBranchEq 1 0 7, .load 1 1, .arith .add 0 0 1,
        .idxInc 1, .goto 2, .branch .zero 0 10, .constLoad 0 0, .halt 0,
        .constLoad 0 1, .halt 0]
    let M : BSSMachine ℚ := ⟨2, 2, prog⟩
    refine ⟨Cslib.PolynomiallyBounded.id, M, fun _ => 1, fun m => 5 * m + 6, fun m _ => -c m,
      Cslib.PolynomiallyBounded.const 1,
      ((Cslib.PolynomiallyBounded.const 5).mul Cslib.PolynomiallyBounded.id).add
        (Cslib.PolynomiallyBounded.const 6), fun n x => ?_⟩
    dsimp only [L, id] at x ⊢
    obtain ⟨w', idx', hw0, hreach⟩ := advSum_reachIn (prog := prog)
      rfl rfl rfl rfl rfl rfl rfl n x (-c n)
    have hbase : M.run (5 * n + 6) (Fin.append x (fun _ : Fin 1 => -c n)) =
        M.runFrom 3 ⟨7, w', (M.initState (Fin.append x (fun _ : Fin 1 => -c n))).tape, idx'⟩ := by
      rw [BSSMachine.run, show 5 * n + 6 = (5 * n + 3) + 3 by omega,
        BSSMachine.runFrom_add_of_reachIn hreach]
    constructor
    · intro hx
      have hz : w' 0 = 0 := by rw [hw0, hx]; ring
      rw [hbase]
      dsimp only [M, prog, BSSMachine.runFrom, BSSMachine.step, BSSInstr.exec]
      simp [hz, Function.update]
    · intro hx
      have hnz : w' 0 ≠ 0 := fun h => hx (by rw [hw0, neg_add_eq_zero] at h; exact h.symm)
      rw [hbase]
      dsimp only [M, prog, BSSMachine.runFrom, BSSMachine.step, BSSInstr.exec]
      simp [hnz, Function.update]
  have hL_ord : L ∈ P_BSS_poly ℚ PosBranch := by
    rcases hL with ⟨hdim, M, adv, T, a, hadv, hT, hdec⟩
    exact ⟨hdim, M.toOrdBSSMachine, adv, fun m => 5 * T m, a, hadv,
      (Cslib.PolynomiallyBounded.const 5).mul hT, fun n x =>
      ⟨fun hx => M.toOrdBSSMachine_run_of_halted ((hdec n x).1 hx),
        fun hx => M.toOrdBSSMachine_run_of_halted ((hdec n x).2 hx)⟩⟩
  exact ⟨hf, FP_BSS_poly_subset_FP_OrdBSS_poly ℚ hf,
    FP_BSS_poly_subset_SumFP_BSS_poly ℚ hf,
    SumFP_BSS_poly_subset_SumFP_OrdBSS_poly ℚ (FP_BSS_poly_subset_SumFP_BSS_poly ℚ hf),
    hL, P_BSS_poly_subset_ADT_poly ℚ hL,
    hL_ord, P_BSS_poly_subset_ADT_poly ℚ hL_ord⟩

private def sqTree {m : ℕ} {β : Type} :
    (steps : ℕ) → {j : ℕ} → AlgArg ℚ (Fin m) j → AlgTree ℚ (Fin m) (AlgArg ℚ (Fin m)) β j
  | 0, _, cur => .leaf cur
  | steps + 1, j, cur => .comp .mul cur cur (sqTree steps (.val (Fin.last j)))

private theorem sqTree_depth {m : ℕ} {β : Type} (steps : ℕ) {j : ℕ} (cur : AlgArg ℚ (Fin m) j) :
    (sqTree (β := β) steps cur).depth = steps := by
  induction steps generalizing j cur with
  | zero => rfl
  | succ steps ih => simp [sqTree, ih]

private theorem sqTree_evalArgFrom {m : ℕ} {β : Type} [BranchSem β ℚ] (steps : ℕ) (x : Fin m → ℚ)
    {j : ℕ} (vals : Fin j → ℚ) (cur : AlgArg ℚ (Fin m) j) :
    (sqTree (β := β) steps cur).evalArgFrom x vals = some ((cur.eval x vals) ^ (2 ^ steps)) := by
  induction steps generalizing j vals cur with
  | zero => simp [sqTree]
  | succ steps ih =>
    simp only [sqTree, AlgTree.evalArgFrom_comp_mul]
    rw [ih, AlgArg.eval_val, Fin.snoc_last, ← sq, ← pow_mul, ← pow_succ']

private theorem program_eval_totalDegree_le {n s : ℕ}
    (p : Cslib.Circuits.Program (Cslib.Circuits.arithSignature ℚ) n s) :
    ∀ g : Fin s,
      (p.eval (Cslib.Circuits.arithInterpretationWith ℚ MvPolynomial.C) X g).totalDegree ≤
        2 ^ s := by
  induction p with
  | empty => intro g; exact g.elim0
  | @gate k p line ih =>
    have hwire : ∀ w : Cslib.Circuits.Wire n k,
        (Cslib.Circuits.Wire.elim X
          (p.eval (Cslib.Circuits.arithInterpretationWith ℚ MvPolynomial.C) X) w).totalDegree ≤
          2 ^ k := by
      intro w
      cases w with
      | input i =>
        simp only [Cslib.Circuits.Wire.elim_input]
        exact (totalDegree_X (R := ℚ) i).le.trans (Nat.one_le_pow k 2 (by decide))
      | gate g => exact ih g
    intro g
    refine Fin.lastCases ?_ (fun g' => ?_) g
    · rw [Cslib.Circuits.Program.eval_gate_last, Cslib.Circuits.Line.eval]
      rcases line with ⟨op, wires⟩
      cases op with
      | add =>
        simp only [Cslib.Circuits.arithInterpretationWith_add, Function.comp_apply]
        exact (totalDegree_add _ _).trans
          (max_le ((hwire _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
            ((hwire _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))))
      | mul =>
        simp only [Cslib.Circuits.arithInterpretationWith_mul, Function.comp_apply]
        calc
          _ ≤ _ + _ := totalDegree_mul _ _
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add (hwire _) (hwire _)
          _ = 2 ^ (k + 1) := by ring
      | const c =>
        simp only [Cslib.Circuits.arithInterpretationWith_const, totalDegree_C, Nat.zero_le]
    · rw [Cslib.Circuits.Program.eval_gate_castSucc]
      exact (ih g').trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))

private theorem hasCircuit_totalDegree_le {n s : ℕ} {p : MvPolynomial (Fin n) ℚ}
    (h : Cslib.Circuits.Arithmetic.HasCircuit p s) : p.totalDegree ≤ 2 ^ s := by
  obtain ⟨c, hc, hsz⟩ := h
  rw [← hc, Cslib.Circuits.Circuit.polynomial, Cslib.Circuits.Circuit.eval, Function.comp_apply]
  cases c.outputs 0 with
  | input i =>
    rw [Cslib.Circuits.Program.trace_input]
    exact (totalDegree_X (R := ℚ) i).le.trans (Nat.one_le_pow s 2 (by decide))
  | gate g =>
    dsimp only [Cslib.Circuits.Program.trace, Cslib.Circuits.Wire.elim]
    exact (program_eval_totalDegree_le c.program g).trans
      (Nat.pow_le_pow_right (by decide) hsz)

/-- Input-dimension time bound and strict separation witness (`f.dim n = Nat.log2 (n + 1) + 1`):
`x₀ ^ (2 ^ (2 ^ Nat.log2 (n + 1)))` lies in both `FP_ADT_poly ℚ` and `FP_OrdADT_poly ℚ`,
but requires `Ω(2 ^ |x|)` steps in the input dimension `|x| = f.dim n`, so it lies outside
`FP_OrdBSS_poly ℚ`, `FP_BSS_poly ℚ`, `FP_OrdBSS ℚ`, and `FP_BSS ℚ` (via
`FP_BSS_poly.exists_algTree` and `OrdAlgTree.exists_rational_repr`). -/
example :
    let f : FieldFuncFamily ℚ :=
      ⟨fun n => Nat.log2 (n + 1) + 1, fun n x => (x 0) ^ (2 ^ (2 ^ Nat.log2 (n + 1)))⟩
    Cslib.PolynomiallyBounded f.dim ∧ f ∈ FP_ADT_poly ℚ ∧ f ∈ FP_OrdADT_poly ℚ ∧
      f ∉ FP_OrdBSS_poly ℚ ∧ f ∉ FP_BSS_poly ℚ ∧ f ∉ FP_OrdBSS ℚ ∧ f ∉ FP_BSS ℚ := by
  intro f
  have hdim : Cslib.PolynomiallyBounded f.dim :=
    Cslib.PolynomiallyBounded.of_forall_le 2 1 fun n => by
      have := Nat.log2_le_self (n + 1)
      simpa only [f, pow_one] using show Nat.log2 (n + 1) + 1 ≤ 2 * (n + 1) by omega
  have hadt (β : Type) [BranchSem β ℚ] : f ∈ FP_ADT_poly ℚ β := by
    refine ⟨hdim,
      ⟨fun | 0, _ => 0 | k + 1, x => (x 0) ^ (2 ^ (2 ^ k)), fun _ _ => rfl⟩,
      fun n => n + 1, Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1),
      fun n => ⟨sqTree (β := β) (2 ^ Nat.log2 (n + 1)) (.input 0), ?_, fun x => ?_⟩⟩
    · rw [sqTree_depth]
      simpa only [Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    · simpa [AlgTree.evalArg] using
        sqTree_evalArgFrom (β := β) (2 ^ Nat.log2 (n + 1)) x Fin.elim0 (.input 0)
  have hnot_ord_poly : f ∉ FP_OrdBSS_poly ℚ := by
    intro hf
    obtain ⟨d, hd, htrees⟩ := FP_BSS_poly.exists_algTree hf
    have hpb : Cslib.PolynomiallyBounded fun m => 5 * d (m + 1) + 3 :=
      ((Cslib.PolynomiallyBounded.const 5).mul
        (hd.comp (Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1)))).add
        (Cslib.PolynomiallyBounded.const 3)
    obtain ⟨m, hm⟩ := hpb.eventually_lt_two_pow.exists
    let n := 2 ^ m - 1
    have hlog : Nat.log2 (n + 1) = m := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow m 2 (by decide)), Nat.log2_two_pow]
    obtain ⟨T, hTd, hTev⟩ := htrees n
    have hT' : ∃ T' : OrdAlgTree ℚ (Fin (m + 1)) (AlgArg ℚ (Fin (m + 1))),
        T'.depth ≤ d (m + 1) ∧
        ∀ x : Fin (m + 1) → ℚ,
          T'.evalArg x = some (MvPolynomial.eval x (X 0 ^ (2 ^ (2 ^ m)))) := by
      revert T hTd hTev
      dsimp only [f]
      rw [hlog]
      exact fun T hTd hTev =>
        ⟨T, hTd, fun x => by simpa [map_pow, MvPolynomial.eval_X] using hTev x⟩
    obtain ⟨T', hT'd, hT'ev⟩ := hT'
    obtain ⟨N, D, hD0, hND, hNc, _⟩ := T'.exists_rational_repr hT'ev
    have hNdeg : N.totalDegree ≤ 2 ^ (5 * T'.depth + 3) := hasCircuit_totalDegree_le hNc
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.2 hD0
    have hmem_N : Finsupp.single 0 (2 ^ (2 ^ m)) + s ∈ N.support := by
      rw [MvPolynomial.mem_support_iff, ← hND, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.1 hs
    have hlow : 2 ^ (2 ^ m) ≤ N.totalDegree := by
      have h2 : 2 ^ (2 ^ m) ≤ (Finsupp.single (0 : Fin (m + 1)) (2 ^ (2 ^ m)) + s).sum
          fun _ e => e := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
        omega
      exact h2.trans (MvPolynomial.le_totalDegree hmem_N)
    have hle : 2 ^ m ≤ 5 * d (m + 1) + 3 := (Nat.pow_le_pow_iff_right one_lt_two).1
      (hlow.trans (hNdeg.trans (Nat.pow_le_pow_right (by decide) (by omega))))
    omega
  have hnot_poly : f ∉ FP_BSS_poly ℚ := fun hf =>
    hnot_ord_poly (FP_BSS_poly_subset_FP_OrdBSS_poly ℚ hf)
  exact ⟨hdim, hadt EqBranch, hadt PosBranch, hnot_ord_poly, hnot_poly,
    fun hf => hnot_ord_poly (FP_BSS_subset_FP_BSS_poly ℚ hf),
    fun hf => hnot_poly (FP_BSS_subset_FP_BSS_poly ℚ hf)⟩

private def zmod2TreeAux {n : ℕ} {α : ℕ → Type*} (leafFn : (Fin n → ZMod 2) → α 0) :
    (m k : ℕ) → k ≤ n → m = n - k → ((i : Fin n) → i.val < k → ZMod 2) →
      AlgTree (ZMod 2) (Fin n) α EqBranch 0
  | 0, k, _, hm, pref =>
      .leaf (leafFn fun i => pref i (by omega))
  | m + 1, k, hk, hm, pref =>
      let ext (v : ZMod 2) : (i : Fin n) → i.val < k + 1 → ZMod 2 :=
        fun i hi => if h : i.val = k then v else pref i (by omega)
      .branch .zero (.input ⟨k, by omega⟩)
        (zmod2TreeAux leafFn m (k + 1) (by omega) (by omega) (ext 0))
        (zmod2TreeAux leafFn m (k + 1) (by omega) (by omega) (ext 1))

private theorem zmod2TreeAux_depth {n : ℕ} {α : ℕ → Type*} (leafFn : (Fin n → ZMod 2) → α 0) :
    ∀ (m k : ℕ) (hk : k ≤ n) (hm : m = n - k) (pref : (i : Fin n) → i.val < k → ZMod 2),
      (zmod2TreeAux leafFn m k hk hm pref).depth ≤ m
  | 0, _, _, _, _ => le_rfl
  | m + 1, _, _, _, _ => by
    simp only [zmod2TreeAux, AlgTree.depth_branch]
    exact Nat.succ_le_succ (max_le (zmod2TreeAux_depth ..) (zmod2TreeAux_depth ..))

private theorem zmod2TreeAux_runFrom {n : ℕ} {α : ℕ → Type*} (leafFn : (Fin n → ZMod 2) → α 0) :
    ∀ (m k : ℕ) (hk : k ≤ n) (hm : m = n - k) (pref : (i : Fin n) → i.val < k → ZMod 2)
      (x : Fin n → ZMod 2), (∀ i (hi : i.val < k), x i = pref i hi) →
      (zmod2TreeAux leafFn m k hk hm pref).runFrom x Fin.elim0 =
        some ⟨0, leafFn x, Fin.elim0⟩
  | 0, k, hk, hm, pref, x, hpref => by
    simp only [zmod2TreeAux, AlgTree.runFrom_leaf]
    congr 2
    exact congrArg leafFn (funext fun i => (hpref i (by omega)).symm)
  | m + 1, k, hk, hm, pref, x, hpref => by
    simp only [zmod2TreeAux, AlgTree.runFrom_branch, branchPred_zero, AlgArg.eval_input]
    split_ifs with hxk
    · exact zmod2TreeAux_runFrom leafFn m (k + 1) (by omega) (by omega) _ x fun i hi => by
        by_cases heq : i.val = k
        · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext heq
          simpa [heq, hi_eq] using hxk
        · simpa [heq] using hpref i (by omega)
    · have h1 : x ⟨k, by omega⟩ = 1 := ZMod.eq_one_of_ne_zero hxk
      exact zmod2TreeAux_runFrom leafFn m (k + 1) (by omega) (by omega) _ x fun i hi => by
        by_cases heq : i.val = k
        · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext heq
          simpa [heq, hi_eq] using h1
        · simpa [heq] using hpref i (by omega)

private def zmod2Tree {n : ℕ} {α : ℕ → Type*} (leafFn : (Fin n → ZMod 2) → α 0) :
    AlgTree (ZMod 2) (Fin n) α EqBranch 0 :=
  zmod2TreeAux leafFn n 0 (Nat.zero_le n) (Nat.sub_zero n) (fun _ h => absurd h (Nat.not_lt_zero _))

private theorem zmod2Tree_runFrom {n : ℕ} {α : ℕ → Type*} (leafFn : (Fin n → ZMod 2) → α 0)
    (x : Fin n → ZMod 2) :
    (zmod2Tree leafFn).runFrom x Fin.elim0 = some ⟨0, leafFn x, Fin.elim0⟩ :=
  zmod2TreeAux_runFrom leafFn n 0 (Nat.zero_le n) (Nat.sub_zero n) _ x
    (fun _ h => absurd h (Nat.not_lt_zero _))

private abbrev InstrCodeZMod2 (nw ni : ℕ) :=
  Fin 14 × Option AlgOp × Option (ZMod 2) × Option (Fin nw) × Option (Fin nw) ×
  Option (Fin nw) × Option (Fin ni) × Option (Fin ni) × Option (Fin ni) × ℕ

private def encodeInstrZMod2 {nw ni : ℕ} :
    BSSInstr (ZMod 2) nw ni EqBranch → InstrCodeZMod2 nw ni
  | .constLoad d c => (0, none, some c, some d, none, none, none, none, none, 0)
  | .load d r => (1, none, none, some d, none, none, some r, none, none, 0)
  | .store r s => (2, none, none, some s, none, none, some r, none, none, 0)
  | .copy d s => (3, none, none, some d, some s, none, none, none, none, 0)
  | .arith op d a b => (4, some op, none, some d, some a, some b, none, none, none, 0)
  | .branch _ a t => (5, none, none, some a, none, none, none, none, none, t)
  | .idxZero r => (6, none, none, none, none, none, some r, none, none, 0)
  | .idxInc r => (7, none, none, none, none, none, some r, none, none, 0)
  | .idxDec r => (8, none, none, none, none, none, some r, none, none, 0)
  | .idxCopy d s => (9, none, none, none, none, none, some d, some s, none, 0)
  | .idxAdd d a b => (10, none, none, none, none, none, some d, some a, some b, 0)
  | .idxBranchEq a b t => (11, none, none, none, none, none, some a, some b, none, t)
  | .goto t => (12, none, none, none, none, none, none, none, none, t)
  | .halt o => (13, none, none, some o, none, none, none, none, none, 0)

private def decodeInstrZMod2 {nw ni : ℕ} :
    InstrCodeZMod2 nw ni → Option (BSSInstr (ZMod 2) nw ni EqBranch)
  | (0, none, some c, some d, none, none, none, none, none, 0) => some (.constLoad d c)
  | (1, none, none, some d, none, none, some r, none, none, 0) => some (.load d r)
  | (2, none, none, some s, none, none, some r, none, none, 0) => some (.store r s)
  | (3, none, none, some d, some s, none, none, none, none, 0) => some (.copy d s)
  | (4, some op, none, some d, some a, some b, none, none, none, 0) => some (.arith op d a b)
  | (5, none, none, some a, none, none, none, none, none, t) => some (.branch .zero a t)
  | (6, none, none, none, none, none, some r, none, none, 0) => some (.idxZero r)
  | (7, none, none, none, none, none, some r, none, none, 0) => some (.idxInc r)
  | (8, none, none, none, none, none, some r, none, none, 0) => some (.idxDec r)
  | (9, none, none, none, none, none, some d, some s, none, 0) => some (.idxCopy d s)
  | (10, none, none, none, none, none, some d, some a, some b, 0) => some (.idxAdd d a b)
  | (11, none, none, none, none, none, some a, some b, none, t) => some (.idxBranchEq a b t)
  | (12, none, none, none, none, none, none, none, none, t) => some (.goto t)
  | (13, none, none, some o, none, none, none, none, none, 0) => some (.halt o)
  | _ => none

private structure ZMod2SumParam where
  w : Polynomial ℕ
  machine : BSSMachine (ZMod 2)
  cAdv : ℕ
  dAdv : ℕ
  cTime : ℕ
  dTime : ℕ

private def zmod2OutOrZero : BSSOutcome (ZMod 2) → ZMod 2
  | .halted v => v
  | _ => 0

private theorem exists_uncomputed_zmod2 (p : ZMod2SumParam) (m : ℕ)
    (hm : p.cAdv * (m + 1) ^ p.dAdv + 1 < 2 ^ m) :
    ∃ g : (Fin m → ZMod 2) → ZMod 2,
      ∀ (ℓ : ℕ), ℓ ≤ p.cAdv * (m + 1) ^ p.dAdv → ∀ (a : Fin ℓ → ZMod 2),
        ¬ ∀ x : Fin m → ZMod 2,
          (∑ e : Fin (p.w.eval m) → Bool,
            zmod2OutOrZero (p.machine.run (p.cTime * (m + 1) ^ p.dTime)
              (Fin.append (Fin.append x (boolToField e)) a))) = g x := by
  classical
  let B := p.cAdv * (m + 1) ^ p.dAdv
  let evalAdv : (Σ ℓ : Fin (B + 1), (Fin ℓ.val → ZMod 2)) → ((Fin m → ZMod 2) → ZMod 2) :=
    fun ⟨_, a⟩ x => ∑ e : Fin (p.w.eval m) → Bool,
      zmod2OutOrZero (p.machine.run (p.cTime * (m + 1) ^ p.dTime)
        (Fin.append (Fin.append x (boolToField e)) a))
  have hsum : ∑ ℓ ∈ Finset.range (B + 1), 2 ^ ℓ < 2 ^ (B + 1) := by
    induction B with
    | zero => simp
    | succ B ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hcard : Fintype.card (Σ ℓ : Fin (B + 1), (Fin ℓ.val → ZMod 2)) <
      Fintype.card ((Fin m → ZMod 2) → ZMod 2) := by
    simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Fin.sum_univ_eq_sum_range (fun ℓ => 2 ^ ℓ) (B + 1)]
    exact hsum.trans (Nat.pow_lt_pow_right one_lt_two hm)
  have hnot : ¬ Function.Surjective evalAdv := fun h =>
    not_le.2 hcard (Fintype.card_le_of_surjective evalAdv h)
  rw [Function.Surjective] at hnot
  push Not at hnot
  obtain ⟨g, hg⟩ := hnot
  exact ⟨g, fun ℓ hℓ a hall => hg ⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, a⟩ (funext hall)⟩

private theorem encodeInstrZMod2_injective {nw ni : ℕ} :
    Function.Injective (encodeInstrZMod2 (nw := nw) (ni := ni)) := by
  have hdec : ∀ i, decodeInstrZMod2 (encodeInstrZMod2 (nw := nw) (ni := ni) i) = some i := by
    intro i
    cases i with
    | branch k _ _ => cases k; rfl
    | _ => rfl
  exact fun a b h =>
    Option.some.inj ((hdec a).symm.trans ((congrArg decodeInstrZMod2 h).trans (hdec b)))

private theorem countable_zmod2SumParam : Countable ZMod2SumParam := by
  have : Countable AlgOp := Function.Injective.countable
    (f := fun | AlgOp.add => (0 : Fin 4) | .sub => 1 | .mul => 2 | .div => 3)
    fun a b h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  have : Countable (BSSMachine (ZMod 2)) := Function.Injective.countable
    (f := fun M : BSSMachine (ZMod 2) =>
      (⟨M.numWork, M.numIdx, M.prog.map encodeInstrZMod2⟩ :
        Σ nw : ℕ, Σ ni : ℕ, List (InstrCodeZMod2 nw ni)))
    fun ⟨nw₁, ni₁, p₁⟩ ⟨nw₂, ni₂, p₂⟩ h => by
      rcases Sigma.mk.inj_iff.1 h with ⟨rfl, h1⟩
      rcases Sigma.mk.inj_iff.1 (eq_of_heq h1) with ⟨rfl, h2⟩
      exact congrArg (BSSMachine.mk nw₁ ni₁)
        ((List.map_injective_iff.2 encodeInstrZMod2_injective) (eq_of_heq h2))
  exact Function.Injective.countable
    (f := fun p : ZMod2SumParam => (p.w, p.machine, p.cAdv, p.dAdv, p.cTime, p.dTime))
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by
      cases h
      rfl

/-- Non-collapse and strict separation over `ZMod 2`: unlike the polynomial-depth tree classes
`ADT_poly`, `FP_ADT_poly`, and `SumFP_ADT_poly`, the polynomial-advice classes
`P_BSS_poly (ZMod 2)`, `FP_BSS_poly (ZMod 2)`, and `SumFP_BSS_poly (ZMod 2)` are strictly
smaller. -/
example :
    (∃ L : AlgLanguage (ZMod 2), L ∈ ADT_poly (ZMod 2) ∧ L ∉ P_BSS_poly (ZMod 2)) ∧
    (∃ f : FieldFuncFamily (ZMod 2),
      f ∈ FP_ADT_poly (ZMod 2) ∧ f ∈ SumFP_ADT_poly (ZMod 2) ∧
      f ∉ FP_BSS_poly (ZMod 2) ∧ f ∉ SumFP_BSS_poly (ZMod 2)) := by
  classical
  have : Countable ZMod2SumParam := countable_zmod2SumParam
  have : Nonempty ZMod2SumParam := ⟨⟨0, ⟨0, 0, []⟩, 0, 0, 0, 0⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat ZMod2SumParam
  have hstep (prev : ℕ) (p : ZMod2SumParam) : ∃ m > prev, p.cAdv * (m + 1) ^ p.dAdv + 1 < 2 ^ m :=
    let ⟨m, h1, h2⟩ := (((Cslib.PolynomiallyBounded.of_forall_le p.cAdv p.dAdv fun _ => le_rfl).add
      (Cslib.PolynomiallyBounded.const 1)).eventually_lt_two_pow.and
      (Filter.eventually_gt_atTop prev)).exists
    ⟨m, h2, h1⟩
  let slot : ℕ → ℕ :=
    Nat.rec (hstep 0 (enum 0)).choose fun k prev => (hstep prev (enum (k + 1))).choose
  have hstrict : StrictMono slot :=
    strictMono_nat_of_lt_succ fun k => (hstep (slot k) (enum (k + 1))).choose_spec.1
  have hbound (k : ℕ) : (enum k).cAdv * (slot k + 1) ^ (enum k).dAdv + 1 < 2 ^ slot k := by
    cases k <;> exact (hstep _ _).choose_spec.2
  let diag (k : ℕ) := (exists_uncomputed_zmod2 (enum k) (slot k) (hbound k)).choose
  let f : FieldFuncFamily (ZMod 2) :=
    ⟨id, fun n x => @dite _ (∃ k, slot k = n) (Classical.propDecidable _)
      (fun h => diag h.choose (x ∘ Fin.cast h.choose_spec)) (fun _ => 0)⟩
  have hf_not_sum : f ∉ SumFP_BSS_poly (ZMod 2) := by
    rintro ⟨_, w, M, adv, T, a, hadv, hT, hsum⟩
    obtain ⟨cA, dA, hcA⟩ := Cslib.polynomiallyBounded_iff_le.1 hadv
    obtain ⟨cT, dT, hcT⟩ := Cslib.polynomiallyBounded_iff_le.1 hT
    obtain ⟨k, hk⟩ := henum ⟨w, M, cA, dA, cT, dT⟩
    refine (exists_uncomputed_zmod2 (enum k) (slot k) (hbound k)).choose_spec
      (adv (slot k)) (by simpa only [hk] using hcA (slot k)) (a (slot k)) fun x => ?_
    obtain ⟨v, hv, hfeq⟩ := hsum (slot k) x
    have hfk : f.eval (slot k) x = diag k x := by
      have hcast (k' : ℕ) (h : slot k' = slot k) : diag k' (x ∘ Fin.cast h) = diag k x := by
        cases hstrict.injective h
        rfl
      simpa only [f, show ∃ k', slot k' = slot k from ⟨k, rfl⟩, ↓reduceDIte] using hcast _ _
    have hrun_eq (p : ZMod2SumParam) (hp : p = ⟨w, M, cA, dA, cT, dT⟩) :
        (∑ e : Fin (p.w.eval (slot k)) → Bool, zmod2OutOrZero (p.machine.run
          (p.cTime * (slot k + 1) ^ p.dTime) (Fin.append (Fin.append x (boolToField e))
            (a (slot k))))) = ∑ e : Fin (w.eval (slot k)) → Bool, v e := by
      subst hp
      exact Finset.sum_congr rfl fun e _ =>
        congrArg zmod2OutOrZero (BSSMachine.runFrom_halted_mono (hv e) (hcT (slot k)))
    exact (hrun_eq (enum k) hk).trans (hfeq.symm.trans hfk)
  let L : AlgLanguage (ZMod 2) := ⟨id, fun n => {x | f.eval n x = 1}⟩
  have hL_not : L ∉ P_BSS_poly (ZMod 2) := by
    rintro ⟨hdim, M, adv, T, a, hadv, hT, hdec⟩
    refine hf_not_sum (FP_BSS_poly_subset_SumFP_BSS_poly (ZMod 2)
      ⟨hdim, M, adv, T, a, hadv, hT, fun n x => ?_⟩)
    by_cases h1 : f.eval n x = 1
    · simpa only [h1] using (hdec n x).1 h1
    · simpa only [ZMod.ne_one_iff_eq_zero.1 h1] using (hdec n x).2 h1
  have hL_adt : L ∈ ADT_poly (ZMod 2) :=
    ⟨Cslib.PolynomiallyBounded.id, id, Cslib.PolynomiallyBounded.id, fun n =>
      ⟨zmod2Tree fun x => decide (x ∈ L.mem n), zmod2TreeAux_depth .., fun x => by
        simp only [AlgTree.eval, AlgTree.evalFrom, zmod2Tree_runFrom, Option.map_some]
        exact ⟨(congrArg some <| decide_eq_true ·), (congrArg some <| decide_eq_false ·)⟩⟩⟩
  have hf_adt : f ∈ FP_ADT_poly (ZMod 2) :=
    ⟨Cslib.PolynomiallyBounded.id, ⟨f.eval, fun _ _ => rfl⟩, id, Cslib.PolynomiallyBounded.id,
      fun n => ⟨zmod2Tree fun x => AlgArg.const (f.eval n x), zmod2TreeAux_depth .., fun x => by
        simp only [AlgTree.evalArg, AlgTree.evalArgFrom, zmod2Tree_runFrom, Option.map_some,
          AlgArg.eval_const]⟩⟩
  exact ⟨⟨L, hL_adt, hL_not⟩, ⟨f, hf_adt, FP_ADT_poly_subset_SumFP_ADT_poly (ZMod 2) hf_adt,
    fun hf => hf_not_sum (FP_BSS_poly_subset_SumFP_BSS_poly (ZMod 2) hf), hf_not_sum⟩⟩

/-- Unique leaf Boolean of a branchless (`β = Empty`) decision tree. -/
private def emptyTreeLeaf {K : Type*} {σ : Type*} :
    {k : ℕ} → AlgTree K σ (fun _ => Bool) Empty k → Bool
  | _, .leaf b => b
  | _, .comp _ _ _ next => emptyTreeLeaf next
  | _, .branch e _ _ _ => e.elim

private theorem evalFrom_eq_some_emptyTreeLeaf {K : Type*} [Field K] {σ : Type*}
    [BranchSem Empty K] :
    ∀ {k : ℕ} (T : AlgTree K σ (fun _ => Bool) Empty k) (x : σ → K) (vals : Fin k → K)
      (b : Bool), T.evalFrom x vals = some b → b = emptyTreeLeaf T
  | _, .leaf _, _, _, _, h => by
    rw [AlgTree.evalFrom_leaf] at h
    exact (Option.some.inj h).symm
  | _, .comp .add _ _ next, x, vals, b, h =>
    evalFrom_eq_some_emptyTreeLeaf next x _ b (by simpa only [AlgTree.evalFrom_comp_add] using h)
  | _, .comp .sub _ _ next, x, vals, b, h =>
    evalFrom_eq_some_emptyTreeLeaf next x _ b (by simpa only [AlgTree.evalFrom_comp_sub] using h)
  | _, .comp .mul _ _ next, x, vals, b, h =>
    evalFrom_eq_some_emptyTreeLeaf next x _ b (by simpa only [AlgTree.evalFrom_comp_mul] using h)
  | _, .comp .div _ b' next, x, vals, b, h => by
    rw [AlgTree.evalFrom_comp_div] at h
    by_cases hdiv : b'.eval x vals = 0
    · rw [ite_eq_left hdiv] at h
      cases h
    · rw [ite_eq_right hdiv] at h
      exact evalFrom_eq_some_emptyTreeLeaf next x _ b h
  | _, .branch e _ _ _, _, _, _, _ => e.elim

/-- Positive total-tree witnesses (`EqBranch` and `PosBranch`) and negative branchless witness
(`β = Empty`) for `{x : Fin 1 → ℚ | x 0 ≠ 0}` under total `ADT_poly` semantics. -/
example :
    letI : BranchSem Empty ℚ := ⟨fun e _ => e.elim⟩
    let L : AlgLanguage ℚ := ⟨fun _ => 1, fun _ => {x | x 0 ≠ 0}⟩
    let Teq : AlgTree ℚ (Fin 1) (fun _ => Bool) EqBranch 0 :=
      AlgTree.zeroTest (.input 0) false true
    let Tpos : AlgTree ℚ (Fin 1) (fun _ => Bool) PosBranch 0 :=
      AlgTree.zeroTest (.input 0) false true
    Teq.eval ![1] = some true ∧ Teq.eval ![0] = some false ∧
      Tpos.eval ![1] = some true ∧ Tpos.eval ![-1] = some true ∧ Tpos.eval ![0] = some false ∧
      L ∈ ADT_poly ℚ EqBranch ∧ L ∈ ADT_poly ℚ PosBranch ∧ L ∉ ADT_poly ℚ Empty := by
  let : BranchSem Empty ℚ := ⟨fun e _ => e.elim⟩
  intro L Teq Tpos
  have hmem (β : Type) [BranchSem β ℚ] [HasZeroTest β ℚ] : L ∈ ADT_poly ℚ β :=
    ⟨Cslib.PolynomiallyBounded.const 1, fun _ => 3, Cslib.PolynomiallyBounded.const 3, fun _ =>
      ⟨AlgTree.zeroTest (.input 0) false true, AlgTree.depth_zeroTest_le _ _ _, fun x =>
        ⟨fun hx => AlgTree.evalFrom_zeroTest_ne_zero _ _ _ x Fin.elim0 hx,
         fun hx => AlgTree.evalFrom_zeroTest_eq_zero _ _ _ x Fin.elim0 (not_not.mp hx)⟩⟩⟩
  refine ⟨AlgTree.evalFrom_zeroTest_ne_zero _ _ _ ![1] Fin.elim0 (by norm_num),
    AlgTree.evalFrom_zeroTest_eq_zero _ _ _ ![0] Fin.elim0 rfl,
    AlgTree.evalFrom_zeroTest_ne_zero _ _ _ ![1] Fin.elim0 (by norm_num),
    AlgTree.evalFrom_zeroTest_ne_zero _ _ _ ![-1] Fin.elim0 (by norm_num),
    AlgTree.evalFrom_zeroTest_eq_zero _ _ _ ![0] Fin.elim0 rfl,
    hmem EqBranch, hmem PosBranch, ?_⟩
  rintro ⟨_, _, _, hT⟩
  obtain ⟨T, _, hdec⟩ := hT 0
  have ht := evalFrom_eq_some_emptyTreeLeaf T ![1] Fin.elim0 true ((hdec ![1]).1 (by simp [L]))
  have hf := evalFrom_eq_some_emptyTreeLeaf T ![0] Fin.elim0 false ((hdec ![0]).2 (by simp [L]))
  exact Bool.false_ne_true (hf.trans ht.symm)

/-- Negative `β = Empty` witness showing why `HasZeroTest` is required for
`P_BSS_poly_subset_ADT_poly`: over `ZMod 2`, `{x : Fin 1 → ZMod 2 | x 0 = 1}` lies in
`P_BSS_poly (ZMod 2) Empty` (via a branchless load-and-halt machine) but not in total
`ADT_poly (ZMod 2) Empty`. -/
example :
    letI : BranchSem Empty (ZMod 2) := ⟨fun e _ => e.elim⟩
    let L : AlgLanguage (ZMod 2) := ⟨fun _ => 1, fun _ => {x | x 0 = 1}⟩
    L ∈ P_BSS_poly (ZMod 2) Empty ∧ L ∉ ADT_poly (ZMod 2) Empty := by
  let : BranchSem Empty (ZMod 2) := ⟨fun e _ => e.elim⟩
  intro L
  let M : BSSMachine (ZMod 2) Empty := ⟨1, 1, [.idxZero 0, .load 0 0, .halt 0]⟩
  have hL : L ∈ P_BSS_poly (ZMod 2) Empty := by
    refine ⟨Cslib.PolynomiallyBounded.const 1, M, fun _ => 0, fun _ => 3, fun _ => Fin.elim0,
      Cslib.PolynomiallyBounded.const 0, Cslib.PolynomiallyBounded.const 3, fun n x => ?_⟩
    dsimp only [L] at x ⊢
    have hrun : M.run 3 (Fin.append x (Fin.elim0 : Fin 0 → ZMod 2)) = .halted (x 0) := by
      dsimp [M, BSSMachine.run, BSSMachine.runFrom, BSSMachine.step, BSSMachine.initState,
        BSSInstr.exec]
      simp [Function.update, Fin.append, Fin.addCases]
    exact ⟨fun hx => hrun.trans (congrArg BSSOutcome.halted hx),
      fun hx => hrun.trans (congrArg BSSOutcome.halted (ZMod.ne_one_iff_eq_zero.1 hx))⟩
  refine ⟨hL, ?_⟩
  rintro ⟨_, _, _, hT⟩
  obtain ⟨T, _, hdec⟩ := hT 0
  have ht := evalFrom_eq_some_emptyTreeLeaf T ![1] Fin.elim0 true ((hdec ![1]).1 rfl)
  have hf := evalFrom_eq_some_emptyTreeLeaf T ![0] Fin.elim0 false
    ((hdec ![0]).2 (by decide))
  exact Bool.false_ne_true (hf.trans ht.symm)

end CslibTests.BSS.AlgTree

namespace CslibTests.BSS.OrderedTree

open Cslib.BSS MvPolynomial

/-- A concrete ordered computation tree branching on `0 < x₀`. -/
example :
    let T : OrdAlgTree ℚ (Fin 1) (AlgArg ℚ (Fin 1)) :=
      .branch .pos (.input 0) (.leaf (.const 1)) (.leaf (.const (-1)))
    T.evalArg ![2] = some 1 ∧ T.evalArg ![-3] = some (-1) := by
  intro T
  refine ⟨?_, ?_⟩
  · simp [T, AlgTree.evalArg, AlgTree.evalArgFrom_branch]
  · simp [T, AlgTree.evalArg, AlgTree.evalArgFrom_branch]

/-- Univariate positivity above `cauchyBound` on `X - 2 ∈ ℚ[X]`. -/
example :
    0 < (Polynomial.X - Polynomial.C (2 : ℚ)).eval
      (cauchyBound (Polynomial.X - Polynomial.C (2 : ℚ))) := by
  have hlc : 0 < (Polynomial.X - Polynomial.C (2 : ℚ)).leadingCoeff := by
    simp [Polynomial.leadingCoeff_X_sub_C]
  exact eval_pos_of_cauchyBound_le hlc le_rfl

/-- Univariate positivity within `posRadius` on `1 - X ∈ ℚ[X]`. -/
example :
    0 < (Polynomial.C (1 : ℚ) - Polynomial.X).eval
      (posRadius (Polynomial.C (1 : ℚ) - Polynomial.X)) := by
  have h0 : 0 < (Polynomial.C (1 : ℚ) - Polynomial.X).coeff 0 := by simp
  exact eval_pos_of_le_posRadius h0 (posRadius_pos h0) le_rfl

/-- Rational extraction on an `OrdAlgTree ℚ` computing `x₀ + 1`. -/
example :
    ∃ N D : MvPolynomial (Fin 1) ℚ,
      D ≠ 0 ∧ (X 0 + 1 : MvPolynomial (Fin 1) ℚ) * D = N ∧
      Cslib.Circuits.Arithmetic.HasCircuit N 8 ∧ Cslib.Circuits.Arithmetic.HasCircuit D 8 := by
  let T : OrdAlgTree ℚ (Fin 1) (AlgArg ℚ (Fin 1)) :=
    .comp .add (.input 0) (.const 1) (.leaf (.val 0))
  refine T.exists_rational_repr fun x => ?_
  simp [T, AlgTree.evalArg, Fin.snoc]

/-- Concrete 5-slot compilation of a halting equality-branching BSS machine into `OrdBSSMachine`. -/
example :
    let M : BSSMachine ℚ := { numWork := 1, numIdx := 1, prog := [.constLoad 0 2, .halt 0] }
    M.toOrdBSSMachine.run 10 (Fin.elim0 : Fin 0 → ℚ) = .halted 2 := by
  intro M
  refine M.toOrdBSSMachine_run_of_halted (fuel := 2) ?_
  dsimp [M, BSSMachine.run, BSSMachine.runFrom, BSSMachine.step, BSSMachine.initState,
    BSSInstr.exec]
  simp [Function.update]

/-- Scope weakening (`AlgArg.castSucc`), `mulDepth_le_depth`, and `scoped grind` automation on
intrinsically scoped `AlgArg`/`AlgTree`. -/
example (x : Fin 2 → ℚ) (vals : Fin 1 → ℚ) (v : ℚ) (a : AlgArg ℚ (Fin 2) 1)
    (T : AlgTree ℚ (Fin 2) (fun _ => Bool) EqBranch 0) :
    a.castSucc.eval x (Fin.snoc vals v) = a.eval x vals ∧ T.mulDepth ≤ T.depth := by
  open scoped Cslib.BSS Cslib.BSS.AlgArg Cslib.BSS.AlgTree in
  exact ⟨by grind, by grind⟩

end CslibTests.BSS.OrderedTree
