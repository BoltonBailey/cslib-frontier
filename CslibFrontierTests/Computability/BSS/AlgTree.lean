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
  refine ⟨T, hTd, fun x => ?_⟩
  simp only [AlgTree.Accepts, AlgTree.eval,
    hTev x Fin.elim0 (fun _ h => absurd h (Nat.not_lt_zero _))]
  simp

/-- Non-trivial input-reading witness for `FP_BSS ℚ` and `FP_OrdBSS ℚ`: a 6-instruction uniform
BSS machine summing all `n` input coordinates `∑ i : Fin n, x i` in `5 * n + 2` steps. -/
example :
    let f : FieldFuncFamily ℚ := ⟨id, fun n x => ∑ i : Fin n, x i⟩
    f ∈ FP_BSS ℚ ∧ f ∈ FP_OrdBSS ℚ := by
  intro f
  let M : BSSMachine ℚ :=
    { numWork := 2
      numIdx := 2
      prog := [.idxBranchEq 1 0 5, .load 1 1, .arith .add 0 0 1, .idxInc 1, .goto 0, .halt 0] }
  have hmem : f ∈ FP_BSS ℚ := by
    refine ⟨Cslib.PolynomiallyBounded.id, M, fun m => 5 * m + 2,
      ((Cslib.PolynomiallyBounded.const 5).mul Cslib.PolynomiallyBounded.id).add
        (Cslib.PolynomiallyBounded.const 2), fun n x => ?_⟩
    dsimp only [f, id] at x ⊢
    set st0 := M.initState x
    have hloop : ∀ k ≤ n, ∀ (work : Fin 2 → ℚ) (idx : Fin 2 → ℕ),
        idx 0 = n → idx 1 = k →
        M.runFrom (5 * (n - k) + 2) ⟨0, work, st0.tape, idx⟩ =
          .halted (work 0 + ∑ i ∈ Finset.Ico k n, st0.tape i) := by
      intro k hk
      induction hrem : n - k generalizing k with
      | zero =>
        intro work idx h0 h1
        have hkn : k = n := by omega
        subst hkn
        have hs0 : M.step ⟨0, work, st0.tape, idx⟩ = .next ⟨5, work, st0.tape, idx⟩ := by
          simp [M, BSSMachine.step, BSSInstr.exec, h0, h1]
        rw [Nat.mul_zero, zero_add, BSSMachine.runFrom_succ_next hs0, BSSMachine.runFrom]
        simp [M, BSSMachine.step, BSSInstr.exec]
      | succ r ih =>
        intro work idx h0 h1
        have hne : k ≠ n := by omega
        set w1 := Function.update work 1 (st0.tape k)
        set w2 := Function.update w1 0 (work 0 + st0.tape k)
        set idx1 := Function.update idx 1 (k + 1)
        have hs0 : M.step ⟨0, work, st0.tape, idx⟩ = .next ⟨1, work, st0.tape, idx⟩ := by
          simp [M, BSSMachine.step, BSSInstr.exec, h0, h1, hne]
        have hs1 : M.step ⟨1, work, st0.tape, idx⟩ = .next ⟨2, w1, st0.tape, idx⟩ := by
          simp [M, BSSMachine.step, BSSInstr.exec, w1, h1]
        have hs2 : M.step ⟨2, w1, st0.tape, idx⟩ = .next ⟨3, w2, st0.tape, idx⟩ := by
          simp [M, BSSMachine.step, BSSInstr.exec, w2, w1]
        have hs3 : M.step ⟨3, w2, st0.tape, idx⟩ = .next ⟨4, w2, st0.tape, idx1⟩ := by
          simp [M, BSSMachine.step, BSSInstr.exec, idx1, h1]
        have hs4 : M.step ⟨4, w2, st0.tape, idx1⟩ = .next ⟨0, w2, st0.tape, idx1⟩ := by
          simp [M, BSSMachine.step, BSSInstr.exec]
        rw [show 5 * (r + 1) + 2 = ((((5 * r + 2) + 1) + 1) + 1) + 1 + 1 by omega,
          BSSMachine.runFrom_succ_next hs0, BSSMachine.runFrom_succ_next hs1,
          BSSMachine.runFrom_succ_next hs2, BSSMachine.runFrom_succ_next hs3,
          BSSMachine.runFrom_succ_next hs4,
          ih (k + 1) (by omega) (by omega) w2 idx1 (by simp [idx1, h0]) (by simp [idx1]),
          ← Finset.insert_Ico_succ_left_eq_Ico (by omega : k < n), Order.succ_eq_add_one,
          Finset.sum_insert (by simp), ← add_assoc]
        simp [w2]
    have hrun := hloop 0 (Nat.zero_le n) st0.work st0.idx
      (by simp [st0, BSSMachine.initState]) (by simp [st0, BSSMachine.initState])
    simp only [Nat.sub_zero, Nat.Ico_zero_eq_range] at hrun
    have hval : st0.work 0 + ∑ i ∈ Finset.range n, st0.tape i = ∑ i : Fin n, x i := by
      rw [show st0.work 0 = 0 from rfl, zero_add,
        ← Fin.sum_univ_eq_sum_range (fun i => st0.tape i) n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [st0, BSSMachine.initState]
    rw [hval] at hrun
    exact hrun
  exact ⟨hmem, FP_BSS_subset_FP_OrdBSS ℚ hmem⟩

private def sqTree {m : ℕ} :
    (steps : ℕ) → {j : ℕ} → AlgArg ℚ (Fin m) j → AlgTree ℚ (Fin m) (AlgArg ℚ (Fin m)) EqBranch j
  | 0, _, cur => .leaf cur
  | steps + 1, j, cur => .comp .mul cur cur (sqTree steps (.val (Fin.last j)))

private theorem sqTree_depth {m : ℕ} (steps : ℕ) {j : ℕ} (cur : AlgArg ℚ (Fin m) j) :
    (sqTree steps cur).depth = steps := by
  induction steps generalizing j cur with
  | zero => rfl
  | succ steps ih => simp [sqTree, ih]

private theorem sqTree_evalArgFrom {m : ℕ} (steps : ℕ) (x : Fin m → ℚ) {j : ℕ}
    (vals : Fin j → ℚ) (cur : AlgArg ℚ (Fin m) j) :
    (sqTree steps cur).evalArgFrom x vals = some ((cur.eval x vals) ^ (2 ^ steps)) := by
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

/-- Input-dimension time bound witness (`f.dim n = Nat.log2 (n + 1) + 1`):
`x₀ ^ (2 ^ (2 ^ Nat.log2 (n + 1)))` is computable in `O(n)` index-parameterized depth
(`FP_ADT_poly ℚ`), but requires `2 ^ |x|` steps in the input dimension `|x| = f.dim n`, so it
lies outside both `FP_OrdBSS ℚ` and `FP_BSS ℚ`. -/
example :
    let f : FieldFuncFamily ℚ :=
      ⟨fun n => Nat.log2 (n + 1) + 1, fun n x => (x 0) ^ (2 ^ (2 ^ Nat.log2 (n + 1)))⟩
    Cslib.PolynomiallyBounded f.dim ∧ f ∈ FP_ADT_poly ℚ ∧
      f ∉ FP_OrdBSS ℚ ∧ f ∉ FP_BSS ℚ := by
  intro f
  have hdim : Cslib.PolynomiallyBounded f.dim :=
    Cslib.PolynomiallyBounded.of_forall_le 2 1 fun n => by
      have : Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_le_self (n + 1)
      dsimp only [f]
      rw [pow_one]
      omega
  have hadt : f ∈ FP_ADT_poly ℚ := by
    have hext : f.DimensionExtensional := by
      let g : (m : ℕ) → (Fin m → ℚ) → ℚ
        | 0, _ => 0
        | k + 1, x => (x 0) ^ (2 ^ (2 ^ k))
      exact ⟨g, fun _ _ => rfl⟩
    refine ⟨hdim, hext, fun n => n + 1,
      Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1),
      fun n => ⟨sqTree (2 ^ Nat.log2 (n + 1)) (.input 0), ?_, fun x => ?_⟩⟩
    · rw [sqTree_depth]
      simpa only [Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    · simpa [AlgTree.evalArg] using
        sqTree_evalArgFrom (2 ^ Nat.log2 (n + 1)) x Fin.elim0 (.input 0)
  have hnot_ord : f ∉ FP_OrdBSS ℚ := by
    rintro ⟨_, M, T, hT, hrun⟩
    have hpb : Cslib.PolynomiallyBounded fun m => 5 * T (m + 1) + 3 :=
      ((Cslib.PolynomiallyBounded.const 5).mul
        (hT.comp (Cslib.PolynomiallyBounded.id.add (Cslib.PolynomiallyBounded.const 1)))).add
        (Cslib.PolynomiallyBounded.const 3)
    obtain ⟨m, hm⟩ := hpb.eventually_lt_two_pow.exists
    let n := 2 ^ m - 1
    have hn1 : n + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_pow m 2 (by decide))
    have hlog : Nat.log2 (n + 1) = m := by rw [hn1, Nat.log2_two_pow]
    have hT' : ∃ T' : OrdAlgTree ℚ (Fin (m + 1)) (AlgArg ℚ (Fin (m + 1))),
        T'.depth ≤ T (m + 1) ∧
        ∀ x : Fin (m + 1) → ℚ,
          T'.evalArg x = some (MvPolynomial.eval x (X 0 ^ (2 ^ (2 ^ m)))) := by
      have hrun' := hrun n
      dsimp only [f] at hrun'
      rw [hlog] at hrun'
      exact ⟨M.unroll (m + 1) (T (m + 1)), M.depth_unroll_le _ _, fun x => by
        simpa [map_pow, MvPolynomial.eval_X] using M.evalArg_unroll_of_halted (hrun' x)⟩
    obtain ⟨T', hT'd, hT'ev⟩ := hT'
    obtain ⟨N, D, hD0, hND, hNc, _⟩ := T'.exists_rational_repr hT'ev
    have hNdeg : N.totalDegree ≤ 2 ^ (5 * T'.depth + 3) := hasCircuit_totalDegree_le hNc
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.2 hD0
    have hcoeff : N.coeff (Finsupp.single 0 (2 ^ (2 ^ m)) + s) = D.coeff s := by
      rw [← hND, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul, one_mul]
    have hmem_N : Finsupp.single 0 (2 ^ (2 ^ m)) + s ∈ N.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact MvPolynomial.mem_support_iff.1 hs
    have hlow : 2 ^ (2 ^ m) ≤ N.totalDegree := by
      have h2 : 2 ^ (2 ^ m) ≤ (Finsupp.single (0 : Fin (m + 1)) (2 ^ (2 ^ m)) + s).sum
          fun _ e => e := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
        omega
      exact h2.trans (MvPolynomial.le_totalDegree hmem_N)
    have hpow : 2 ^ (2 ^ m) ≤ 2 ^ (5 * T (m + 1) + 3) :=
      hlow.trans (hNdeg.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have hle : 2 ^ m ≤ 5 * T (m + 1) + 3 := (Nat.pow_le_pow_iff_right one_lt_two).1 hpow
    omega
  exact ⟨hdim, hadt, hnot_ord, fun hf => hnot_ord (FP_BSS_subset_FP_OrdBSS ℚ hf)⟩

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
