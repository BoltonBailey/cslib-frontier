/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Canonical uniform Blum–Shub–Smale machines and complexity classes

Defines canonical uniform Blum–Shub–Smale register machines `Cslib.BSS.BSSMachine`
([BlumShubSmale1989; Burgisser2000]) parameterized by branch alphabet `β` (`EqBranch` or
`PosBranch`), their exact depth-`≤ fuel` unrolling into intrinsically scoped `AlgTree`s, and the
uniform (`FP_BSS`, `SumFP_BSS`), polynomial-advice (`P_BSS_poly`, `FP_BSS_poly`, `SumFP_BSS_poly`),
and polynomial-depth tree (`FP_ADT_poly`, `SumFP_ADT_poly`) complexity classes together with their
basic inclusions and tree-extraction bridges.

## Main definitions

* `Cslib.BSS.BSSInstr`, `Cslib.BSS.BSSMachine`, `Cslib.BSS.BSSState`, `Cslib.BSS.BSSStepResult`,
  `Cslib.BSS.BSSOutcome`: uniform BSS register-machine syntax and operational semantics.
* `Cslib.BSS.BSSMachine.ReachIn`: exact-step non-halting reachability relation.
* `Cslib.BSS.BSSMachine.unrollFrom`, `Cslib.BSS.BSSMachine.unroll`: depth-`≤ fuel` unrolling into
  an intrinsically scoped `AlgTree K (Fin n) (AlgArg K (Fin n)) β 0`.
* `Cslib.BSS.FieldFuncFamily`, `Cslib.BSS.boolToField`, `Cslib.BSS.P_BSS_poly`,
  `Cslib.BSS.FP_BSS`, `Cslib.BSS.FP_BSS_poly`, `Cslib.BSS.FP_ADT_poly`, `Cslib.BSS.SumFP_BSS`,
  `Cslib.BSS.SumFP_BSS_poly`, `Cslib.BSS.SumFP_ADT_poly`: uniform BSS, polynomial-advice BSS, and
  polynomial-depth algebraic computation tree complexity classes.

## Main results

* `Cslib.BSS.BSSMachine.depth_unroll_le`, `Cslib.BSS.BSSMachine.evalArg_unroll_of_halted`,
  `Cslib.BSS.FP_BSS_poly.exists_algTree`: exact simulation of uniform and advice-assisted BSS
  machines by polynomial-depth `AlgTree`s.
* `Cslib.BSS.P_BSS_poly_subset_ADT_poly`, `Cslib.BSS.FP_BSS_subset_FP_BSS_poly`,
  `Cslib.BSS.FP_BSS_poly_subset_FP_ADT_poly`, `Cslib.BSS.FP_BSS_subset_FP_ADT_poly`,
  `Cslib.BSS.FP_BSS_subset_SumFP_BSS`, `Cslib.BSS.FP_BSS_poly_subset_SumFP_BSS_poly`,
  `Cslib.BSS.FP_ADT_poly_subset_SumFP_ADT_poly`, `Cslib.BSS.SumFP_BSS_subset_SumFP_BSS_poly`,
  `Cslib.BSS.SumFP_BSS_poly_subset_SumFP_ADT_poly`, `Cslib.BSS.SumFP_BSS_subset_SumFP_ADT_poly`:
  inclusions among uniform BSS, polynomial-advice BSS, and tree complexity classes.

## References

* [L. Blum, M. Shub, S. Smale, *On a Theory of Computation and Complexity over the Real Numbers*]
  [BlumShubSmale1989] (uniform BSS register-machine model; primary text not checked for
  section-level locators)
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
  (algebraic classes and Boolean-sum counting class `∑·FP_K`)
* [K. Meer, *Counting Problems over the Reals*][Meer2000] (contrasted discrete root-counting
  `#P_K`; primary text not checked for section-level locators)
-/

public section

namespace Cslib.BSS

universe u

/-! ### Canonical uniform Blum–Shub–Smale machines (`BSSMachine`) -/

/-- Instructions of a canonical uniform Blum–Shub–Smale machine over `K` with `numWork` named
field working registers, an infinite addressable field tape `ℕ → K` (initialized with the input
vector at indices `0 .. n - 1`), `numIdx` elementary integer index registers (with `idx 0`
initialized to the input length `n`), and field branch alphabet `β` (defaulting to `EqBranch` for
`= 0`, or `PosBranch` for `0 < ·`). -/
inductive BSSInstr (K : Type u) (numWork numIdx : ℕ) (β : Type := EqBranch) : Type u
  /-- Load field constant `c` into working register `dst`. -/
  | constLoad (dst : Fin numWork) (c : K)
  /-- Indirect read from field tape: `work dst := tape (idx r)`. -/
  | load (dst : Fin numWork) (r : Fin numIdx)
  /-- Indirect write to field tape: `tape (idx r) := work src`. -/
  | store (r : Fin numIdx) (src : Fin numWork)
  /-- Copy working register: `work dst := work src`. -/
  | copy (dst src : Fin numWork)
  /-- Field arithmetic `work dst := op (work a) (work b)` (aborts on division by `0`). -/
  | arith (op : AlgOp) (dst a b : Fin numWork)
  /-- Branch to instruction `target` if `BranchSem.branchPred kind (work a)`, else `pc + 1`. -/
  | branch (kind : β) (a : Fin numWork) (target : ℕ)
  /-- Set integer index register `idx r := 0`. -/
  | idxZero (r : Fin numIdx)
  /-- Increment integer index register `idx r := idx r + 1`. -/
  | idxInc (r : Fin numIdx)
  /-- Decrement integer index register `idx r := idx r - 1`. -/
  | idxDec (r : Fin numIdx)
  /-- Copy integer index register `idx dst := idx src`. -/
  | idxCopy (dst src : Fin numIdx)
  /-- Add integer index registers `idx dst := idx a + idx b`. -/
  | idxAdd (dst a b : Fin numIdx)
  /-- Branch to instruction index `target` if `idx a = idx b`, else advance `pc + 1`. -/
  | idxBranchEq (a b : Fin numIdx) (target : ℕ)
  /-- Unconditional jump to instruction index `target`. -/
  | goto (target : ℕ)
  /-- Halt and output `work out`. -/
  | halt (out : Fin numWork)

/-- A uniform Blum–Shub–Smale register machine over a field `K` with branch alphabet `β`
([BlumShubSmale1989; Burgisser2000]): a single fixed finite program independent of input length
`n`. -/
structure BSSMachine (K : Type u) (β : Type := EqBranch) : Type u where
  /-- Number of field working registers. -/
  numWork : ℕ
  /-- Number of integer index registers. -/
  numIdx : ℕ
  /-- Finite program list; execution begins at instruction `0`. -/
  prog : List (BSSInstr K numWork numIdx β)

/-- Runtime configuration of a `BSSMachine`. -/
structure BSSState (K : Type u) (numWork numIdx : ℕ) : Type u where
  /-- Current program counter. -/
  pc : ℕ
  /-- Values of field working registers. -/
  work : Fin numWork → K
  /-- Infinite addressable field tape. -/
  tape : ℕ → K
  /-- Elementary integer index registers. -/
  idx : Fin numIdx → ℕ

/-- Outcome of a single `BSSMachine` step. -/
inductive BSSStepResult (K : Type u) (numWork numIdx : ℕ) : Type u
  /-- Transition to a successor configuration. -/
  | next (st : BSSState K numWork numIdx)
  /-- Halted normally with scalar output `val`. -/
  | halted (val : K)
  /-- Aborted due to division by zero (or out-of-bounds program counter). -/
  | aborted

/-- Outcome of bounded-step `BSSMachine` execution. -/
inductive BSSOutcome (K : Type u) : Type u
  /-- Did not halt within the allotted step budget. -/
  | timeout
  /-- Aborted (division by zero or invalid program counter). -/
  | aborted
  /-- Halted with output `val`. -/
  | halted (val : K)

/-- Initial machine configuration for input `x : Fin n → K`: `tape` holds `x` at `0 .. n - 1`
(and `0` elsewhere), `work` is zeroed, and `idx 0 = n` (all other index registers `0`). -/
@[expose] def BSSMachine.initState {K : Type u} [Zero K] {β : Type} (M : BSSMachine K β) {n : ℕ}
    (x : Fin n → K) : BSSState K M.numWork M.numIdx where
  pc := 0
  work := fun _ => 0
  tape := fun k => if hk : k < n then x ⟨k, hk⟩ else 0
  idx := fun r => if r.val = 0 then n else 0

/-- Execute a single instruction `instr` on state `st`. -/
@[expose] noncomputable def BSSInstr.exec {K : Type u} [Field K] {nw ni : ℕ} {β : Type}
    [BranchSem β K] (st : BSSState K nw ni) : BSSInstr K nw ni β → BSSStepResult K nw ni
  | .constLoad dst c => .next { st with pc := st.pc + 1, work := Function.update st.work dst c }
  | .load dst r =>
      .next { st with pc := st.pc + 1, work := Function.update st.work dst (st.tape (st.idx r)) }
  | .store r src =>
      .next { st with pc := st.pc + 1, tape := Function.update st.tape (st.idx r) (st.work src) }
  | .copy dst src =>
      .next { st with pc := st.pc + 1, work := Function.update st.work dst (st.work src) }
  | .arith .add dst a b =>
      .next { st with
        pc := st.pc + 1
        work := Function.update st.work dst (st.work a + st.work b) }
  | .arith .sub dst a b =>
      .next { st with
        pc := st.pc + 1
        work := Function.update st.work dst (st.work a - st.work b) }
  | .arith .mul dst a b =>
      .next { st with
        pc := st.pc + 1
        work := Function.update st.work dst (st.work a * st.work b) }
  | .arith .div dst a b =>
      @ite _ (st.work b = 0) (Classical.propDecidable _) .aborted
        (.next { st with
          pc := st.pc + 1
          work := Function.update st.work dst (st.work a / st.work b) })
  | .branch k a target =>
      .next { st with
        pc := @ite _ (BranchSem.branchPred k (st.work a)) (Classical.propDecidable _)
          target (st.pc + 1) }
  | .idxZero r => .next { st with pc := st.pc + 1, idx := Function.update st.idx r 0 }
  | .idxInc r => .next { st with pc := st.pc + 1, idx := Function.update st.idx r (st.idx r + 1) }
  | .idxDec r => .next { st with pc := st.pc + 1, idx := Function.update st.idx r (st.idx r - 1) }
  | .idxCopy dst src =>
      .next { st with pc := st.pc + 1, idx := Function.update st.idx dst (st.idx src) }
  | .idxAdd dst a b =>
      .next { st with pc := st.pc + 1, idx := Function.update st.idx dst (st.idx a + st.idx b) }
  | .idxBranchEq a b target =>
      .next { st with pc := if st.idx a = st.idx b then target else st.pc + 1 }
  | .goto target => .next { st with pc := target }
  | .halt out => .halted (st.work out)

/-- Execute a single step of `M`. -/
@[expose] noncomputable def BSSMachine.step {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) (st : BSSState K M.numWork M.numIdx) :
    BSSStepResult K M.numWork M.numIdx :=
  match M.prog[st.pc]? with
  | none => .aborted
  | some instr => instr.exec st

/-- Unfold `BSSMachine.step` for a non-halting step from a concrete instruction lookup. -/
theorem BSSMachine.step_of_eq {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {nw ni : ℕ} {prog : List (BSSInstr K nw ni β)}
    {pc pc' : ℕ} {work work' : Fin nw → K} {tape tape' : ℕ → K} {idx idx' : Fin ni → ℕ}
    {instr : BSSInstr K nw ni β}
    (hp : prog[pc]? = some instr)
    (hres : instr.exec ⟨pc, work, tape, idx⟩ = .next ⟨pc', work', tape', idx'⟩) :
    BSSMachine.step ⟨nw, ni, prog⟩ ⟨pc, work, tape, idx⟩ = .next ⟨pc', work', tape', idx'⟩ := by
  simp only [BSSMachine.step, hp]
  exact hres

/-- Unfold `BSSMachine.step` for a halting step from a concrete instruction lookup. -/
theorem BSSMachine.step_of_eq_halted {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {nw ni : ℕ} {prog : List (BSSInstr K nw ni β)}
    {pc : ℕ} {work : Fin nw → K} {tape : ℕ → K} {idx : Fin ni → ℕ}
    {instr : BSSInstr K nw ni β} {v : K}
    (hp : prog[pc]? = some instr) (hres : instr.exec ⟨pc, work, tape, idx⟩ = .halted v) :
    BSSMachine.step ⟨nw, ni, prog⟩ ⟨pc, work, tape, idx⟩ = .halted v := by
  simp only [BSSMachine.step, hp]
  exact hres

/-- Execute `M` from configuration `st` for at most `fuel` steps. -/
@[expose] noncomputable def BSSMachine.runFrom {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) :
    ℕ → BSSState K M.numWork M.numIdx → BSSOutcome K
  | 0, _ => .timeout
  | fuel + 1, st =>
    match M.step st with
    | .next st' => M.runFrom fuel st'
    | .halted v => .halted v
    | .aborted => .aborted

/-- Execute `M` on input `x : Fin n → K` for at most `fuel` steps. -/
@[expose] noncomputable def BSSMachine.run {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) (fuel : ℕ) {n : ℕ} (x : Fin n → K) : BSSOutcome K :=
  M.runFrom fuel (M.initState x)

/-- Reachability of `st'` from `st` in exactly `k` non-halting steps of `M`. -/
@[expose] def BSSMachine.ReachIn {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) :
    ℕ → BSSState K M.numWork M.numIdx → BSSState K M.numWork M.numIdx → Prop
  | 0, st, st' => st = st'
  | k + 1, st, st'' => ∃ st', M.step st = .next st' ∧ M.ReachIn k st' st''

/-- Transitivity of exact-step reachability `BSSMachine.ReachIn`. -/
theorem BSSMachine.ReachIn.trans {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {a b : ℕ} {s₁ s₂ s₃ : BSSState K M.numWork M.numIdx}
    (h₁ : M.ReachIn a s₁ s₂) (h₂ : M.ReachIn b s₂ s₃) : M.ReachIn (a + b) s₁ s₃ := by
  induction a generalizing s₁ with
  | zero => subst h₁; simpa only [zero_add] using h₂
  | succ a ih =>
    rcases h₁ with ⟨s', hstep, hrest⟩
    rw [Nat.succ_add]
    exact ⟨s', hstep, ih hrest⟩

/-- Advance `BSSMachine.runFrom` along an `a`-step reachability witness. -/
theorem BSSMachine.runFrom_add_of_reachIn {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {a b : ℕ} {s₁ s₂ : BSSState K M.numWork M.numIdx}
    (h : M.ReachIn a s₁ s₂) :
    M.runFrom (a + b) s₁ = M.runFrom b s₂ := by
  induction a generalizing s₁ with
  | zero => subst h; rw [zero_add]
  | succ a ih =>
    rcases h with ⟨s', hstep, hrest⟩
    rw [Nat.succ_add, BSSMachine.runFrom, hstep]
    exact ih hrest

/-- One-step reduction for `BSSMachine.runFrom` on a `.next` transition. -/
theorem BSSMachine.runFrom_succ_next {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {n : ℕ} {s s' : BSSState K M.numWork M.numIdx}
    (h : M.step s = .next s') : M.runFrom (n + 1) s = M.runFrom n s' := by
  rw [BSSMachine.runFrom, h]

/-- Halting of `BSSMachine.runFrom` is monotone in the step budget. -/
theorem BSSMachine.runFrom_halted_mono {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {a b : ℕ} {st : BSSState K M.numWork M.numIdx} {v : K}
    (h : M.runFrom a st = .halted v) (hab : a ≤ b) : M.runFrom b st = .halted v := by
  induction a generalizing b st with
  | zero => simp [BSSMachine.runFrom] at h
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [BSSMachine.runFrom] at h ⊢
      cases hs : M.step st with
      | next st' =>
        rw [hs] at h
        exact ih h (by omega)
      | halted w =>
        rw [hs] at h
        exact h
      | aborted =>
        rw [hs] at h
        exact h

/-! ### Explicit depth-`≤ fuel` unrolling of a uniform `BSSMachine` into an `AlgTree` -/

/-- Unroll `M : BSSMachine K β` at fixed input length `n` and step budget `fuel` from symbolic
state `(pc, idx, symWork, symTape)` at scope `k` into an
`AlgTree K (Fin n) (AlgArg K (Fin n)) β k`. -/
def BSSMachine.unrollFrom {K : Type u} [Zero K] {β : Type} (M : BSSMachine K β) (n : ℕ) :
    ℕ → {k : ℕ} → ℕ → (Fin M.numIdx → ℕ) → (Fin M.numWork → AlgArg K (Fin n) k) →
      (ℕ → AlgArg K (Fin n) k) → AlgTree K (Fin n) (AlgArg K (Fin n)) β k
  | 0, _, _, _, _, _ => .leaf (.const 0)
  | fuel + 1, k, pc, idx, symWork, symTape =>
    match M.prog[pc]? with
    | none => .leaf (.const 0)
    | some instr =>
      match instr with
      | .constLoad dst c =>
          M.unrollFrom n fuel (pc + 1) idx (Function.update symWork dst (.const c)) symTape
      | .load dst r =>
          M.unrollFrom n fuel (pc + 1) idx (Function.update symWork dst (symTape (idx r))) symTape
      | .store r src =>
          M.unrollFrom n fuel (pc + 1) idx symWork (Function.update symTape (idx r) (symWork src))
      | .copy dst src =>
          M.unrollFrom n fuel (pc + 1) idx (Function.update symWork dst (symWork src)) symTape
      | .arith op dst a b =>
          .comp op (symWork a) (symWork b)
            (M.unrollFrom n fuel (pc + 1) idx
              (Function.update (AlgArg.castSucc ∘ symWork) dst (.val (Fin.last k)))
              (AlgArg.castSucc ∘ symTape))
      | .branch kind a target =>
          .branch kind (symWork a)
            (M.unrollFrom n fuel target idx symWork symTape)
            (M.unrollFrom n fuel (pc + 1) idx symWork symTape)
      | .idxZero r =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx r 0) symWork symTape
      | .idxInc r =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx r (idx r + 1)) symWork symTape
      | .idxDec r =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx r (idx r - 1)) symWork symTape
      | .idxCopy dst src =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx dst (idx src)) symWork symTape
      | .idxAdd dst a b =>
          M.unrollFrom n fuel (pc + 1) (Function.update idx dst (idx a + idx b)) symWork symTape
      | .idxBranchEq a b target =>
          M.unrollFrom n fuel (if idx a = idx b then target else pc + 1) idx symWork symTape
      | .goto target =>
          M.unrollFrom n fuel target idx symWork symTape
      | .halt out => .leaf (symWork out)

/-- Unroll uniform `M : BSSMachine K β` at input length `n` and time budget `fuel` into a
root-scoped algebraic computation tree `AlgTree K (Fin n) (AlgArg K (Fin n)) β 0`. -/
@[expose] def BSSMachine.unroll {K : Type u} [Zero K] {β : Type} (M : BSSMachine K β)
    (n fuel : ℕ) : AlgTree K (Fin n) (AlgArg K (Fin n)) β 0 :=
  M.unrollFrom n fuel 0 (fun r => if r.val = 0 then n else 0) (fun _ => .const 0)
    (fun k => if hk : k < n then .input ⟨k, hk⟩ else .const 0)

private theorem BSSMachine.depth_unrollFrom_le {K : Type u} [Zero K] {β : Type}
    (M : BSSMachine K β) (n : ℕ) :
    ∀ (fuel : ℕ) {k : ℕ} (pc : ℕ) (idx : Fin M.numIdx → ℕ)
      (symWork : Fin M.numWork → AlgArg K (Fin n) k) (symTape : ℕ → AlgArg K (Fin n) k),
      (M.unrollFrom n fuel pc idx symWork symTape).depth ≤ fuel
  | 0, _, _, _, _, _ => le_rfl
  | fuel + 1, _, pc, idx, symWork, symTape => by
      dsimp only [BSSMachine.unrollFrom]
      cases M.prog[pc]? with
      | none => exact Nat.zero_le _
      | some instr =>
        cases instr with
        | constLoad _ _ | load _ _ | store _ _ | copy _ _ | idxZero _ | idxInc _ | idxDec _
        | idxCopy _ _ | idxAdd _ _ _ | idxBranchEq _ _ _ | goto _ =>
          exact (M.depth_unrollFrom_le n fuel ..).trans (Nat.le_succ _)
        | arith _ _ _ _ =>
          simp only [AlgTree.depth_comp]
          exact Nat.succ_le_succ (M.depth_unrollFrom_le n fuel ..)
        | branch _ _ _ =>
          simp only [AlgTree.depth_branch]
          exact Nat.succ_le_succ (max_le (M.depth_unrollFrom_le n fuel ..)
            (M.depth_unrollFrom_le n fuel ..))
        | halt _ => exact Nat.zero_le _

/-- Unrolling a `fuel`-step BSS machine produces an `AlgTree` of depth at most `fuel`. -/
theorem BSSMachine.depth_unroll_le {K : Type u} [Zero K] {β : Type} (M : BSSMachine K β)
    (n fuel : ℕ) : (M.unroll n fuel).depth ≤ fuel :=
  M.depth_unrollFrom_le n fuel ..

scoped grind_pattern BSSMachine.depth_unroll_le => (M.unroll n fuel).depth

private theorem BSSMachine.unrollFrom_sound {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) {n : ℕ} (x : Fin n → K) :
    ∀ (fuel : ℕ) {k : ℕ} (st : BSSState K M.numWork M.numIdx) (vals : Fin k → K)
      (symWork : Fin M.numWork → AlgArg K (Fin n) k) (symTape : ℕ → AlgArg K (Fin n) k),
      (∀ w, (symWork w).eval x vals = st.work w) →
      (∀ i, (symTape i).eval x vals = st.tape i) →
      ∀ y : K, M.runFrom fuel st = .halted y →
        (M.unrollFrom n fuel st.pc st.idx symWork symTape).evalArgFrom x vals = some y
  | 0, _, _, _, _, _, _, _, _, h => by simp [BSSMachine.runFrom] at h
  | fuel + 1, k, st, vals, symWork, symTape, hW, hT, y, hrun => by
      have hStepVal (dst : Fin M.numWork) (v : K)
          (hrun' : M.runFrom fuel
            { st with pc := st.pc + 1, work := Function.update st.work dst v } = .halted y) :
          (M.unrollFrom n fuel (st.pc + 1) st.idx
            (Function.update (AlgArg.castSucc ∘ symWork) dst (.val (Fin.last k)))
            (AlgArg.castSucc ∘ symTape)).evalArgFrom x (Fin.snoc vals v) = some y := by
        refine M.unrollFrom_sound x fuel
          { st with pc := st.pc + 1, work := Function.update st.work dst v } (Fin.snoc vals v) _ _
          (fun w => by by_cases hw : w = dst <;> simp [hw, hW w])
          (fun i => by simp [hT i]) y hrun'
      have hUpdWork (dst : Fin M.numWork) (v : K) (arg : AlgArg K (Fin n) k)
          (harg : arg.eval x vals = v)
          (hrun' : M.runFrom fuel
            { st with pc := st.pc + 1, work := Function.update st.work dst v } = .halted y) :
          (M.unrollFrom n fuel (st.pc + 1) st.idx (Function.update symWork dst arg)
            symTape).evalArgFrom x vals = some y :=
        M.unrollFrom_sound x fuel
          { st with pc := st.pc + 1, work := Function.update st.work dst v } vals _ symTape
          (fun w => by by_cases hw : w = dst <;> simp [hw, harg, hW w]) hT y hrun'
      dsimp only [BSSMachine.runFrom, BSSMachine.step] at hrun
      dsimp only [BSSMachine.unrollFrom]
      cases hp : M.prog[st.pc]? with
      | none =>
        rw [hp] at hrun
        cases hrun
      | some instr =>
        rw [hp] at hrun
        cases instr with
        | constLoad dst c =>
          exact hUpdWork dst c (.const c) rfl hrun
        | load dst r =>
          exact hUpdWork dst (st.tape (st.idx r)) (symTape (st.idx r)) (hT _) hrun
        | store r src =>
          dsimp only [BSSInstr.exec] at hrun
          exact M.unrollFrom_sound x fuel
            { st with pc := st.pc + 1, tape := Function.update st.tape (st.idx r) (st.work src) }
            vals symWork _ hW
            (fun i => by by_cases hi : i = st.idx r <;> simp [hi, hW src, hT i]) y hrun
        | copy dst src =>
          exact hUpdWork dst (st.work src) (symWork src) (hW _) hrun
        | arith op dst a b =>
          cases op with
          | add =>
            dsimp only [BSSInstr.exec] at hrun
            rw [AlgTree.evalArgFrom_comp_add, hW a, hW b]
            exact hStepVal dst _ hrun
          | sub =>
            dsimp only [BSSInstr.exec] at hrun
            rw [AlgTree.evalArgFrom_comp_sub, hW a, hW b]
            exact hStepVal dst _ hrun
          | mul =>
            dsimp only [BSSInstr.exec] at hrun
            rw [AlgTree.evalArgFrom_comp_mul, hW a, hW b]
            exact hStepVal dst _ hrun
          | div =>
            classical
            dsimp only [BSSInstr.exec] at hrun
            rw [AlgTree.evalArgFrom_comp_div, hW a, hW b]
            by_cases hb0 : st.work b = 0
            · simp only [hb0, ↓reduceIte] at hrun
              cases hrun
            · simp only [hb0, ↓reduceIte] at hrun ⊢
              exact hStepVal dst (st.work a / st.work b) hrun
        | branch kind a target =>
          classical
          dsimp only [BSSInstr.exec] at hrun
          rw [AlgTree.evalArgFrom_branch, hW a]
          split_ifs with hpred <;> simp only [hpred, ↓reduceIte] at hrun
          · exact M.unrollFrom_sound x fuel { st with pc := target } vals symWork symTape
              hW hT y hrun
          · exact M.unrollFrom_sound x fuel { st with pc := st.pc + 1 } vals symWork symTape
              hW hT y hrun
        | idxZero _ | idxInc _ | idxDec _ | idxCopy _ _ | idxAdd _ _ _ | idxBranchEq _ _ _
        | goto _ =>
          dsimp only [BSSInstr.exec] at hrun
          have hKeep (pc' : ℕ) (idx' : Fin M.numIdx → ℕ)
              (hrun' : M.runFrom fuel { st with pc := pc', idx := idx' } = .halted y) :=
            M.unrollFrom_sound x fuel { st with pc := pc', idx := idx' } vals symWork symTape
              hW hT y hrun'
          exact hKeep _ _ hrun
        | halt out =>
          dsimp only [BSSInstr.exec] at hrun
          cases hrun
          simp only [AlgTree.evalArgFrom_leaf, hW out]

/-- **Exact simulation of `BSSMachine` by `AlgTree`:** whenever `M : BSSMachine K β` halts on input
`x : Fin n → K` within `fuel` steps returning `y`, its unrolled tree `M.unroll n fuel` (of depth
`≤ fuel`) evaluates to `some y`. -/
theorem BSSMachine.evalArg_unroll_of_halted {K : Type u} [Field K] {β : Type} [BranchSem β K]
    (M : BSSMachine K β) {n fuel : ℕ} {x : Fin n → K} {y : K} (h : M.run fuel x = .halted y) :
    (M.unroll n fuel).evalArg x = some y :=
  M.unrollFrom_sound x fuel (M.initState x) Fin.elim0 (fun _ => .const 0)
    (fun k => if hk : k < n then .input ⟨k, hk⟩ else .const 0)
    (fun _ => rfl)
    (fun k => by dsimp only [BSSMachine.initState]; split_ifs <;> rfl)
    y h

/-! ### Substituting fixed advice coordinates into unrolled `AlgTree`s -/

/-- Substitute a fixed advice suffix `a : Fin m → K` as constants for the rightmost `m` inputs of
a scoped `AlgArg`. -/
private def AlgArg.fixRight {K : Type u} {n m k : ℕ} (a : Fin m → K) :
    AlgArg K (Fin (n + m)) k → AlgArg K (Fin n) k
  | .input i => Fin.addCases AlgArg.input (fun j => .const (a j)) i
  | .const c => .const c
  | .val j => .val j

private theorem AlgArg.eval_fixRight {K : Type u} {n m k : ℕ} (x : Fin n → K) (a : Fin m → K)
    (vals : Fin k → K) :
    ∀ u : AlgArg K (Fin (n + m)) k, (u.fixRight a).eval x vals = u.eval (Fin.append x a) vals
  | .input i => by
    refine Fin.addCases (fun p => ?_) (fun q => ?_) i
    · dsimp only [AlgArg.fixRight]
      simp only [Fin.addCases_left, AlgArg.eval_input, Fin.append_left]
    · dsimp only [AlgArg.fixRight]
      simp only [Fin.addCases_right, AlgArg.eval_const, AlgArg.eval_input, Fin.append_right]
  | .const _ => rfl
  | .val _ => rfl

/-- Substitute a fixed advice suffix `a : Fin m → K` as constants throughout an `AlgTree` and
replace every leaf `out` with the continuation subtree `f out`. -/
private def AlgTree.fixRightBind {K : Type u} {n m : ℕ} {α α' : ℕ → Type*} {β : Type}
    (a : Fin m → K) (f : ∀ {k}, α k → AlgTree K (Fin n) α' β k) :
    {k : ℕ} → AlgTree K (Fin (n + m)) α β k → AlgTree K (Fin n) α' β k
  | _, .leaf out => f out
  | _, .comp op u v next => .comp op (u.fixRight a) (v.fixRight a) (next.fixRightBind a f)
  | _, .branch kind v yes no =>
      .branch kind (v.fixRight a) (yes.fixRightBind a f) (no.fixRightBind a f)

private theorem AlgTree.depth_fixRightBind_le {K : Type u} {n m c : ℕ} {α α' : ℕ → Type*}
    {β : Type} (a : Fin m → K) (f : ∀ {k}, α k → AlgTree K (Fin n) α' β k)
    (hf : ∀ {k} (out : α k), (f out).depth ≤ c) :
    ∀ {k : ℕ} (T : AlgTree K (Fin (n + m)) α β k), (T.fixRightBind a f).depth ≤ T.depth + c
  | _, .leaf out => by
    dsimp only [AlgTree.fixRightBind]
    simpa only [AlgTree.depth_leaf, zero_add] using hf out
  | _, .comp _ _ _ next => by
    dsimp only [AlgTree.fixRightBind]
    simp only [AlgTree.depth_comp]
    have ih := next.depth_fixRightBind_le a f hf
    omega
  | _, .branch _ _ yes no => by
    dsimp only [AlgTree.fixRightBind]
    simp only [AlgTree.depth_branch]
    have ihy := yes.depth_fixRightBind_le a f hf
    have ihn := no.depth_fixRightBind_le a f hf
    omega

private theorem AlgTree.runFrom_fixRightBind {K : Type u} [Field K] {n m : ℕ} {α α' : ℕ → Type*}
    {β : Type} [BranchSem β K] (x : Fin n → K) (a : Fin m → K)
    (f : ∀ {k}, α k → AlgTree K (Fin n) α' β k) :
    ∀ {k : ℕ} (T : AlgTree K (Fin (n + m)) α β k) (vals : Fin k → K),
      (T.fixRightBind a f).runFrom x vals =
        (T.runFrom (Fin.append x a) vals).bind fun r => (f r.out).runFrom x r.vals
  | _, .leaf out, vals => by
    dsimp only [AlgTree.fixRightBind]
    simp only [AlgTree.runFrom_leaf, Option.bind_some]
  | _, .comp op u v next, vals => by
    dsimp only [AlgTree.fixRightBind]
    cases op with
    | add =>
      simp only [AlgTree.runFrom_comp_add, AlgArg.eval_fixRight, next.runFrom_fixRightBind x a f]
    | sub =>
      simp only [AlgTree.runFrom_comp_sub, AlgArg.eval_fixRight, next.runFrom_fixRightBind x a f]
    | mul =>
      simp only [AlgTree.runFrom_comp_mul, AlgArg.eval_fixRight, next.runFrom_fixRightBind x a f]
    | div =>
      classical
      simp only [AlgTree.runFrom_comp_div, AlgArg.eval_fixRight]
      split_ifs
      · rfl
      · exact next.runFrom_fixRightBind x a f _
  | _, .branch kind v yes no, vals => by
    classical
    dsimp only [AlgTree.fixRightBind]
    simp only [AlgTree.runFrom_branch, AlgArg.eval_fixRight]
    split_ifs
    · exact yes.runFrom_fixRightBind x a f vals
    · exact no.runFrom_fixRightBind x a f vals

private theorem AlgTree.evalArg_fixRight {K : Type u} [Field K] {n m : ℕ} {β : Type}
    [BranchSem β K] (T : AlgTree K (Fin (n + m)) (AlgArg K (Fin (n + m))) β 0)
    (x : Fin n → K) (a : Fin m → K) :
    (T.fixRightBind a (fun out => .leaf (out.fixRight a))).evalArg x =
      T.evalArg (Fin.append x a) := by
  simp only [AlgTree.evalArg, AlgTree.evalArgFrom,
    T.runFrom_fixRightBind x a (fun out => .leaf (out.fixRight a)) Fin.elim0]
  cases T.runFrom (Fin.append x a) Fin.elim0 with
  | none => rfl
  | some r =>
    simp only [Option.bind_some, AlgTree.runFrom_leaf, Option.map_some, AlgArg.eval_fixRight]

/-! ### BSS complexity classes (`P_BSS_poly`, `FP_BSS`, `SumFP_BSS`, `/poly`, and tree classes) -/

/-- Nonuniform polynomial-time Blum–Shub–Smale decision class `P_K/poly` (polynomial-advice
extension of the uniform BSS model [BlumShubSmale1989]; [Burgisser2000]): language families of
polynomially bounded input dimension decided by a single uniform `BSSMachine K β` supplied with
polynomial-length advice `a m : Fin (adv m) → K` appended to the input tape (so `idx 0` starts at
`L.inputDim n + adv (L.inputDim n)`), halting within `T (L.inputDim n)` steps with `1` on
`L.mem n` and `0` outside `L.mem n` (defaulting to `β = EqBranch` for `P_K/poly`, or
`β = PosBranch` for `P_R^≤/poly`). -/
@[expose, nolint defsWithUnderscore] def P_BSS_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (AlgLanguage K) :=
  {L | PolynomiallyBounded L.inputDim ∧
    ∃ (M : BSSMachine K β) (adv T : ℕ → ℕ) (a : ∀ m, Fin (adv m) → K),
      PolynomiallyBounded adv ∧ PolynomiallyBounded T ∧
      ∀ n (x : Fin (L.inputDim n) → K),
        (x ∈ L.mem n →
          M.run (T (L.inputDim n)) (Fin.append x (a (L.inputDim n))) = .halted 1) ∧
        (x ∉ L.mem n →
          M.run (T (L.inputDim n)) (Fin.append x (a (L.inputDim n))) = .halted 0)}

/-- A family of scalar functions over a field `K`: at size parameter `n`, a function
`(Fin (dim n) → K) → K`. -/
structure FieldFuncFamily (K : Type u) : Type u where
  /-- Input dimension at size parameter `n`. -/
  dim : ℕ → ℕ
  /-- Function evaluated at size parameter `n`. -/
  eval (n : ℕ) : (Fin (dim n) → K) → K

/-- The index selects an input dimension. Two indices with the same dimension must specify
the same function whenever a family is compared to a machine that reads only the input vector. -/
@[expose] def FieldFuncFamily.DimensionExtensional {K : Type u} (f : FieldFuncFamily K) : Prop :=
  ∃ g : (m : ℕ) → (Fin m → K) → K, ∀ n x, f.eval n x = g (f.dim n) x

private def outputOrZero {K : Type u} [Zero K] : BSSOutcome K → K
  | .halted v => v
  | _ => 0

/-- Convert a Boolean witness vector `e : Fin w → Bool` into `{0, 1}`-valued field entries. -/
@[expose] def boolToField {K : Type u} [Zero K] [One K] {w : ℕ} (e : Fin w → Bool) : Fin w → K :=
  fun i => if e i then 1 else 0

/-- Uniform polynomial-time Blum–Shub–Smale function class `FP_K` ([BlumShubSmale1989;
Burgisser2000]): families of polynomially bounded input dimension computed by a single uniform
`BSSMachine K β` within time `T (f.dim n)` polynomially bounded in the input dimension `f.dim n`
(defaulting to `β = EqBranch` for `FP_K`, or `β = PosBranch` for ordered `FP_R^≤`). -/
@[expose, nolint defsWithUnderscore] def FP_BSS (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧
    ∃ (M : BSSMachine K β) (T : ℕ → ℕ), PolynomiallyBounded T ∧
      ∀ n (x : Fin (f.dim n) → K), M.run (T (f.dim n)) x = .halted (f.eval n x)}

/-- Nonuniform polynomial-time Blum–Shub–Smale function class `FP_K/poly` (polynomial-advice
extension of the uniform BSS model [BlumShubSmale1989]; [Burgisser2000]): families of polynomially
bounded input dimension computed by a single uniform `BSSMachine K β` supplied with
polynomial-length advice `a m : Fin (adv m) → K` appended to the input tape (so `idx 0` starts at
`f.dim n + adv (f.dim n)`), halting within time `T (f.dim n)` polynomially bounded in the input
dimension `f.dim n` (defaulting to `β = EqBranch` for `FP_K/poly`, or `β = PosBranch` for ordered
`FP_R^≤/poly`). -/
@[expose, nolint defsWithUnderscore] def FP_BSS_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧
    ∃ (M : BSSMachine K β) (adv T : ℕ → ℕ) (a : ∀ m, Fin (adv m) → K),
      PolynomiallyBounded adv ∧ PolynomiallyBounded T ∧
      ∀ n (x : Fin (f.dim n) → K),
        M.run (T (f.dim n)) (Fin.append x (a (f.dim n))) = .halted (f.eval n x)}

/-- Index-parameterized polynomial-depth algebraic computation tree function class
`FP_ADT_poly`: dimension-extensional families of polynomially bounded input dimension.
The tree depth bound is polynomial in the family index `n`, while `FP_BSS` bounds time in
`f.dim n`. Each tree has depth
`T.depth ≤ d n` (allowing up to `2 ^ (d n)` leaves and `2 ^ (d n + 1) - 1` total nodes, with no
polynomial bound on tree size or restriction on hardcoded field constants). -/
@[expose, nolint defsWithUnderscore] def FP_ADT_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧ f.DimensionExtensional ∧
    ∃ d : ℕ → ℕ, PolynomiallyBounded d ∧
      ∀ n, ∃ T : AlgTree K (Fin (f.dim n)) (AlgArg K (Fin (f.dim n))) β 0,
        T.depth ≤ d n ∧ ∀ x, T.evalArg x = some (f.eval n x)}

/-- Bürgisser's uniform Boolean-sum counting class `∑·FP_K` ([Burgisser2000, Chapters 2 & 8]):
families of the form `f n x = ∑_{e ∈ {0, 1}^{w.eval (f.dim n)}} M(x, e)` where `w : Polynomial ℕ`
fixes a polynomial witness length in the input dimension `f.dim n` and `M` is a uniform
`BSSMachine K β` halting within time `T (f.dim n)` polynomially bounded in `f.dim n`. (Note: this
is Bürgisser's exponential Boolean-sum analogue of `#P`, distinct from Meer's discrete
root-counting `#P_K` [Meer2000].) -/
@[expose, nolint defsWithUnderscore] def SumFP_BSS (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧
    ∃ (w : Polynomial ℕ) (M : BSSMachine K β) (T : ℕ → ℕ),
      PolynomiallyBounded T ∧
      ∀ n (x : Fin (f.dim n) → K),
        ∃ v : (Fin (w.eval (f.dim n)) → Bool) → K,
          (∀ e, M.run (T (f.dim n)) (Fin.append x (boolToField e)) = .halted (v e)) ∧
          f.eval n x = ∑ e : Fin (w.eval (f.dim n)) → Bool, v e}

/-- Nonuniform Boolean-sum counting class `∑·FP_K/poly` ([Burgisser2000], extending the uniform
BSS model [BlumShubSmale1989]): families of the form
`f n x = ∑_{e ∈ {0, 1}^{w.eval (f.dim n)}} M(x, e, a (f.dim n))` where `w : Polynomial ℕ` fixes a
polynomial witness length in the input dimension `f.dim n`, `M` is a uniform `BSSMachine K β`
supplied with polynomial-length advice `a m : Fin (adv m) → K` appended to the input tape (so
`idx 0` starts at `f.dim n + w.eval (f.dim n) + adv (f.dim n)`), halting within time
`T (f.dim n)` polynomially bounded in `f.dim n` (defaulting to `β = EqBranch` for `∑·FP_K/poly`,
or `β = PosBranch` for ordered `∑·FP_R^≤/poly`). -/
@[expose, nolint defsWithUnderscore] def SumFP_BSS_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧
    ∃ (w : Polynomial ℕ) (M : BSSMachine K β) (adv T : ℕ → ℕ) (a : ∀ m, Fin (adv m) → K),
      PolynomiallyBounded adv ∧ PolynomiallyBounded T ∧
      ∀ n (x : Fin (f.dim n) → K),
        ∃ v : (Fin (w.eval (f.dim n)) → Bool) → K,
          (∀ e, M.run (T (f.dim n))
              (Fin.append (Fin.append x (boolToField e)) (a (f.dim n))) = .halted (v e)) ∧
          f.eval n x = ∑ e : Fin (w.eval (f.dim n)) → Bool, v e}

/-- Index-parameterized polynomial-depth algebraic tree Boolean-sum class `SumFP_ADT_poly`:
dimension-extensional families of the form `f n x = ∑_{e ∈ {0, 1}^{w n}} T_n(x, e)`.
Witness length and depth are polynomial in the family index `n`, with
`T_n.depth ≤ d n` (allowing up to `2 ^ (d n)` leaves and `2 ^ (d n + 1) - 1` total nodes, with no
polynomial bound on tree size or restriction on hardcoded field constants). -/
@[expose, nolint defsWithUnderscore] def SumFP_ADT_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (FieldFuncFamily K) :=
  {f | PolynomiallyBounded f.dim ∧ f.DimensionExtensional ∧
    ∃ (w d : ℕ → ℕ), PolynomiallyBounded w ∧ PolynomiallyBounded d ∧
      ∀ n, ∃ T : AlgTree K (Fin (f.dim n + w n)) (AlgArg K (Fin (f.dim n + w n))) β 0,
        T.depth ≤ d n ∧
        ∀ x : Fin (f.dim n) → K,
          ∃ v : (Fin (w n) → Bool) → K,
            (∀ e, T.evalArg (Fin.append x (boolToField e)) = some (v e)) ∧
            f.eval n x = ∑ e : Fin (w n) → Bool, v e}

/-- Transport a Boolean-sum `BSSMachine` witness across an equality of witness widths. -/
theorem sumFP_witness_of_eq {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {M : BSSMachine K β} {fuel d k k' : ℕ} (hk : k = k') {x : Fin d → K} {y : K}
    (h : ∃ v : (Fin k' → Bool) → K,
      (∀ e, M.run fuel (Fin.append x (boolToField e)) = .halted (v e)) ∧
      y = ∑ e : Fin k' → Bool, v e) :
    ∃ v : (Fin k → Bool) → K,
      (∀ e, M.run fuel (Fin.append x (boolToField e)) = .halted (v e)) ∧
      y = ∑ e : Fin k → Bool, v e :=
  hk ▸ h

/-- Every family in `FP_BSS_poly K β` is computed at each index `n` by an algebraic computation
tree of depth polynomially bounded in `f.dim n`, obtained by unrolling the advice-assisted
`BSSMachine` and substituting the advice vector as constants. -/
theorem FP_BSS_poly.exists_algTree {K : Type u} [Field K] {β : Type} [BranchSem β K]
    {f : FieldFuncFamily K} (hf : f ∈ FP_BSS_poly K β) :
    ∃ d : ℕ → ℕ, PolynomiallyBounded d ∧
      ∀ n, ∃ T : AlgTree K (Fin (f.dim n)) (AlgArg K (Fin (f.dim n))) β 0,
        T.depth ≤ d (f.dim n) ∧ ∀ x, T.evalArg x = some (f.eval n x) := by
  rcases hf with ⟨_, M, adv, T, a, _, hT, hrun⟩
  refine ⟨T, hT, fun n => ?_⟩
  let tree := (M.unroll (f.dim n + adv (f.dim n)) (T (f.dim n))).fixRightBind
    (a (f.dim n)) (fun out => .leaf (out.fixRight (a (f.dim n))))
  refine ⟨tree, ?_, fun x => ?_⟩
  · exact (AlgTree.depth_fixRightBind_le _ _ (fun _ => le_rfl) _).trans
      (by simpa only [add_zero] using M.depth_unroll_le _ _)
  · rw [AlgTree.evalArg_fixRight]
    exact M.evalArg_unroll_of_halted (hrun n x)

/-- Every language in `P_BSS_poly K β` lies in `ADT_poly K β`: unrolling the advice-assisted
`BSSMachine`, substituting the advice suffix as constants, and dividing `1` by each leaf's
`{0, 1}` output before `.leaf true` yields an `AlgTree` of depth `≤ T (L.inputDim n) + 1` that
evaluates to `some true` on `L.mem n` and aborts (`none`) outside `L.mem n`, for any branch
alphabet `β` (including branchless `β = Empty`). -/
theorem P_BSS_poly_subset_ADT_poly (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    P_BSS_poly K β ⊆ ADT_poly K β := by
  classical
  rintro L ⟨hdim, M, adv, T, a, _, hT, hdec⟩
  refine ⟨hdim, fun n => T (L.inputDim n) + 1,
    (hT.comp hdim).add (PolynomiallyBounded.const 1), fun n => ?_⟩
  let leafDec : ∀ {k}, AlgArg K (Fin (L.inputDim n + adv (L.inputDim n))) k →
      AlgTree K (Fin (L.inputDim n)) (fun _ => Bool) β k :=
    fun out => .comp .div (.const 1) (out.fixRight (a (L.inputDim n))) (.leaf true)
  let tree := (M.unroll (L.inputDim n + adv (L.inputDim n)) (T (L.inputDim n))).fixRightBind
    (a (L.inputDim n)) leafDec
  refine ⟨tree, ?_, fun x => ?_⟩
  · exact (AlgTree.depth_fixRightBind_le _ _ (fun _ => le_rfl) _).trans
      (Nat.add_le_add_right (M.depth_unroll_le _ _) 1)
  · have heval (y : K)
        (hy : M.run (T (L.inputDim n)) (Fin.append x (a (L.inputDim n))) = .halted y) :
        tree.eval x = if y = 0 then none else some true := by
      have hun := M.evalArg_unroll_of_halted hy
      simp only [AlgTree.evalArg, AlgTree.evalArgFrom, Option.map_eq_some_iff] at hun
      obtain ⟨r, hrun, hrval⟩ := hun
      simp only [AlgTree.eval, AlgTree.evalFrom, tree,
        AlgTree.runFrom_fixRightBind, hrun, Option.bind_some, leafDec, AlgTree.runFrom_comp_div,
        AlgArg.eval_fixRight, hrval]
      split_ifs
      · rfl
      · simp only [AlgTree.runFrom_leaf, Option.map_some]
    by_cases hx : x ∈ L.mem n
    · rw [AlgTree.Accepts, heval 1 ((hdec n x).1 hx), ite_eq_right one_ne_zero]
      exact iff_of_true rfl hx
    · rw [AlgTree.Accepts, heval 0 ((hdec n x).2 hx), ite_eq_left rfl]
      exact iff_of_false (fun h => nomatch h) hx

/-- Every uniform polynomial-time BSS function family lies in `FP_BSS_poly`. -/
theorem FP_BSS_subset_FP_BSS_poly (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    FP_BSS K β ⊆ FP_BSS_poly K β := by
  rintro f ⟨hdim, M, T, hT, hrun⟩
  exact ⟨hdim, M, fun _ => 0, T, fun _ => Fin.elim0, PolynomiallyBounded.const 0, hT,
    fun n x => by
      simpa only [Fin.append_right_nil x Fin.elim0 rfl, Fin.cast_refl, Function.comp_id] using
        hrun n x⟩

/-- Every nonuniform polynomial-time BSS function family lies in `FP_ADT_poly`. -/
theorem FP_BSS_poly_subset_FP_ADT_poly (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    FP_BSS_poly K β ⊆ FP_ADT_poly K β := by
  intro f hf
  obtain ⟨d, hd, htrees⟩ := FP_BSS_poly.exists_algTree hf
  rcases hf with ⟨hdim, M, adv, T, a, _, _, hrun⟩
  have hext : f.DimensionExtensional := by
    refine ⟨fun m x => outputOrZero (M.run (T m) (Fin.append x (a m))), fun n x => ?_⟩
    simp only [hrun, outputOrZero]
  exact ⟨hdim, hext, fun n => d (f.dim n), hd.comp hdim, htrees⟩

/-- Every uniform polynomial-time BSS function family lies in `FP_ADT_poly`. -/
theorem FP_BSS_subset_FP_ADT_poly (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    FP_BSS K β ⊆ FP_ADT_poly K β :=
  (FP_BSS_subset_FP_BSS_poly K).trans (FP_BSS_poly_subset_FP_ADT_poly K)

/-- Every uniform polynomial-time BSS function family lies in `SumFP_BSS`. -/
theorem FP_BSS_subset_SumFP_BSS (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    FP_BSS K β ⊆ SumFP_BSS K β := by
  rintro f ⟨hdim, M, T, hT, hrun⟩
  refine ⟨hdim, 0, M, T, hT, fun n x => sumFP_witness_of_eq Polynomial.eval_zero ?_⟩
  exact ⟨fun _ => f.eval n x,
    fun e => by simpa [Fin.append_right_nil x (boolToField e) rfl] using hrun n x, by simp⟩

/-- Every nonuniform polynomial-time BSS function family lies in `SumFP_BSS_poly`. -/
theorem FP_BSS_poly_subset_SumFP_BSS_poly (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    FP_BSS_poly K β ⊆ SumFP_BSS_poly K β := by
  rintro f ⟨hdim, M, adv, T, a, hadv, hT, hrun⟩
  refine ⟨hdim, 0, M, adv, T, a, hadv, hT, fun n x => ?_⟩
  rw [Polynomial.eval_zero]
  exact ⟨fun _ => f.eval n x, fun e => by
    simpa only [Fin.append_right_nil x (boolToField e) rfl, Fin.cast_refl, Function.comp_id] using
      hrun n x, by simp⟩

/-- Every polynomial-depth algebraic tree function family lies in `SumFP_ADT_poly`. -/
theorem FP_ADT_poly_subset_SumFP_ADT_poly (K : Type u) [Field K] {β : Type}
    [BranchSem β K] : FP_ADT_poly K β ⊆ SumFP_ADT_poly K β := by
  rintro f ⟨hdim, hext, d, hd, htrees⟩
  refine ⟨hdim, hext, fun _ => 0, d, PolynomiallyBounded.const 0, hd, fun n => ?_⟩
  obtain ⟨T, hTd, hTev⟩ := htrees n
  exact ⟨T, hTd, fun x => ⟨fun _ => f.eval n x,
    fun e => by simpa [Fin.append_right_nil x (boolToField e) rfl] using hTev x, by simp⟩⟩

/-- Every `SumFP_BSS` family lies in `SumFP_BSS_poly`. -/
theorem SumFP_BSS_subset_SumFP_BSS_poly (K : Type u) [Field K] {β : Type} [BranchSem β K] :
    SumFP_BSS K β ⊆ SumFP_BSS_poly K β := by
  rintro f ⟨hdim, w, M, T, hT, hsum⟩
  refine ⟨hdim, w, M, fun _ => 0, T, fun _ => Fin.elim0, PolynomiallyBounded.const 0, hT,
    fun n x => ?_⟩
  obtain ⟨v, hv, hfeq⟩ := hsum n x
  exact ⟨v, fun e => by
    simpa only [Fin.append_right_nil _ Fin.elim0 rfl, Fin.cast_refl, Function.comp_id] using hv e,
    hfeq⟩

/-- Every `SumFP_BSS_poly` family lies in `SumFP_ADT_poly`. -/
theorem SumFP_BSS_poly_subset_SumFP_ADT_poly (K : Type u) [Field K] {β : Type}
    [BranchSem β K] : SumFP_BSS_poly K β ⊆ SumFP_ADT_poly K β := by
  rintro f ⟨hdim, w, M, adv, T, a, _, hT, hsum⟩
  have hext : f.DimensionExtensional := by
    refine ⟨fun m x => ∑ e : Fin (w.eval m) → Bool,
      outputOrZero (M.run (T m) (Fin.append (Fin.append x (boolToField e)) (a m))), fun n x => ?_⟩
    obtain ⟨v, hv, heq⟩ := hsum n x
    rw [heq]
    exact Finset.sum_congr rfl fun e _ => by simp only [hv, outputOrZero]
  refine ⟨hdim, hext, fun n => w.eval (f.dim n), fun n => T (f.dim n),
    (PolynomiallyBounded.polynomial_eval w).comp hdim, hT.comp hdim, fun n => ?_⟩
  let tree := (M.unroll (f.dim n + w.eval (f.dim n) + adv (f.dim n)) (T (f.dim n))).fixRightBind
    (a (f.dim n)) (fun out => .leaf (out.fixRight (a (f.dim n))))
  refine ⟨tree,
    (AlgTree.depth_fixRightBind_le _ _ (fun _ => le_rfl) _).trans
      (by simpa only [add_zero] using M.depth_unroll_le _ _), fun x => ?_⟩
  obtain ⟨v, hv, hfeq⟩ := hsum n x
  exact ⟨v, fun e => by
    rw [AlgTree.evalArg_fixRight]
    exact M.evalArg_unroll_of_halted (hv e), hfeq⟩

/-- Every `SumFP_BSS` family lies in `SumFP_ADT_poly`. -/
theorem SumFP_BSS_subset_SumFP_ADT_poly (K : Type u) [Field K] {β : Type}
    [BranchSem β K] : SumFP_BSS K β ⊆ SumFP_ADT_poly K β :=
  (SumFP_BSS_subset_SumFP_BSS_poly K).trans (SumFP_BSS_poly_subset_SumFP_ADT_poly K)

end Cslib.BSS
