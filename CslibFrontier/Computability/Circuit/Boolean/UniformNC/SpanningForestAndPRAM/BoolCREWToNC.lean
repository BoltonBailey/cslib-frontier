/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Circuit.Boolean.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.FinCases

/-!
# Static-Addressing 1-Bit Boolean `CREW`-to-`LogspaceUniformNC (k + 1)` Compilation

Write-resolution OR-tree depth-expansion compilation (after [StockmeyerVishkin1984] and
[Vollmer1999], Chapter 4) of `L`-uniform polynomial-processor static-addressing 1-bit Boolean
`CREW` schedule families (`CREWIndex`, `UniformBoolCREWFamily`) with runtime conditional writes
(`DisjointWrites`) and `O((log₂ n)^k)` stages into `LogspaceUniformNC (k + 1)` fan-in-2 De Morgan
circuits (`mem_LUniformNC_succ_of_uniformBoolCREWFamily`).
-/

public section

namespace Cslib.Circuits.Boolean.ParallelMSF

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

/-- Schedule index `(inputLen, stage, proc)` addressing processor `proc` at synchronous stage
`stage` on input length `inputLen` of a `UniformBoolCREWFamily`. -/
structure CREWIndex where
  /-- Input bitstring length `n`. -/
  inputLen : ℕ
  /-- Zero-based synchronous stage index `t`. -/
  stage : ℕ
  /-- Zero-based processor index `p`. -/
  proc : ℕ
deriving DecidableEq

/-- Binary encoding of `CREWIndex` as framed `inputLen`, framed `stage`, and `proc`. -/
enc_structure encCREWIndex : CREWIndex where
  inputLen : encNat,
  stage : encNat,
  proc : encNat

/-- `L`-uniform polynomial-processor static-addressing 1-bit Boolean `CREW` schedule family with
`O((log₂ n)^k)` stages and runtime conditional writes. Memory cells hold 1 bit and all four
addresses `(condCell, writeCell, arg1, arg2)` are statically fixed functions of `(n, t, p)` (no
indirect read/write, multi-bit word arithmetic, or local processor state). Each processor
`p < numProcs n` in stage `t < numStages n` evaluates a De Morgan gate `valOp` on memory cells
`(arg1, arg2)`, fires iff `active` holds and `mem[condCell] = true`, and writes to `writeCell`
under pairwise `DisjointWrites`. -/
structure UniformBoolCREWFamily (k : ℕ) where
  /-- Number of shared 1-bit memory cells for input length `n` (at least `max n 1`). -/
  memCells : ℕ → ℕ
  /-- Initial value of each non-input cell. With `true`, an unwritten scratch cell
  supplies a permanent guard for unconditional writes, even on the all-zero input. -/
  scratchInit : Bool := false
  /-- Number of processors for input length `n` (at least `1`). -/
  numProcs : ℕ → ℕ
  /-- Number of synchronous stages for input length `n`. -/
  numStages : ℕ → ℕ
  /-- Output memory cell read after `numStages n` stages. -/
  outCell : ℕ → ℕ
  /-- Static processor activation flag at `(n, t, p)`. -/
  active : ℕ → ℕ → ℕ → Bool
  /-- Runtime guard memory cell checked by processor `p` in stage `t`. -/
  condCell : ℕ → ℕ → ℕ → ℕ
  /-- Target memory cell written by processor `p` in stage `t`. -/
  writeCell : ℕ → ℕ → ℕ → ℕ
  /-- Boolean gate evaluated by processor `p` in stage `t`. -/
  valOp : ℕ → ℕ → ℕ → Op
  /-- First input memory cell for `valOp`. -/
  arg1 : ℕ → ℕ → ℕ → ℕ
  /-- Second input memory cell for `valOp`. -/
  arg2 : ℕ → ℕ → ℕ → ℕ
  /-- Initial input fits in shared memory and memory is nonempty. -/
  memCells_ge : ∀ n, max n 1 ≤ memCells n
  /-- At least one processor exists. -/
  numProcs_pos : ∀ n, 1 ≤ numProcs n
  /-- Output cell lies within shared memory. -/
  outCell_lt : ∀ n, outCell n < memCells n
  /-- Guard, target, and operand cells lie within shared memory. -/
  cells_lt : ∀ n t p, t < numStages n → p < numProcs n →
    condCell n t p < memCells n ∧ writeCell n t p < memCells n ∧
      arg1 n t p < memCells n ∧ arg2 n t p < memCells n
  /-- Stage depth bound `numStages n ≤ c_T * (Nat.log 2 n + 1) ^ k`. -/
  stageConst : ℕ
  numStages_le : ∀ n, numStages n ≤ stageConst * (Nat.log 2 n + 1) ^ k
  /-- Polynomial shared-memory and processor bounds. -/
  poly_memCells : PolynomiallyBounded memCells
  poly_numProcs : PolynomiallyBounded numProcs
  /-- Linear-workspace (`L`-uniform) description of all geometry and per-processor schedules. -/
  inSpace_memCells : ComputableInSpaceWithOutput memCells encNat encNat (fun n => (encNat n).length)
  inSpace_numProcs : ComputableInSpaceWithOutput numProcs encNat encNat (fun n => (encNat n).length)
  inSpace_numStages :
    ComputableInSpaceWithOutput numStages encNat encNat (fun n => (encNat n).length)
  inSpace_outCell : ComputableInSpaceWithOutput outCell encNat encNat (fun n => (encNat n).length)
  inSpace_active : ComputableInSpaceWithOutput
    (fun s : CREWIndex => active s.inputLen s.stage s.proc)
    encCREWIndex encBool (fun s => (encCREWIndex s).length)
  inSpace_condCell : ComputableInSpaceWithOutput
    (fun s : CREWIndex => condCell s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_writeCell : ComputableInSpaceWithOutput
    (fun s : CREWIndex => writeCell s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_valOp : ComputableInSpaceWithOutput
    (fun s : CREWIndex => valOp s.inputLen s.stage s.proc)
    encCREWIndex encOp (fun s => (encCREWIndex s).length)
  inSpace_arg1 : ComputableInSpaceWithOutput
    (fun s : CREWIndex => arg1 s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_arg2 : ComputableInSpaceWithOutput
    (fun s : CREWIndex => arg2 s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)

/-- Evaluate a single De Morgan operation on two Boolean operand values. -/
@[expose] def evalBoolOp (op : Op) (b₁ b₂ : Bool) : Bool :=
  match op with
  | .const c => c
  | .not => !b₁
  | .and => b₁ && b₂
  | .or => b₁ || b₂

/-- Synchronous Boolean `CREW` memory state after `t` stages on input `x : BitString n`. -/
@[expose] def UniformBoolCREWFamily.evalMem {k : ℕ} (F : UniformBoolCREWFamily k)
    {n : ℕ} (x : BitString n) : ℕ → ℕ → Bool
  | 0, a => if h : a < n then x ⟨a, h⟩ else F.scratchInit
  | t + 1, a =>
    let prev := F.evalMem x t
    let writer? := (List.range (F.numProcs n)).find? fun p =>
      F.active n t p && prev (F.condCell n t p) && decide (F.writeCell n t p = a)
    match writer? with
    | some p => evalBoolOp (F.valOp n t p) (prev (F.arg1 n t p)) (prev (F.arg2 n t p))
    | none => prev a

/-- Pairwise write-conflict-free (`CREW`) predicate on all reachable runs of `F`: in every stage
`t < F.numStages n`, at most one firing processor targets any memory cell `a`. -/
@[expose] def UniformBoolCREWFamily.DisjointWrites {k : ℕ} (F : UniformBoolCREWFamily k) : Prop :=
  ∀ (n : ℕ) (x : BitString n) (t : ℕ), t < F.numStages n →
    ∀ p₁ p₂, p₁ < F.numProcs n → p₂ < F.numProcs n →
      F.active n t p₁ = true → F.evalMem x t (F.condCell n t p₁) = true →
      F.active n t p₂ = true → F.evalMem x t (F.condCell n t p₂) = true →
      F.writeCell n t p₁ = F.writeCell n t p₂ → p₁ = p₂

/-- Language decided by `F : UniformBoolCREWFamily k`. -/
@[expose] def UniformBoolCREWFamily.language {k : ℕ}
    (F : UniformBoolCREWFamily k) : Language Bool :=
  {w | F.evalMem (fun i : Fin w.length => w[i.val])
      (F.numStages w.length) (F.outCell w.length) = true}

section StockmeyerVishkin

open Cslib.Circuits.Circuit _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

private def svCell (M : ℕ) (hM : 0 < M) (c : ℕ) : Fin M :=
  if h : c < M then ⟨c, h⟩ else ⟨0, hM⟩

private theorem svCell_eq {M : ℕ} (hM : 0 < M) {c : ℕ} (hc : c < M) :
    svCell M hM c = ⟨c, hc⟩ := by
  simp [svCell, hc]

private theorem memCells_pos {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    0 < F.memCells n :=
  lt_of_lt_of_le Nat.zero_lt_one ((le_max_right n 1).trans (F.memCells_ge n))

private def svOpFormula {M : ℕ} (op : Op) (w₁ w₂ : Fin M) : Formula signature M :=
  match op with
  | .const b => Formula.const b
  | .not => Formula.not (.input w₁)
  | .and => Formula.and (.input w₁) (.input w₂)
  | .or => Formula.or (.input w₁) (.input w₂)

private theorem eval_svOpFormula {M : ℕ} (op : Op) (w₁ w₂ : Fin M) (x : BitString M) :
    (svOpFormula op w₁ w₂).eval interpretation x = evalBoolOp op (x w₁) (x w₂) := by
  cases op <;> rfl

private theorem size_svOpFormula {M : ℕ} (op : Op) (w₁ w₂ : Fin M) :
    (svOpFormula op w₁ w₂).size = 1 := by
  cases op <;> simp [svOpFormula]

@[local circuit_bound]
private theorem depth_svOpFormula_le {M : ℕ} (op : Op) (w₁ w₂ : Fin M) :
    (svOpFormula op w₁ w₂).depth ≤ 1 := by
  cases op <;> simp [svOpFormula]

private def svOrPair : Circuit signature (2 + 2) 2 :=
  (Formula.or (.input 0) (.input 2)).toCircuit.append
    (Formula.or (.input 1) (.input 3)).toCircuit

private theorem eval_svOrPair (u v : BitString 2) (j : Fin 2) :
    svOrPair.eval interpretation (Fin.append u v) j = (u j || v j) := by
  fin_cases j <;> simp [svOrPair, Fin.append, Fin.addCases]

@[local circuit_bound]
private theorem depth_svOrPair_le : svOrPair.depth ≤ 1 := by
  circuit_bound [svOrPair]

private theorem gateOutputs_svOrPair : svOrPair.GateOutputs :=
  GateOutputs.append (GateOutputs.formula_gate (σ := signature) Op.or _)
    (GateOutputs.formula_gate (σ := signature) Op.or _)

private def svFalsePair (M : ℕ) : Circuit signature M 2 :=
  (Formula.const false).toCircuit.append (Formula.const false).toCircuit

private theorem eval_svFalsePair (M : ℕ) (x : BitString M) (j : Fin 2) :
    (svFalsePair M).eval interpretation x j = false := by
  fin_cases j <;> simp [svFalsePair, Fin.append, Fin.addCases]

@[local circuit_bound]
private theorem depth_svFalsePair_le (M : ℕ) : (svFalsePair M).depth ≤ 1 := by
  circuit_bound [svFalsePair]

private theorem eval_balanced_svOrPair_eq_true {M P : ℕ}
    (cs : Fin P → Circuit signature M 2) (x : BitString M) (j : Fin 2) :
    (Circuit.balanced svOrPair (svFalsePair M) (List.ofFn cs)).eval interpretation x j = true ↔
      ∃ p : Fin P, (cs p).eval interpretation x j = true := by
  rw [Circuit.eval_balanced]
  simpa [List.mem_ofFn] using List.balancedFold_induction
    (op := fun u v => svOrPair.eval interpretation (Fin.append u v))
    (e := (svFalsePair M).eval interpretation x)
    (f := fun c : Circuit signature M 2 => c.eval interpretation x)
    (p := fun l v => v j = true ↔ ∃ c ∈ l, c.eval interpretation x j = true)
    (by simp [eval_svFalsePair]) (fun _ => by simp)
    (fun _ _ _ _ _ _ hu hv => by
      simp only [eval_svOrPair, Bool.or_eq_true, hu, hv, List.mem_append, or_and_right, exists_or])
    (List.ofFn cs)

private def svProcLeaf {k : ℕ} (F : UniformBoolCREWFamily k) (n t a p : ℕ) :
    Circuit signature (F.memCells n) 2 :=
  let hM := memCells_pos F n
  if F.active n t p && decide (F.writeCell n t p = a) then
    let c := svCell (F.memCells n) hM (F.condCell n t p)
    (Formula.input c).toCircuit.append
      (Formula.and (.input c)
        (svOpFormula (F.valOp n t p)
          (svCell (F.memCells n) hM (F.arg1 n t p))
          (svCell (F.memCells n) hM (F.arg2 n t p)))).toCircuit
  else
    svFalsePair (F.memCells n)

private theorem size_svProcLeaf {k : ℕ} (F : UniformBoolCREWFamily k) (n t a p : ℕ) :
    (svProcLeaf F n t a p).size = 2 := by
  dsimp only [svProcLeaf, svFalsePair]
  split_ifs <;> simp [size_svOpFormula]

@[local circuit_bound]
private theorem depth_svProcLeaf_le {k : ℕ} (F : UniformBoolCREWFamily k) (n t a p : ℕ) :
    (svProcLeaf F n t a p).depth ≤ 2 := by
  circuit_bound [svProcLeaf]

/-- Predicate that processor `p` fires and writes to cell `a` in stage `t` on input `x`. -/
private def svFires {k n : ℕ} (F : UniformBoolCREWFamily k) (x : BitString n)
    (t a p : ℕ) : Prop :=
  F.active n t p = true ∧ F.evalMem x t (F.condCell n t p) = true ∧ F.writeCell n t p = a

private theorem eval_svProcLeaf_eq_true {k n t a : ℕ} (F : UniformBoolCREWFamily k)
    (x : BitString n) (ht : t < F.numStages n) (p : Fin (F.numProcs n)) :
    let mem : BitString (F.memCells n) := fun i => F.evalMem x t i.val
    ((svProcLeaf F n t a p.val).eval interpretation mem 0 = true ↔ svFires F x t a p.val) ∧
    ((svProcLeaf F n t a p.val).eval interpretation mem 1 = true ↔
      svFires F x t a p.val ∧
        evalBoolOp (F.valOp n t p.val)
          (F.evalMem x t (F.arg1 n t p.val)) (F.evalMem x t (F.arg2 n t p.val)) = true) := by
  intro mem
  obtain ⟨hcCond, _, hcArg1, hcArg2⟩ := F.cells_lt n t p.val ht p.isLt
  have hM := memCells_pos F n
  dsimp only [svProcLeaf, svFires]
  by_cases hact : F.active n t p.val && decide (F.writeCell n t p.val = a)
  · simp only [hact, ↓reduceIte, Circuit.eval_append]
    obtain ⟨hactA, hactW⟩ : F.active n t p.val = true ∧ F.writeCell n t p.val = a := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hact
    refine ⟨?_, ?_⟩
    · change (Formula.input _).toCircuit.eval interpretation mem 0 = true ↔ _
      simp [svCell_eq hM hcCond, mem, hactA, hactW]
    · change (Formula.and _ _).toCircuit.eval interpretation mem 0 = true ↔ _
      simp [svCell_eq hM hcCond, svCell_eq hM hcArg1, svCell_eq hM hcArg2,
        eval_svOpFormula, mem, hactA, hactW]
  · simp only [hact, Bool.false_eq_true, ↓reduceIte, eval_svFalsePair, false_iff]
    have hno : ¬ (F.active n t p.val = true ∧ F.writeCell n t p.val = a) := fun h =>
      hact (by simp [h.1, h.2])
    exact ⟨fun ⟨h1, _, h2⟩ => hno ⟨h1, h2⟩, fun ⟨⟨h1, _, h2⟩, _⟩ => hno ⟨h1, h2⟩⟩

private def svMuxFormula : Formula signature (2 + 1) :=
  Formula.or (.input 1) (Formula.and (Formula.not (.input 0)) (.input 2))

private def svCellCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ)
    (a : Fin (F.memCells n)) : Circuit signature (F.memCells n) 1 :=
  svMuxFormula.toCircuit.comp
    ((Circuit.balanced svOrPair (svFalsePair (F.memCells n))
        (List.ofFn fun p : Fin (F.numProcs n) => svProcLeaf F n t a.val p.val)).append
      (Formula.input a).toCircuit)

private theorem size_svCellCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ)
    (a : Fin (F.memCells n)) :
    (svCellCircuit F n t a).size = 2 * F.numProcs n + 2 * (F.numProcs n - 1) + 3 := by
  have hne : (List.ofFn fun p : Fin (F.numProcs n) => svProcLeaf F n t a.val p.val) ≠ [] := by
    simp [Nat.ne_of_gt (F.numProcs_pos n)]
  simp only [svCellCircuit, svMuxFormula, svOrPair, Circuit.size_comp, Circuit.size_append,
    Circuit.size_balanced _ _ hne, List.map_ofFn, List.sum_ofFn, List.length_ofFn,
    size_svProcLeaf, Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Formula.size_toCircuit, Formula.size_or, Formula.size_and, Formula.size_not,
    Formula.size_input]
  ring

@[local circuit_bound]
private theorem depth_svCellCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ)
    (a : Fin (F.memCells n)) :
    (svCellCircuit F n t a).depth ≤ Nat.clog 2 (F.numProcs n) + 5 := by
  circuit_bound [svCellCircuit, svMuxFormula]

private theorem gateOutputs_svCellCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ)
    (a : Fin (F.memCells n)) : (svCellCircuit F n t a).GateOutputs :=
  GateOutputs.comp (GateOutputs.formula_gate (σ := signature) Op.or _)

private theorem eval_svCellCircuit {k n t : ℕ} (F : UniformBoolCREWFamily k)
    (hdisj : F.DisjointWrites) (x : BitString n) (ht : t < F.numStages n)
    (a : Fin (F.memCells n)) :
    (svCellCircuit F n t a).eval interpretation (fun i => F.evalMem x t i.val) 0 =
      F.evalMem x (t + 1) a.val := by
  let mem : BitString (F.memCells n) := fun i => F.evalMem x t i.val
  let tree := Circuit.balanced svOrPair (svFalsePair (F.memCells n))
    (List.ofFn fun p : Fin (F.numProcs n) => svProcLeaf F n t a.val p.val)
  have hany : tree.eval interpretation mem 0 = true ↔
      ∃ p : Fin (F.numProcs n), svFires F x t a.val p.val :=
    (eval_balanced_svOrPair_eq_true _ _ _).trans <|
      exists_congr fun p => (eval_svProcLeaf_eq_true F x ht p).1
  have hval : tree.eval interpretation mem 1 = true ↔
      ∃ p : Fin (F.numProcs n), svFires F x t a.val p.val ∧
        evalBoolOp (F.valOp n t p.val)
          (F.evalMem x t (F.arg1 n t p.val)) (F.evalMem x t (F.arg2 n t p.val)) = true :=
    (eval_balanced_svOrPair_eq_true _ _ _).trans <|
      exists_congr fun p => (eval_svProcLeaf_eq_true F x ht p).2
  have hev : (svCellCircuit F n t a).eval interpretation mem 0 =
      (tree.eval interpretation mem 1 ||
        (!(tree.eval interpretation mem 0) && F.evalMem x t a.val)) := by
    simp [svCellCircuit, svMuxFormula, tree, mem, Fin.append, Fin.addCases]
  rw [hev]
  dsimp only [UniformBoolCREWFamily.evalMem]
  cases hfind : (List.range (F.numProcs n)).find? fun p =>
      F.active n t p && F.evalMem x t (F.condCell n t p) && decide (F.writeCell n t p = a.val) with
  | some p =>
    have hp_mem : p < F.numProcs n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hp_cond := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
    obtain ⟨⟨hpa, hpc⟩, hpw⟩ := hp_cond
    have hany_t : tree.eval interpretation mem 0 = true := hany.mpr ⟨⟨p, hp_mem⟩, hpa, hpc, hpw⟩
    rw [hany_t, Bool.not_true, Bool.false_and, Bool.or_false, Bool.eq_iff_iff, hval]
    refine ⟨fun ⟨q, ⟨hqa, hqc, hqw⟩, hqv⟩ =>
      (hdisj n x t ht q.val p q.isLt hp_mem hqa hqc hpa hpc (hqw.trans hpw.symm)) ▸ hqv,
      fun h => ⟨⟨p, hp_mem⟩, ⟨hpa, hpc, hpw⟩, h⟩⟩
  | none =>
    have hno : ∀ p : Fin (F.numProcs n), ¬ svFires F x t a.val p.val := fun p ⟨h1, h2, h3⟩ => by
      have hne := List.find?_eq_none.mp hfind p.val (List.mem_range.mpr p.isLt)
      simp [h1, h2, h3] at hne
    have hfalse₁ : tree.eval interpretation mem 0 = false :=
      Bool.eq_false_iff.mpr fun h => (hany.mp h).elim hno
    have hfalse₂ : tree.eval interpretation mem 1 = false :=
      Bool.eq_false_iff.mpr fun h => (hval.mp h).elim fun p hp => hno p hp.1
    simp [hfalse₁, hfalse₂]

private def svStageCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ) :
    Circuit signature (F.memCells n) (F.memCells n) :=
  Circuit.pi fun a : Fin (F.memCells n) => svCellCircuit F n t a

private theorem size_svStageCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ) :
    (svStageCircuit F n t).size =
      F.memCells n * (2 * F.numProcs n + 2 * (F.numProcs n - 1) + 3) := by
  simp [svStageCircuit, Circuit.size_pi, size_svCellCircuit]

@[local circuit_bound]
private theorem depth_svStageCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ) :
    (svStageCircuit F n t).depth ≤ Nat.clog 2 (F.numProcs n) + 5 := by
  circuit_bound [svStageCircuit]

private theorem gateOutputs_svStageCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n t : ℕ) :
    (svStageCircuit F n t).GateOutputs :=
  GateOutputs.pi fun a => gateOutputs_svCellCircuit F n t a

private def svInitCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    Circuit signature n (F.memCells n) :=
  (Circuit.wiring signature fun a : Fin (F.memCells n) =>
      if h : a.val < n then Fin.castAdd 1 ⟨a.val, h⟩ else Fin.natAdd n 0).comp
    ((Circuit.id signature n).append (Formula.const F.scratchInit).toCircuit)

private theorem size_svInitCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    (svInitCircuit F n).size = 1 := by
  simp [svInitCircuit]

@[local circuit_bound]
private theorem depth_svInitCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    (svInitCircuit F n).depth ≤ 1 := by
  circuit_bound [svInitCircuit]

private theorem eval_svInitCircuit {k n : ℕ} (F : UniformBoolCREWFamily k) (x : BitString n) :
    (svInitCircuit F n).eval interpretation x =
      fun a : Fin (F.memCells n) => F.evalMem x 0 a.val := by
  funext a
  simp only [svInitCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply, UniformBoolCREWFamily.evalMem]
  split_ifs with h
  · simp [Fin.append, Fin.addCases, h]
  · simp

private def svCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) : Circuit signature n 1 :=
  (Circuit.wiring signature fun _ : Fin 1 => ⟨F.outCell n, F.outCell_lt n⟩).comp
    ((Circuit.stepChain (svStageCircuit F n) (F.numStages n)).comp (svInitCircuit F n))

private theorem eval_svCircuit_eq {k : ℕ} (F : UniformBoolCREWFamily k) (hdisj : F.DisjointWrites)
    {n : ℕ} (x : BitString n) :
    (svCircuit F n).eval interpretation x 0 = F.evalMem x (F.numStages n) (F.outCell n) := by
  have hchain : ∀ t ≤ F.numStages n,
      (Circuit.stepChain (svStageCircuit F n) t).eval interpretation
        ((svInitCircuit F n).eval interpretation x) = fun a => F.evalMem x t a.val := fun t => by
    induction t with
    | zero =>
      intro _
      rw [eval_stepChain_zero, eval_svInitCircuit]
    | succ t ih =>
      intro ht
      rw [eval_stepChain_succ, ih (by omega)]
      funext a
      simpa [svStageCircuit] using eval_svCellCircuit F hdisj x (by omega) a
  simp only [svCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
    hchain (F.numStages n) le_rfl]

private theorem depth_svCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) :
    ∃ C : ℕ, ∀ n : ℕ, (svCircuit F n).depth ≤ C * (Nat.log 2 n + 1) ^ (k + 1) := by
  obtain ⟨A, d, hP_poly⟩ := polynomiallyBounded_iff_le.mp F.poly_numProcs
  set Bp := Nat.size (A + 1) + d + 2
  refine ⟨(F.stageConst + 1) * (Bp + 5) + 1, fun n => ?_⟩
  have hdepth : (svCircuit F n).depth ≤ 1 + F.numStages n * (Nat.clog 2 (F.numProcs n) + 5) := by
    have hstep := depth_stepChain_le (svStageCircuit F n) (t := F.numStages n)
      (fun s _ => depth_svStageCircuit_le F n s)
    circuit_bound [svCircuit]
  set logN := Nat.log 2 n + 1
  have hlog_pos : 1 ≤ logN := Nat.succ_pos _
  have hclog_le : Nat.clog 2 (F.numProcs n) ≤ Bp * logN := by
    have hA : A < 2 ^ Nat.size (A + 1) := (Nat.lt_succ_self A).trans (Nat.lt_size_self _)
    have hsz : (F.numProcs n).size ≤ Nat.size (A + 1) + d * logN :=
      Nat.size_le.mpr <| (hP_poly n).trans_lt (by
        dsimp only [logN]
        nat_log)
    have hcl : Nat.clog 2 (F.numProcs n) ≤ (F.numProcs n).size :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_size_self _).le
    dsimp only [Bp]
    nlinarith
  have hmul : F.numStages n * (Nat.clog 2 (F.numProcs n) + 5) ≤
      (F.stageConst * (Bp + 5)) * logN ^ (k + 1) :=
    (Nat.mul_le_mul (F.numStages_le n)
      (by nlinarith : Nat.clog 2 (F.numProcs n) + 5 ≤ (Bp + 5) * logN)).trans_eq
      (by
        rw [pow_succ]
        ring)
  have h1_le : 1 ≤ logN ^ (k + 1) := Nat.one_le_pow (k + 1) logN hlog_pos
  nlinarith

private theorem lsc_svFalsePair {α : Type} {enc : α ↪ List Bool} {P : α → Prop} {m : α → ℕ}
    (hm : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length) :
    LinearSpaceCodeOn P (fun a _ => svFalsePair (m a)) enc encOp :=
  LinearSpaceCodeOn.append arity_le_two
    (LinearSpaceCodeOn.formula_const false hm) (LinearSpaceCodeOn.formula_const false hm)

private theorem linearSpaceCodeOn_svOpFormula {α : Type} {enc : α ↪ List Bool}
    {P : α → Prop} {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    {op : α → Op} (hop : ComputableInSpaceWithOutput op enc encOp fun a => (enc a).length)
    {w₁ w₂ : (a : α) → P a → Fin (n a)} {f₁ f₂ : α → ℕ}
    (hf₁ : ComputableInSpaceWithOutput f₁ enc encNat fun a => (enc a).length)
    (hf₂ : ComputableInSpaceWithOutput f₂ enc encNat fun a => (enc a).length)
    (heq₁ : ∀ a (h : P a), f₁ a = (w₁ a h).val)
    (heq₂ : ∀ a (h : P a), f₂ a = (w₂ a h).val) :
    LinearSpaceCodeOn P (fun a h => (svOpFormula (op a) (w₁ a h) (w₂ a h)).toCircuit)
      enc encOp := by
  have hEq (o : Op) : ComputableInSpaceWithOutput (fun a => decide (op a = o))
      enc encBool fun a => (enc a).length := by space
  have h1 {Q : α → Prop} (hQ : ∀ a, Q a → P a) :=
    LinearSpaceCodeOn.formula_input (σ := signature) (encOp := encOp)
      (fun a h => w₁ a (hQ a h)) hn f₁ hf₁ (fun a h => heq₁ a (hQ a h))
  have h2 {Q : α → Prop} (hQ : ∀ a, Q a → P a) :=
    LinearSpaceCodeOn.formula_input (σ := signature) (encOp := encOp)
      (fun a h => w₂ a (hQ a h)) hn f₂ hf₂ (fun a h => heq₂ a (hQ a h))
  refine (LinearSpaceCodeOn.dite (hEq (.const false)) (LinearSpaceCodeOn.formula_const false hn)
    (LinearSpaceCodeOn.dite (hEq (.const true)) (LinearSpaceCodeOn.formula_const true hn)
      (LinearSpaceCodeOn.dite (hEq .not)
        ((h1 fun _ h => And.left (And.left (And.left h))).formula_not)
        (LinearSpaceCodeOn.dite (hEq .and)
          ((h1 fun _ h => And.left (And.left (And.left (And.left h)))).formula_and
            (h2 fun _ h => And.left (And.left (And.left (And.left h)))))
          ((h1 fun _ h => And.left (And.left (And.left (And.left h)))).formula_or
            (h2 fun _ h => And.left (And.left (And.left (And.left h))))))))).of_code_eq
    fun a _ => ?_
  cases op a with
  | const c => cases c <;> rfl
  | not | and | or => rfl

private abbrev svLeafN : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun (((n, _), _), _) => n
private abbrev svLeafT : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun (((_, t), _), _) => t
private abbrev svLeafA : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun ((_, a), _) => a
private abbrev svCellN : (ℕ × ℕ) × ℕ → ℕ := fun ((n, _), _) => n
private abbrev svCellT : (ℕ × ℕ) × ℕ → ℕ := fun ((_, t), _) => t

private theorem linearSpaceCodeOn_svProcLeaf {k : ℕ} (F : UniformBoolCREWFamily k) :
    LinearSpaceCodeOn
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((True ∧ svLeafT q < F.numStages (svLeafN q)) ∧ svLeafA q < F.memCells (svLeafN q)) ∧
          q.2 < F.numProcs (svLeafN q))
      (fun q _ => svProcLeaf F (svLeafN q) (svLeafT q) (svLeafA q) q.2)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encOp := by
  let encQ := encProd (encProd (encProd encNat encNat) encNat) encNat
  let Pq : ((ℕ × ℕ) × ℕ) × ℕ → Prop := fun q =>
    ((True ∧ svLeafT q < F.numStages (svLeafN q)) ∧ svLeafA q < F.memCells (svLeafN q)) ∧
      q.2 < F.numProcs (svLeafN q)
  let svC (q : ((ℕ × ℕ) × ℕ) × ℕ) (c : ℕ) : Fin (F.memCells (svLeafN q)) :=
    svCell (F.memCells (svLeafN q)) (memCells_pos F (svLeafN q)) c
  have hM : ComputableInSpaceWithOutput (fun q => F.memCells (svLeafN q))
      encQ encNat fun q => (encQ q).length :=
    budget_comp_linear F.inSpace_memCells (by space)
  have hidx : ComputableInSpaceWithOutput (fun q => CREWIndex.mk (svLeafN q) (svLeafT q) q.2)
      encQ encCREWIndex fun q => (encQ q).length :=
    encCREWIndex_mk_budget (by space) (by space) (by space)
  have := budget_comp_linear F.inSpace_active hidx
  have := budget_comp_linear F.inSpace_writeCell hidx
  let cond : ((ℕ × ℕ) × ℕ) × ℕ → Bool := fun q =>
    F.active (svLeafN q) (svLeafT q) q.2 &&
      decide (F.writeCell (svLeafN q) (svLeafT q) q.2 = svLeafA q)
  have hcond_in : ComputableInSpaceWithOutput cond encQ encBool fun q => (encQ q).length := by
    space [cond]
  have hcell_lt : ∀ q, Pq q ∧ cond q = true →
      F.condCell (svLeafN q) (svLeafT q) q.2 < F.memCells (svLeafN q) ∧
      F.writeCell (svLeafN q) (svLeafT q) q.2 < F.memCells (svLeafN q) ∧
      F.arg1 (svLeafN q) (svLeafT q) q.2 < F.memCells (svLeafN q) ∧
      F.arg2 (svLeafN q) (svLeafT q) q.2 < F.memCells (svLeafN q) :=
    fun q ⟨⟨⟨⟨_, ht⟩, _⟩, hp⟩, _⟩ => F.cells_lt (svLeafN q) (svLeafT q) q.2 ht hp
  have hsc (q : ((ℕ × ℕ) × ℕ) × ℕ) {c : ℕ} (hc : c < F.memCells (svLeafN q)) :
      c = (svC q c).val := by
    simp only [svC, svCell_eq (memCells_pos F (svLeafN q)) hc]
  have hcin : LinearSpaceCodeOn (fun q => Pq q ∧ cond q = true)
      (fun q _ => (Formula.input (σ := signature)
        (svC q (F.condCell (svLeafN q) (svLeafT q) q.2))).toCircuit) encQ encOp :=
    LinearSpaceCodeOn.formula_input _ hM _ (budget_comp_linear F.inSpace_condCell hidx)
      fun q h => hsc q (hcell_lt q h).1
  have hop : LinearSpaceCodeOn (fun q => Pq q ∧ cond q = true)
      (fun q _ => (svOpFormula (F.valOp (svLeafN q) (svLeafT q) q.2)
        (svC q (F.arg1 (svLeafN q) (svLeafT q) q.2))
        (svC q (F.arg2 (svLeafN q) (svLeafT q) q.2))).toCircuit)
      encQ encOp :=
    linearSpaceCodeOn_svOpFormula hM (budget_comp_linear F.inSpace_valOp hidx)
      (budget_comp_linear F.inSpace_arg1 hidx) (budget_comp_linear F.inSpace_arg2 hidx)
      (fun q ⟨⟨⟨⟨_, ht⟩, _⟩, hp⟩, _⟩ => by
        obtain ⟨_, _, h1, _⟩ := F.cells_lt _ _ _ ht hp
        exact hsc q h1)
      (fun q ⟨⟨⟨⟨_, ht⟩, _⟩, hp⟩, _⟩ => by
        obtain ⟨_, _, _, h2⟩ := F.cells_lt _ _ _ ht hp
        exact hsc q h2)
  refine (LinearSpaceCodeOn.dite hcond_in
      (LinearSpaceCodeOn.append arity_le_two hcin (hcin.formula_and hop))
      (lsc_svFalsePair hM)).of_code_eq fun q _ => ?_
  dsimp only [svProcLeaf, cond]
  split_ifs <;> rfl

private theorem linearSpaceCodeOn_svCellCircuit {k : ℕ} (F : UniformBoolCREWFamily k) :
    LinearSpaceCodeOn
      (fun p : (ℕ × ℕ) × ℕ =>
        (True ∧ svCellT p < F.numStages (svCellN p)) ∧ p.2 < F.memCells (svCellN p))
      (fun p h => svCellCircuit F (svCellN p) (svCellT p) ⟨p.2, h.2⟩)
      (encProd (encProd encNat encNat) encNat) encOp := by
  let encP := encProd (encProd encNat encNat) encNat
  let Pp : (ℕ × ℕ) × ℕ → Prop := fun p =>
    (True ∧ svCellT p < F.numStages (svCellN p)) ∧ p.2 < F.memCells (svCellN p)
  have hM : ComputableInSpaceWithOutput (fun p => F.memCells (svCellN p))
      encP encNat fun p => (encP p).length :=
    budget_comp_linear F.inSpace_memCells (by space)
  have hP : ComputableInSpaceWithOutput (fun p => F.numProcs (svCellN p))
      encP encNat fun p => (encP p).length :=
    budget_comp_linear F.inSpace_numProcs (by space)
  have hIn (m : ℕ) (i : Fin m) : LinearSpaceCodeOn Pp
      (fun _ _ => (Formula.input (σ := signature) i).toCircuit) encP encOp :=
    LinearSpaceCodeOn.formula_input (fun _ _ => i) (budget_const m) (fun _ => i.val)
      (budget_const i.val) (fun _ _ => rfl)
  have horPair : LinearSpaceCodeOn Pp (fun _ _ => svOrPair) encP encOp :=
    LinearSpaceCodeOn.append arity_le_two
      ((hIn 4 0).formula_or (hIn 4 2)) ((hIn 4 1).formula_or (hIn 4 3))
  have hbal := LinearSpaceCodeOn.balanced arity_le_two hP horPair (lsc_svFalsePair hM)
    (leaf := fun p _ j => svProcLeaf F (svCellN p) (svCellT p) p.2 j.val)
    (linearSpaceCodeOn_svProcLeaf F)
    (fun _ _ _ _ => by simp only [size_svProcLeaf])
    (fun _ _ => gateOutputs_svOrPair)
  have hmux : LinearSpaceCodeOn Pp (fun _ _ => svMuxFormula.toCircuit) encP encOp :=
    (hIn 3 1).formula_or ((hIn 3 0).formula_not.formula_and (hIn 3 2))
  have ha : LinearSpaceCodeOn Pp
      (fun p h =>
        (Formula.input (σ := signature) (⟨p.2, h.2⟩ : Fin (F.memCells (svCellN p)))).toCircuit)
      encP encOp :=
    LinearSpaceCodeOn.formula_input _ hM (fun p => p.2) (by space) (fun _ _ => rfl)
  exact LinearSpaceCodeOn.comp arity_le_two hmux (LinearSpaceCodeOn.append arity_le_two hbal ha)

private theorem computableInLogSpace_svCircuit {k : ℕ} (F : UniformBoolCREWFamily k) :
    ComputableInLogSpace (fun n => (⟨n, svCircuit F n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hstage : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < F.numStages p.1)
      (fun p _ => svStageCircuit F p.1 p.2) (encProd encNat encNat) encOp :=
    LinearSpaceCodeOn.pi_uniform arity_le_two
      (budget_comp_linear F.inSpace_memCells (by space))
      (linearSpaceCodeOn_svCellCircuit F)
      (fun _ _ _ _ => by simp only [size_svCellCircuit])
  have hchain : LinearSpaceCode (fun n => Circuit.stepChain (svStageCircuit F n) (F.numStages n))
      encNat encOp :=
    LinearSpaceCodeOn.stepChain arity_le_two F.inSpace_numStages hstage
      (fun _ _ _ _ => by simp only [size_svStageCircuit])
      (fun n _ s _ => gateOutputs_svStageCircuit F n s)
  have hinit : LinearSpaceCode (svInitCircuit F) encNat encOp :=
    LinearSpaceCodeOn.comp arity_le_two
      (LinearSpaceCodeOn.wiring _ (by space) F.inSpace_memCells
        (fun p => if p.2 < p.1 then p.2 else p.1) (by space)
        (fun _ _ a => by split_ifs <;> rfl))
      (LinearSpaceCodeOn.append arity_le_two
        (LinearSpaceCodeOn.id (by space))
        (LinearSpaceCodeOn.formula_const F.scratchInit (by space)))
  have hwiring : LinearSpaceCode
      (fun n => Circuit.wiring signature fun _ : Fin 1 => ⟨F.outCell n, F.outCell_lt n⟩)
      encNat encOp :=
    LinearSpaceCodeOn.wiring _ F.inSpace_memCells (budget_const 1)
      (fun p => F.outCell p.1) (budget_comp_linear F.inSpace_outCell (by space))
      (fun _ _ _ => rfl)
  have hlsc : LinearSpaceCode (svCircuit F) encNat encOp :=
    LinearSpaceCodeOn.comp arity_le_two hwiring (LinearSpaceCodeOn.comp arity_le_two hchain hinit)
  have hpoly_T : PolynomiallyBounded F.numStages :=
    (by fun_prop : PolynomiallyBounded fun n => F.stageConst * (n + 1) ^ k).mono_of_le fun n =>
      (F.numStages_le n).trans <| Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_le_self 2 n) 1) k)
  have hpoly_size : PolynomiallyBounded fun n => (svCircuit F n).size := by
    have := F.poly_memCells
    have := F.poly_numProcs
    refine (by fun_prop : PolynomiallyBounded fun n =>
        1 + F.numStages n * (F.memCells n * (4 * F.numProcs n + 3))).mono_of_le fun n => ?_
    rw [svCircuit, Circuit.size_comp, Circuit.size_wiring, Nat.add_zero, Circuit.size_comp,
      size_svInitCircuit, Circuit.size_stepChain _ (fun s _ => size_svStageCircuit F n s)]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
  exact hlsc.computableInLogSpace hpoly_size

end StockmeyerVishkin

/-- **Static-addressing 1-bit Boolean `CREW`-to-`LogspaceUniformNC (k + 1)` compilation** (the
write-resolution OR-tree depth-expansion step, after [StockmeyerVishkin1984] and [Vollmer1999],
Chapter 4): every `L`-uniform polynomial-processor static-addressing 1-bit Boolean `CREW` schedule
family (fixed addresses `condCell`, `writeCell`, `arg1`, `arg2` per `(n, t, p)`) running in
`O((log₂ n)^k)` write-conflict-free stages decides a language in `LogspaceUniformNC (k + 1)`. Full
word-width indirect-addressing PRAM simulation is outside the scope of this theorem. -/
theorem mem_LUniformNC_succ_of_uniformBoolCREWFamily {k : ℕ} (F : UniformBoolCREWFamily k)
    (hdisj : F.DisjointWrites) :
    F.language ∈ LogspaceUniformNC (k + 1) := by
  obtain ⟨C, hC⟩ := depth_svCircuit_le F
  refine ⟨svCircuit F, computableInLogSpace_svCircuit F, C, fun n => ⟨fun x => ?_, hC n⟩⟩
  funext j
  fin_cases j
  change (svCircuit F n).eval interpretation x 0 = F.language.slice n x
  rw [Bool.eq_iff_iff, eval_svCircuit_eq F hdisj x, Language.slice_eq_true_iff]
  dsimp only [UniformBoolCREWFamily.language, Set.mem_ofPred_eq]
  have hcongr : ∀ {m : ℕ} (y : BitString m) (hm : m = n),
      (∀ i : Fin m, y i = x ⟨i.val, hm ▸ i.isLt⟩) →
      (F.evalMem x (F.numStages n) (F.outCell n) = true ↔
        F.evalMem y (F.numStages m) (F.outCell m) = true) := by
    intro m y hm hy
    subst hm
    rw [show y = x from funext hy]
  exact hcongr (fun i : Fin (List.ofFn x).length => (List.ofFn x)[i.val]) List.length_ofFn
    fun i => by simp

end Cslib.Circuits.Boolean.ParallelMSF
