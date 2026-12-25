/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.ProductArgs

/-!
# The arguments of the calls of the single-row lines

The lines of the preparation, direct, negative and copy descriptors read one row, the first call
of the descriptor (`DescKind.firstRowTask`). This file writes the arguments of that call into
registers, as `productArgsBody` does for products:

* `otherArgsBody`: the preparation, direct and negative kinds, whose task is chosen by the number
  of the kind by indicator arithmetic (`RowTaskArgs.otherExpr`);
* `copyArgsBody`: the copy kinds, which also push the representatives of the two symbols onto the
  suffix stacks; `copyArgsClearBody` clears the arguments and pops the stacks.

The registers store the child task (the calls themselves are stated with the line calls): the
preparation, direct and negative tasks keep the suffixes (`RowCallIdx.Stores.of_suffixes`), and the
copy tasks find theirs on the pushed stacks (`copyArgs_writes`). The task of a preparation exists
only if the task reads one (`RowKind.masked`); the line gates on it. `argsClearBody` and
`copyArgsClearBody` restore the global registers (`argsClear_restores`,
`copyArgsClear_restores`). All the bodies are loads and stores
(`Turing.CounterProgram.WithCalls.Digits.loadStoreBody_setGlobals`), so they are set around the
line by `Turing.CounterProgram.WithCalls.Digits.setBody`.

## Main definitions

* `RowTaskArgs.otherExpr`: the first task of the preparation, direct and negative kinds.
* `otherArgsBody`, `copyArgsBody`, `argsClearBody`, `copyArgsClearBody`: the bodies.

## Main results

* `RowTaskArgs.eval_otherExpr`: the expressions compute the first task.
* `otherArgs_writes`, `copyArgs_writes`: the written registers.
* `argsClear_restores`, `copyArgsClear_restores`: clearing restores the global registers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

namespace RowTaskArgs

variable {m : ℕ}

/-- The first task of the kind of number `kn` among the preparation (`0`), the direct line (`1`)
and the negative residual (`3`), at the exponent `k`, by indicators of `kn`. -/
@[expose] def otherExpr (x : RowTaskArgs Expr) (kn k : Expr) (rounds : ℕ) : RowTaskArgs Expr :=
  let isP : Expr := .sub (.const 1) kn
  let isD : Expr := .sub (.sub (.const 1) (.sub kn (.const 1))) isP
  let isN : Expr := .sub (.sub (.const 1) isP) isD
  let a' : Expr := .add (.mul isD k) (.mul isN x.stage)
  ⟨.add (.mod x.roles (.const 9)) (.mul (.const 9) isP), x.u, .add (.mul isP x.a) a',
    .add (.mul isP x.t) (.mul (.sub (.const 1) isP) (maxExpr x.a a')), x.stage,
    .add (.mul isP x.kind) (.mul isN (.const (3 + 5 * (rounds - 1)))), x.sourceLength,
    x.terminalLength⟩

theorem eval_otherExpr {x : RowTaskArgs Expr} {r : List ℕ} {τ : RowTaskData m}
    (hx : x.map (·.eval r) = .ofTask τ) {kn k : Expr} (rounds P : ℕ)
    {κ : DescKind (Fin (m + 1))} (hkn : kn.eval r = (kindEquiv m κ).val)
    {child : RowTaskData m} (h : κ.firstRowTask τ rounds P (k.eval r) = some child)
    (hκ : κ = .prep ∨ κ = .direct ∨ κ = .neg) :
    (x.otherExpr kn k rounds).map (·.eval r) = .ofTask child := by
  have hf : x.roles.eval r = τ.frame.source + 3 * τ.frame.terminal + 9 * τ.prep.toNat ∧
      x.u.eval r = τ.frame.u ∧ x.a.eval r = τ.frame.a ∧ x.t.eval r = τ.frame.t ∧
      x.stage.eval r = τ.stage ∧ x.kind.eval r = RowCall.kindCode τ.kind ∧
      x.sourceLength.eval r = τ.frame.ss.length ∧
      x.terminalLength.eval r = τ.frame.st.length := by
    simp only [map, ofTask, RowTaskArgs.mk.injEq] at hx
    exact hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
  have hs := τ.frame.source.isLt
  have ht := τ.frame.terminal.isLt
  have hp := Bool.toNat_le τ.prep
  rcases hκ with rfl | rfl | rfl
  · simp only [DescKind.firstRowTask] at h
    split_ifs at h with hprep
    cases h
    have hprep' : τ.prep = false := by
      revert hprep
      rcases τ with ⟨_, _, kind, prep⟩
      cases kind <;> cases prep <;> simp [RowKind.masked]
    simp only [kindEquiv_val] at hkn
    simp only [map, otherExpr, maxExpr, ofTask, RowTaskData.preparation, Expr.eval_mod,
      Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_const, hkn, h1, h2, h3, h4, h5, h6,
      h7, h8, hprep', Bool.toNat_false, Bool.toNat_true, RowTaskArgs.mk.injEq]
    refine ⟨by omega, trivial, by simp, by simp, trivial, by simp, trivial, trivial⟩
  · simp only [DescKind.firstRowTask, Option.some.injEq] at h
    subst h
    simp only [kindEquiv_val] at hkn
    simp only [map, otherExpr, maxExpr, ofTask, RowTaskData.direct, RowFrameData.childFrame,
      Expr.eval_mod, Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_const, hkn, h1, h2,
      h3, h4, h5, h7, h8, Bool.toNat_false, RowTaskArgs.mk.injEq]
    refine ⟨by omega, trivial, by simp, by simp; omega, trivial, by simp [RowCall.kindCode],
      trivial, trivial⟩
  · simp only [DescKind.firstRowTask, Option.some.injEq] at h
    subst h
    simp only [kindEquiv_val] at hkn
    simp only [map, otherExpr, maxExpr, ofTask, RowTaskData.negative, RowFrameData.childFrame,
      Expr.eval_mod, Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_const, hkn, h1, h2,
      h3, h4, h5, h7, h8, Bool.toNat_false, RowTaskArgs.mk.injEq]
    refine ⟨by omega, trivial, by simp, by simp; omega, trivial, by simp [RowCall.kindCode],
      trivial, trivial⟩

end RowTaskArgs

/-! ### The preparation, direct and negative kinds -/

/-- The global registers loaded by `otherArgsBody` and `copyArgsBody`, in the order of their
local registers: the fields of the task (`0`–`7`), the exponent (`8`), the budget (`9`) and the
slack (`10`) of the row, the difference (`11`), the sign (`12`), the first port (`13`), the number
of ports (`14`), the number of the kind (`15`), the two symbols of a copy (`16`, `17`), the prime
(`18`) and the two suffix stacks (`19`, `20`). -/
@[expose] def lineArgsIns (A : RowArgIdx) (R : DecodeIdx) (Y : RowCallIdx) : List ℕ :=
  A.task.toList ++ [R.exponent, R.budget, R.slack, R.diff, R.sign, R.left, R.ports, R.kind,
    R.first, R.second, R.prime, Y.sourceStack, Y.terminalStack]

/-- The stores of `otherArgsBody`: the arguments of the first call into `AL`. -/
@[expose] def otherArgsStores (rounds : ℕ) (AL : RowArgIdx) : List (ℕ × Expr) :=
  AL.task.zip ((RowTaskArgs.regs 0).otherExpr (.reg 15) (.reg 8) rounds) ++
    [(AL.budget, productBudgetExpr), (AL.port, .mod (.reg 13) (.reg 14))]

/-- Write the arguments of the first call of a preparation, direct or negative descriptor. -/
@[expose] def otherArgsBody (rounds : ℕ) (A AL : RowArgIdx) (R : DecodeIdx) (Y : RowCallIdx) :
    Stmt :=
  loadStoreBody (lineArgsIns A R Y) (otherArgsStores rounds AL)

/-- The registers of the arguments of a call. -/
@[expose] def RowArgIdx.outputs (A : RowArgIdx) : List ℕ := A.task.toList ++ [A.budget, A.port]

theorem map_fst_otherArgsStores (rounds : ℕ) (AL : RowArgIdx) :
    (otherArgsStores rounds AL).map Prod.fst = AL.outputs := by
  simp [otherArgsStores, RowArgIdx.outputs, RowTaskArgs.map_fst_zip]

/-- The local registers of the line bodies. -/
private theorem map_lineArgsIns {m : ℕ} {A : RowArgIdx} {R : DecodeIdx} {Y : RowCallIdx}
    {D : Desc m} {g : List ℕ} {a M d N kn fst snd S T P : ℕ}
    (hk : g.getD R.exponent 0 = D.exponent a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hN : g.getD R.ports 0 = N) (hkn : g.getD R.kind 0 = kn) (hfst : g.getD R.first 0 = fst)
    (hsnd : g.getD R.second 0 = snd) (hP : g.getD R.prime 0 = P)
    (hS : g.getD Y.sourceStack 0 = S) (hT : g.getD Y.terminalStack 0 = T) :
    (lineArgsIns A R Y).map (g.getD · 0) = (A.task.map fun i => g.getD i 0).toList ++
      [D.exponent a d, M, d, D.diff, if D.sign then 1 else 0, D.left, N, kn, fst, snd, P, S,
        T] := by
  simp only [lineArgsIns, List.map_append, hk, hM, hd, hdiff, hs, hl, hN, hkn, hfst, hsnd, hP, hS,
    hT, List.map_cons, List.map_nil]
  rfl

/-- **The arguments of the first call of a preparation, direct or negative descriptor.** -/
theorem otherArgs_writes {m rounds N M d : ℕ} {A AL : RowArgIdx} {R : DecodeIdx}
    {Y : RowCallIdx} {D : Desc m} {τ child : RowTaskData m} {g : List ℕ}
    (hnd : AL.outputs.Nodup) (hok : D.kind = .prep ∨ D.kind = .direct ∨ D.kind = .neg)
    (ht : (A.task.map fun i => g.getD i 0) = .ofTask τ)
    (hchild : D.kind.firstRowTask τ rounds (g.getD R.prime 0) (D.exponent τ.frame.a d) =
      some child)
    (hk : g.getD R.exponent 0 = D.exponent τ.frame.a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hN : g.getD R.ports 0 = N) (hkn : g.getD R.kind 0 = (kindEquiv m D.kind).val) :
    let g' := writes g (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g)
    (AL.task.map fun i => g'.getD i 0) = .ofTask child ∧
      g'.getD AL.budget 0 = D.budget τ.frame.a M d ∧ g'.getD AL.port 0 = D.left % N := by
  intro g'
  have hloc := map_lineArgsIns (A := A) (Y := Y) hk hM hd hdiff hs hl hN hkn rfl rfl rfl rfl rfl
  set r := (lineArgsIns A R Y).map (g.getD · 0)
  have hx : (RowTaskArgs.regs 0).map (·.eval r) = .ofTask τ := by
    rw [hloc, RowTaskArgs.map_eval_regs, ht]
  have hxa : (A.task.map fun i => g.getD i 0).a = τ.frame.a := by rw [ht]; rfl
  have hW : (loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g).map Prod.fst =
      AL.outputs := by
    rw [loadStoreWrites, List.map_map]
    exact map_fst_otherArgsStores rounds AL
  have hnd' := hW ▸ hnd
  have hmem : ∀ q ∈ otherArgsStores rounds AL, (q.1, q.2.eval r) ∈
      loadStoreWrites (lineArgsIns A R Y) (otherArgsStores rounds AL) g :=
    fun q hq => List.mem_map.2 ⟨q, hq, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← RowTaskArgs.eval_otherExpr hx rounds (g.getD R.prime 0) (kn := .reg 15) (k := .reg 8)
      (κ := D.kind) (by rw [hloc]; rfl) (by rw [hloc]; exact hchild) hok]
    refine RowTaskArgs.map_getD_writes hnd' fun q hq => ?_
    rw [← RowTaskArgs.map_zip] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hmem p (List.mem_append_left _ hp)
  · rw [getD_writes_of_mem hnd' (hmem (AL.budget, productBudgetExpr)
      (by simp [otherArgsStores])), hloc]
    exact eval_productBudgetExpr D _ τ.frame.a M d _ hxa
  · rw [getD_writes_of_mem hnd' (hmem (AL.port, .mod (.reg 13) (.reg 14))
      (by simp [otherArgsStores]))]
    simp [hloc, RowTaskArgs.toList]

/-! ### The copy kinds -/

/-- Push the representative modulo the prime (local register `18`) of the symbol in the local
register `s` onto the stack in the local register `st`. -/
@[expose] def pushExpr (m s st : ℕ) : Expr :=
  .add (.add (.mod (.reg s) (.reg 18)) (.const 1)) (.mul (.const (m + 2)) (.reg st))

/-- The stores of `copyArgsBody`: the arguments of the first call into `AL`, and the
representatives modulo the prime of the two symbols pushed onto the suffix stacks. -/
@[expose] def copyArgsStores (m : ℕ) (AL : RowArgIdx) (Y : RowCallIdx) : List (ℕ × Expr) :=
  AL.task.zip ((RowTaskArgs.regs 0).copyExpr (.reg 8) (.reg 17)) ++
    [(AL.budget, productBudgetExpr), (AL.port, .mod (.reg 13) (.reg 14)),
      (Y.sourceStack, pushExpr m 16 19), (Y.terminalStack, pushExpr m 17 20)]

/-- Write the arguments of the first call of a copy descriptor and push its symbols. -/
@[expose] def copyArgsBody (m : ℕ) (A AL : RowArgIdx) (R : DecodeIdx) (Y : RowCallIdx) : Stmt :=
  loadStoreBody (lineArgsIns A R Y) (copyArgsStores m AL Y)

/-- The stores of `copyArgsClearBody`: zeros into the arguments, and the pops of the stacks
(local registers `0`, `1`). -/
@[expose] def copyArgsClearStores (m : ℕ) (AL : RowArgIdx) (Y : RowCallIdx) :
    List (ℕ × Expr) :=
  AL.outputs.map (fun o => (o, .const 0)) ++
    [(Y.sourceStack, .div (.reg 0) (.const (m + 2))),
      (Y.terminalStack, .div (.reg 1) (.const (m + 2)))]

/-- Clear the arguments of the first call of a copy descriptor and pop its symbols. -/
@[expose] def copyArgsClearBody (m : ℕ) (AL : RowArgIdx) (Y : RowCallIdx) : Stmt :=
  loadStoreBody Y.stackRegs (copyArgsClearStores m AL Y)

/-- The registers written by the copy bodies. -/
@[expose] def copyArgsOutputs (AL : RowArgIdx) (Y : RowCallIdx) : List ℕ :=
  AL.outputs ++ Y.stackRegs

theorem map_fst_copyArgsStores (m : ℕ) (AL : RowArgIdx) (Y : RowCallIdx) :
    (copyArgsStores m AL Y).map Prod.fst = copyArgsOutputs AL Y := by
  simp [copyArgsStores, copyArgsOutputs, RowArgIdx.outputs, RowTaskArgs.map_fst_zip,
    RowCallIdx.stackRegs]

theorem map_fst_copyArgsClearStores (m : ℕ) (AL : RowArgIdx) (Y : RowCallIdx) :
    (copyArgsClearStores m AL Y).map Prod.fst = copyArgsOutputs AL Y := by
  simp [copyArgsClearStores, copyArgsOutputs, RowCallIdx.stackRegs, Function.comp_def]

/-- **The arguments of the first call of a copy descriptor.** After the writes of `copyArgsBody`,
the registers `AL` hold the arguments of the copy task, and the stacks store its suffixes. -/
theorem copyArgs_writes {m N M d : ℕ} {A AL : RowArgIdx} {R : DecodeIdx}
    {Y : RowCallIdx} {D : Desc m} {τ : RowTaskData m} {σ σ' : EnvData 3} {i j : Fin (m + 1)}
    {g : List ℕ} {P : ℕ} (hnd : (copyArgsOutputs AL Y).Nodup) (hkind : D.kind = .copy i j)
    (ht : (A.task.map fun i => g.getD i 0) = .ofTask τ) (hst : Y.Stores τ σ g)
    (hk : g.getD R.exponent 0 = D.exponent τ.frame.a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hN : g.getD R.ports 0 = N) (hfst : g.getD R.first 0 = D.kind.copySymbols.1)
    (hsnd : g.getD R.second 0 = D.kind.copySymbols.2) (hP : g.getD R.prime 0 = P) :
    let g' := writes g (loadStoreWrites (lineArgsIns A R Y) (copyArgsStores m AL Y) g)
    (AL.task.map fun i => g'.getD i 0) = .ofTask (τ.copy P (D.exponent τ.frame.a d) i j) ∧
      g'.getD AL.budget 0 = D.budget τ.frame.a M d ∧ g'.getD AL.port 0 = D.left % N ∧
      ∀ g'' : List ℕ, (∀ e, g''.getD (Y.env e) 0 = RowCall.channelCode (σ' e)) →
        (∀ r ∈ Y.stackRegs, g''.getD r 0 = g'.getD r 0) →
        Y.Stores (τ.copy P (D.exponent τ.frame.a d) i j) σ' g'' := by
  intro g'
  have hloc := map_lineArgsIns (A := A) (Y := Y) hk hM hd hdiff hs hl hN rfl hfst hsnd hP rfl rfl
  set r := (lineArgsIns A R Y).map (g.getD · 0)
  have hx : (RowTaskArgs.regs 0).map (·.eval r) = .ofTask τ := by
    rw [hloc, RowTaskArgs.map_eval_regs, ht]
  have hxa : (A.task.map fun i => g.getD i 0).a = τ.frame.a := by rw [ht]; rfl
  have hW : (loadStoreWrites (lineArgsIns A R Y) (copyArgsStores m AL Y) g).map Prod.fst =
      copyArgsOutputs AL Y := by
    rw [loadStoreWrites, List.map_map]
    exact map_fst_copyArgsStores m AL Y
  have hnd' := hW ▸ hnd
  have hmem : ∀ q ∈ copyArgsStores m AL Y, (q.1, q.2.eval r) ∈
      loadStoreWrites (lineArgsIns A R Y) (copyArgsStores m AL Y) g :=
    fun q hq => List.mem_map.2 ⟨q, hq, rfl⟩
  have hsym : D.kind.copySymbols = (i.val, j.val) := by rw [hkind]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h8 : (Expr.reg 8).eval r = D.exponent τ.frame.a d := by rw [hloc]; rfl
    rw [← h8, ← RowTaskArgs.eval_copyExpr hx P (.reg 8) (.reg 17) i j
      (by rw [hloc]; simp [RowTaskArgs.toList, hsym])]
    refine RowTaskArgs.map_getD_writes hnd' fun q hq => ?_
    rw [← RowTaskArgs.map_zip] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hmem p (List.mem_append_left _ hp)
  · rw [getD_writes_of_mem hnd' (hmem (AL.budget, productBudgetExpr)
      (by simp [copyArgsStores])), hloc]
    exact eval_productBudgetExpr D _ τ.frame.a M d _ hxa
  · rw [getD_writes_of_mem hnd' (hmem (AL.port, .mod (.reg 13) (.reg 14))
      (by simp [copyArgsStores]))]
    simp [hloc, RowTaskArgs.toList]
  · intro g'' henv hstk
    obtain ⟨-, ss, st, hss, hstt, hgs, hgt⟩ := hst
    have hi : i.val % P ≤ m := (Nat.mod_le _ _).trans (Nat.le_of_lt_succ i.isLt)
    have hj : j.val % P ≤ m := (Nat.mod_le _ _).trans (Nat.le_of_lt_succ j.isLt)
    refine ⟨henv, ss, st, ?_, ?_, ?_, ?_⟩
    · simp only [RowTaskData.copy, List.cons_append, List.mem_cons]
      rintro s (rfl | hs')
      · exact hi
      · exact hss s hs'
    · simp only [RowTaskData.copy, List.cons_append, List.mem_cons]
      rintro s (rfl | hs')
      · exact hj
      · exact hstt s hs'
    · rw [hstk _ (by simp [RowCallIdx.stackRegs]), getD_writes_of_mem hnd'
        (hmem (Y.sourceStack, pushExpr m 16 19) (by simp [copyArgsStores]))]
      simp only [pushExpr, hloc, RowTaskArgs.toList, Expr.eval_add, Expr.eval_mod, Expr.eval_mul,
        Expr.eval_reg, Expr.eval_const, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ, hsym, hgs, RowTaskData.copy, List.cons_append, RowCall.suffixCode,
        RowFrameData.childFrame, List.map_cons, Nat.ofDigits_cons]
    · rw [hstk _ (by simp [RowCallIdx.stackRegs]), getD_writes_of_mem hnd'
        (hmem (Y.terminalStack, pushExpr m 17 20) (by simp [copyArgsStores]))]
      simp only [pushExpr, hloc, RowTaskArgs.toList, Expr.eval_add, Expr.eval_mod, Expr.eval_mul,
        Expr.eval_reg, Expr.eval_const, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ, hsym, hgt, RowTaskData.copy, List.cons_append, RowCall.suffixCode,
        RowFrameData.childFrame, List.map_cons, Nat.ofDigits_cons]

/-- The last two writes of a list decide the registers they write. -/
private theorem getD_writes_append_pair {i j u v : ℕ} :
    ∀ {l : List (ℕ × ℕ)} {g : List ℕ}, (writes g (l ++ [(i, u), (j, v)])).getD j 0 = v ∧
      (i ≠ j → (writes g (l ++ [(i, u), (j, v)])).getD i 0 = u)
  | [], g => ⟨getD_write_self _ _ _, fun h => by
      rw [List.nil_append, writes, writes, writes, getD_write_ne h, getD_write_self]⟩
  | q :: l, g => getD_writes_append_pair (l := l) (g := write g q.1 q.2)

/-- Set the arguments of a call back to zero. -/
@[expose] def argsClearBody (AL : RowArgIdx) : Stmt :=
  loadStoreBody [] (AL.outputs.map fun o => (o, .const 0))

/-- **Clearing the arguments of a call** restores the global registers before the writes of
the arguments, if the registers of the arguments held zeros. -/
theorem argsClear_restores {AL : RowArgIdx} {ins : List ℕ} {l : List (ℕ × Expr)}
    {g : List ℕ} (hl : l.map Prod.fst = AL.outputs) (hlen : ∀ o ∈ AL.outputs, o < g.length)
    (hz : ∀ o ∈ AL.outputs, g.getD o 0 = 0) :
    let g' := writes g (loadStoreWrites ins l g)
    writes g' (loadStoreWrites [] (AL.outputs.map fun o => (o, .const 0)) g') = g := by
  intro g'
  have hk : (loadStoreWrites ins l g).map Prod.fst = AL.outputs := by
    rw [loadStoreWrites, List.map_map]; exact hl
  refine writes_restore ?_ ?_ ?_
  · simp only [loadStoreWrites, List.map_map, List.mem_map, Function.comp_apply]
    rintro _ ⟨o, ho, rfl⟩
    exact hlen o ho
  · intro j hj
    rw [hk] at hj
    simpa [loadStoreWrites, Function.comp_def] using hj
  · simp only [loadStoreWrites, List.map_map, List.mem_map, Function.comp_apply]
    rintro _ ⟨o, ho, rfl⟩
    exact (hz o ho).symm

/-- **Clearing a copy call** restores the global registers before the writes of `copyArgsBody`,
if the registers of the arguments held zeros and the pushed symbols are at most `m`. -/
theorem copyArgsClear_restores {m P : ℕ} {AL : RowArgIdx} {Y : RowCallIdx} {ins : List ℕ}
    {g : List ℕ} (hlen : ∀ o ∈ copyArgsOutputs AL Y, o < g.length)
    (hz : ∀ o ∈ AL.outputs, g.getD o 0 = 0)
    (hS : (pushExpr m 16 19).eval (ins.map (g.getD · 0)) =
      ((ins.map (g.getD · 0)).getD 16 0 % P) + 1 + (m + 2) * g.getD Y.sourceStack 0)
    (hT : (pushExpr m 17 20).eval (ins.map (g.getD · 0)) =
      ((ins.map (g.getD · 0)).getD 17 0 % P) + 1 + (m + 2) * g.getD Y.terminalStack 0)
    (hiS : (ins.map (g.getD · 0)).getD 16 0 % P ≤ m)
    (hiT : (ins.map (g.getD · 0)).getD 17 0 % P ≤ m) :
    let g' := writes g (loadStoreWrites ins (copyArgsStores m AL Y) g)
    writes g' (loadStoreWrites Y.stackRegs (copyArgsClearStores m AL Y) g') = g := by
  intro g'
  have hk : (loadStoreWrites ins (copyArgsStores m AL Y) g).map Prod.fst =
      copyArgsOutputs AL Y := by
    rw [loadStoreWrites, List.map_map]; exact map_fst_copyArgsStores m AL Y
  have hpop {s c : ℕ} (hs : s ≤ m) : (s + 1 + (m + 2) * c) / (m + 2) = c := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  set r := ins.map (g.getD · 0)
  have hw : g' = writes g (((AL.task.zip ((RowTaskArgs.regs 0).copyExpr (.reg 8) (.reg 17)) ++
      [(AL.budget, productBudgetExpr), (AL.port, .mod (.reg 13) (.reg 14))]).map
        fun p => (p.1, p.2.eval r)) ++ [(Y.sourceStack, (pushExpr m 16 19).eval r),
          (Y.terminalStack, (pushExpr m 17 20).eval r)]) := by
    simp only [g', loadStoreWrites, copyArgsStores, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hgT := (hw ▸ getD_writes_append_pair).1
  have hgS := hw ▸ (getD_writes_append_pair (i := Y.sourceStack) (j := Y.terminalStack)).2
  refine writes_restore ?_ ?_ ?_
  · simp only [loadStoreWrites, copyArgsClearStores, List.map_append, List.map_map,
      List.mem_append, List.mem_map, Function.comp_apply, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (⟨o, ho, rfl⟩ | rfl | rfl)
    · exact hlen o (List.mem_append_left _ ho)
    · exact hlen _ (List.mem_append_right _ (by simp [RowCallIdx.stackRegs]))
    · exact hlen _ (List.mem_append_right _ (by simp [RowCallIdx.stackRegs]))
  · intro j hj
    have : (loadStoreWrites Y.stackRegs (copyArgsClearStores m AL Y) g').map Prod.fst =
        copyArgsOutputs AL Y := by
      rw [loadStoreWrites, List.map_map]; exact map_fst_copyArgsClearStores m AL Y
    rw [this]; rwa [hk] at hj
  · simp only [loadStoreWrites, copyArgsClearStores, List.map_append, List.map_map,
      List.mem_append, List.mem_map, Function.comp_apply, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (⟨o, ho, rfl⟩ | rfl | rfl)
    · exact (hz o ho).symm
    · simp only [RowCallIdx.stackRegs, List.map_cons, List.map_nil, Expr.eval_div, Expr.eval_reg,
        Expr.eval_const, List.getD_cons_zero]
      by_cases hST : Y.sourceStack = Y.terminalStack
      · rw [hST, hgT, hT]
        exact hpop hiT
      · rw [hgS hST, hS]
        exact hpop hiS
    · simp only [RowCallIdx.stackRegs, List.map_cons, List.map_nil, Expr.eval_div, Expr.eval_reg,
        Expr.eval_const, List.getD_cons_zero, List.getD_cons_succ, hgT, hT]
      exact hpop hiT

/-! ### The first calls -/

/-- A child whose suffixes are those of its task is stored by the stacks of the task. -/
theorem RowCallIdx.Stores.of_suffixes {m : ℕ} {Y : RowCallIdx} {τ τ' : RowTaskData m}
    {σ σ' : EnvData 3} {g g' : List ℕ} (h : Y.Stores τ σ g) (hss : τ'.frame.ss = τ.frame.ss)
    (hst : τ'.frame.st = τ.frame.st)
    (henv : ∀ j, g'.getD (Y.env j) 0 = RowCall.channelCode (σ' j))
    (hsfx : ∀ r ∈ Y.stackRegs, g'.getD r 0 = g.getD r 0) : Y.Stores τ' σ' g' := by
  obtain ⟨-, ss, st, hs1, hs2, hgs, hgt⟩ := h
  refine ⟨henv, ss, st, hss ▸ hs1, hst ▸ hs2, ?_, ?_⟩
  · rw [hsfx _ (by simp [RowCallIdx.stackRegs]), hgs, hss]
  · rw [hsfx _ (by simp [RowCallIdx.stackRegs]), hgt, hst]

/-- The first tasks of the preparation, direct and negative kinds keep the suffixes. -/
theorem DescKind.firstRowTask_suffixes {m : ℕ} {κ : DescKind (Fin (m + 1))}
    {τ child : RowTaskData m} {rounds P k : ℕ} (hκ : κ = .prep ∨ κ = .direct ∨ κ = .neg)
    (h : κ.firstRowTask τ rounds P k = some child) :
    child.frame.ss = τ.frame.ss ∧ child.frame.st = τ.frame.st := by
  rcases hκ with rfl | rfl | rfl <;> simp only [DescKind.firstRowTask] at h
  · split_ifs at h; cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
