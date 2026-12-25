/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Decode
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowArgs

/-!
# The product line with its calls set up

A product descriptor reads two rows: the left factor of its task at the first port, and the right
factor at the exponent of the descriptor at the second port (`Desc.lineDigits`). The procedure of
its line asks them through the row-call interface (`RowArgIdx.call`), so the arguments of the two
calls and the environment they read have to be in registers while it runs:

1. `productArgsBody` writes the arguments of the two calls (`productArgs_writes`), computed from
   the arguments of the task and the decoded descriptor (`DecodeIdx`);
2. a move procedure writes the environment moved by the word of the descriptor into the
   environment registers, and a second one restores it (`SetGlobals` hypotheses);
3. the product line answers its digits on the calls of the registers;
4. the environment is restored and the arguments are cleared (`productArgsClearBody`).

`productCall_digitProc` composes these with two nested `setBody`. While the line runs, the two
frames of `setBody` hold one register each: no endpoint and no record is held across a call.

## Main definitions

* `productArgsBody`, `productArgsClearBody`: write the arguments of the two calls of a product
  descriptor, and clear them.

## Main results

* `productArgs_writes`: the written registers hold the arguments of the two calls;
  `productArgsBody_setGlobals`, `productArgsClearBody_setGlobals`: the bodies write and clear
  them.
* `productArgs_calls`: after the writes and the move of the environment, the calls of the
  registers are the two calls of the descriptor.
* `productCall_digitProc`: the product line with its calls set up.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Turing.MultiTapeTM

attribute [local simp] List.getD_cons_zero List.getD_cons_succ

namespace RowTaskArgs

/-- The fields in the local registers `i`, …, `i + 7`. -/
@[expose] def regs (i : ℕ) : RowTaskArgs Expr :=
  ⟨.reg i, .reg (i + 1), .reg (i + 2), .reg (i + 3), .reg (i + 4), .reg (i + 5), .reg (i + 6),
    .reg (i + 7)⟩

theorem map_eval_regs (x : RowTaskArgs ℕ) (rest : List ℕ) :
    (regs 0).map (·.eval (x.toList ++ rest)) = x := rfl

/-- The pairs of the registers `A` and the values `v` of the fields. -/
@[expose] def zip {β : Type} (A : RowTaskArgs ℕ) (v : RowTaskArgs β) : List (ℕ × β) :=
  [(A.roles, v.roles), (A.u, v.u), (A.a, v.a), (A.t, v.t), (A.stage, v.stage), (A.kind, v.kind),
    (A.sourceLength, v.sourceLength), (A.terminalLength, v.terminalLength)]

theorem map_zip {β γ : Type} (A : RowTaskArgs ℕ) (v : RowTaskArgs β) (f : β → γ) :
    (A.zip v).map (fun p => (p.1, f p.2)) = A.zip (v.map f) := rfl

theorem map_fst_zip {β : Type} (A : RowTaskArgs ℕ) (v : RowTaskArgs β) :
    (A.zip v).map Prod.fst = A.toList := rfl

/-- Writes with distinct registers that contain the fields `v` at the registers `A` leave `v` in
the registers. -/
theorem map_getD_writes {A : RowTaskArgs ℕ} {v : RowTaskArgs ℕ} {g : List ℕ}
    {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup) (h : ∀ q ∈ A.zip v, q ∈ l) :
    A.map (fun i => (writes g l).getD i 0) = v := by
  simp only [zip, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [map, getD_writes_of_mem hnd h1, getD_writes_of_mem hnd h2, getD_writes_of_mem hnd h3,
    getD_writes_of_mem hnd h4, getD_writes_of_mem hnd h5, getD_writes_of_mem hnd h6,
    getD_writes_of_mem hnd h7, getD_writes_of_mem hnd h8]

end RowTaskArgs

/-! ### The arguments of the calls of a product descriptor -/

/-- The global registers loaded by `productArgsBody`, in the order of its local registers: the
fields of the task (`0`–`7`), the exponent (`8`), the budget (`9`) and the slack (`10`) of the row,
the difference (`11`), the sign (`12`) and the two ports (`13`, `14`) of the descriptor and the
number of ports (`15`). -/
@[expose] def productArgsIns (A : RowArgIdx) (R : DecodeIdx) : List ℕ :=
  A.task.toList ++ [R.exponent, R.budget, R.slack, R.diff, R.sign, R.left, R.right, R.ports]

/-- The budget of the descriptor (`Desc.budget`) from the local registers of `productArgsBody`. -/
@[expose] def productBudgetExpr : Expr :=
  let a : Expr := .reg 2
  let k : Expr := .reg 8
  let h : Expr := .mul (.const 4) (.add (.sub a k) (.sub k a))
  let cut : Expr := .mul (.const 2) (.add (.const 1) h)
  let last : Expr := .sub (.reg 9) (.add (.reg 10) (.sub cut (.reg 10)))
  .add (.sub (.sub last (.const 1)) (.reg 11)) (.reg 12)

/-- The stores of `productArgsBody`: the arguments of the left call into `AL` and those of the
right call into `AR`. -/
@[expose] def productArgsStores (rounds : ℕ) (AL AR : RowArgIdx) : List (ℕ × Expr) :=
  let x := RowTaskArgs.regs 0
  AL.task.zip (x.leftExpr (RowTaskArgs.leftKindExpr rounds (.reg 5))) ++
    [(AL.budget, productBudgetExpr), (AL.port, .mod (.reg 13) (.reg 15))] ++
    AR.task.zip (x.rightExpr (.reg 8)) ++
    [(AR.budget, productBudgetExpr), (AR.port, .mod (.reg 14) (.reg 15))]

/-- Write the arguments of the two calls of a product descriptor, from the arguments of the
task in `A` and the decoded descriptor in `R`. -/
@[expose] def productArgsBody (rounds : ℕ) (A AL AR : RowArgIdx) (R : DecodeIdx) : Stmt :=
  loadStoreBody (productArgsIns A R) (productArgsStores rounds AL AR)

/-- The registers written by `productArgsBody`. -/
@[expose] def productArgsOutputs (AL AR : RowArgIdx) : List ℕ :=
  AL.task.toList ++ [AL.budget, AL.port] ++ AR.task.toList ++ [AR.budget, AR.port]

theorem map_fst_productArgsStores (rounds : ℕ) (AL AR : RowArgIdx) :
    (productArgsStores rounds AL AR).map Prod.fst = productArgsOutputs AL AR := by
  simp [productArgsStores, productArgsOutputs, RowTaskArgs.map_fst_zip]

/-- The budget expression computes `Desc.budget`, whatever the local registers after the sign. -/
theorem eval_productBudgetExpr {m : ℕ} (D : Desc m) (x : RowTaskArgs ℕ) (a M d : ℕ)
    (t : List ℕ) (ha : x.a = a) :
    productBudgetExpr.eval (x.toList ++ [D.exponent a d, M, d, D.diff,
      if D.sign then 1 else 0] ++ t) = D.budget a M d := by
  simp only [productBudgetExpr, RowTaskArgs.toList, ha, Desc.budget,
    Cslib.LogSpaceEstimation.slackBudget, Cslib.LogSpaceEstimation.lastBudget,
    Cslib.LogSpaceEstimation.scaleCutoff, lineOffset, Expr.eval_add, Expr.eval_sub,
    Expr.eval_mul, Expr.eval_reg, Expr.eval_const, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  omega

/-- **The arguments of the calls of a product descriptor.** If the registers `A` hold the
arguments of the task `τ`, and the decoded registers hold the descriptor `D` of a row of budget
`M` and slack `d` with `N` ports, then the writes of `productArgsBody` put the arguments of the
left factor `τ.left κ` and of the right factor at the exponent of `D` into `AL` and `AR`, with the
budget of `D` and its two ports. -/
theorem productArgs_writes {m rounds N M d : ℕ} {A AL AR : RowArgIdx} {R : DecodeIdx}
    {D : Desc m} {τ : RowTaskData m} {κ : RowKind (Fin (m + 1))} {g : List ℕ}
    (hnd : (productArgsOutputs AL AR).Nodup)
    (ht : (A.task.map fun i => g.getD i 0) = .ofTask τ) (hκ : τ.kind.leftFactor rounds = some κ)
    (hk : g.getD R.exponent 0 = D.exponent τ.frame.a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hr : g.getD R.right 0 = D.right) (hN : g.getD R.ports 0 = N) :
    let g' := writes g (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g)
    (AL.task.map fun i => g'.getD i 0) = .ofTask (τ.left κ) ∧
      g'.getD AL.budget 0 = D.budget τ.frame.a M d ∧ g'.getD AL.port 0 = D.left % N ∧
      (AR.task.map fun i => g'.getD i 0) = .ofTask (τ.right (D.exponent τ.frame.a d)) ∧
      g'.getD AR.budget 0 = D.budget τ.frame.a M d ∧ g'.getD AR.port 0 = D.right % N := by
  intro g'
  set x := A.task.map fun i => g.getD i 0 with hxdef
  have hloc : (productArgsIns A R).map (g.getD · 0) = x.toList ++
      [D.exponent τ.frame.a d, M, d, D.diff, if D.sign then 1 else 0, D.left, D.right, N] := by
    simp only [productArgsIns, List.map_append, hk, hM, hd, hdiff, hs, hl, hr, hN, List.map_cons,
      List.map_nil]
    rfl
  set r := (productArgsIns A R).map (g.getD · 0)
  have hx : (RowTaskArgs.regs 0).map (·.eval r) = .ofTask τ := by
    rw [hloc, RowTaskArgs.map_eval_regs, ht]
  have hxa : x.a = τ.frame.a := by rw [ht]; rfl
  have hW : (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g).map
      Prod.fst = productArgsOutputs AL AR := by
    rw [loadStoreWrites, List.map_map]
    exact map_fst_productArgsStores rounds AL AR
  have hnd' := hW ▸ hnd
  have hmem : ∀ q ∈ productArgsStores rounds AL AR, (q.1, q.2.eval r) ∈
      loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g :=
    fun q hq => List.mem_map.2 ⟨q, hq, rfl⟩
  have hbud : productBudgetExpr.eval r = D.budget τ.frame.a M d := by
    rw [hloc]
    exact eval_productBudgetExpr D x _ M d [D.left, D.right, N] hxa
  have hkind : (RowTaskArgs.leftKindExpr rounds (.reg 5)).eval r = RowCall.kindCode κ :=
    RowTaskArgs.eval_leftKindExpr rounds _ r (κ := τ.kind)
      (by rw [hloc]; exact congrArg RowTaskArgs.kind ht) hκ
  have hreg8 : (Expr.reg 8).eval r = D.exponent τ.frame.a d := by rw [hloc]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← RowTaskArgs.eval_leftExpr hx hkind]
    refine RowTaskArgs.map_getD_writes hnd' fun q hq => ?_
    rw [← RowTaskArgs.map_zip] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hmem p (by simp [productArgsStores, hp])
  · rw [getD_writes_of_mem hnd' (hmem (AL.budget, productBudgetExpr) (by simp [productArgsStores])),
      hbud]
  · rw [getD_writes_of_mem hnd' (hmem (AL.port, .mod (.reg 13) (.reg 15))
      (by simp [productArgsStores]))]
    simp [hloc, RowTaskArgs.toList]
  · rw [← hreg8, ← RowTaskArgs.eval_rightExpr hx]
    refine RowTaskArgs.map_getD_writes hnd' fun q hq => ?_
    rw [← RowTaskArgs.map_zip] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hmem p (by simp [productArgsStores, hp])
  · rw [getD_writes_of_mem hnd' (hmem (AR.budget, productBudgetExpr) (by simp [productArgsStores])),
      hbud]
  · rw [getD_writes_of_mem hnd' (hmem (AR.port, .mod (.reg 14) (.reg 15))
      (by simp [productArgsStores]))]
    simp [hloc, RowTaskArgs.toList]

/-- The global registers after `productArgsBody`. -/
@[expose] def productArgsAt (rounds : ℕ) (A AL AR : RowArgIdx) (R : DecodeIdx) (g : List ℕ) :
    List ℕ :=
  writes g (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g)

/-- Set the registers of the arguments of the two calls back to zero. -/
@[expose] def productArgsClearBody (AL AR : RowArgIdx) : Stmt :=
  loadStoreBody [] ((productArgsOutputs AL AR).map fun o => (o, .const 0))

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The arguments are written** by `productArgsBody`. -/
theorem productArgsBody_setGlobals {rounds st pl J n V L : ℕ} {A AL AR : RowArgIdx}
    {R : DecodeIdx} {Ok : List ℕ → Prop} (hb : P.body st = productArgsBody rounds A AL AR R)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧
      ∀ q ∈ loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g, q.2 ≤ V)
    (hout : ∀ o ∈ productArgsOutputs AL AR, o < L) (hpl : pl < L)
    (hplI : pl ∉ productArgsIns A R) (hplO : pl ∉ productArgsOutputs AL AR) (hJ : J ≤ V)
    (hG : L * (2 * (encNat V).length + 1) ≤ G) (hW : 16 * (2 * (encNat V).length + 1) ≤ W) :
    SetGlobals P w W G pl st Ok (fun g => g) (productArgsAt rounds A AL AR R) J n :=
  loadStoreBody_setGlobals hb hOk
    (fun q hq => hout _ (map_fst_productArgsStores rounds AL AR ▸ List.mem_map_of_mem hq)) hpl
    hplI (by rwa [map_fst_productArgsStores]) hJ hG
    (by simp only [productArgsIns, RowTaskArgs.toList, List.length_append, List.length_cons,
      List.length_nil]; omega)

/-- **The arguments are cleared** by `productArgsClearBody`, if their registers held zeros
before `productArgsBody`. -/
theorem productArgsClearBody_setGlobals {rounds cl pl J n V L : ℕ} {A AL AR : RowArgIdx}
    {R : DecodeIdx} {Ok : List ℕ → Prop} (hb : P.body cl = productArgsClearBody AL AR)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧
      (∀ o ∈ productArgsOutputs AL AR, g.getD o 0 = 0) ∧
      ∀ q ∈ loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g, q.2 ≤ V)
    (hout : ∀ o ∈ productArgsOutputs AL AR, o < L) (hpl : pl < L)
    (hplO : pl ∉ productArgsOutputs AL AR) (hJ : J ≤ V)
    (hG : L * (2 * (encNat V).length + 1) ≤ G) (hW : 1 ≤ W) :
    SetGlobals P w W G pl cl Ok (productArgsAt rounds A AL AR R) (fun g => g) J n := by
  have hkeys : ∀ g, (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR)
      g).map Prod.fst = productArgsOutputs AL AR := fun g => by
    rw [loadStoreWrites, List.map_map]
    exact map_fst_productArgsStores rounds AL AR
  have hback : ∀ g, Ok g → writes (productArgsAt rounds A AL AR R g)
      (loadStoreWrites [] ((productArgsOutputs AL AR).map fun o => (o, .const 0))
        (productArgsAt rounds A AL AR R g)) = g := fun g hg => by
    obtain ⟨hL, -, hz, -⟩ := hOk g hg
    have hl : loadStoreWrites [] ((productArgsOutputs AL AR).map fun o => (o, .const 0))
        (productArgsAt rounds A AL AR R g) =
        (loadStoreWrites (productArgsIns A R) (productArgsStores rounds AL AR) g).map
          fun p => (p.1, 0) := by
      rw [← hkeys g]
      simp [loadStoreWrites, Function.comp_def]
    rw [hl, productArgsAt]
    refine writes_zeros fun p hp => ?_
    have hm : p.1 ∈ productArgsOutputs AL AR := hkeys g ▸ List.mem_map_of_mem hp
    exact ⟨hL ▸ hout _ hm, hz _ hm⟩
  intro g hg
  have h := loadStoreBody_setGlobals (P := P) (w := w) (W := W) (G := G) (n := n) (J := J)
    (V := V) (L := L) (A := productArgsAt rounds A AL AR R) (Ok := Ok) hb (fun g hg => by
      obtain ⟨hL, hV, hz, hq⟩ := hOk g hg
      refine ⟨?_, ?_, ?_⟩
      · rw [productArgsAt, length_writes fun q hq' => ?_, hL]
        rw [hL]; exact hout _ (hkeys g ▸ List.mem_map_of_mem hq')
      · exact forall_mem_writes (p := (· ≤ V)) (Nat.zero_le _) hV hq
      · simp [loadStoreWrites])
    (by simpa using hout) hpl (by simp) (by simpa [Function.comp_def] using hplO) hJ hG
    (by simpa using hW) g hg
  simpa only [hback g hg] using h

/-! ### The product line on the calls of the registers -/

/-- **The line of a product descriptor on its calls.** If the left factor exists and the calls
`rL`, `rR` are the calls of the two factors at the visit `v`, the line reads the product at the
position of `rL`. -/
theorem Desc.lineDigits_of_product_calls {m : ℕ} (D : Desc m) (read : DescriptorRead m)
    (c : ℕ) (τ : RowTaskData m) (rounds N d P : ℕ) (v : DescVisitData) (x : ℕ)
    {κ : RowKind (Fin (m + 1))} (hk : D.kind = .product) (hκ : τ.kind.leftFactor rounds = some κ)
    {rL rR : RowCallData m} (hL : rL = ⟨τ.left κ, v.tableBudget, v.environment, D.left % N⟩)
    (hR : rR = ⟨τ.right (D.exponent τ.frame.a d), v.tableBudget, v.environment, D.right % N⟩) :
    D.lineDigits read c τ rounds N d P v x =
      ((read.position rL x).map fun z =>
        productDigits c P τ.stage (read.row rL x) (read.row rR z)).getD fun _ => zeroDig := by
  subst hL hR
  rw [lineDigits, hk]
  simp only [RowTaskData.resolveLeft, hκ, Option.map_some, Option.bind_some]

/-- The table budget of a visit is the budget of the descriptor. -/
theorem Desc.tableBudget_of_visitContext {m : ℕ} (D : Desc m) {p : EstimatorParams}
    {τ : RowTaskData m} {M d P : ℕ} {σ : EnvData 3} {v : DescVisitData}
    (hv : D.visitContext p τ M d P σ = some v) : v.tableBudget = D.budget τ.frame.a M d := by
  unfold visitContext at hv
  split at hv
  · cases hv; rfl
  · cases hv

/-- **The calls of the registers.** At the global registers `g` that hold the arguments of the
task `τ` and the decoded descriptor `D` and store `τ`, the writes of `productArgsBody` followed by
a move `mv` that writes the environment of the visit `v` and keeps the arguments and the suffix
stacks,
give the registers whose calls are the two calls of `D` at `v`. -/
theorem productArgs_calls {m rounds N M d P : ℕ} {A AL AR : RowArgIdx} {R : DecodeIdx}
    {Y : RowCallIdx} {D : Desc m} {p : EstimatorParams} {τ : RowTaskData m} {σ : EnvData 3}
    {κ : RowKind (Fin (m + 1))} {v : DescVisitData} {g : List ℕ} {mv : List ℕ → List ℕ}
    (hnd : (productArgsOutputs AL AR).Nodup)
    (hsfxO : ∀ r ∈ Y.stackRegs, r ∉ productArgsOutputs AL AR)
    (ht : (A.task.map fun i => g.getD i 0) = .ofTask τ) (hκ : τ.kind.leftFactor rounds = some κ)
    (hk : g.getD R.exponent 0 = D.exponent τ.frame.a d) (hM : g.getD R.budget 0 = M)
    (hd : g.getD R.slack 0 = d) (hdiff : g.getD R.diff 0 = D.diff)
    (hs : g.getD R.sign 0 = if D.sign then 1 else 0) (hl : g.getD R.left 0 = D.left)
    (hr : g.getD R.right 0 = D.right) (hN : g.getD R.ports 0 = N)
    (hv : D.visitContext p τ M d P σ = some v) (hst : Y.Stores τ σ g)
    (hmvA : ∀ r ∈ productArgsOutputs AL AR,
      (mv (productArgsAt rounds A AL AR R g)).getD r 0 =
        (productArgsAt rounds A AL AR R g).getD r 0)
    (hmvE : ∀ j, (mv (productArgsAt rounds A AL AR R g)).getD (Y.env j) 0 =
      RowCall.channelCode (v.environment j))
    (hmvS : ∀ r ∈ Y.stackRegs, (mv (productArgsAt rounds A AL AR R g)).getD r 0 =
      (productArgsAt rounds A AL AR R g).getD r 0) :
    AL.call m Y (mv (productArgsAt rounds A AL AR R g)) =
        ⟨τ.left κ, v.tableBudget, v.environment, D.left % N⟩ ∧
      AR.call m Y (mv (productArgsAt rounds A AL AR R g)) =
        ⟨τ.right (D.exponent τ.frame.a d), v.tableBudget, v.environment, D.right % N⟩ := by
  set g' := productArgsAt rounds A AL AR R g
  obtain ⟨hLt, hLb, hLp, hRt, hRb, hRp⟩ :=
    productArgs_writes (rounds := rounds) (A := A) (AL := AL) (AR := AR) (κ := κ) hnd ht hκ hk hM
      hd hdiff hs hl hr hN
  have hsfx : ∀ r ∈ Y.stackRegs, (mv g').getD r 0 = g.getD r 0 := fun r hr => by
    rw [hmvS r hr]
    refine getD_writes_of_not_mem ?_
    rw [loadStoreWrites, List.map_map]
    change r ∉ (productArgsStores rounds AL AR).map Prod.fst
    rw [map_fst_productArgsStores]
    exact hsfxO r hr
  have hkeep : ∀ i ∈ productArgsOutputs AL AR, (mv g').getD i 0 = g'.getD i 0 := hmvA
  have hmapL : (AL.task.map fun i => (mv g').getD i 0) = AL.task.map fun i => g'.getD i 0 :=
    RowTaskArgs.map_congr fun i hi => hkeep i (by simp [productArgsOutputs, hi])
  have hmapR : (AR.task.map fun i => (mv g').getD i 0) = AR.task.map fun i => g'.getD i 0 :=
    RowTaskArgs.map_congr fun i hi => hkeep i (by simp [productArgsOutputs, hi])
  have hb := D.tableBudget_of_visitContext hv
  constructor
  · refine RowArgIdx.call_of_stores (hmapL.trans hLt) ?_ ?_
      (hst.left κ hmvE hsfx)
    · rw [hkeep _ (by simp [productArgsOutputs]), hb]; exact hLb
    · rw [hkeep _ (by simp [productArgsOutputs])]; exact hLp
  · refine RowArgIdx.call_of_stores (hmapR.trans hRt) ?_ ?_
      (hst.right _ hmvE hsfx)
    · rw [hkeep _ (by simp [productArgsOutputs]), hb]; exact hRb
    · rw [hkeep _ (by simp [productArgsOutputs])]; exact hRp

/-- **The product line with its calls set up.** The procedure `self` writes the arguments of the
two calls (`st`, `cl`: `productArgsBody` and its clearing), moves the environment (`mvSt`, `mvCl`),
and asks the product line `line` on the calls of the registers. If at the registers so set the
calls are the two calls of the descriptor at the visit `v` and the cursor is unchanged, `self`
answers the line of the descriptor. -/
theorem productCall_digitProc {m : ℕ} {read : DescriptorRead m} {Y : RowCallIdx}
    {AL AR : RowArgIdx} {self inner st cl mvSt mvCl line pl J D b n c rounds N d P' : ℕ}
    {Ok Ok₁ Ok₂ : List ℕ → Prop} {F mv : List ℕ → List ℕ} {Dd : Desc m} {τ : RowTaskData m}
    {κ : RowKind (Fin (m + 1))} {v : DescVisitData}
    (hself : P.body self = setBody st inner cl) (hinner : P.body inner = setBody mvSt line mvCl)
    (hst : SetGlobals P w W G pl st Ok (fun g => g) F J n)
    (hcl : SetGlobals P w W G pl cl Ok F (fun g => g) J n)
    (hmv : SetGlobals P w W G pl mvSt Ok₁ (fun g => g) mv J n)
    (hmvb : SetGlobals P w W G pl mvCl Ok₁ mv (fun g => g) J n)
    (hline : DigitProc P w W G pl line Ok₂ (fun g t =>
      (((read.position (AL.call m Y g) (Y.curAt g)).map fun z =>
        productDigits c P' τ.stage (read.row (AL.call m Y g) (Y.curAt g))
          (read.row (AR.call m Y g) z)).getD (fun _ => zeroDig) t).val) J D b)
    (hOk₁ : ∀ g, Ok g → Ok₁ (F g)) (hOk₂ : ∀ g, Ok₁ g → Ok₂ (mv g))
    (hk : Dd.kind = .product) (hκ : τ.kind.leftFactor rounds = some κ)
    (hcalls : ∀ g, Ok g →
      AL.call m Y (mv (F g)) = ⟨τ.left κ, v.tableBudget, v.environment, Dd.left % N⟩ ∧
        AR.call m Y (mv (F g)) =
          ⟨τ.right (Dd.exponent τ.frame.a d), v.tableBudget, v.environment, Dd.right % N⟩)
    (hcur : ∀ g, Ok g → Y.curAt (mv (F g)) = Y.curAt g) (hW : 18 ≤ W) :
    DigitProc P w W G pl self Ok
      (fun g t => (Dd.lineDigits read c τ rounds N d P' v (Y.curAt g) t).val) J D
      (max (max b n + 10) n + 10) := by
  have hi := setBody_digitProc (x := fun g t =>
      (((read.position (AL.call m Y g) (Y.curAt g)).map fun z =>
        productDigits c P' τ.stage (read.row (AL.call m Y g) (Y.curAt g))
          (read.row (AR.call m Y g) z)).getD (fun _ => zeroDig) t).val)
    hinner hmv hmvb hline hOk₂ (fun _ _ => isSignedStream_val _) hW
  have ho := setBody_digitProc hself hst hcl hi hOk₁ (fun _ _ => isSignedStream_val _) hW
  intro g hg j hj
  obtain ⟨hL, hR⟩ := hcalls g hg
  convert ho g hg j hj using 5
  dsimp only
  rw [Desc.lineDigits_of_product_calls Dd read c τ rounds N d P' v (Y.curAt g) hk hκ hL hR,
    hcur g hg]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
