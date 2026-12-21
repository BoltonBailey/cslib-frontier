/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMLayout
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Scaling
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Word-RAM scaling context, refine memory invariant, and initial saturation (`saturateCode`)

Defines the shared Word-RAM representation invariants (`ScalingCtx`, `RefineMemRep`), signed-op
frame helpers (`exec_signedSub_pi_mod2`, `exec_exCellSignedOp`), and proves `saturateCode_spec`:
initializing excesses, current-arc cursors, topological order `[0, …, N - 1]`, and saturating
every negative-reduced-cost arc (`saturateNeg`) in `O(N²)` instructions via `exec_loop_2d`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM
open Cslib.WordRAM.Signed

/-! ### Uniform scaling context and `RefineState` memory invariant -/

/-- Uniform parameter bounds shared by Phase I (`phase1Network inst`) and Phase II
(`inst.toCostNetwork`), allowing a single Word-RAM proof of `refineCode` and `costScaleCode`. -/
structure ScalingCtx (inst : CostFlowInstance) (N : ℕ) (M : CostNetwork (Fin N) ℤ) : Prop where
  /-- Original instance has at least one vertex. -/
  hn_pos : 0 < inst.n
  /-- Active phase network has at least one vertex. -/
  hN_pos : 0 < N
  /-- Active vertex count fits within the `(inst.n + 1)` workspace stride. -/
  hN_le : N ≤ inst.n + 1
  /-- Maximum scaled cost bound in terms of `inst.maxAbsCost`. -/
  hmaxSc_bound : maxScaledCost M ≤ (inst.n + 2) * (inst.maxAbsCost + 1)
  /-- Potential plus scaled-cost envelope fitting within the signed cost word bound. -/
  hpi_bound : ∀ k : ℕ, k ≤ 6 * N * maxScaledCost M →
    k + maxScaledCost M ≤ (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1)
  /-- Arc capacity envelope fitting within the excess word bound. -/
  hcap_bound : ∀ u v : Fin N, M.cap u v ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap
  /-- Vertex excess envelope for any pseudoflow on `scaledNetwork M`. -/
  hex_bound : ∀ (f : Pseudoflow (scaledNetwork M)) (v : Fin N),
    (f.excess v).natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap

theorem scaledCost_natAbs_le_maxScaledCost {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    (u v : Fin N) : ((scaledNetwork M).cost u v).natAbs ≤ maxScaledCost M :=
  Finset.le_sup (f := fun p : Fin N × Fin N => ((scaledNetwork M).cost p.fst p.snd).natAbs)
    (Finset.mem_univ (u, v))

/-- Full memory representation of a `RefineState (scaledNetwork M)` across workspace arrays. -/
structure RefineMemRep (n N : ℕ) (M : CostNetwork (Fin N) ℤ)
    (f : Pseudoflow (scaledNetwork M)) (π : Fin N → ℤ) (cur : Fin N → ℕ)
    (ord : List (Fin N)) (mem : ℕ → ℕ) : Prop where
  /-- Capacity matrix stored row-major at `capAddr n`. -/
  hcap : ∀ u v : Fin N, mem (capAddr n + (u.val * N + v.val)) = M.cap u v
  /-- Signed-encoded scaled cost matrix stored row-major at `scCostAddr n`. -/
  hcost : ∀ u v : Fin N,
    mem (scCostAddr n + (u.val * N + v.val)) = Signed.encode ((scaledNetwork M).cost u v)
  /-- Pseudoflow matrix stored row-major at `flowAddr n`. -/
  hflow : ∀ u v : Fin N, mem (flowAddr n + (u.val * N + v.val)) = f.toFun u v
  /-- Signed-encoded excess vector stored at `exAddr n`. -/
  hex : ∀ v : Fin N, mem (exAddr n + v.val) = Signed.encode (f.excess v)
  /-- Signed-encoded potential vector stored at `piAddr n`. -/
  hpi : ∀ v : Fin N, mem (piAddr n + v.val) = Signed.encode (π v)
  /-- Current-arc cursor vector stored at `curAddr n`. -/
  hcur : ∀ v : Fin N, mem (curAddr n + v.val) = cur v
  /-- Topological vertex order stored at `ordAddr n`. -/
  hord : ∀ (i : ℕ) (_hi : i < N) (v : Fin N), ord[i]? = some v → mem (ordAddr n + i) = v.val

theorem RefineMemRep.of_agree_lt_pi {n N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {f : Pseudoflow (scaledNetwork M)} {π π' : Fin N → ℤ} {cur cur' : Fin N → ℕ}
    {ord ord' : List (Fin N)} {m m' : ℕ → ℕ}
    (hrep : RefineMemRep n N M f π cur ord m) (hN : N ≤ n + 1)
    (hlt : ∀ a < piAddr n, m' a = m a)
    (hpi' : ∀ z : Fin N, m' (piAddr n + z.val) = Signed.encode (π' z))
    (hcur' : ∀ z : Fin N, m' (curAddr n + z.val) = cur' z)
    (hord' : ∀ i < N, ∀ z : Fin N, ord'[i]? = some z → m' (ordAddr n + i) = z.val) :
    RefineMemRep n N M f π' cur' ord' m' := by
  have hwr : WorkRep n N M ⟨f.toFun, f.le_cap⟩ m' :=
    WorkRep.of_agree_lt_ex ⟨hrep.hcap, hrep.hcost, hrep.hflow⟩ hN fun a ha =>
      hlt a (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))
  exact ⟨hwr.hcap, hwr.hcost, hwr.hflow,
    fun z => (hlt _ (Nat.add_lt_add_left (z.isLt.trans_le hN) (exAddr n))).trans (hrep.hex z),
    hpi', hcur', hord'⟩

theorem RefineMemRep.update_cur {n N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ}
    {ord : List (Fin N)} {m : ℕ → ℕ}
    (hrep : RefineMemRep n N M f π cur ord m) (hN : N ≤ n + 1) (u : Fin N) (c' : ℕ) :
    RefineMemRep n N M f π (Function.update cur u c') ord
      (Function.update m (curAddr n + u.val) c') :=
  hrep.of_agree_lt_pi hN
    (fun _ ha => Function.update_of_ne (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le ha ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))) c' m)
    (fun z => (Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (z.isLt.trans_le hN) (piAddr n)) (Nat.le_add_right _ _))) c' m).trans
      (hrep.hpi z))
    (fun z => by
      by_cases hzu : z = u
      · subst hzu
        simp only [Function.update_self]
      · rw [Function.update_of_ne (fun h => hzu (Fin.ext (Nat.add_left_cancel h))),
          Function.update_of_ne hzu]
        exact hrep.hcur z)
    (fun i hi z hget => (Function.update_of_ne
      (Ne.symm (cur_ne_ord (u.isLt.trans_le hN))) c' m).trans (hrep.hord i hi z hget))

/-! ### Shared word-fit and signed-arithmetic frame helpers -/

section SharedHelpers

theorem fits_of_le_two_maxScaledCost {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {v : ℕ} (hv : v ≤ 2 * maxScaledCost M + 1) :
    Fits w v := by
  have h1 : 2 * maxScaledCost M ≤
      2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) := by
    rw [Nat.mul_assoc (2 * (12 * inst.n + 14))]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)) hctx.hmaxSc_bound
  exact fits_val_of_cost_bound hw hctx.hn_pos (hv.trans (Nat.add_le_add h1 (Nat.le_succ 1)))

theorem signedOp_ctx_frame {inst : CostFlowInstance} {x₁ y₁ : Data 38}
    (hx₁ : CtxInv inst x₁) (hfr : Signed.Frame x₁ y₁) :
    CtxInv inst y₁ ∧ y₁.mem = x₁.mem ∧ RegFrame signedScratchRegs x₁ y₁ :=
  ⟨hx₁.of_delimit hfr, hfr.1, RegFrame.of_signedFrame hfr⟩

private theorem exec_signedOp_with_ctx {inst : CostFlowInstance} {w k : ℕ}
    {op : Code .standard 38} {x₀ x₁ : Data 38} {res : ℤ}
    (hx₁_ctx : CtxInv inst x₁) (hx₁_mem : x₁.mem = x₀.mem)
    (hop : ∃ y₁, ExecWithin w op x₁ y₁ k ∧ y₁.regs Signed.result = Signed.encode res ∧
      Signed.Frame x₁ y₁) :
    ∃ y₁, ExecWithin w op x₁ y₁ k ∧ CtxInv inst y₁ ∧ y₁.mem = x₀.mem ∧
      y₁.regs Signed.result = Signed.encode res ∧ RegFrame signedScratchRegs x₁ y₁ := by
  obtain ⟨y₁, hex, hres, hfr⟩ := hop
  obtain ⟨hyc, hym, hfr'⟩ := signedOp_ctx_frame hx₁_ctx hfr
  exact ⟨y₁, hex, hyc, hym.trans hx₁_mem, hres, hfr'⟩

theorem exec_signedSub_ctx_3set {inst : CostFlowInstance} {w : ℕ}
    (hw : Fits w inst.wordBound) {x : Data 38} (hx : CtxInv inst x)
    {r₁ r₂ r₃ : Fin 38} (hr₁ : r₁.val < 9 ∨ 23 ≤ r₁.val) (hr₂ : r₂.val < 9 ∨ 23 ≤ r₂.val)
    (hr₃ : r₃.val < 9 ∨ 23 ≤ r₃.val) {v₁ v₂ v₃ : ℕ} {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x₁ : Data 38) (hx₁ : x₁ = ((x.set r₁ v₁).set r₂ v₂).set r₃ v₃)
    (hl : x₁.regs Signed.left = Signed.encode a) (hr : x₁.regs Signed.right = Signed.encode b) :
    ∃ y₁, ExecWithin w Signed.subtract x₁ y₁ 17 ∧ CtxInv inst y₁ ∧ y₁.mem = x.mem ∧
      y₁.regs Signed.result = Signed.encode (a - b) ∧ RegFrame signedScratchRegs x₁ y₁ :=
  exec_signedOp_with_ctx (x₀ := x) (hx₁ ▸ ((hx.set hr₁ _).set hr₂ _).set hr₃ _)
    (hx₁ ▸ rfl) (exec_signedSub_w hw ha hb x₁ hl hr)

theorem fits_arc_addrs (inst : CostFlowInstance) {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) (a b : Fin N) :
    Fits w (a.val * N) ∧ Fits w (a.val * N + b.val) ∧
    Fits w (capAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (scCostAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (flowAddr inst.n + (a.val * N + b.val)) ∧
    Fits w (piAddr inst.n + a.val) ∧ Fits w (piAddr inst.n + b.val) := by
  have hidx : a.val * N + b.val ≤ (inst.n + 1) * (inst.n + 1) :=
    (List.mul_add_lt_sq a.isLt b.isLt).le.trans (Nat.mul_le_mul hctx.hN_le hctx.hN_le)
  exact ⟨fits_addr_of_le_sq hw ((Nat.le_add_right _ _).trans hidx), fits_addr_of_le_sq hw hidx,
    fits_capAddr_add hw hidx, fits_scCostAddr_add hw hidx, fits_flowAddr_add hw hidx,
    fits_piAddr_add hw (a.isLt.le.trans hctx.hN_le),
    fits_piAddr_add hw (b.isLt.le.trans hctx.hN_le)⟩

theorem exec_signedSub_pi_mod2 (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) {x₁ : Data 38} (hx₁ : CtxInv inst x₁)
    {v : ℕ} (hv : x₁.regs rV = v) (hf_piv : Fits w (piAddr inst.n + v))
    {r1 pv : ℤ} (hr1_sf : GenericRAM.Signed.Fits (w - 2) r1)
    (hpv_sf : GenericRAM.Signed.Fits (w - 2) pv)
    (hres : x₁.regs Signed.result = Signed.encode r1)
    (hpv_m : x₁.mem (piAddr inst.n + v) = Signed.encode pv) :
    ∃ y, ExecWithin w subPiVMod2Code x₁ y 21 ∧
      CtxInv inst y ∧ y.mem = x₁.mem ∧
      RegFrame (rAddr :: rEx :: signedScratchRegs) x₁ y ∧
      y.regs Signed.result = Signed.encode (r1 - pv) ∧
      y.regs rEx = if r1 - pv < 0 then 1 else 0 := by
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [subPiVMod2Code, hres, hx₁.hbasePi, hv, hpv_m, hf_piv]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hy₂_res, hf₂⟩ := exec_signedSub_ctx_3set hw hx₁
    (Or.inl (Nat.le_of_ble_eq_true rfl)) (Or.inr (Nat.le_of_ble_eq_true rfl))
    (Or.inl (Nat.le_of_ble_eq_true rfl)) hr1_sf hpv_sf x₂ hx₂
    (hx₂ ▸ by wram_simp) (hx₂ ▸ by wram_simp)
  have hf_mod : Fits w (if r1 - pv < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw
      (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_left 32 _))
  refine WP.of_execWithin hy₂_ex ?_
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [hy₂_res, hy₂_ctx.hcTwo, Signed.encode_mod_two, hf_mod]
  refine ⟨by ctxPreserve, hy₂_mem, fun r hr => ?_, by wram_simp [hy₂_res], by wram_simp⟩
  simp only [List.mem_cons, not_or] at hr
  have hl : r ≠ Signed.left := fun h => hr.2.2 (h ▸ List.mem_cons_self)
  have hrg : r ≠ Signed.right := fun h => hr.2.2 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  rw [Data.set_regs_of_ne hr.2.1, hf₂ r hr.2.2, hx₂,
    Data.set_regs_of_ne hrg, Data.set_regs_of_ne hr.1, Data.set_regs_of_ne hl]

/-- Single-vertex signed update of `baseEx[rVtx]` by `±rAmt` via `op` (`Signed.add`/`subtract`). -/
theorem exec_exCellSignedOp (inst : CostFlowInstance) {w k : ℕ}
    {rVtx rAmt : Fin 38} {vIdx δ : ℕ} {exv res : ℤ}
    {op : Code .standard 38} {x : Data 38} (hx : CtxInv inst x)
    (hv : x.regs rVtx = vIdx) (hamt : x.regs rAmt = δ)
    (hmem : x.mem (exAddr inst.n + vIdx) = Signed.encode exv)
    (hf_ex : Fits w (exAddr inst.n + vIdx)) (hf_2d : Fits w (δ + δ))
    (hrAmt_ne_a : rAmt ≠ rAddr := by decide) (hrAmt_ne_l : rAmt ≠ Signed.left := by decide)
    (hop : ∀ s, s.regs Signed.left = Signed.encode exv →
      s.regs Signed.right = Signed.encode (δ : ℤ) →
      ∃ t, ExecWithin w op s t k ∧ t.regs Signed.result = Signed.encode res ∧ Signed.Frame s t) :
    ∃ y, ExecWithin w (exUpdateCode rVtx rAmt op) x y (k + 4) ∧
      CtxInv inst y ∧ RegFrame (rAddr :: signedScratchRegs) x y ∧
      y.mem = Function.update x.mem (exAddr inst.n + vIdx) (Signed.encode res) := by
  have h2d_enc : δ + δ = Signed.encode (δ : ℤ) := (Signed.encode_natCast_eq_add_self δ).symm
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [exUpdateCode, hx.hbaseEx, hv, hmem, hamt, hf_ex, hf_2d,
    hrAmt_ne_a, hrAmt_ne_l]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁_ctx : CtxInv inst x₁ := hx₁ ▸ by ctxPreserve
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ :=
    exec_signedOp_with_ctx (x₀ := x) hx₁_ctx (hx₁ ▸ rfl)
      (hop x₁ (hx₁ ▸ by wram_simp) (hx₁ ▸ by wram_simp [h2d_enc]))
  have hy₁_addr : y₁.regs rAddr = exAddr inst.n + vIdx := by
    rw [hf₁.apply rAddr (notMem rfl), hx₁]
    wram_simp
  refine WP.of_execWithin hy₁_ex ?_
  wram_exec (disch := first | assumption | exact Nat.le_refl _) [hy₁_addr, hy₁_res]
  have hge_ex := capAddr_le_exAddr inst.n vIdx
  refine ⟨by ctxPreserve, fun r hr => ?_, by rw [Data.write_mem, hy₁_mem]⟩
  simp only [List.mem_cons, not_or] at hr
  have hl : r ≠ Signed.left := fun h => hr.2 (h ▸ List.mem_cons_self)
  have hrg : r ≠ Signed.right := fun h => hr.2 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  rw [Data.write_regs, hf₁ r hr.2, hx₁, Data.set_regs_of_ne hrg, Data.set_regs_of_ne hl,
    Data.set_regs_of_ne hr.1]

theorem curAddr_fits_ge (inst : CostFlowInstance) {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) (u : Fin N) :
    Fits w (curAddr inst.n + u.val) ∧ capAddr inst.n ≤ curAddr inst.n + u.val :=
  ⟨fits_curAddr_add hw (u.isLt.le.trans hctx.hN_le), capAddr_le_curAddr inst.n u.val⟩

theorem signed_fits_of_scaling_cost {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {z : ℤ}
    (hz : z.natAbs ≤ 6 * N * maxScaledCost M + maxScaledCost M) :
    GenericRAM.Signed.Fits (w - 2) z :=
  signed_fits_cost_bound hw hctx.hn_pos (hz.trans (hctx.hpi_bound _ le_rfl))

theorem signed_fits_arc_rc_parts {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) {π : Fin N → ℤ}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M) (a b u v : Fin N) :
    GenericRAM.Signed.Fits (w - 2) ((scaledNetwork M).cost a b) ∧
    GenericRAM.Signed.Fits (w - 2) (π u) ∧
    GenericRAM.Signed.Fits (w - 2) ((scaledNetwork M).cost a b + π u) ∧
    GenericRAM.Signed.Fits (w - 2) (π u - (scaledNetwork M).cost a b) ∧
    GenericRAM.Signed.Fits (w - 2) (π v) := by
  have hc := scaledCost_natAbs_le_maxScaledCost M a b
  exact ⟨signed_fits_of_scaling_cost hw hctx (hc.trans (Nat.le_add_left _ _)),
    signed_fits_of_scaling_cost hw hctx ((hpi_abs u).trans (Nat.le_add_right _ _)),
    signed_fits_of_scaling_cost hw hctx
      ((Int.natAbs_add_le _ _).trans ((Nat.add_comm _ _).le.trans (Nat.add_le_add (hpi_abs u) hc))),
    signed_fits_of_scaling_cost hw hctx
      ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hpi_abs u) hc)),
    signed_fits_of_scaling_cost hw hctx ((hpi_abs v).trans (Nat.le_add_right _ _))⟩

end SharedHelpers

/-! ### Initial saturation (`saturateCode`) -/

section Saturate

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem satInitLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ} {x : Data 38}
    (hx : CtxInv inst x) (hrN : x.regs rN = N) (hrIdx : x.regs rIdx = 0)
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rN) satInitBody) x y (9 * N + 2) ∧
      CtxInv inst y ∧ RegFrame [rIdx, rAddr] x y ∧
      RefineMemRep inst.n N M (ofFlow f₀) π₀ (fun _ => 0) (List.finRange N) y.mem := by
  have hN1 := hctx.hN_le
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ RegFrame [rIdx, rAddr] x s ∧
    WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ s.mem ∧
    (∀ v : Fin N, s.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) ∧
    (∀ i < k, s.mem (exAddr inst.n + i) = 0 ∧ s.mem (curAddr inst.n + i) = 0 ∧
      s.mem (ordAddr inst.n + i) = i)
  obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rep, hy_pi, hy_init⟩ :=
    exec_loop_count_zero w satInitBody rIdx 7 P
      (fun _ _ h => (h.2.1.apply rN (notMem rfl)).trans hrN)
      (fun k s hlt hk ⟨hsc, hsfr, hsrep, hspi, hsinit⟩ => by
        have hk1 : k < inst.n + 1 := hlt.trans_le hN1
        have hge_ex := capAddr_le_exAddr inst.n k
        have hge_cur := capAddr_le_curAddr inst.n k
        have hge_ord := capAddr_le_ordAddr inst.n k
        wram_exec (disch := first | assumption | exact Nat.le_refl _)
          [satInitBody, hk, hsc.hbaseEx, hsc.hbaseCur, hsc.hbaseOrd, hsc.hcZero, hsc.hcOne,
            fits_exAddr_add hw hk1.le, fits_curAddr_add hw hk1.le, fits_ordAddr_add hw hk1.le,
            fits_of_le_succ_n hw (Nat.succ_le_of_lt hk1)]
        refine ⟨⟨by ctxPreserve, by regFrame,
          hsrep.of_agree_lt_ex hN1 fun _ ha => by
            have hne {a} (h : exAddr inst.n ≤ a) := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha h)
            simp only [Data.set_mem, Data.write_mem_of_ne (hne (exAddr_le_ordAddr inst.n k)),
              Data.write_mem_of_ne (hne (exAddr_le_curAddr inst.n k)),
              Data.write_mem_of_ne (hne (Nat.le_add_right _ k))],
          fun v => by
            have hv1 := Nat.add_lt_add_left (v.isLt.trans_le hN1) (piAddr inst.n)
            have hne {a} (h : curAddr inst.n ≤ a) := Nat.ne_of_lt (Nat.lt_of_lt_of_le hv1 h)
            simpa only [Data.set_mem, Data.write_mem_of_ne (hne (curAddr_le_ordAddr inst.n k)),
              Data.write_mem_of_ne (hne (Nat.le_add_right _ k)),
              Data.write_mem_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
                (Nat.add_lt_add_left hk1 (exAddr inst.n)) (Nat.le_add_right (piAddr inst.n) _)))]
              using hspi v,
          fun i hi => by
            simpa only [Data.set_mem, Data.write_mem] using
              triple_write_step hlt (fun _ _ ha _ => ex_ne_cur (ha.trans_le hN1))
                (fun _ _ ha _ => ex_ne_ord (ha.trans_le hN1))
                (fun _ _ ha _ => cur_ne_ord (ha.trans_le hN1))
                hsinit rfl rfl rfl i hi⟩, by wram_simp⟩)
      hrIdx ⟨hx, RegFrame.refl x, hrep, hpi, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨y, hy_ex.mono (Nat.mul_comm N 9 ▸ Nat.le_refl _), hy_c, hy_fr,
    ⟨hy_rep.hcap, hy_rep.hcost, hy_rep.hflow,
      fun v => (by
        change (scaledNetwork M).balance v + (∑ u : Fin N, (f₀ u v : ℤ)) -
          (∑ w : Fin N, (f₀ v w : ℤ)) = 0
        rw [← f₀.balance_eq v, sub_add_cancel, sub_self] : (ofFlow f₀).excess v = 0).symm ▸
        (hy_init v.val v.isLt).1,
      hy_pi, fun v => (hy_init v.val v.isLt).2.1, fun i hi v hget => by
        rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange,
          Option.some.injEq] at hget
        exact hget ▸ (hy_init i hi).2.2⟩⟩

/-- Update pseudoflow `f` at a single ordered pair `(u, v)` to `val ≤ M.cap u v`. -/
private def setArcFlow {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u v : Fin N) (val : ℕ) (hval : val ≤ M.cap u v) : Pseudoflow M where
  toFun x y := if x = u ∧ y = v then val else f.toFun x y
  le_cap x y := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact hval
    · exact f.le_cap x y

private theorem setArcFlow_excess {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u v : Fin N) (val : ℕ) (hval : val ≤ M.cap u v) (x : Fin N) :
    (setArcFlow f u v val hval).excess x =
      f.excess x + (if x = v then (val : ℤ) - (f.toFun u v : ℤ) else 0) -
        (if x = u then (val : ℤ) - (f.toFun u v : ℤ) else 0) := by
  have hcoe : ∀ a b : Fin N, ((setArcFlow f u v val hval).toFun a b : ℤ) =
      (f.toFun a b : ℤ) + (if a = u ∧ b = v then (val : ℤ) - (f.toFun u v : ℤ) else 0) :=
    fun a b => by
    unfold setArcFlow
    dsimp only
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact (add_sub_cancel _ _).symm
    · exact (add_zero _).symm
  unfold Pseudoflow.excess
  simp only [hcoe, Finset.sum_add_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
  omega

private theorem satCellCalc_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val) :
    ∃ y, ExecWithin w satCellCalc x y 44 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      RegFrame (rIdx :: rAddr :: rEx :: signedScratchRegs) x y ∧
      y.regs rIdx = u.val * N + v.val ∧
      y.regs Signed.result = Signed.encode (reducedCost (scaledNetwork M) π u v) ∧
      y.regs rEx = if reducedCost (scaledNetwork M) π u v < 0 then 1 else 0 := by
  obtain ⟨hf1, hf2, -, hf3, -, hf4, hf5⟩ := fits_arc_addrs inst hw hctx u v
  obtain ⟨hc_sf, hpu_sf, hsum_sf, -, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs u v u v
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [satCellCalc, hrU, hrN, hrV, hx.hbaseScCost, hrep.hcost u v,
    hx.hbasePi, hrep.hpi u, hf1, hf2, hf3, hf4]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁_ctx : CtxInv inst x₁ := hx₁ ▸ by ctxPreserve
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ :=
    exec_signedOp_with_ctx (x₀ := x) hx₁_ctx (hx₁ ▸ rfl)
      (exec_signedAdd_w hw hc_sf hpu_sf x₁ (hx₁ ▸ by wram_simp) (hx₁ ▸ by wram_simp))
  have hy₁_v : y₁.regs rV = v.val := by
    rw [hf₁.apply rV (notMem rfl), hx₁]
    wram_simp [hrV]
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hfr₂, hy₂_res, hy₂_exr⟩ :=
    exec_signedSub_pi_mod2 inst hw hy₁_ctx hy₁_v hf5 hsum_sf hpv_sf hy₁_res (hy₁_mem ▸ hrep.hpi v)
  have hfr_x₁ : RegFrame (rIdx :: rAddr :: signedScratchRegs) x x₁ := hx₁ ▸ by regFrame
  have hfr : RegFrame (rIdx :: rAddr :: rEx :: signedScratchRegs) x y₂ :=
    ((hfr_x₁.mono (subMem rfl)).trans (hf₁.mono (subMem rfl))).trans (hfr₂.mono (subMem rfl))
  refine WP.of_execWithin hy₁_ex (WP.of_execWithin hy₂_ex ⟨Nat.le_of_ble_eq_true rfl,
    hy₂_ctx, hy₂_mem.trans hy₁_mem, hfr, ?_, hy₂_res, hy₂_exr⟩)
  rw [hfr₂.apply rIdx (notMem rfl), hf₁.apply rIdx (notMem rfl), hx₁]
  wram_simp

private theorem satCellExUpdate_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) (huv : u ≠ v) (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v)
    (δ : ℕ) (hδ_bound : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap)
    (isNeg : Bool)
    (hdiff : (val : ℤ) - (f.toFun u v : ℤ) = if isNeg then (δ : ℤ) else -(δ : ℤ))
    {x : Data 38} (hx : CtxInv inst x)
    (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val) (hrDel : x.regs rDelta = δ)
    (hcap : ∀ a b : Fin N, x.mem (capAddr inst.n + (a.val * N + b.val)) = M.cap a b)
    (hcost : ∀ a b : Fin N,
      x.mem (scCostAddr inst.n + (a.val * N + b.val)) =
        Signed.encode ((scaledNetwork M).cost a b))
    (hflow : ∀ a b : Fin N,
      x.mem (flowAddr inst.n + (a.val * N + b.val)) = (setArcFlow f u v val hval).toFun a b)
    (hex : ∀ z : Fin N, x.mem (exAddr inst.n + z.val) = Signed.encode (f.excess z))
    (hpi : ∀ z : Fin N, x.mem (piAddr inst.n + z.val) = Signed.encode (π z))
    (hcur : ∀ z : Fin N, x.mem (curAddr inst.n + z.val) = cur z)
    (hord : ∀ (i : ℕ) (_hi : i < N) (z : Fin N), ord[i]? = some z →
      x.mem (ordAddr inst.n + i) = z.val) :
    ∃ y, ExecWithin w (if isNeg then satCellNegEx else satCellPosEx) x y 46 ∧
      CtxInv inst y ∧ RegFrame (rAddr :: signedScratchRegs) x y ∧
      RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
  have hN1 := hctx.hN_le
  have hf_2d : Fits w (δ + δ) := fits_val_of_ex_bound hw (by
    simpa only [← Nat.two_mul, ← Nat.mul_assoc] using
      (Nat.mul_le_mul_left 2 hδ_bound).trans (Nat.le_add_right _ 2))
  have hd_sf : GenericRAM.Signed.Fits (w - 2) (δ : ℤ) :=
    signed_fits_ex_bound hw (by simpa only [Int.natAbs_natCast] using hδ_bound)
  have hexec_pair (op1 op2 : Code .standard 38) (k1 k2 : ℕ) (hk : k1 + 4 + (k2 + 4) ≤ 46)
      (r1 r2 : ℤ)
      (h1 : ∀ s, s.regs Signed.left = Signed.encode (f.excess u) →
        s.regs Signed.right = Signed.encode (δ : ℤ) →
        ∃ t, ExecWithin w op1 s t k1 ∧ t.regs Signed.result = Signed.encode r1 ∧ Signed.Frame s t)
      (h2 : ∀ s, s.regs Signed.left = Signed.encode (f.excess v) →
        s.regs Signed.right = Signed.encode (δ : ℤ) →
        ∃ t, ExecWithin w op2 s t k2 ∧ t.regs Signed.result = Signed.encode r2 ∧ Signed.Frame s t)
      (hr1 : r1 = f.excess u - (if isNeg then (δ : ℤ) else -(δ : ℤ)))
      (hr2 : r2 = f.excess v + (if isNeg then (δ : ℤ) else -(δ : ℤ))) :
      ∃ y, ExecWithin w ((exUpdateCode rU rDelta op1).seq (exUpdateCode rV rDelta op2)) x y 46 ∧
        CtxInv inst y ∧ RegFrame (rAddr :: signedScratchRegs) x y ∧
        RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
    obtain ⟨y₁, hy₁_ex, hy₁_ctx, hf₁, hy₁_mem⟩ :=
      exec_exCellSignedOp inst (rVtx := rU) (rAmt := rDelta) hx hrU hrDel (hex u)
        (fits_exAddr_add hw (u.isLt.le.trans hN1)) hf_2d
        (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl))
        (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl)) h1
    obtain ⟨y₂, hy₂_ex, hy₂_ctx, hf₂, hy₂_mem⟩ :=
      exec_exCellSignedOp inst (rVtx := rV) (rAmt := rDelta) hy₁_ctx
        ((hf₁.apply rV (notMem rfl)).trans hrV) ((hf₁.apply rDelta (notMem rfl)).trans hrDel)
        (by rw [hy₁_mem,
          Function.update_of_ne (fun h => huv (Fin.ext (Nat.add_left_cancel h)).symm), hex v])
        (fits_exAddr_add hw (v.isLt.le.trans hN1)) hf_2d
        (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl))
        (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl)) h2
    have hmout : ∀ a, a < exAddr inst.n ∨ piAddr inst.n ≤ a → y₂.mem a = x.mem a := fun a ha => by
      have hne : ∀ z : Fin N, a ≠ exAddr inst.n + z.val := fun z => ha.elim
        (fun hlt => Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
        (fun hge => Nat.ne_of_gt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (z.isLt.trans_le hN1) (exAddr inst.n)) hge))
      rw [hy₂_mem, Function.update_of_ne (hne v), hy₁_mem, Function.update_of_ne (hne u)]
    have hwrep := WorkRep.of_agree_lt_ex (M := M)
      (f := ⟨(setArcFlow f u v val hval).toFun, (setArcFlow f u v val hval).le_cap⟩)
      ⟨hcap, hcost, hflow⟩ hN1 fun a ha => hmout a (Or.inl ha)
    refine ⟨y₂, (hy₁_ex.seq hy₂_ex).mono hk, hy₂_ctx, hf₁.trans hf₂,
      ⟨hwrep.hcap, hwrep.hcost, hwrep.hflow, fun z => ?_,
        fun z => (hmout _ (Or.inr (Nat.le_add_right _ _))).trans (hpi z),
        fun z => (hmout _ (Or.inr (piAddr_le_curAddr inst.n z.val))).trans (hcur z),
        fun i hi z hget =>
          (hmout _ (Or.inr (piAddr_le_ordAddr inst.n i))).trans (hord i hi z hget)⟩⟩
    rw [setArcFlow_excess f u v val hval z, hdiff, hy₂_mem]
    by_cases hzv : z = v
    · simp [hzv, huv.symm, hr2]
    · rw [Function.update_of_ne (fun h => hzv (Fin.ext (Nat.add_left_cancel h))), hy₁_mem]
      by_cases hzu : z = u
      · simp [hzu, huv, hr1]
      · simp [Function.update_of_ne (fun h => hzu (Fin.ext (Nat.add_left_cancel h))),
          hex z, hzv, hzu]
  cases isNeg
  · exact hexec_pair Signed.add Signed.subtract 15 17 (Nat.le_of_ble_eq_true rfl)
      (f.excess u + δ) (f.excess v - δ)
      (exec_signedAdd_w hw (signed_fits_ex_bound hw (hctx.hex_bound f u)) hd_sf)
      (exec_signedSub_w hw (signed_fits_ex_bound hw (hctx.hex_bound f v)) hd_sf)
      (by simp [sub_neg_eq_add]) (by simp [sub_eq_add_neg])
  · exact hexec_pair Signed.subtract Signed.add 17 15 (Nat.le_of_ble_eq_true rfl)
      (f.excess u - δ) (f.excess v + δ)
      (exec_signedSub_w hw (signed_fits_ex_bound hw (hctx.hex_bound f u)) hd_sf)
      (exec_signedAdd_w hw (signed_fits_ex_bound hw (hctx.hex_bound f v)) hd_sf) rfl rfl

private def satUpdateArc {N : ℕ} (M : CostNetwork (Fin N) ℤ) (π : Fin N → ℤ)
    (f : Pseudoflow (scaledNetwork M)) (u v : Fin N) : Pseudoflow (scaledNetwork M) :=
  let rc := reducedCost (scaledNetwork M) π u v
  if rc < 0 then setArcFlow f u v ((scaledNetwork M).cap u v) le_rfl
  else if 0 < rc then setArcFlow f u v 0 (Nat.zero_le _)
  else f

private theorem satCellWriteFlow_mem (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {m0 m : ℕ → ℕ} (hrep : RefineMemRep inst.n N M f π cur ord m0)
    (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v)
    (hm : m = Function.update m0 (flowAddr inst.n + (u.val * N + v.val)) val) :
    (∀ a b : Fin N, m (capAddr inst.n + (a.val * N + b.val)) = M.cap a b) ∧
    (∀ a b : Fin N, m (scCostAddr inst.n + (a.val * N + b.val)) =
      Signed.encode ((scaledNetwork M).cost a b)) ∧
    (∀ a b : Fin N, m (flowAddr inst.n + (a.val * N + b.val)) =
      (setArcFlow f u v val hval).toFun a b) ∧
    (∀ z : Fin N, m (exAddr inst.n + z.val) = Signed.encode (f.excess z)) ∧
    (∀ z : Fin N, m (piAddr inst.n + z.val) = Signed.encode (π z)) ∧
    (∀ z : Fin N, m (curAddr inst.n + z.val) = cur z) ∧
    (∀ (i : ℕ) (_hi : i < N) (z : Fin N), ord[i]? = some z → m (ordAddr inst.n + i) = z.val) := by
  subst hm
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hctx.hN_le hctx.hN_le
  have hlt_uv := (List.mul_add_lt_sq u.isLt v.isLt).trans_le hsq
  have hge_ex : ∀ a, exAddr inst.n ≤ a → a ≠ flowAddr inst.n + (u.val * N + v.val) := fun _ ha =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_uv (flowAddr inst.n)) ha)
  refine ⟨fun a b => (Function.update_of_ne
      (cap_ne_flow ((List.mul_add_lt_sq a.isLt b.isLt).trans_le hsq)) val m0).trans (hrep.hcap a b),
    fun a b => (Function.update_of_ne
      (scCost_ne_flow ((List.mul_add_lt_sq a.isLt b.isLt).trans_le hsq)) val m0).trans
      (hrep.hcost a b),
    fun a b => ?_,
    fun z => (Function.update_of_ne (hge_ex _ (Nat.le_add_right _ _)) val m0).trans (hrep.hex z),
    fun z => (Function.update_of_ne (hge_ex _ (exAddr_le_piAddr inst.n z.val)) val m0).trans
      (hrep.hpi z),
    fun z => (Function.update_of_ne (hge_ex _ (exAddr_le_curAddr inst.n z.val)) val m0).trans
      (hrep.hcur z),
    fun i hi z hget => (Function.update_of_ne (hge_ex _ (exAddr_le_ordAddr inst.n i)) val m0).trans
      (hrep.hord i hi z hget)⟩
  unfold setArcFlow
  dsimp only
  by_cases heq : a = u ∧ b = v
  · rcases heq with ⟨rfl, rfl⟩
    simp
  · have hne : a.val * N + b.val ≠ u.val * N + v.val := fun h => heq (List.fin_mul_add_inj.mp h)
    rw [Function.update_of_ne (fun h => hne (Nat.add_left_cancel h)), ite_eq_right heq]
    exact hrep.hflow a b

private theorem satCellBranch_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) (val : ℕ) (hval : val ≤ (scaledNetwork M).cap u v)
    (δ : ℕ) (hδ_bound : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) (isNeg : Bool)
    (hdiff : (val : ℤ) - (f.toFun u v : ℤ) = if isNeg then (δ : ℤ) else -(δ : ℤ))
    {x₁ x₂ : Data 38} (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₂_c : CtxInv inst x₂) (hx₂_u : x₂.regs rU = u.val) (hx₂_v : x₂.regs rV = v.val)
    (hx₂_del : x₂.regs rDelta = δ)
    (hx₂_mem : x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) val) :
    ∃ y, ExecWithin w
        (Code.branch (.eq rU rV) (ram[ rDelta ← rDelta ])
          (if isNeg then satCellNegEx else satCellPosEx)) x₂ y 48 ∧
      CtxInv inst y ∧ RegFrame (rDelta :: rAddr :: signedScratchRegs) x₂ y ∧
      RefineMemRep inst.n N M (setArcFlow f u v val hval) π cur ord y.mem := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    satCellWriteFlow_mem inst M hctx u v hrep val hval hx₂_mem
  by_cases huv : u = v
  · subst huv
    refine ⟨x₂.set rDelta (x₂.regs rDelta),
      (ExecWithin.branch_pos (cond := .eq rU rV) (by simp [Cond.holds_eq, hx₂_u, hx₂_v])
        (ExecWithin.copy (d := rDelta) (s := rDelta))).mono (Nat.le_of_ble_eq_true rfl),
      by ctxPreserve, by regFrame,
      ⟨h1, h2, h3, fun z => ?_, h5, h6, h7⟩⟩
    rw [Data.set_mem, h4 z, setArcFlow_excess]
    simp only [add_sub_cancel_right]
  · obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rep⟩ :=
      satCellExUpdate_spec inst M hw hctx u v huv val hval δ hδ_bound isNeg hdiff
        hx₂_c hx₂_u hx₂_v hx₂_del h1 h2 h3 h4 h5 h6 h7
    exact ⟨y, (ExecWithin.branch_neg (cond := .eq rU rV)
        (by simpa only [Cond.holds_eq, hx₂_u, hx₂_v] using fun h => huv (Fin.ext h)) hy_ex).mono
        (Nat.le_of_ble_eq_true rfl),
      hy_c, hy_fr.mono (subMem rfl), hy_rep⟩

private theorem satCellNeg_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {x₁ : Data 38} (hx₁_c : CtxInv inst x₁)
    (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₁_u : x₁.regs rU = u.val) (hx₁_v : x₁.regs rV = v.val)
    (hx₁_idx : x₁.regs rIdx = u.val * N + v.val) :
    ∃ y, ExecWithin w satCellNeg x₁ y 56 ∧
      CtxInv inst y ∧ RegFrame (rRc :: rDelta :: rAddr :: signedScratchRegs) x₁ y ∧
      RefineMemRep inst.n N M (setArcFlow f u v ((scaledNetwork M).cap u v) le_rfl)
        π cur ord y.mem := by
  obtain ⟨-, -, hf_cap, -, hf_fl, -, -⟩ := fits_arc_addrs inst hw hctx u v
  have hcap_bound := hctx.hcap_bound u v
  have hf_sub : Fits w (M.cap u v - f.toFun u v) := fits_val_of_ex_bound hw
    (((Nat.sub_le _ _).trans hcap_bound).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))).trans
        (Nat.le_add_right _ 2)))
  have hpre : ∃ x₂, ExecWithin w satCellNegPre x₁ x₂ 6 ∧
      CtxInv inst x₂ ∧ RegFrame [rRc, rDelta, rAddr] x₁ x₂ ∧
      x₂.regs rDelta = M.cap u v - f.toFun u v ∧
      x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) (M.cap u v) := by
    have hge_fl := capAddr_le_flowAddr inst.n (u.val * N + v.val)
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [satCellNegPre, hx₁_c.hbaseCap, hx₁_idx, hrep.hcap u v, hx₁_c.hbaseFlow, hrep.hflow u v,
        hf_cap, hf_fl, hf_sub]
    exact ⟨by ctxPreserve, by regFrame, by wram_simp, rfl⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_fr, hx₂_del, hx₂_mem⟩ := hpre
  obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rep⟩ := satCellBranch_spec inst M hw hctx u v
    ((scaledNetwork M).cap u v) le_rfl (M.cap u v - f.toFun u v)
    ((Nat.sub_le _ _).trans hcap_bound) true
    (by simpa only [↓reduceIte, scaledNetwork] using (Int.ofNat_sub (f.le_cap u v)).symm)
    hrep hx₂_c ((hx₂_fr.apply rU (notMem rfl)).trans hx₁_u)
    ((hx₂_fr.apply rV (notMem rfl)).trans hx₁_v) hx₂_del hx₂_mem
  exact ⟨y, (hx₂_ex.seq (by simpa only [↓reduceIte] using hy_ex)).mono (Nat.le_of_ble_eq_true rfl),
    hy_c, (hx₂_fr.mono (subMem rfl)).trans (hy_fr.mono (subMem rfl)), hy_rep⟩

private theorem satCellPos_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u v : Fin N) {x₁ : Data 38} (hx₁_c : CtxInv inst x₁)
    (hrep : RefineMemRep inst.n N M f π cur ord x₁.mem)
    (hx₁_u : x₁.regs rU = u.val) (hx₁_v : x₁.regs rV = v.val)
    (hx₁_idx : x₁.regs rIdx = u.val * N + v.val) :
    ∃ y, ExecWithin w satCellPos x₁ y 54 ∧
      CtxInv inst y ∧ RegFrame (rRc :: rDelta :: rAddr :: signedScratchRegs) x₁ y ∧
      RefineMemRep inst.n N M (setArcFlow f u v 0 (Nat.zero_le _)) π cur ord y.mem := by
  obtain ⟨-, -, -, -, hf_fl, -, -⟩ := fits_arc_addrs inst hw hctx u v
  have hpre : ∃ x₂, ExecWithin w satCellPosPre x₁ x₂ 3 ∧
      CtxInv inst x₂ ∧ RegFrame [rDelta, rAddr] x₁ x₂ ∧
      x₂.regs rDelta = f.toFun u v ∧
      x₂.mem = Function.update x₁.mem (flowAddr inst.n + (u.val * N + v.val)) 0 := by
    have hge_fl := capAddr_le_flowAddr inst.n (u.val * N + v.val)
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [satCellPosPre, hx₁_c.hbaseFlow, hx₁_idx, hrep.hflow u v, hx₁_c.hcZero, hf_fl]
    exact ⟨by ctxPreserve, by regFrame, by wram_simp, rfl⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_fr, hx₂_del, hx₂_mem⟩ := hpre
  obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rep⟩ := satCellBranch_spec inst M hw hctx u v 0 (Nat.zero_le _)
    (f.toFun u v) ((f.le_cap u v).trans (hctx.hcap_bound u v)) false
    (by simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_sub])
    hrep hx₂_c ((hx₂_fr.apply rU (notMem rfl)).trans hx₁_u)
    ((hx₂_fr.apply rV (notMem rfl)).trans hx₁_v) hx₂_del hx₂_mem
  exact ⟨y, (hx₂_ex.seq (by simpa only [Bool.false_eq_true, ↓reduceIte] using hy_ex)).mono
    (Nat.le_of_ble_eq_true rfl), hy_c,
    (hx₂_fr.mono (subMem rfl)).trans (hy_fr.mono (subMem rfl)), hy_rep⟩

private theorem satCellCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrV : x.regs rV = v.val) :
    ∃ y, ExecWithin w satCellCode x y 105 ∧
      CtxInv inst y ∧
      RegFrame (rIdx :: rAddr :: rEx :: rRc :: rDelta :: signedScratchRegs) x y ∧
      RefineMemRep inst.n N M (satUpdateArc M π f u v) π cur ord y.mem := by
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_fr, hx₁_idx, hx₁_res, hx₁_exr⟩ :=
    satCellCalc_spec inst M hw hctx hpi_abs u v hx hrep hrN hrU hrV
  set rc := reducedCost (scaledNetwork M) π u v
  have hx₁_rep : RefineMemRep inst.n N M f π cur ord x₁.mem := hx₁_mem.symm ▸ hrep
  have hx₁_u : x₁.regs rU = u.val := (hx₁_fr.apply rU (notMem rfl)).trans hrU
  have hx₁_v : x₁.regs rV = v.val := (hx₁_fr.apply rV (notMem rfl)).trans hrV
  by_cases hneg : rc < 0
  · obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rep⟩ :=
      satCellNeg_spec inst M hw hctx u v hx₁_c hx₁_rep hx₁_u hx₁_v hx₁_idx
    have hbr := ExecWithin.branch_pos (cond := .eq rEx cOne)
      (neg := Code.branch (.lt cZero Signed.result) satCellPos (ram[ rEx ← rEx ]))
      (by simp [Cond.holds_eq, hneg, hx₁_exr, hx₁_c.hcOne]) hy_ex
    simp only [satUpdateArc, show reducedCost (scaledNetwork M) π u v < 0 from hneg, ↓reduceIte]
    exact ⟨y, (hx₁_ex.seq hbr).mono (Nat.le_of_ble_eq_true rfl), hy_c,
      (hx₁_fr.mono (subMem rfl)).trans (hy_fr.mono (subMem rfl)), hy_rep⟩
  · by_cases hpos : 0 < rc
    · have hres_pos : 0 < Signed.encode rc := by
        simpa only [Signed.encode, ite_eq_right hneg, Nat.add_zero] using
          Nat.mul_pos (Nat.succ_pos 1) (Int.natAbs_pos.mpr (ne_of_gt hpos))
      obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rep⟩ :=
        satCellPos_spec inst M hw hctx u v hx₁_c hx₁_rep hx₁_u hx₁_v hx₁_idx
      have hbr1 := ExecWithin.branch_neg (cond := .eq rEx cOne) (pos := satCellNeg)
        (by simp [Cond.holds_eq, hneg, hx₁_exr, hx₁_c.hcOne])
        (ExecWithin.branch_pos (cond := .lt cZero Signed.result) (neg := ram[ rEx ← rEx ])
          (by simpa only [Cond.holds_lt, hx₁_c.hcZero, hx₁_res] using hres_pos) hy_ex)
      rw [show satUpdateArc M π f u v = setArcFlow f u v 0 (Nat.zero_le _) from
        (ite_eq_right hneg).trans (ite_eq_left hpos)]
      exact ⟨y, (hx₁_ex.seq hbr1).mono (Nat.le_of_ble_eq_true rfl), hy_c,
        (hx₁_fr.mono (subMem rfl)).trans (hy_fr.mono (subMem rfl)), hy_rep⟩
    · have hres0 : x₁.regs Signed.result = 0 := by
        simp [hx₁_res, le_antisymm (not_lt.mp hpos) (not_lt.mp hneg), Signed.encode]
      have hbr1 := ExecWithin.branch_neg (cond := .eq rEx cOne) (pos := satCellNeg)
        (by simp [Cond.holds_eq, hneg, hx₁_exr, hx₁_c.hcOne])
        (ExecWithin.branch_neg (w := w) (x := x₁) (cond := .lt cZero Signed.result)
          (pos := satCellPos) (by simp [Cond.holds_lt, hx₁_c.hcZero, hres0])
          (ExecWithin.copy (d := rEx) (s := rEx)))
      rw [show satUpdateArc M π f u v = f from (ite_eq_right hneg).trans (ite_eq_right hpos)]
      exact ⟨x₁.set rEx (x₁.regs rEx), (hx₁_ex.seq hbr1).mono (Nat.le_of_ble_eq_true rfl),
        by ctxPreserve, (hx₁_fr.mono (subMem rfl)).set (List.mem_of_elem_eq_true rfl) _,
        hx₁_mem.symm ▸ hrep⟩

/-- Partial saturation pseudoflow: saturated on all pairs `(a, b)` lexicographically before
`(ku, kv)`. -/
private def satPrefix {N : ℕ} (M : CostNetwork (Fin N) ℤ) (π : Fin N → ℤ)
    (f₀ : Pseudoflow (scaledNetwork M)) (ku kv : ℕ) : Pseudoflow (scaledNetwork M) where
  toFun a b :=
    if a.val < ku ∨ (a.val = ku ∧ b.val < kv) then (saturateNeg (scaledNetwork M) f₀ π).toFun a b
    else f₀.toFun a b
  le_cap a b := by
    split_ifs
    · exact (saturateNeg (scaledNetwork M) f₀ π).le_cap a b
    · exact f₀.le_cap a b

private theorem satUpdateArc_satPrefix (π : Fin N → ℤ)
    (f₀ : Pseudoflow (scaledNetwork M)) {ku kv : ℕ} (hku : ku < N) (hkv : kv < N) :
    satUpdateArc M π (satPrefix M π f₀ ku kv) ⟨ku, hku⟩ ⟨kv, hkv⟩ =
      satPrefix M π f₀ ku (kv + 1) := by
  apply pseudoflow_ext
  funext a b
  by_cases heq : a = ⟨ku, hku⟩ ∧ b = ⟨kv, hkv⟩
  · rcases heq with ⟨rfl, rfl⟩
    unfold satUpdateArc
    dsimp only
    split_ifs with h1 h2
    · simp [setArcFlow, satPrefix, saturateNeg, h1]
    · simp [setArcFlow, satPrefix, saturateNeg, h1, h2]
    · simp [satPrefix, saturateNeg, h1, h2]
  · have hne : ¬ (a.val = ku ∧ b.val = kv) := fun ⟨h1, h2⟩ => heq ⟨Fin.ext h1, Fin.ext h2⟩
    have hiff : (a.val < ku ∨ a.val = ku ∧ b.val < kv) ↔
        (a.val < ku ∨ a.val = ku ∧ b.val < kv + 1) :=
      ⟨fun h => h.imp id fun ⟨h1, h2⟩ => ⟨h1, Nat.lt_succ_of_lt h2⟩,
       fun h => h.imp id fun ⟨h1, h2⟩ =>
        ⟨h1, (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2)).resolve_right fun h3 => hne ⟨h1, h3⟩⟩⟩
    unfold satUpdateArc
    dsimp only
    split_ifs with h1 h2
    · simp only [setArcFlow, ite_eq_right heq, satPrefix, hiff]
    · simp only [setArcFlow, ite_eq_right heq, satPrefix, hiff]
    · simp only [satPrefix, hiff]

theorem saturateCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hpi_abs : ∀ z, (π₀ z).natAbs ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hrTwoN : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    ∃ y, ExecWithin w saturateCode x y (108 * N * N + 16 * N + 8) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = x.regs rEpsEnc ∧
      RefineMemRep inst.n N M (saturateNeg (scaledNetwork M) (ofFlow f₀) π₀)
        π₀ (fun _ => 0) (List.finRange N) y.mem := by
  have hN1 := hctx.hN_le
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_fr, hx₁_rep⟩ :=
    satInitLoop_spec inst M hw hctx (x := x.set rIdx 0) (by ctxPreserve)
      (by wram_simp [hrN]) (by simp) hrep hpi
  have hpref0 : satPrefix M π₀ (ofFlow f₀) 0 0 = ofFlow f₀ :=
    pseudoflow_ext (funext fun _ => funext fun _ => by simp [satPrefix])
  have hprefN : satPrefix M π₀ (ofFlow f₀) N 0 = saturateNeg (scaledNetwork M) (ofFlow f₀) π₀ :=
    pseudoflow_ext (funext fun _ => funext fun _ => by simp [satPrefix])
  let P (ku kv : ℕ) (t : Data 38) : Prop :=
    CtxInv inst t ∧ t.regs rN = N ∧ t.regs rTwoN = 2 * N ∧
    t.regs rEps = x.regs rEps ∧ t.regs rEpsEnc = x.regs rEpsEnc ∧
    RefineMemRep inst.n N M (satPrefix M π₀ (ofFlow f₀) ku kv) π₀ (fun _ => 0)
      (List.finRange N) t.mem
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_e, hy_ee, hy_rep⟩ :=
    exec_loop_2d w hw (rLim := rN) (bound := N) hN1 satRowBody 106 P
      (fun _ _ _ h => h.1) (fun _ _ _ h => h.2.1)
      (fun s ⟨hc, hn, h2n, he, hee, hrm⟩ => ⟨hc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _,
        by wram_simp [hn], by wram_simp [h2n], by wram_simp [he], by wram_simp [hee],
        by simpa only [Data.set_mem] using hrm⟩)
      (fun _ s _ _ ⟨hc, hn, h2n, he, hee, hrm⟩ => ⟨hc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _,
        by wram_simp [hn], by wram_simp [h2n], by wram_simp [he], by wram_simp [hee],
        by simpa only [Data.set_mem] using hrm⟩)
      (fun ku kv t hult hvlt htu hkv ⟨hc, hn, h2n, he, hee, hrm⟩ => by
        obtain ⟨t₁, ht₁_ex, ht₁_c, ht₁_fr, ht₁_rep⟩ :=
          satCellCode_spec inst M hw hctx hpi_abs ⟨ku, hult⟩ ⟨kv, hvlt⟩ hc hrm hn htu hkv
        rw [satUpdateArc_satPrefix M π₀ (ofFlow f₀) hult hvlt] at ht₁_rep
        have hinc := exec_inc_reg ht₁_c rV ((ht₁_fr.apply rV (notMem rfl)).trans hkv)
          (fits_of_le_succ_n hw ((Nat.succ_le_of_lt hvlt).trans hN1))
        exact ⟨t₁.set rV (kv + 1), (ht₁_ex.seq hinc).mono (Nat.le_refl _),
          ⟨by ctxPreserve, by wram_simp [(ht₁_fr.apply rN (notMem rfl)).trans hn],
            by wram_simp [(ht₁_fr.apply rTwoN (notMem rfl)).trans h2n],
            by wram_simp [(ht₁_fr.apply rEps (notMem rfl)).trans he],
            by wram_simp [(ht₁_fr.apply rEpsEnc (notMem rfl)).trans hee],
            by simpa only [Data.set_mem] using ht₁_rep⟩,
          by wram_simp [(ht₁_fr.apply rU (notMem rfl)).trans htu], by wram_simp⟩)
      (fun ku t _ _ ⟨hc, hn, h2n, he, hee, hrm⟩ => by
        have hpref_eq : satPrefix M π₀ (ofFlow f₀) ku N = satPrefix M π₀ (ofFlow f₀) (ku + 1) 0 :=
          pseudoflow_ext (funext fun a => funext fun b => by
            simp only [satPrefix, Nat.not_lt_zero, and_false, or_false, show
              (a.val < ku ∨ a.val = ku ∧ b.val < N) ↔ a.val < ku + 1 from
              ⟨fun h => h.elim Nat.lt_succ_of_lt fun ⟨h1, _⟩ => h1 ▸ Nat.lt_succ_self ku,
               fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp id fun h1 => ⟨h1, b.isLt⟩⟩])
        exact ⟨hc.set (Or.inr (Nat.le_of_ble_eq_true rfl)) _, by wram_simp [hn],
          by wram_simp [h2n], by wram_simp [he], by wram_simp [hee],
          by simpa only [Data.set_mem] using hpref_eq ▸ hrm⟩)
      ⟨hx₁_c, (hx₁_fr.apply rN (notMem rfl)).trans (by wram_simp [hrN]),
        (hx₁_fr.apply rTwoN (notMem rfl)).trans (by wram_simp [hrTwoN]),
        (hx₁_fr.apply rEps (notMem rfl)).trans (by wram_simp),
        (hx₁_fr.apply rEpsEnc (notMem rfl)).trans (by wram_simp),
        by simpa only [hpref0] using hx₁_rep⟩
  refine ⟨y, ((exec_zero_reg w hx rIdx).seq (hx₁_ex.seq hy_ex)).mono ?_,
    hy_c, hy_n, hy_2n, hy_e, hy_ee, hprefN ▸ hy_rep⟩
  rw [Nat.mul_add, Nat.mul_comm N (106 + 2), Nat.mul_left_comm, ← Nat.mul_assoc, Nat.mul_comm N 6]
  change 1 + (9 * N + 2 + (108 * N * N + 6 * N + 3)) ≤ 108 * N * N + 16 * N + 8
  omega

end Saturate

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
