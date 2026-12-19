/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.CoreSpec
import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.BasicSpec
import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.FinEnumBridges
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Entry point `edmondsProg` and shared `finishArbProg` wrapper (internal)

Implements `finishArbProg` (running `edmondsCoreProg` on the workspace and formatting the
length-prefixed parent list) and `edmondsProg` (loading initialized input into the workspace),
with `Realizes .exact` and `O(n³)` specifications.
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.Algorithms.Lean.Arborescence
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

attribute [local wram_arith] wsSize curAdjBase curCostBase curParentBase frameBase

/-- Parameters for `finishArbProg`. -/
public structure FinishArbArgs where
  /-- Number of vertices. -/
  n : ℕ
  /-- Designated root vertex index. -/
  r : ℕ
  /-- Workspace base address. -/
  ws : ℕ
  /-- Output list base address. -/
  outAddr : ℕ

/-- Word encoding of `FinishArbArgs` into 4 consecutive registers. -/
public word_enc_structure encFinishArbArgs : FinishArbArgs where
  n : wordWords, r : wordWords, ws : wordWords, outAddr : wordWords

private instance : WordEncoding FinishArbArgs := ⟨4, encFinishArbArgs⟩

/-- Runs `edmondsCoreProg` and writes the length-prefixed parent list (or `0` when infeasible) at
`a.outAddr`. -/
public def finishArbProg (a : FinishArbArgs) : Memory.Prog ℕ := do
  let status ← edmondsCoreProg ⟨a.n, a.r, a.ws⟩
  if status = 1 then
    Memory.write a.outAddr a.n
    let _ ← copyWordsProg ⟨curParentBase a.ws a.n, a.outAddr + 1, a.n⟩
    pure a.outAddr
  else
    Memory.write a.outAddr 0
    pure a.outAddr

/-- Safety precondition for `finishArbProg`. -/
public abbrev FinishArbSafe (w : ℕ) (a : FinishArbArgs) (s₃ : Memory.State) : Prop :=
  let ca : CoreArgs := ⟨a.n, a.r, a.ws⟩
  let res := (Memory.spec 0).clientResult s₃ (forwardProg ca)
  let sf := (Memory.spec 0).clientState s₃ (forwardProg ca)
  let status := (Memory.spec 0).clientResult s₃ (edmondsCoreProg ca)
  let s₄ := (Memory.spec 0).clientState s₃ (edmondsCoreProg ca)
  let s₄w : Memory.State := ⟨Function.update s₄.mem a.outAddr a.n, s₄.frontier⟩
  a.outAddr = a.ws + wsSize a.n ∧ Fits w (a.outAddr + (a.n + 1) + 8) ∧
    iterationSafe forwardStep ForwardStepSafe w ca a.n ⟨0, 0, 0⟩ s₃ ∧
    (res.status = 1 →
      iterationSafe backwardStep BackwardStepSafe w ⟨a.n, a.ws, res.depth⟩ res.depth 0 sf) ∧
    (status = 1 →
      iterationSafe copyStep CopyStepSafe w ⟨curParentBase a.ws a.n, a.outAddr + 1, a.n⟩
        a.n 0 s₄w)

public theorem finishArbProg_realizes :
    Realizes .exact finishArbProg encFinishArbArgs wordWords FinishArbSafe (fun _ _ => 0) := by
  unfold finishArbProg
  realize [edmondsCoreProg_realizes, copyWordsProg_realizes]
  all_goals
    obtain ⟨hout, hfit, hfwd, hbwd, hcpOut⟩ := h
    first
    | exact hfwd
    | exact hbwd
    | exact hcpOut ‹_›
    | exact hfit.of_le (by rw [hout]; dsimp only [wsSize, curParentBase, frameBase]; nlinarith)

public theorem finishArbProg_spec {w n ws M₀ : ℕ} (root : Fin n)
    (a₀ : AdjTable n) (c₀ : CostTable ℤ n) (s₃ : Memory.State) (expected : List ℕ)
    (hfit_top : Fits w (ws + wsSize n + (n + 1) + 8))
    (hs₃_fr : s₃.frontier = ws + wsSize n + (n + 1))
    (hwb : Fits w (wordBound n M₀))
    (ha₃ : ∀ u col : Fin n,
      s₃.mem (curAdjBase ws n + u.val * n + col.val) = if a₀[u.val][col.val] then 1 else 0)
    (hc₃ : ∀ u col : Fin n,
      s₃.mem (curCostBase ws n + u.val * n + col.val) = Signed.encode c₀[u.val][col.val])
    (hB₀ : ∀ u col : Fin n, (c₀[u.val][col.val]).natAbs ≤ M₀)
    (hexp : match edmondsTableAux root n a₀ c₀ with
      | some pTab => expected = (List.finRange n).map fun v => (pTab[v.val]).val
      | none => expected = []) :
    let outAddr := ws + wsSize n
    let fa : FinishArbArgs := ⟨n, root.val, ws, outAddr⟩
    let s' := (Memory.spec 0).clientState s₃ (finishArbProg fa)
    FinishArbSafe w fa s₃ ∧
      (Memory.spec w).ValidHistory s₃ ((Memory.spec w).clientHistory s₃ (finishArbProg fa)) ∧
      memoryCost (finishArbProg fa) s₃ ≤ 43 * n ^ 3 + 18 * n ^ 2 + 8 * n + 1 ∧
      (Memory.spec 0).clientResult s₃ (finishArbProg fa) = outAddr ∧
      outputList s'.mem outAddr = expected ∧
      Fits w (outAddr + expected.length) := by
  let outAddr := ws + wsSize n
  let fa : FinishArbArgs := ⟨n, root.val, ws, outAddr⟩
  have hws_fit : WsFits w ws n := by
    dsimp only [WsFits]
    fits
  have hcore := edmondsCoreProg_spec root a₀ c₀ s₃ hws_fit
    (by rw [hs₃_fr]; omega) hwb ha₃ hc₃ hB₀
  let ca : CoreArgs := ⟨n, root.val, ws⟩
  let s₄ := (Memory.spec 0).clientState s₃ (edmondsCoreProg ca)
  have hs₄_fr : s₄.frontier = outAddr + (n + 1) := hcore.2.2.2.1.trans hs₃_fr
  cases haux : edmondsTableAux root n a₀ c₀ with
  | some pTab =>
    rw [haux] at hexp
    have hcore_res : (Memory.spec 0).clientResult s₃ (edmondsCoreProg ca) = 1 ∧
        ∀ v : Fin n, s₄.mem (curParentBase ws n + v.val) = (pTab[v.val]).val := by
      have h := hcore.2.2.2.2.2
      rwa [haux] at h
    let s₄w : Memory.State := ⟨Function.update s₄.mem outAddr n, s₄.frontier⟩
    let cpOut : CopyArgs := ⟨curParentBase ws n, outAddr + 1, n⟩
    have hcpOut := copyWordsProg_spec (w := w) cpOut s₄w
      (by wram_omega [hs₄_fr]) (by wram_omega [hs₄_fr]) (Or.inl (by wram_omega))
      (by wram_omega) (by wram_omega) (by wram_omega)
      (fun i hi => by
        dsimp only [cpOut, s₄w]
        update_simp
        rw [hcore_res.2 ⟨i, hi⟩]
        fits [(pTab[i]).isLt])
    unfold finishArbProg
    refine ⟨⟨rfl, hfit_top, hcore.1.2.1, hcore.1.2.2, fun _ => hcpOut.1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [fa, ca, outAddr, s₄] at hs₄_fr ⊢
      valid_prog [hcore.2.1, hcpOut.2.1] with [hcore_res.1]
      all_goals wram_omega [hs₄_fr]
    · have hcore_r := hcore_res.1
      have cCore := hcore.2.2.1
      have cOut := hcpOut.2.2.1
      dsimp only [fa, ca, cpOut, s₄w, s₄, outAddr] at hcore_r cCore cOut ⊢
      prog_cost [hcore_r, clientState_write]
    · have hcore_r := hcore_res.1
      dsimp only [fa, ca, outAddr] at hcore_r ⊢
      simp [client_simps, hcore_r]
    · have hcore_r := hcore_res.1
      have hcore_m := hcore_res.2
      have hcpOut_m := hcpOut.2.2.2.2.1
      have hcpOut_v := hcpOut.2.2.2.2.2
      dsimp only [fa, ca, cpOut, s₄w, s₄, outAddr] at hcore_r hcore_m hcpOut_m hcpOut_v ⊢
      simp only [client_simps, hcore_r, ↓reduceIte]
      rw [hexp, outputList_eq_iff]
      refine ⟨?_, fun i => ?_⟩
      · simp only [List.length_map, List.length_finRange]
        rw [hcpOut_m (ws + wsSize n) (by omega)]
        exact Function.update_self _ _ _
      · have hi : i.val < n := by simpa using i.isLt
        change ((Memory.spec 0).clientState _ _).mem (ws + wsSize n + 1 + i.val) =
          ((List.finRange n).map fun v => (pTab[v.val]).val)[i.val]
        simp only [List.getElem_map, List.getElem_finRange]
        rw [hcpOut_v i.val hi]
        update_simp
        exact (hcore_m ⟨i.val, hi⟩).trans (by simp)
    · rw [hexp]
      simp only [List.length_map, List.length_finRange]
      fits
  | none =>
    rw [haux] at hexp
    have hcore_res : (Memory.spec 0).clientResult s₃ (edmondsCoreProg ca) = 0 := by
      have h := hcore.2.2.2.2.2
      rwa [haux] at h
    unfold finishArbProg
    refine ⟨⟨rfl, hfit_top, hcore.1.2.1, hcore.1.2.2,
        fun h1' => by rw [hcore_res] at h1'; cases h1'⟩, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [fa, ca, outAddr, s₄] at hs₄_fr ⊢
      valid_prog [hcore.2.1] with [hcore_res]
      all_goals wram_omega [hs₄_fr]
    · have hcore_r := hcore_res
      have cCore := hcore.2.2.1
      dsimp only [fa, ca, outAddr] at hcore_r cCore ⊢
      prog_cost [hcore_r, Nat.zero_ne_one]
    · have hcore_r := hcore_res
      dsimp only [fa, ca, outAddr] at hcore_r ⊢
      simp [client_simps, hcore_r]
    · have hcore_r := hcore_res
      dsimp only [fa, ca, outAddr] at hcore_r ⊢
      simp only [client_simps, hcore_r, Nat.zero_ne_one, ↓reduceIte]
      rw [hexp, outputList_eq_iff]
      exact ⟨Function.update_self _ _ _, fun i => Fin.elim0 i⟩
    · rw [hexp, List.length_nil]
      fits

/-- Word-RAM entry program solving rooted minimum-cost spanning in-arborescence for `(n, root)`. -/
public def edmondsProg (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := Prod.fst d
  let r := Prod.snd d
  let ws ← Memory.allocDirty (wsSize n)
  let outAddr ← Memory.allocDirty (n + 1)
  let _ ← copyWordsProg ⟨3, curAdjBase ws n, 2 * (n * n)⟩
  finishArbProg ⟨n, r, ws, outAddr⟩

/-- Safety precondition for `edmondsProg`. -/
public abbrev EdmondsProgSafe (w : ℕ) (d : ℕ × ℕ) (s₀ : Memory.State) : Prop :=
  let n := Prod.fst d
  let r := Prod.snd d
  let ws := s₀.frontier
  let outAddr := ws + wsSize n
  let s1 : Memory.State := ⟨s₀.mem, outAddr + (n + 1)⟩
  let cp : CopyArgs := ⟨3, curAdjBase ws n, 2 * (n * n)⟩
  let s3 := (Memory.spec 0).clientState s1 (copyWordsProg cp)
  Fits w (outAddr + (n + 1) + 8) ∧ r < n ∧
    iterationSafe copyStep CopyStepSafe w cp (2 * (n * n)) 0 s1 ∧
    FinishArbSafe w ⟨n, r, ws, outAddr⟩ s3

public theorem edmondsProg_realizes :
    Realizes .exact edmondsProg pairWords wordWords EdmondsProgSafe (fun _ _ => 0) := by
  unfold edmondsProg
  realize [copyWordsProg_realizes, finishArbProg_realizes]
  all_goals
    obtain ⟨hfit, hr, hcp, hfin⟩ := h
    first
    | exact hcp
    | exact hfin
    | exact hfit.of_le (by dsimp only [wsSize, curAdjBase]; nlinarith)

/-- Shared entry correctness and `O(n³)` memory-cost specification for any workspace loader
initializing the adjacency and cost tables before running `finishArbProg`. -/
public theorem finishArbEntry_spec {w M₀ : ℕ} (I : ArborescenceInput)
    (hM : ∀ u v, (I.cost u v).natAbs ≤ M₀) (hwb : Fits w (wordBound I.n M₀))
    (loader : ℕ → Memory.Prog ℕ) (adj' : Fin I.n → Fin I.n → Bool)
    (cost' : Fin I.n → Fin I.n → ℤ) (expected : List ℕ) (lin loaderCost : ℕ)
    (loaderSafe : Memory.State → Prop)
    (hloader :
      let s₀ := Memory.State.init I.encode
      let ws := s₀.frontier
      let outAddr := ws + wsSize I.n
      let s1 : Memory.State := ⟨s₀.mem, outAddr + (I.n + 1)⟩
      ws = 3 + 2 * (I.n * I.n) → Fits w (outAddr + (I.n + 1) + 8) →
        (∀ addr, Fits w (s₀.mem addr)) →
        let s3 := (Memory.spec 0).clientState s1 (loader ws)
        loaderSafe s1 ∧
          (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 (loader ws)) ∧
          memoryCost (loader ws) s1 ≤ loaderCost ∧ s3.frontier = outAddr + (I.n + 1) ∧
          (∀ u col : Fin I.n,
            s3.mem (curAdjBase ws I.n + u.val * I.n + col.val) = if adj' u col then 1 else 0) ∧
          (∀ u col : Fin I.n,
            s3.mem (curCostBase ws I.n + u.val * I.n + col.val) = Signed.encode (cost' u col)))
    (hB₀ : ∀ u col : Fin I.n, (cost' u col).natAbs ≤ M₀)
    (hexp :
      match edmondsTableAux I.root I.n (initAdjTable I.n adj') (initCostTable I.n cost') with
      | some pTab => expected = (List.finRange I.n).map fun v => (pTab[v.val]).val
      | none => expected = [])
    (hcost_eq :
      1 + (1 + (loaderCost + (43 * I.n ^ 3 + 18 * I.n ^ 2 + 8 * I.n + 1))) =
        43 * I.n ^ 3 + 22 * I.n ^ 2 + lin * I.n + 3) :
    let s₀ := Memory.State.init I.encode
    let ws := s₀.frontier
    let outAddr := ws + wsSize I.n
    let s1 : Memory.State := ⟨s₀.mem, outAddr + (I.n + 1)⟩
    let s3 := (Memory.spec 0).clientState s1 (loader ws)
    let prog : Memory.Prog ℕ := do
      let ws ← Memory.allocDirty (wsSize I.n)
      let outAddr ← Memory.allocDirty (I.n + 1)
      let _ ← loader ws
      finishArbProg ⟨I.n, I.root.val, ws, outAddr⟩
    let outAddrRes := (Memory.spec 0).clientResult s₀ prog
    let s' := (Memory.spec 0).clientState s₀ prog
    Fits w (outAddr + (I.n + 1) + 8) ∧ loaderSafe s1 ∧
      FinishArbSafe w ⟨I.n, I.root.val, ws, outAddr⟩ s3 ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
      memoryCost prog s₀ ≤ 43 * I.n ^ 3 + 22 * I.n ^ 2 + lin * I.n + 3 ∧
      outputList s'.mem outAddrRes = expected ∧ Fits w (outAddrRes + expected.length) := by
  set s₀ := Memory.State.init I.encode
  let ws := s₀.frontier
  let outAddr := ws + wsSize I.n
  have hws_eq : ws = 3 + 2 * (I.n * I.n) := by
    change I.encode.length + 1 = _; simp [ArborescenceInput.encode]; omega
  have hfit_top : Fits w (outAddr + (I.n + 1) + 8) := hwb.of_le (by
    have hsq := sq_le_wordBound I.n M₀
    dsimp only [outAddr, ws, wsSize] at hws_eq ⊢; rw [hws_eq]; nlinarith only [hsq])
  obtain ⟨hfit_len1, hin_fits⟩ := inputFits_arb_encode I hM hwb
  have hwf0 := Memory.wellFormed_init hin_fits hfit_len1
  let s1 : Memory.State := ⟨s₀.mem, outAddr + (I.n + 1)⟩
  obtain ⟨hSafe, hvhL, hmcL, hs3_fr, haL, hcL⟩ :=
    hloader hws_eq hfit_top (fun addr => hwf0.mem_fits addr)
  let s3 := (Memory.spec 0).clientState s1 (loader ws)
  let a₀ := initAdjTable I.n adj'
  let c₀ := initCostTable I.n cost'
  have hfin := finishArbProg_spec I.root a₀ c₀ s3 expected hfit_top hs3_fr hwb
    (fun u col => by simp only [a₀, initAdjTable, Vector.getElem_ofFn]; exact haL u col)
    (fun u col => by simp only [c₀, initCostTable, Vector.getElem_ofFn]; exact hcL u col)
    (fun u col => by simp [c₀, initCostTable, hB₀ u col])
    (by
      revert hexp
      dsimp only [a₀, c₀]
      cases edmondsTableAux I.root I.n (initAdjTable I.n adj') (initCostTable I.n cost') <;>
        exact id)
  refine ⟨hfit_top, hSafe, hfin.1, ?_, ?_, ?_, ?_⟩
  · exact validHistory_allocDirty_bind (by wram_omega)
      (validHistory_allocDirty_bind (by wram_omega) (validHistory_bind_step hvhL hfin.2.1))
  · have cFin := hfin.2.2.1
    dsimp only [s3, s1, outAddr, ws] at hmcL cFin ⊢
    prog_cost [clientState_allocDirty]
  · simp only [client_simps]; rw [hfin.2.2.2.1]; exact hfin.2.2.2.2.1
  · simp only [client_simps]; rw [hfin.2.2.2.1]; exact hfin.2.2.2.2.2

public theorem edmondsProg_spec {w M₀ : ℕ} (I : ArborescenceInput)
    (hM : ∀ u v, (I.cost u v).natAbs ≤ M₀) (hwb : Fits w (wordBound I.n M₀)) :
    let s₀ := Memory.State.init I.encode
    let d := (I.n, I.root.val)
    let outAddr := (Memory.spec 0).clientResult s₀ (edmondsProg d)
    let s' := (Memory.spec 0).clientState s₀ (edmondsProg d)
    EdmondsProgSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (edmondsProg d)) ∧
      memoryCost (edmondsProg d) s₀ ≤ 43 * I.n ^ 3 + 22 * I.n ^ 2 + 8 * I.n + 3 ∧
      outputList s'.mem outAddr = I.expectedParentList ∧
      Fits w (outAddr + I.expectedParentList.length) := by
  have h := finishArbEntry_spec I hM hwb
    (fun ws => copyWordsProg ⟨3, curAdjBase ws I.n, 2 * (I.n * I.n)⟩)
    (fun u col => decide (I.digraph.Adj u col)) I.cost I.expectedParentList
    8 (2 * (2 * (I.n * I.n)))
    (fun s1 => iterationSafe copyStep CopyStepSafe w
      ⟨3, curAdjBase (Memory.State.init I.encode).frontier I.n, 2 * (I.n * I.n)⟩
      (2 * (I.n * I.n)) 0 s1)
    (fun hws_eq hfit_top hmem_fits => by
      dsimp only
      let ws := (Memory.State.init I.encode).frontier
      let outAddr := ws + wsSize I.n
      let cp : CopyArgs := ⟨3, curAdjBase ws I.n, 2 * (I.n * I.n)⟩
      have hcp := copyWordsProg_spec (w := w) cp
        ⟨(Memory.State.init I.encode).mem, outAddr + (I.n + 1)⟩
        (by wram_omega [hws_eq]) (by wram_omega) (Or.inl (by wram_omega [hws_eq]))
        (by wram_omega [hws_eq]) (by wram_omega) (by wram_omega) (fun i _ => hmem_fits (3 + i))
      refine ⟨hcp.1, hcp.2.1, hcp.2.2.1, hcp.2.2.2.1, fun u col => ?_, fun u col => ?_⟩
      · have hlt := List.mul_add_lt_sq u.isLt col.isLt
        rw [show curAdjBase ws I.n + u.val * I.n + col.val = cp.dst + (u.val * I.n + col.val) by
            wram_omega, hcp.2.2.2.2.2 _ (by wram_omega)]
        exact init_mem_encode_arb_adj I u col
      · have hlt := List.mul_add_lt_sq u.isLt col.isLt
        rw [show curCostBase ws I.n + u.val * I.n + col.val =
            cp.dst + (I.n * I.n + (u.val * I.n + col.val)) by wram_omega,
          hcp.2.2.2.2.2 _ (by wram_omega)]
        simpa [Nat.add_assoc] using init_mem_encode_arb_cost I u col)
    (fun u col => hM u col)
    (by
      have hmap_eq := edmonds_fin_map_eq I.digraph I.cost I.root
      unfold ArborescenceInput.expectedParentList
      revert hmap_eq
      cases edmondsTableAux I.root I.n (initAdjTable I.n fun u col => decide (I.digraph.Adj u col))
          (initCostTable I.n I.cost) <;>
        cases edmonds I.digraph I.cost I.root <;> simp)
    (by ring)
  unfold edmondsProg
  obtain ⟨hfit_top, hSafe, hfin, hvh, hmc, hout, hfitOut⟩ := h
  exact ⟨⟨hfit_top, I.root.isLt, hSafe, hfin⟩, hvh, hmc, hout, hfitOut⟩

-- Transpose loader for `edmondsOutProg`

end Cslib.Algorithms.WordRAM.Arborescence.Internal
