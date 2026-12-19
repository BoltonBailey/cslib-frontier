/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.CoreSpec
import CslibFrontier.Algorithms.WordRAM.Arborescence.Internal.FinEnumBridges
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Super-root reduction and `optimumBranchingProg` entry (internal)

Implements `superRootProg` (adding a super-root with zero-cost incoming arcs and reversing/negating
original arcs), `extractBranchingProg`, and `optimumBranchingProg`, together with
`Realizes .exact`, `inputFits_branching_encode`, and `optimumBranchingProg_spec`.
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.Algorithms.Lean.Arborescence
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

attribute [local wram_arith] wsSize curAdjBase curCostBase

private theorem init_mem_encode_branching_adj (I : BranchingInput) (u v : Fin I.n) :
    (Memory.State.init I.encode).mem (2 + (u.val * I.n + v.val)) = if I.adj u v then 1 else 0 := by
  rw [show 2 + (u.val * I.n + v.val) = ((u.val * I.n + v.val) + 1) + 1 by omega]
  change (Data.init (r := 0) I.encode).mem (((u.val * I.n + v.val) + 1) + 1) = _
  rw [Data.init_mem_succ]
  dsimp only [BranchingInput.encode]
  rw [List.getD_cons_succ]
  have hlt : u.val * I.n + v.val < (flattenBoolMatrix I.n I.adj).length := by
    rw [length_flattenBoolMatrix]; exact List.mul_add_lt_sq u.isLt v.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
  exact getD_flattenBoolMatrix I.n I.adj u v

private theorem init_mem_encode_branching_wt (I : BranchingInput) (u v : Fin I.n) :
    (Memory.State.init I.encode).mem (2 + I.n * I.n + (u.val * I.n + v.val)) =
      Signed.encode (I.weight u v) := by
  rw [show 2 + I.n * I.n + (u.val * I.n + v.val) =
    ((I.n * I.n + (u.val * I.n + v.val)) + 1) + 1 by omega]
  change (Data.init (r := 0) I.encode).mem (((I.n * I.n + (u.val * I.n + v.val)) + 1) + 1) = _
  rw [Data.init_mem_succ]
  dsimp only [BranchingInput.encode]
  rw [List.getD_cons_succ]
  have hlen1 : (flattenBoolMatrix I.n I.adj).length = I.n * I.n :=
    length_flattenBoolMatrix I.n I.adj
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen1]; omega)]
  simp only [hlen1, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  exact getD_flattenSignedMatrix I.n I.weight u v

public theorem inputFits_branching_encode {w M₀ : ℕ} (I : BranchingInput)
    (hM : ∀ u v, (I.weight u v).natAbs ≤ M₀) (hwb : Fits w (wordBound (I.n + 1) M₀)) :
    Fits w (I.encode.length + 1) ∧ InputFits w I.encode := by
  have hsq := sq_le_wordBound (I.n + 1) M₀
  have hlen : I.encode.length = 1 + 2 * (I.n * I.n) := by
    simp [BranchingInput.encode, length_flattenBoolMatrix, length_flattenSignedMatrix]
    omega
  have hfit_len1 : Fits w (I.encode.length + 1) :=
    hwb.of_le (by rw [hlen]; nlinarith only [hsq])
  refine ⟨hfit_len1, hfit_len1.of_le (by omega), fun x hx => ?_⟩
  simp only [BranchingInput.encode, List.mem_cons] at hx
  rcases hx with rfl | hrest
  · exact hwb.of_le (by nlinarith only [hsq])
  · exact fits_mem_flatten_adj_signed I.adj I.weight hM hwb hrest

private structure SuperRootRowArgs where
  n : ℕ
  x : ℕ
  ws : ℕ

private word_enc_structure encSuperRootRowArgs : SuperRootRowArgs where
  n : wordWords, x : wordWords, ws : wordWords

private instance : WordEncoding SuperRootRowArgs := ⟨3, encSuperRootRowArgs⟩

private def superRootRowBody (q : SuperRootRowArgs × ℕ) : Memory.Prog Unit := do
  let (env, y) := q
  let _ ← Memory.read 0
  let m := env.n + 1
  if env.x < env.n then
    if y < env.n then
      let a ← Memory.read (2 + y * env.n + env.x)
      let wtVal ← Memory.read (2 + env.n * env.n + y * env.n + env.x)
      let nw ← signedNegProg wtVal
      Memory.write (curAdjBase env.ws m + env.x * m + y) a
      Memory.write (curCostBase env.ws m + env.x * m + y) nw
    else
      Memory.write (curAdjBase env.ws m + env.x * m + y) 1
      Memory.write (curCostBase env.ws m + env.x * m + y) 0
  else
    Memory.write (curAdjBase env.ws m + env.x * m + y) 0
    Memory.write (curCostBase env.ws m + env.x * m + y) 0

private abbrev SuperRootRowBodySafe (w : ℕ) (q : SuperRootRowArgs × ℕ)
    (s : Memory.State) : Prop :=
  let (env, y) := q
  let m := env.n + 1
  env.x < m ∧ y < m ∧ WsFits w env.ws m ∧ Fits w (2 + 2 * (env.n * env.n)) ∧
    (env.x < env.n → y < env.n →
      Fits w (s.mem (2 + env.n * env.n + y * env.n + env.x) + 1))

private theorem superRootRowBody_realizes :
    Realizes .exact superRootRowBody WordEncoding.encode WordEncoding.encode
      SuperRootRowBodySafe (fun _ _ => 0) := by
  unfold superRootRowBody
  realize [signedNegProg_realizes]
  all_goals
    obtain ⟨hx_m, hy_m, hws, hin, hwt_fit⟩ := h
    first
    | exact hwt_fit ‹_› ‹_›
    | exact hin.of_le (by
        have : d.2 < d.1.n := ‹_›
        have : d.1.x < d.1.n := ‹_›
        nlinarith)
    | exact hws.of_le (by dsimp only [wsSize, curAdjBase, curCostBase]; nlinarith)

private def superRootOuterBody (q : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((n, ws), x) := q
  let _ ← Memory.read 0
  forRangeProg superRootRowBody ⟨n, x, ws⟩ (n + 1)

private abbrev SuperRootOuterBodySafe (w : ℕ) (q : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((n, ws), x) := q
  Fits w (n + 1) ∧ forRangeSafe superRootRowBody SuperRootRowBodySafe w ⟨n, x, ws⟩ (n + 1) s

private theorem superRootOuterBody_realizes :
    Realizes .exact superRootOuterBody WordEncoding.encode WordEncoding.encode
      SuperRootOuterBodySafe (fun _ _ => 0) := by
  have hrow := realizes_forRangeProg superRootRowBody_realizes
    (fun _ _ => by simp only [superRootRowBody, memoryCost_bind', memoryCost_read]; omega)
  unfold superRootOuterBody
  realize [hrow]
  all_goals first | exact h.1 | exact h.2

private def superRootProg (d : ℕ × ℕ) : Memory.Prog Unit :=
  forRangeProg superRootOuterBody d (d.1 + 1)

private theorem fillSuperRootRowProg_spec {w n ws : ℕ} (xFin : Fin (n + 1))
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (wt : Fin n → Fin n → ℤ) (s : Memory.State)
    (hws : WsFits w ws (n + 1)) (hin_fit : Fits w (2 + 2 * (n * n)))
    (hws_lo : 2 + 2 * (n * n) ≤ ws) (hf : ws + wsSize (n + 1) ≤ s.frontier)
    (hadj_in : ∀ u v : Fin n, s.mem (2 + (u.val * n + v.val)) = if decide (G.Adj u v) then 1 else 0)
    (hwt_in : ∀ u v : Fin n, s.mem (2 + n * n + (u.val * n + v.val)) = Signed.encode (wt u v))
    (hfit_wt1 : ∀ u v : Fin n, Fits w (Signed.encode (wt u v) + 1)) :
    let m := n + 1
    forRangeSafe superRootRowBody SuperRootRowBodySafe w ⟨n, xFin.val, ws⟩ m s ∧
      Memory.FramedTriple w s (forRangeProg superRootRowBody ⟨n, xFin.val, ws⟩ m) (5 * m)
        (Set.Ico (curAdjBase ws m + xFin.val * m) (curAdjBase ws m + xFin.val * m + m) ∪
          Set.Ico (curCostBase ws m + xFin.val * m) (curCostBase ws m + xFin.val * m + m))
        fun () sr' => sr'.frontier = s.frontier ∧
          ∀ y : Fin m,
            sr'.mem (curAdjBase ws m + xFin.val * m + y.val) =
              (if (superRootAdjFin G)[xFin.val][y.val] then 1 else 0) ∧
            sr'.mem (curCostBase ws m + xFin.val * m + y.val) =
              Signed.encode (superRootCostFin wt)[xFin.val][y.val] := by
  let m := n + 1
  have h1 : Fits w 1 := hws.of_le (by wram_omega)
  have hx_lt := xFin.isLt
  refine forRangeProg_framed
    (fun y sr => sr.frontier = s.frontier ∧ ∀ y0 : Fin m, y0.val < y →
      sr.mem (curAdjBase ws m + xFin.val * m + y0.val) =
        (if (superRootAdjFin G)[xFin.val][y0.val] then 1 else 0) ∧
      sr.mem (curCostBase ws m + xFin.val * m + y0.val) =
        Signed.encode (superRootCostFin wt)[xFin.val][y0.val])
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun y hy sr ⟨hfr_r, hdone_r⟩ hmod => ?_)
    fun _ ⟨hfr, hdone⟩ _ => ⟨hfr, fun y => hdone y y.isLt⟩
  have hcell_xy := List.mul_add_lt_sq hx_lt hy
  have hf_pos : 0 < sr.frontier := by dsimp only [wsSize, m] at hf; nlinarith
  have ha_yx (hy_n : y < n) (hx_n : xFin.val < n) : sr.mem (2 + y * n + xFin.val) =
      if decide (G.Adj ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩) then 1 else 0 := by
    have := List.mul_add_lt_sq hy_n hx_n
    rw [hmod.2 _ (by omega) (by region_omega), Nat.add_assoc]
    exact hadj_in ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩
  have hw_yx (hy_n : y < n) (hx_n : xFin.val < n) : sr.mem (2 + n * n + y * n + xFin.val) =
      Signed.encode (wt ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩) := by
    have := List.mul_add_lt_sq hy_n hx_n
    rw [hmod.2 _ (by omega) (by region_omega), Nat.add_assoc]
    exact hwt_in ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩
  refine ⟨⟨hx_lt, hy, hws, hin_fit, fun hx_n hy_n =>
    hw_yx hy_n hx_n ▸ hfit_wt1 ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩⟩, ?_⟩
  have hpost_upd (a c : ℕ)
      (ha : a = if (superRootAdjFin G)[xFin.val][y] then 1 else 0)
      (hc : c = Signed.encode (superRootCostFin wt)[xFin.val][y]) :
      ∀ y0 : Fin m, y0.val < y + 1 →
        (Function.update (Function.update sr.mem (curAdjBase ws m + xFin.val * m + y) a)
          (curCostBase ws m + xFin.val * m + y) c) (curAdjBase ws m + xFin.val * m + y0.val) =
          (if (superRootAdjFin G)[xFin.val][y0.val] then 1 else 0) ∧
        (Function.update (Function.update sr.mem (curAdjBase ws m + xFin.val * m + y) a)
          (curCostBase ws m + xFin.val * m + y) c) (curCostBase ws m + xFin.val * m + y0.val) =
          Signed.encode (superRootCostFin wt)[xFin.val][y0.val] := by
    intro y0 hy0
    rcases eq_or_ne y0.val y with heq | hne
    · obtain rfl : y0 = ⟨y, hy⟩ := Fin.ext heq
      dsimp only
      simp (disch := wram_omega) only [Function.update_self, Function.update_of_ne]
      exact ⟨ha, hc⟩
    · have := List.mul_add_lt_sq hx_lt y0.isLt
      obtain ⟨ha0, hc0⟩ := hdone_r y0 (by omega)
      refine ⟨?_, ?_⟩ <;> simp (disch := wram_omega) only [Function.update_of_ne, ha0, hc0]
  unfold superRootRowBody
  by_cases hx_n : xFin.val < n
  · by_cases hy_n : y < n
    · have hcell_in := List.mul_add_lt_sq hy_n hx_n
      have ha_eq := ha_yx hy_n hx_n
      have hw_eq := hw_yx hy_n hx_n
      have hfit_a : Fits w (sr.mem (2 + y * n + xFin.val)) := by
        rw [ha_eq]; split_ifs <;> first | exact h1 | exact fits_zero w
      have hneg : Memory.FramedTriple w sr
          (signedNegProg (Signed.encode (wt ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩))) 0 ∅
          fun r t => r = Signed.encode (-wt ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩) ∧ t = sr :=
        Memory.FramedTriple.of_readOnly (validHistory_signedNegProg w sr _)
          (clientState_signedNegProg sr _) (clientResult_signedNegProg sr _)
          (memoryCost_signedNegProg _ sr).le
      have hfit_neg : Fits w (Signed.encode (-wt ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩)) := by
        have hfit1 := hfit_wt1 ⟨y, hy_n⟩ ⟨xFin.val, hx_n⟩
        unfold Signed.encode at hfit1 ⊢
        rw [Int.natAbs_neg]
        split_ifs <;> fits
      framed_triple [hx_n, hy_n, hw_eq]
      exact ⟨hfr_r, hpost_upd _ _
        (by rw [ha_eq]; simp [superRootAdjFin, initAdjTable, hx_n, hy_n])
        (by simp [superRootCostFin, initCostTable, hx_n, hy_n])⟩
    · framed_triple [hx_n, hy_n]
      exact ⟨hfr_r, hpost_upd _ _
        (by simp [superRootAdjFin, initAdjTable, hx_n, hy_n])
        (by simp [superRootCostFin, initCostTable, hx_n, hy_n, Signed.encode])⟩
  · framed_triple [hx_n]
    exact ⟨hfr_r, hpost_upd _ _
      (by simp [superRootAdjFin, initAdjTable, hx_n])
      (by simp [superRootCostFin, initCostTable, hx_n, Signed.encode])⟩

private theorem superRootProg_spec {w n ws : ℕ}
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (wt : Fin n → Fin n → ℤ) (s₀ : Memory.State)
    (hws : WsFits w ws (n + 1)) (hin_fit : Fits w (2 + 2 * (n * n)))
    (hws_lo : 2 + 2 * (n * n) ≤ ws) (hf : ws + wsSize (n + 1) ≤ s₀.frontier)
    (hadj_in : ∀ u v : Fin n,
      s₀.mem (2 + (u.val * n + v.val)) = if decide (G.Adj u v) then 1 else 0)
    (hwt_in : ∀ u v : Fin n, s₀.mem (2 + n * n + (u.val * n + v.val)) = Signed.encode (wt u v))
    (hfit_wt1 : ∀ u v : Fin n, Fits w (Signed.encode (wt u v) + 1)) :
    let m := n + 1
    forRangeSafe superRootOuterBody SuperRootOuterBodySafe w (n, ws) m s₀ ∧
      Memory.FramedTriple w s₀ (superRootProg (n, ws)) ((5 * m + 1) * m)
        (Set.Ico (curAdjBase ws m) (curCostBase ws m + m * m))
        fun () s' => s'.frontier = s₀.frontier ∧
          (∀ x y : Fin m,
            s'.mem (curAdjBase ws m + x.val * m + y.val) =
              if (superRootAdjFin G)[x.val][y.val] then 1 else 0) ∧
          (∀ x y : Fin m,
            s'.mem (curCostBase ws m + x.val * m + y.val) =
              Signed.encode (superRootCostFin wt)[x.val][y.val]) := by
  let m := n + 1
  have hfit_m : Fits w m := hws.of_le (by dsimp only [wsSize, m]; nlinarith)
  refine forRangeProg_framed
    (fun k s => s.frontier = s₀.frontier ∧ ∀ x y : Fin m, x.val < k →
      s.mem (curAdjBase ws m + x.val * m + y.val) =
        (if (superRootAdjFin G)[x.val][y.val] then 1 else 0) ∧
      s.mem (curCostBase ws m + x.val * m + y.val) =
        Signed.encode (superRootCostFin wt)[x.val][y.val])
    ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk s ⟨hfr, hdone_o⟩ hmod => ?_)
    fun _ ⟨hfr, hdone⟩ _ => ⟨hfr, fun x y => (hdone x y x.isLt).1, fun x y => (hdone x y x.isLt).2⟩
  have hf_pos : 0 < s.frontier := by dsimp only [wsSize, m] at hf; nlinarith
  obtain ⟨hsafe_r, hrow⟩ := fillSuperRootRowProg_spec ⟨k, hk⟩ G wt s hws hin_fit hws_lo (hfr ▸ hf)
    (fun u v => by
      have := List.mul_add_lt_sq u.isLt v.isLt
      exact (hmod.2 _ (by omega) (by region_omega)).trans (hadj_in u v))
    (fun u v => by
      have := List.mul_add_lt_sq u.isLt v.isLt
      exact (hmod.2 _ (by omega) (by region_omega)).trans (hwt_in u v))
    hfit_wt1
  have hk_mul : k * m + m ≤ m * m := by dsimp only [m]; nlinarith
  refine ⟨⟨hfit_m, hsafe_r⟩, ?_⟩
  have hrow' : Memory.FramedTriple w s (forRangeProg superRootRowBody ⟨n, k, ws⟩ m) (5 * m)
      (Set.Ico (curAdjBase ws m) (curCostBase ws m + m * m))
      fun () t => t.frontier = s₀.frontier ∧ ∀ x y : Fin m, x.val < k + 1 →
        t.mem (curAdjBase ws m + x.val * m + y.val) =
          (if (superRootAdjFin G)[x.val][y.val] then 1 else 0) ∧
        t.mem (curCostBase ws m + x.val * m + y.val) =
          Signed.encode (superRootCostFin wt)[x.val][y.val] :=
    hrow.weaken (by region_omega) fun _ t ⟨ht_fr, ht_row⟩ hmod_r => ⟨ht_fr.trans hfr,
      fun x0 y0 hx0 => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx0) with hlt | heq
        · have hlt_mul : x0.val * m + y0.val < k * m := by
            have := y0.isLt; have := Nat.mul_le_mul_right m hlt
            nlinarith [Nat.succ_mul x0.val m]
          have := List.mul_add_lt_sq x0.isLt y0.isLt
          obtain ⟨ha0, hc0⟩ := hdone_o x0 y0 hlt
          exact ⟨(hmod_r.2 _ (by wram_omega) (by region_omega)).trans ha0,
            (hmod_r.2 _ (by wram_omega) (by region_omega)).trans hc0⟩
        · obtain rfl : x0 = ⟨k, hk⟩ := Fin.ext heq
          exact ht_row y0⟩
  unfold superRootOuterBody
  framed_triple

private structure ExtractArgs where
  n : ℕ
  src : ℕ
  dst : ℕ

private word_enc_structure encExtractArgs : ExtractArgs where
  n : wordWords, src : wordWords, dst : wordWords

private instance : WordEncoding ExtractArgs := ⟨3, encExtractArgs⟩

private def extractBranchingBody (q : ExtractArgs × ℕ) : Memory.Prog Unit := do
  let (env, v) := q
  let pv ← Memory.read (env.src + v)
  let outVal := if pv < env.n then pv else v
  Memory.write (env.dst + v) outVal

private def extractBranchingProg (a : ExtractArgs) : Memory.Prog Unit :=
  forRangeProg extractBranchingBody a a.n

private theorem extractBranchingProg_realizes :
    Realizes .exact extractBranchingProg encExtractArgs (WordEncoding.encode (α := Unit))
      (fun w a _ => Fits w (a.src + a.n) ∧ Fits w (a.dst + a.n)) (fun _ _ => 0) := by
  have hbody : Realizes .exact extractBranchingBody WordEncoding.encode WordEncoding.encode
      (fun w (env, v) _ => Fits w (env.src + v) ∧ Fits w (env.dst + v)) (fun _ _ => 0) := by
    unfold extractBranchingBody
    realize
    all_goals first | exact h.1 | exact h.2
  have hloop := realizes_forRangeProg_stateless hbody
    (fun _ _ => by simp only [extractBranchingBody, memoryCost_bind', memoryCost_read]; omega)
    (pre := fun w (a, cnt) _ => cnt = a.n ∧ Fits w (a.src + a.n) ∧ Fits w (a.dst + a.n))
    fun _ a cnt _ _ ⟨hcnt, hsrc, hdst⟩ _ hv _ =>
      ⟨hsrc.of_le (by omega), hdst.of_le (by omega)⟩
  unfold extractBranchingProg
  realize [hloop]
  all_goals
    rcases h with ⟨hsrc, hdst⟩
    assumption

private theorem extractBranching_framed {w : ℕ} (a : ExtractArgs) (s₀ : Memory.State)
    (hsrc_f : a.src + a.n ≤ s₀.frontier) (hdst_f : a.dst + a.n ≤ s₀.frontier)
    (hdisj : a.src + a.n ≤ a.dst) (hfit_n : Fits w a.n) :
    Memory.FramedTriple w s₀ (extractBranchingProg a) (2 * a.n) (Set.Ico a.dst (a.dst + a.n))
      fun () s' => s'.frontier = s₀.frontier ∧
        ∀ i < a.n, s'.mem (a.dst + i) =
          if s₀.mem (a.src + i) < a.n then s₀.mem (a.src + i) else i :=
  forRangeProg_framed_triple
    (fun k s => s.frontier = s₀.frontier ∧
      ∀ j < k, s.mem (a.dst + j) = if s₀.mem (a.src + j) < a.n then s₀.mem (a.src + j) else j)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk s ⟨hfr, hdone⟩ hmod => by
      have hk_val : s.mem (a.src + k) = s₀.mem (a.src + k) :=
        hmod.2 _ (by omega) (by region_omega)
      have hfit_out : Fits w (if s.mem (a.src + k) < a.n then s.mem (a.src + k) else k) := by
        split_ifs <;> fits
      unfold extractBranchingBody
      framed_triple
      refine ⟨hfr, fun j hj => ?_⟩
      rcases eq_or_ne j k with rfl | hne
      · simp [hk_val]
      · simp only [Function.update_of_ne (by omega : a.dst + j ≠ a.dst + k)]
        exact hdone j (by omega))
    fun _ hr _ => hr

/-- Word-RAM entry program solving maximum-weight branching on `n` vertices via the `(n + 1)`-node
super-root reduction to `edmondsCoreProg`. -/
public def optimumBranchingProg (n : ℕ) : Memory.Prog ℕ := do
  let m := n + 1
  let ws ← Memory.allocDirty (wsSize m)
  let outAddr ← Memory.allocDirty (n + 1)
  superRootProg (n, ws)
  let _ ← edmondsCoreProg ⟨m, n, ws⟩
  Memory.write outAddr n
  extractBranchingProg ⟨n, curParentBase ws m, outAddr + 1⟩
  pure outAddr

/-- Safety precondition for `optimumBranchingProg`. -/
public def OptimumBranchingProgSafe (w n : ℕ) (s₀ : Memory.State) : Prop :=
  let m := n + 1
  let ws := s₀.frontier
  let outAddr := ws + wsSize m
  let s1 : Memory.State := ⟨s₀.mem, outAddr + (n + 1)⟩
  let s3 := (Memory.spec 0).clientState s1 (superRootProg (n, ws))
  let ca : CoreArgs := ⟨m, n, ws⟩
  let res := (Memory.spec 0).clientResult s3 (forwardProg ca)
  let sf := (Memory.spec 0).clientState s3 (forwardProg ca)
  Fits w (outAddr + (n + 1) + 8) ∧
    forRangeSafe superRootOuterBody SuperRootOuterBodySafe w (n, ws) m s1 ∧
    iterationSafe forwardStep ForwardStepSafe w ca m ⟨0, 0, 0⟩ s3 ∧
    (res.status = 1 →
      iterationSafe backwardStep BackwardStepSafe w ⟨m, ws, res.depth⟩ res.depth 0 sf)

public theorem optimumBranchingProg_realizes :
    Realizes .exact optimumBranchingProg wordWords wordWords
      OptimumBranchingProgSafe (fun _ _ => 0) := by
  have hsr := realizes_forRangeProg superRootOuterBody_realizes
    (fun _ _ => by simp only [superRootOuterBody, memoryCost_bind', memoryCost_read]; omega)
  unfold optimumBranchingProg superRootProg
  realize [hsr, edmondsCoreProg_realizes, extractBranchingProg_realizes]
  all_goals
    obtain ⟨hfit, hsr', hfwd, hbwd⟩ := h
    first
    | exact hsr'
    | exact hfwd
    | exact hbwd
    | exact hfit.of_le (by dsimp only [wsSize, curParentBase, frameBase]; nlinarith)

public theorem optimumBranchingProg_spec {w M₀ : ℕ} (I : BranchingInput)
    (hM : ∀ u v, (I.weight u v).natAbs ≤ M₀) (hwb : Fits w (wordBound (I.n + 1) M₀)) :
    let s₀ := Memory.State.init I.encode
    let n := I.n
    let outAddr := (Memory.spec 0).clientResult s₀ (optimumBranchingProg n)
    let s' := (Memory.spec 0).clientState s₀ (optimumBranchingProg n)
    OptimumBranchingProgSafe w n s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (optimumBranchingProg n)) ∧
      memoryCost (optimumBranchingProg n) s₀ ≤
        43 * (I.n + 1) ^ 3 + 23 * (I.n + 1) ^ 2 + 9 * (I.n + 1) + 3 ∧
      outputList s'.mem outAddr = I.expectedParentList ∧
      Fits w (outAddr + I.expectedParentList.length) := by
  rcases I with ⟨n, adj, weight⟩
  let I : BranchingInput := ⟨n, adj, weight⟩
  let m := n + 1
  set s₀ := Memory.State.init I.encode
  let ws := s₀.frontier
  let outAddr := ws + wsSize m
  have hws_eq : ws = 2 + 2 * (n * n) := by
    change I.encode.length + 1 = _
    simp [I, BranchingInput.encode, length_flattenBoolMatrix, length_flattenSignedMatrix]
    omega
  have hfit_top : Fits w (outAddr + (n + 1) + 8) :=
    hwb.of_le (by
      have hsq := sq_le_wordBound (n + 1) M₀
      dsimp only [outAddr, ws, m, wsSize] at hws_eq ⊢
      rw [hws_eq]
      nlinarith only [hsq])
  have hws_fit : WsFits w ws m := hfit_top.of_le (by dsimp only [outAddr, ws]; omega)
  let s1 : Memory.State := ⟨s₀.mem, outAddr + (n + 1)⟩
  have hfit_wt1 : ∀ u v : Fin n, Fits w (Signed.encode (weight u v) + 1) :=
    fun u v => fits_signedEncode_add_one_of_wordBound (hM u v) hwb
  let G : Digraph (Fin n) := BranchingInput.digraph ⟨n, adj, weight⟩
  obtain ⟨hsr_safe, hsr_ft⟩ := superRootProg_spec G weight s1 hws_fit
    (hfit_top.of_le (by dsimp only [outAddr, ws, m, wsSize] at hws_eq ⊢; rw [hws_eq]; nlinarith))
    (by rw [hws_eq])
    (by dsimp only [s1, outAddr, ws, m]; omega)
    (fun u v => by
      change (Memory.State.init I.encode).mem (2 + (u.val * I.n + v.val)) = _
      rw [init_mem_encode_branching_adj I u v]
      simp [I, G, BranchingInput.digraph])
    (fun u v => init_mem_encode_branching_wt I u v)
    hfit_wt1
  obtain ⟨hsr_vh, hsr_mc, -, hs3_fr, hsr_adj, hsr_cost⟩ := framedTriple_iff_realization.mp hsr_ft
  let s3 := (Memory.spec 0).clientState s1 (superRootProg (n, ws))
  let a₀ := superRootAdjFin G
  let c₀ := superRootCostFin weight
  have hB₀ : ∀ x y : Fin m, (c₀[x.val][y.val]).natAbs ≤ M₀ := by
    intro x y
    simp only [c₀, superRootCostFin, initCostTable, Vector.getElem_ofFn]
    split_ifs with hx hy
    · rw [Int.natAbs_neg]
      exact hM ⟨y.val, hy⟩ ⟨x.val, hx⟩
    · simp
    · simp
  have hcore := edmondsCoreProg_spec (Fin.last n) a₀ c₀ s3 hws_fit
    (by dsimp only [s1, outAddr, ws, m] at hs3_fr ⊢; rw [hs3_fr]; omega) hwb
    hsr_adj hsr_cost hB₀
  let ca : CoreArgs := ⟨m, n, ws⟩
  let s4 := (Memory.spec 0).clientState s3 (edmondsCoreProg ca)
  have hs4_fr : s4.frontier = outAddr + (n + 1) := hcore.2.2.2.1.trans hs3_fr
  obtain ⟨pTab, haux, hp_val⟩ := optimumBranchingParent_fin_eq G weight
  have hcore_res : (Memory.spec 0).clientResult s3 (edmondsCoreProg ca) = 1 ∧
       ∀ v : Fin m, s4.mem (curParentBase ws m + v.val) = (pTab[v.val]).val := by
    have h := hcore.2.2.2.2.2
    rwa [show edmondsTableAux (Fin.last n) m a₀ c₀ = some pTab from haux] at h
  let s4w : Memory.State := ⟨Function.update s4.mem outAddr n, s4.frontier⟩
  let extA : ExtractArgs := ⟨n, curParentBase ws m, outAddr + 1⟩
  have hext_ft := extractBranching_framed extA s4w
    (by dsimp only [extA, s4w]; rw [hs4_fr]; dsimp only [outAddr, ws, m, wsSize, curParentBase];
        nlinarith)
    (by dsimp only [extA, s4w]; rw [hs4_fr]; dsimp only [outAddr, ws]; omega)
    (by dsimp only [extA, outAddr, ws, m, wsSize, curParentBase]; nlinarith)
    (hfit_top.of_le (by dsimp only [extA, outAddr, ws]; omega))
  obtain ⟨hext_vh, hext_mc, hext_mod, -, hext_v⟩ := framedTriple_iff_realization.mp hext_ft
  have hsafe : OptimumBranchingProgSafe w n s₀ :=
    ⟨hfit_top, hsr_safe, hcore.1.2.1, hcore.1.2.2⟩
  unfold optimumBranchingProg
  dsimp only [I]
  refine ⟨hsafe, ?_, ?_, ?_, ?_⟩
  · refine validHistory_allocDirty_bind
      (hfit_top.of_le (by dsimp only [outAddr, ws, m]; omega))
      (validHistory_allocDirty_bind
        (hfit_top.of_le (by dsimp only [outAddr, ws, m]; omega)) ?_)
    refine validHistory_bind_step hsr_vh (validHistory_bind_step hcore.2.1 ?_)
    exact validHistory_write_bind (by rw [hs4_fr]; dsimp only [outAddr, ws, m]; omega)
      (hfit_top.of_le (by dsimp only [outAddr, ws, m]; omega))
      (validHistory_bind_step hext_vh (validHistory_pure w _ _))
  · have cCore := hcore.2.2.1
    dsimp only [s4w, s4, s3, s1, ca, extA, outAddr, ws, m, I] at hsr_mc cCore hext_mc ⊢
    prog_cost [clientState_allocDirty, clientState_write]
    have hid : 1 + (1 + ((5 * (n + 1) + 1) * (n + 1) +
        ((43 * (n + 1) ^ 3 + 18 * (n + 1) ^ 2 + 6 * (n + 1)) + (1 + (2 * n + 0))))) + 2 =
        43 * (n + 1) ^ 3 + 23 * (n + 1) ^ 2 + 9 * (n + 1) + 3 := by ring
    linarith only [hsr_mc, cCore, hext_mc, hid]
  · have hcore_m := hcore_res.2
    unfold BranchingInput.expectedParentList
    dsimp only [s4w, s4, s3, s1, ca, extA, outAddr, ws, m, I, G] at hext_mod hext_v hcore_m hp_val ⊢
    simp only [client_simps]
    rw [outputList_eq_iff]
    refine ⟨?_, fun i => ?_⟩
    · simp only [List.length_map, List.length_finRange]
      rw [hext_mod.2 (s₀.frontier + wsSize (n + 1))
        (by rw [hs4_fr]; dsimp only [outAddr, ws, m]; omega) (by region_omega)]
      exact Function.update_self _ _ _
    · have hi : i.val < n := by simpa using i.isLt
      change ((Memory.spec 0).clientState _ _).mem (s₀.frontier + wsSize (n + 1) + 1 + i.val) =
        ((List.finRange n).map fun v =>
          (optimumBranchingParent (BranchingInput.digraph ⟨n, adj, weight⟩) weight v).val)[i.val]
      simp only [List.getElem_map, List.getElem_finRange]
      rw [hext_v i.val hi, hp_val]
      update_simp [wsSize, curParentBase]
      simp [hcore_m ⟨i.val, by omega⟩]
  · simp only [client_simps, BranchingInput.expectedParentList, List.length_map,
      List.length_finRange]
    exact hfit_top.of_le (by dsimp only [outAddr, ws, m]; omega)

end Cslib.Algorithms.WordRAM.Arborescence.Internal
