/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.EvenShiloach.Spec
import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.EvenShiloach.Repair
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.FinCases

/-!
# Even–Shiloach Decremental SSSP: `finalize`, Dispatcher, and `StateTransitionImpl` Assembly

This module verifies the one-time `finalize` preprocessing phase (bounded Bellman–Ford relaxation
followed by incoming-cursor alignment), proves the unified 3-bit-tag dispatcher
`esDispatchCode_exec`, and assembles the headline Even–Shiloach `StateTransitionImpl` certificate
`evenShiloachImpl` together with its `Basis.standard` result recoding and worst-case `O(1)`
read-only `queryDist` theorem [EvenShiloach1981].

## Main definitions

* `Cslib.DataStructure.DynamicGraph.evenShiloachImpl`: `WordRAM.StateTransitionImpl` certificate
  over `Basis.exact` realizing `decrementalSSSPSpec n mCap WMax`.
* `Cslib.DataStructure.DynamicGraph.evenShiloachResultType`, `evenShiloachResultRecoding`:
  canonical `NativeResultRecoding` for lifting `evenShiloachImpl` to `Basis.standard`.

## Main results

* `Cslib.DataStructure.DynamicGraph.exactTruncatedDist_eq_of_bellman`: Bellman optimality
  fixed-point uniqueness for exact truncated shortest-path distances.
* `Cslib.DataStructure.DynamicGraph.evenShiloach_queryDist_worstCase`: every admissible
  `queryDist v` executes in exact `5 ≤ 12` Word-RAM instructions with `y.mem = x.mem` and
  `ΔΦ = 0`, returning `exactTruncatedDist s v`.

## Implementation notes

* `finalize` runs in three linear/bounded phases: (1) initialize `dist[v] := capD + 1` and
  `inCur[v] := inHead[v]` for all `v`, (2) set `dist[source] := 0` and execute `capD` full
  relaxation rounds over `[0..mCap)`, and (3) align `inCur[v]` onto a tight incoming parent for
  every reachable non-source vertex via `esScanInCurCode`.
* Only `EvenShiloach.Spec` is `public import`ed here; `Program`, `InitAndScan`, `Notify`, and
  `Repair` remain private proof imports so downstream clients importing `Finalize` see only the
  clean public API.

## References

* [Y. Shiloach and S. Even, *An On-Line Edge-Deletion Problem*][EvenShiloach1981]
* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network
  optimization algorithms*][FredmanTarjan1987]
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.PriorityQueue
open Cslib.DataStructure.PriorityQueue.WordRAM
open scoped Cslib.WordRAM

attribute [local wram_arith] FibonacciHeap.space esOutCredit esQueueCredit

/-! ### `finalize`: Initialization, Bounded Relaxation, and Cursor Alignment -/

private structure ESFinFrame (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s' : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x z : Data rES) : Prop where
  bounded : z.Bounded w
  baseRegs : ESBaseRegs n mCap capD source base z
  fibRegs : ∀ j : Fin FibonacciHeap.rFib, z.regs (fFib j) = x.regs (fFib j)
  fib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (z.comap fFib)
  graph : ESGraphInv n mCap WMax base s' loaded inLists outLists z
  mod : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem z.mem

private theorem ESFinFrame.step {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z y : Data rES}
    (hFz : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z)
    (hby : y.Bounded w) (hbry : ESBaseRegs n mCap capD source base y)
    (hrf : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = z.regs (fFib j))
    (hm : ∀ a, a < base + (9 * n + 1) ∨
      (base + (10 * n + 1) ≤ a ∧ a < base + (11 * n + 1)) ∨
      base + (12 * n + 1) ≤ a → y.mem a = z.mem a) :
    ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x y :=
  ⟨hby, hbry, fun j => (hrf j).trans (hFz.fibRegs j),
    fibInv_of_es_mem_regs (x := z) hby (fun j _ => hrf j)
      (fun a ha => hm a (Or.inl (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
        omega))) hFz.fib,
    esGraph_of_non_dist_cur (fun a _ h2 => hm a (by rcases h2 with h2 | h2 <;> omega)) hFz.graph,
    esModifies_trans hFz.mod fun a ha => hm a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
      omega)⟩

private theorem ESFinFrame.set {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    (hFz : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z)
    (r : Fin rES) (v : ℕ) (hr : 61 ≤ r.val) (hv : Fits w v) :
    ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x (z.set r v) :=
  hFz.step ⟨fun i => by by_cases h : i = r <;> simp [h, hv, hFz.bounded.left], hFz.bounded.right⟩
    (esBaseRegs_of_eq hFz.baseRegs fun i _ h2 => Data.set_regs_of_ne
      (fun h => by
        rw [h] at h2
        omega) _)
    (fun j => set_regs_fFib (by omega) j) (fun _ _ => rfl)

private theorem esCountLoop_exec {w N stepT : ℕ} {rIdx rLim : Fin rES} {body : Code .exact rES}
    {I : ℕ → Data rES → Prop}
    (hk_le : ∀ k z, I k z → k ≤ N)
    (hrIdx : ∀ k z, I k z → z.regs rIdx = k)
    (hrLim : ∀ k z, I k z → z.regs rLim = N)
    (hstep : ∀ k z, I k z → k < N → ∃ z₁, ExecWithin w body z z₁ stepT ∧ I (k + 1) z₁) :
    ∀ k z, I k z →
      ∃ z', ExecWithin w (Code.loop (.lt rIdx rLim) body) z z' ((N - k) * (stepT + 2) + 2) ∧
        I N z' := by
  intro k
  induction hr : N - k generalizing k with
  | zero =>
    intro z hI
    have hle := hk_le k z hI
    have hk := hrIdx k z hI
    have hN := hrLim k z hI
    have hkn : k = N := by omega
    subst hkn
    exact ⟨z, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hk, hN])).mono (by omega), hI⟩
  | succ d ih =>
    intro z hI
    have hle := hk_le k z hI
    have hk := hrIdx k z hI
    have hN := hrLim k z hI
    have hlt : k < N := by omega
    obtain ⟨z₁, he₁, hI₁⟩ := hstep k z hI hlt
    obtain ⟨z₂, he₂, hI₂⟩ := ih (k + 1) (by omega) z₁ hI₁
    refine ⟨z₂, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hk, hN, hlt]) he₁ he₂).mono ?_, hI₂⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem esFinInitLoop_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    (hFx : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x) :
    ∃ x₁, ExecWithin w esFinInitLoop x x₁ (9 * n + 4) ∧
      ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x₁ ∧
      (∀ v : Fin n, esDistOf n base x₁ v = capD + 1) ∧
      (∀ v : Fin n, esInCurOf n base x₁ v = esInHeadOf n base x₁ v) := by
  let I1 (k : ℕ) (z : Data rES) : Prop :=
    k ≤ n ∧ ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z ∧
    z.regs esT0 = k ∧ z.regs esT2 = capD + 1 ∧
    (∀ v : Fin n, v.val < k → esDistOf n base z v = capD + 1 ∧
      esInCurOf n base z v = esInHeadOf n base z v)
  have hloop1 := esCountLoop_exec (w := w) (rIdx := esT0) (rLim := esN)
    (body := esFinInitBody) (N := n) (stepT := 7) (I := I1)
    (fun _ _ hI => hI.left)
    (fun _ _ hI => hI.right.right.left)
    (fun _ _ hI => hI.right.left.baseRegs.regs_n)
    (fun k z ⟨_, hFz, hkt0, hkt2, hdone⟩ hkn => by
      refine WP.exists_execWithin (WP.bounded hFz.bounded ?_)
      wram_exec [esFinInitBody, hFz.baseRegs.regs_distBase, hFz.baseRegs.regs_inHeadBase,
        hFz.baseRegs.regs_inCurBase, hFz.baseRegs.regs_oneP, hkt0, hkt2]
      · intro hby
        refine ⟨le_rfl, hkn, hFz.step hby
          (esBaseRegs_of_eq hFz.baseRegs (fun i _ _ => by wram_simp))
          (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (fun a ha => by rcases ha with h | ⟨h1, h2⟩ | h <;> wram_simp),
          by wram_simp, by wram_simp [hkt2], fun v hv => ?_⟩
        by_cases hvk : v.val = k
        · refine ⟨?_, ?_⟩
          · simp only [esDistOf, hvk]
            wram_simp
          · simp only [esInCurOf, esInHeadOf, hvk]
            wram_simp
        · obtain ⟨hd, hc⟩ := hdone v (by omega)
          refine ⟨?_, ?_⟩
          · simp only [esDistOf]
            wram_simp [show z.mem (base + (9 * n + 1) + v.val) = capD + 1 from hd]
          · simp only [esInCurOf, esInHeadOf]
            wram_simp [show z.mem (base + (11 * n + 1) + v.val) =
              z.mem (base + (10 * n + 1) + v.val) from hc])
  have hwp1 : WP w esFinInitLoop x fun x₁ t => t ≤ 9 * n + 4 ∧ I1 n x₁ := by
    refine WP.bounded hFx.bounded ?_
    wram_exec [esFinInitLoop, hFx.baseRegs.regs_capD, hFx.baseRegs.regs_oneP,
      hFx.baseRegs.regs_zeroP]
    · refine WP.name fun x₀ hx₀ => ?_
      have hI0 : I1 0 x₀ := by
        subst hx₀
        exact ⟨Nat.zero_le n, (hFx.set esT2 (capD + 1) (by decide) (hVal.of_le (by omega))).set
          esT0 0 (by decide) (hVal.of_le (by omega)),
          by wram_simp, by wram_simp, fun _ hv => by omega⟩
      obtain ⟨x₁, hl_ex, hI₁⟩ := hloop1 0 x₀ hI0
      exact WP.of_execWithin hl_ex fun _ => ⟨by omega, hI₁⟩
  obtain ⟨x₁, t, he, ht, _, hF1, _, _, hdone1⟩ := hwp1
  exact ⟨x₁, he.mono ht, hF1, fun v => (hdone1 v v.isLt).left, fun v => (hdone1 v v.isLt).right⟩

private structure ESFinRelaxInnerInv (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s' : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x z : Data rES)
    (k e_idx : ℕ) (z' : Data rES) : Prop where
  le_mCap : e_idx ≤ mCap
  frame : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z'
  t0_eq : z'.regs esT0 = k
  t2_eq : z'.regs esT2 = e_idx
  cur_eq : ∀ v : Fin n, esInCurOf n base z' v = esInHeadOf n base z' v
  mono : ∀ v : Fin n, esDistOf n base z' v ≤ esDistOf n base z v
  ge_exact : ∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base z' v
  relaxed : ∀ (e : Fin mCap) (arc : WeightedArc n), e.val < e_idx → s'.edges e = some arc →
    esDistOf n base z' arc.dst ≤ esDistOf n base z arc.src + arc.weight

private theorem esFinRelaxBody_write_inv {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z z' z₁ : Data rES}
    {k ei : ℕ} (hlt : ei < mCap) {arc : WeightedArc n}
    (hI : ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z k ei z')
    (hopt : s'.edges ⟨ei, hlt⟩ = some arc)
    (hby : z₁.Bounded w) (hbr₁ : ESBaseRegs n mCap capD source base z₁)
    (hfib₁ : ∀ j, z₁.regs (fFib j) = z'.regs (fFib j))
    (hm_ne : ∀ a, a ≠ base + (9 * n + 1) + arc.dst.val → z₁.mem a = z'.mem a)
    (hm_eq : z₁.mem (base + (9 * n + 1) + arc.dst.val) = esDistOf n base z' arc.src + arc.weight)
    (ht0 : z₁.regs esT0 = k) (ht2 : z₁.regs esT2 = ei + 1)
    (hlt_c : esDistOf n base z' arc.src + arc.weight < esDistOf n base z' arc.dst)
    (hex_dst : exactTruncatedDist s' arc.dst ≤ esDistOf n base z' arc.src + arc.weight) :
    ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z
      k (ei + 1) z₁ := by
  have hdist_upd (v : Fin n) :
      esDistOf n base z₁ v =
        if v = arc.dst then esDistOf n base z' arc.src + arc.weight else esDistOf n base z' v := by
    by_cases hv : v = arc.dst
    · subst hv
      simpa [esDistOf] using hm_eq
    · have := Fin.val_ne_of_ne hv
      simpa [esDistOf, hv] using hm_ne _ (by omega)
  refine ⟨hlt, hI.frame.step hby hbr₁ hfib₁
    (fun a ha => hm_ne a (by
      have := arc.dst.isLt
      rcases ha with h | ⟨h1, h2⟩ | h <;> omega)),
    ht0, ht2,
    fun v => by
      have hv_lt := v.isLt
      have hd_lt := arc.dst.isLt
      rw [esInCurOf, esInHeadOf, hm_ne _ (by omega), hm_ne _ (by omega)]
      exact hI.cur_eq v,
    fun v => by
      rw [hdist_upd v]
      split_ifs with hv
      · subst hv
        have := hI.mono arc.dst
        omega
      · exact hI.mono v,
    fun v => by
      rw [hdist_upd v]
      split_ifs with hv
      · subst hv
        exact hex_dst
      · exact hI.ge_exact v,
    fun e arc' he hopt' => ?_⟩
  rw [hdist_upd arc'.dst]
  by_cases hee : e = ⟨ei, hlt⟩
  · subst hee
    rw [hopt, Option.some.injEq] at hopt'
    subst hopt'
    have := hI.mono arc.src
    simp only [↓reduceIte]
    omega
  · have hne : e.val ≠ ei := fun h => hee (Fin.ext h)
    have ho := hI.relaxed e arc' (by omega) hopt'
    split_ifs with hv
    · rw [hv] at ho
      omega
    · exact ho

private theorem esFinRelaxBody_some_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z z' : Data rES}
    {k ei : ℕ} (hlt : ei < mCap) {arc : WeightedArc n}
    (hD_s : s'.capD = capD) (hpos_s' : ∀ eid a, s'.edges eid = some a → 0 < a.weight)
    (hdl : ∀ v : Fin n, esDistOf n base z v ≤ capD + 1)
    (hI : ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z k ei z')
    (hopt : s'.edges ⟨ei, hlt⟩ = some arc) :
    ∃ z₁, ExecWithin w esFinRelaxBody z' z₁ 20 ∧
      ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z
        k (ei + 1) z₁ := by
  let e₀ : Fin mCap := ⟨ei, hlt⟩
  have hm0 := hI.frame.graph.edges_match e₀
  rw [hopt] at hm0
  obtain ⟨hld, hact1, hsrc_e, hdst_e, hwt_e⟩ := hm0
  have hwt_le : arc.weight ≤ WMax := by
    have h1 := (hI.frame.graph.loaded_bounds e₀ hld).right.right.right
    omega
  have hdu_le : z'.mem (base + (9 * n + 1) + arc.src.val) ≤ capD + 1 :=
    (hI.mono arc.src).trans (hdl arc.src)
  have hsu_lt := arc.src.isLt
  have hdv_lt := arc.dst.isLt
  refine WP.exists_execWithin (WP.bounded hI.frame.bounded ?_)
  wram_exec [esFinRelaxBody, hI.frame.baseRegs.regs_actBase, hI.frame.baseRegs.regs_zeroP,
    hI.frame.baseRegs.regs_oneP, hI.frame.baseRegs.regs_srcBase, hI.frame.baseRegs.regs_distBase,
    hI.frame.baseRegs.regs_wtBase, hI.frame.baseRegs.regs_dstBase, hI.t2_eq,
    show z'.mem (base + (13 * n + 1) + 3 * mCap + ei) = 1 from hact1,
    show z'.mem (base + (13 * n + 1) + ei) = arc.src.val from hsrc_e,
    show z'.mem (base + (13 * n + 1) + mCap + ei) = arc.dst.val from hdst_e,
    show z'.mem (base + (13 * n + 1) + 2 * mCap + ei) = arc.weight from hwt_e]
  · intro hby
    have hlt_c : esDistOf n base z' arc.src + arc.weight < esDistOf n base z' arc.dst := hc
    have hnd_cap : esDistOf n base z' arc.src + arc.weight ≤ capD := by
      have := (hI.mono arc.dst).trans (hdl arc.dst)
      omega
    have hex_dst : exactTruncatedDist s' arc.dst ≤ esDistOf n base z' arc.src + arc.weight := by
      have h1 := hI.ge_exact arc.src
      have hru_cap : exactTruncatedDist s' arc.src ≤ s'.capD := by
        rw [hD_s]
        omega
      have hru := weightedReach_exactTruncatedDist (s := s') (v := arc.src) hru_cap
      have hstep_cap : exactTruncatedDist s' arc.src + arc.weight ≤ s'.capD := by
        rw [hD_s]
        omega
      have := exactTruncatedDist_le_of_weightedReach
        (WeightedReach.step e₀ arc hru hopt rfl rfl (hpos_s' e₀ arc hopt) hstep_cap)
      omega
    exact ⟨by omega, esFinRelaxBody_write_inv hlt hI hopt hby
      (esBaseRegs_of_eq hI.frame.baseRegs (fun i _ _ => by wram_simp))
      (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
      (fun a ha => by simp only [Data.set_mem, Data.write_mem, Function.update_of_ne ha])
      (by simp only [esDistOf, Data.set_mem, Data.write_mem, Function.update_self])
      (by wram_simp [hI.t0_eq]) (by wram_simp) hlt_c hex_dst⟩
  · intro hby
    have hge_c : esDistOf n base z' arc.dst ≤ esDistOf n base z' arc.src + arc.weight := by
      change z'.mem (base + (9 * n + 1) + arc.dst.val) ≤
        z'.mem (base + (9 * n + 1) + arc.src.val) + arc.weight
      omega
    refine ⟨by omega, hlt, hI.frame.step hby
      (esBaseRegs_of_eq hI.frame.baseRegs (fun i _ _ => by wram_simp))
      (fun j => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl),
      by wram_simp [hI.t0_eq], by wram_simp, hI.cur_eq, hI.mono, hI.ge_exact,
      fun e arc' he hopt' => ?_⟩
    by_cases hee : e = e₀
    · subst hee
      rw [hopt, Option.some.injEq] at hopt'
      subst arc'
      have := hI.mono arc.src
      change esDistOf n base z' arc.dst ≤ _
      omega
    · have hne : e.val ≠ ei := Fin.val_ne_of_ne hee
      exact hI.relaxed e arc' (by omega) hopt'

private theorem esFinRelaxBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z z' : Data rES}
    {k ei : ℕ} (hlt : ei < mCap)
    (hD_s : s'.capD = capD) (hpos_s' : ∀ eid a, s'.edges eid = some a → 0 < a.weight)
    (hdl : ∀ v : Fin n, esDistOf n base z v ≤ capD + 1)
    (hI : ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z k
      ei z') :
    ∃ z₁, ExecWithin w esFinRelaxBody z' z₁ 20 ∧
      ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z
        k (ei + 1) z₁ := by
  let e₀ : Fin mCap := ⟨ei, hlt⟩
  cases hopt : s'.edges e₀ with
  | none =>
    have hm0 := hI.frame.graph.edges_match e₀
    rw [hopt] at hm0
    refine WP.exists_execWithin (WP.bounded hI.frame.bounded ?_)
    wram_exec [esFinRelaxBody, hI.frame.baseRegs.regs_actBase, hI.frame.baseRegs.regs_zeroP,
      hI.frame.baseRegs.regs_oneP, hI.t2_eq,
      show z'.mem (base + (13 * n + 1) + 3 * mCap + ei) = 0 from hm0]
    · intro hby
      refine ⟨by omega, hlt, hI.frame.step hby
        (esBaseRegs_of_eq hI.frame.baseRegs (fun i _ _ => by wram_simp))
        (fun j => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl),
        by wram_simp [hI.t0_eq], by wram_simp, hI.cur_eq, hI.mono, hI.ge_exact,
        fun e arc he hopt' => ?_⟩
      by_cases hee : e = e₀
      · subst hee
        rw [hopt] at hopt'
        cases hopt'
      · have hne : e.val ≠ ei := Fin.val_ne_of_ne hee
        exact hI.relaxed e arc (by omega) hopt'
  | some arc =>
    exact esFinRelaxBody_some_step hSpace hVal hlt hD_s hpos_s' hdl hI hopt

private theorem esFinRelaxRound_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES} {k : ℕ}
    (hD_s : s'.capD = capD) (hpos_s' : ∀ eid a, s'.edges eid = some a → 0 < a.weight)
    (hFz : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z)
    (ht0 : z.regs esT0 = k)
    (hcur : ∀ v : Fin n, esInCurOf n base z v = esInHeadOf n base z v)
    (hdl : ∀ v : Fin n, esDistOf n base z v ≤ capD + 1)
    (hge : ∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base z v)
    (hcomp : ∀ v d, WeightedReach s' v d → d ≤ k → esDistOf n base z v ≤ d) :
    ∃ z', ExecWithin w esFinRelaxRound z z' (22 * mCap + 5) ∧
      ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z' ∧
      z'.regs esT0 = k ∧
      (∀ v : Fin n, esInCurOf n base z' v = esInHeadOf n base z' v) ∧
      (∀ v : Fin n, esDistOf n base z' v ≤ capD + 1) ∧
      (∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base z' v) ∧
      (∀ v d, WeightedReach s' v d → d ≤ k + 1 → esDistOf n base z' v ≤ d) := by
  let I2 := ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z k
  have hloop2 := esCountLoop_exec (w := w) (rIdx := esT2) (rLim := esMCap)
    (body := esFinRelaxBody) (N := mCap) (stepT := 20) (I := I2)
    (fun _ _ hI => hI.le_mCap)
    (fun _ _ hI => hI.t2_eq)
    (fun _ _ hI => hI.frame.baseRegs.regs_mCap)
    (fun _ _ hI hlt => esFinRelaxBody_step hSpace hVal hlt hD_s hpos_s' hdl hI)
  have hwp2 : WP w esFinRelaxRound z fun y t => t ≤ 22 * mCap + 5 ∧ I2 mCap y := by
    refine WP.bounded hFz.bounded ?_
    wram_exec [esFinRelaxRound, hFz.baseRegs.regs_zeroP]
    · refine WP.name fun z₀ hz₀ => ?_
      have hI0 : I2 0 z₀ := by
        subst hz₀
        exact ⟨Nat.zero_le mCap, hFz.set esT2 0 (by decide) (hVal.of_le (by omega)),
          by wram_simp [ht0], by wram_simp, hcur, fun _ => le_rfl, hge, fun _ _ h => by omega⟩
      obtain ⟨y, hl_ex, hIy⟩ := hloop2 0 z₀ hI0
      exact WP.of_execWithin hl_ex fun _ => ⟨by omega, hIy⟩
  obtain ⟨y, t, he, ht, hIy⟩ := hwp2
  refine ⟨y, he.mono ht, hIy.frame, hIy.t0_eq, hIy.cur_eq,
    fun v => (hIy.mono v).trans (hdl v), hIy.ge_exact, fun v d hr hdle => ?_⟩
  cases hr with
  | refl => exact (hIy.mono s'.source).trans (hcomp s'.source 0 .refl (Nat.zero_le k))
  | @step a _ d₀ eid arc ha hopt hsrc hdst hwp _ =>
    have ha_le := hcomp a d₀ ha (by omega)
    have hr_e := hIy.relaxed eid arc eid.isLt hopt
    rw [hsrc, hdst] at hr_e
    omega

private structure ESFinAlignInv (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s' : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x : Data rES)
    (k : ℕ) (z' : Data rES) : Prop where
  le_n : k ≤ n
  frame : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z'
  t0_eq : z'.regs esT0 = k
  dist_exact : ∀ v : Fin n, esDistOf n base z' v = exactTruncatedDist s' v
  cur_unaligned : ∀ v : Fin n, k ≤ v.val → esInCurOf n base z' v = esInHeadOf n base z' v
  cur_aligned : ∀ v : Fin n, v.val < k → ∃ pre suf : List (Fin mCap),
    inLists v = pre ++ suf ∧ IndList (esInNextOf n mCap base z') (esInCurOf n base z' v) suf ∧
    (∀ e ∈ pre, ∀ arc, s'.edges e = some arc →
      esDistOf n base z' v < esDistOf n base z' arc.src + arc.weight) ∧
    (v ≠ s'.source → esDistOf n base z' v ≤ capD →
      ∃ e rest arc, suf = e :: rest ∧ s'.edges e = some arc ∧
        esDistOf n base z' arc.src + arc.weight = esDistOf n base z' v)

private theorem ESFinAlignInv.skip {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z' y : Data rES}
    {k : ℕ} (hkn : k < n)
    (hI : ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x k z')
    (hby : y.Bounded w) (hmy : y.mem = z'.mem) (hbry : ESBaseRegs n mCap capD source base y)
    (ht0y : y.regs esT0 = k + 1)
    (hfry : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = z'.regs (fFib j))
    (hsk : (⟨k, hkn⟩ : Fin n) = s'.source ∨ capD < esDistOf n base z' ⟨k, hkn⟩) :
    ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x (k + 1) y := by
  let v₀ : Fin n := ⟨k, hkn⟩
  refine ⟨hkn, hI.frame.step hby hbry hfry (fun a _ => congrFun hmy a),
    ht0y, fun v => (congrFun hmy _).trans (hI.dist_exact v),
    fun v hv => by
      change y.mem (base + (11 * n + 1) + v.val) = y.mem (base + (10 * n + 1) + v.val)
      rw [hmy]
      exact hI.cur_unaligned v (by omega), fun v hv => ?_⟩
  have hny : esInNextOf n mCap base y = esInNextOf n mCap base z' :=
    esInNextOf_eq_of_mem fun a _ => congrFun hmy a
  have hcy : esInCurOf n base y = esInCurOf n base z' :=
    esInCurOf_eq_of_mem fun a _ => congrFun hmy a
  have hdy : esDistOf n base y = esDistOf n base z' :=
    esDistOf_eq_of_mem fun a _ => congrFun hmy a
  by_cases hvk : v.val = k
  · have hv0 : v = v₀ := Fin.ext hvk
    subst hv0
    refine ⟨[], inLists v₀, by simp, by
        rw [hny, hcy, hI.cur_unaligned v₀ le_rfl]
        exact hI.frame.graph.in_ind v₀,
      by simp, fun h1 h2 => by
        rw [hdy] at h2
        rcases hsk with h | hgt
        · exact absurd h h1
        · dsimp only [v₀] at h2
          omega⟩
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hI.cur_aligned v (by omega)
    exact ⟨pre, suf, hsp, by
        rw [hny, hcy]
        exact hind,
      fun e he arc h => hdy ▸ hpre e he arc h, fun h1 h2 => hdy ▸ hpar h1 (hdy ▸ h2)⟩

private theorem esFinAlignBody_scan_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z' z_a : Data rES}
    {k : ℕ} (hkn : k < n) (hD_s : s'.capD = capD)
    (htri : ∀ e arc, s'.edges e = some arc →
      exactTruncatedDist s' arc.dst ≤ exactTruncatedDist s' arc.src + arc.weight)
    (htight_ex : ∀ v : Fin n, v ≠ s'.source → exactTruncatedDist s' v ≤ capD →
      ∃ e ∈ inLists v, ∃ arc, s'.edges e = some arc ∧
        exactTruncatedDist s' arc.src + arc.weight = exactTruncatedDist s' v)
    (hI : ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x k z')
    (hvs : (⟨k, hkn⟩ : Fin n) ≠ s'.source)
    (hltD : esDistOf n base z' ⟨k, hkn⟩ < capD + 1)
    (hba : z_a.Bounded w) (hbra : ESBaseRegs n mCap capD source base z_a)
    (hfr_a : ∀ j : Fin FibonacciHeap.rFib, z_a.regs (fFib j) = z'.regs (fFib j))
    (hma : z_a.mem = z'.mem) (ht0a : z_a.regs esT0 = k)
    (ht2a : z_a.regs esT2 = esDistOf n base z' ⟨k, hkn⟩) :
    ∃ z_s t_s z₁,
      ExecWithin w esScanInCurCode z_a z_s t_s ∧
      ExecWithin w (ram_exact[ esT0 ← esT0 + esOneP ] : Code .exact rES) z_s z₁ 1 ∧
      ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x (k + 1) z₁ ∧
      t_s ≤ 28 + esInCredit * (inLists ⟨k, hkn⟩).length := by
  let v₀ : Fin n := ⟨k, hkn⟩
  have hGa : ESGraphInv n mCap WMax base s' loaded inLists outLists z_a :=
    esGraph_of_fib (x := z') (fun _ _ => congrFun hma _) hI.frame.graph
  have hda : esDistOf n base z_a = esDistOf n base z' :=
    esDistOf_eq_of_mem fun a _ => congrFun hma a
  have hna : esInNextOf n mCap base z_a = esInNextOf n mCap base z' :=
    esInNextOf_eq_of_mem fun a _ => congrFun hma a
  have hca : esInCurOf n base z_a = esInCurOf n base z' :=
    esInCurOf_eq_of_mem fun a _ => congrFun hma a
  -- Run `esScanInCurCode` on `v₀` starting from `inHead[v₀]`.
  obtain ⟨z_s, t_s, pre', suf', hsc_ex, hbs, hbrs, _, hts0, _, hts3, hfibs_r, hms,
    hsp', hind', _, hpot_s, hpre', ht30, ht3ne⟩ :=
    esScanInCurCode_exec hVal v₀ hba hbra hGa
      (fun v => by
        rw [hda, hI.dist_exact v, ← hD_s]
        exact exactTruncatedDist_le s' v)
      ht0a (by
        rw [hda]
        exact ht2a)
      (by simp : inLists v₀ = [] ++ inLists v₀)
      (by
        rw [hna, hca, hI.cur_unaligned v₀ le_rfl]
        exact hI.frame.graph.in_ind v₀) (by simp)
  -- Increment loop counter `esT0` and verify the alignment invariant for `k + 1`.
  have hinc_wp : WP w (ram_exact[ esT0 ← esT0 + esOneP ] : Code .exact rES) z_s fun z₁ t =>
      t ≤ 1 ∧ z₁ = z_s.set esT0 (k + 1) ∧ z₁.Bounded w := by
    refine WP.bounded hbs ?_
    wram_exec [hbrs.regs_oneP, hts0]
    · intro hby
      exact ⟨le_rfl, rfl, hby⟩
  obtain ⟨z₁, t_inc, hinc_ex, ht_inc, hz₁, hby⟩ := hinc_wp
  subst hz₁
  have hmem_s (a : ℕ) (hne : a ≠ base + (11 * n + 1) + k) : z_s.mem a = z'.mem a :=
    (hms a hne).trans (congrFun hma a)
  have hds : ∀ v, esDistOf n base z_s v = exactTruncatedDist s' v := fun v => by
    have hv := v.isLt
    exact (hmem_s _ (by omega)).trans (hI.dist_exact v)
  have hne0 : z_s.regs esT3 ≠ 0 := fun h0 => by
    have hpre_all : pre' = inLists v₀ := by simpa [ht30 h0] using hsp'.symm
    have hle_ex : exactTruncatedDist s' v₀ ≤ capD := by
      rw [← hI.dist_exact v₀]
      dsimp only [v₀]
      omega
    obtain ⟨e, he, arc, hopt, htight⟩ := htight_ex v₀ hvs hle_ex
    have hstr := hpre' e (hpre_all.symm ▸ he) arc hopt
    rw [hds, hds] at hstr
    omega
  refine ⟨z_s, t_s, z_s.set esT0 (k + 1), hsc_ex, hinc_ex.mono ht_inc,
    ⟨hkn, hI.frame.step hby (esBaseRegs_of_eq hbrs (fun i _ _ => by wram_simp))
      (fun j => by
        simp (disch := decide) only [set_regs_fFib]
        exact (hfibs_r j).trans (hfr_a j))
      (fun a ha => hmem_s a (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega)),
      by wram_simp, hds, fun v hv => by
        have hvlt := v.isLt
        change z_s.mem (base + (11 * n + 1) + v.val) = z_s.mem (base + (10 * n + 1) + v.val)
        rw [hmem_s _ (by omega), hmem_s _ (by omega)]
        exact hI.cur_unaligned v (by omega),
      fun v hv => ?_⟩, by
      dsimp only [v₀] at hpot_s
      omega⟩
  by_cases hvk : v.val = k
  · have hv0 : v = v₀ := Fin.ext hvk
    subst hv0
    refine ⟨pre', suf', hsp', hind', hpre', fun _ _ => ?_⟩
    obtain ⟨e, rest, arc, hsuf, hopt, hle⟩ := ht3ne hne0
    have htr := htri e arc hopt
    have hm := hI.frame.graph.edges_match e
    rw [hopt] at hm
    have he_in : e ∈ inLists v₀ := by
      rw [hsp', hsuf]
      simp
    have hdst : arc.dst = v₀ :=
      Fin.ext (hm.right.right.right.left.symm.trans ((hI.frame.graph.in_mem v₀ e).mp he_in).right)
    rw [hdst] at htr
    change esDistOf n base z_s arc.src + arc.weight ≤ esDistOf n base z_s v₀ at hle
    rw [hds, hds] at hle
    exact ⟨e, rest, arc, hsuf, hopt, by
      change esDistOf n base z_s arc.src + arc.weight = esDistOf n base z_s v₀
      rw [hds, hds]
      omega⟩
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hI.cur_aligned v (by omega)
    have hcv : esInCurOf n base z_s v = esInCurOf n base z' v := hmem_s _ (by omega)
    have hnv : esInNextOf n mCap base z_s = esInNextOf n mCap base z' :=
      memSlice_eq fun a h1 _ => hmem_s a (by omega)
    refine ⟨pre, suf, hsp, by
        change IndList (esInNextOf n mCap base z_s) (esInCurOf n base z_s v) suf
        rw [hnv, hcv]
        exact hind,
      fun e he arc hopt => by
        change esDistOf n base z_s v < esDistOf n base z_s arc.src + arc.weight
        rw [hds, hds, ← hI.dist_exact, ← hI.dist_exact]
        exact hpre e he arc hopt,
      fun hvs' hle' => by
        change esDistOf n base z_s v ≤ capD at hle'
        rw [hds, ← hI.dist_exact] at hle'
        obtain ⟨e, rest, arc, hsuf, hopt, ht⟩ := hpar hvs' hle'
        exact ⟨e, rest, arc, hsuf, hopt, by
          change esDistOf n base z_s arc.src + arc.weight = esDistOf n base z_s v
          rw [hds, hds, ← hI.dist_exact, ← hI.dist_exact]
          exact ht⟩⟩

private theorem esFinAlignBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z' : Data rES}
    {k : ℕ} (hkn : k < n) (hsrc_s : s'.source = source) (hD_s : s'.capD = capD)
    (htri : ∀ e arc, s'.edges e = some arc →
      exactTruncatedDist s' arc.dst ≤ exactTruncatedDist s' arc.src + arc.weight)
    (htight_ex : ∀ v : Fin n, v ≠ s'.source → exactTruncatedDist s' v ≤ capD →
      ∃ e ∈ inLists v, ∃ arc, s'.edges e = some arc ∧
        exactTruncatedDist s' arc.src + arc.weight = exactTruncatedDist s' v)
    (hI : ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x k z') :
    ∃ z₁ t₁, ExecWithin w esFinAlignBody z' z₁ t₁ ∧
      ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x (k + 1) z₁ ∧
      t₁ ≤ 43 + esInCredit * (inLists ⟨k, hkn⟩).length := by
  let v₀ : Fin n := ⟨k, hkn⟩
  have hbr' := hI.frame.baseRegs
  refine WP.bounded hI.frame.bounded ?_
  by_cases hvs : v₀ = s'.source
  · have hvs_v : k = source.val := by
      rw [← hsrc_s]
      exact congrArg Fin.val hvs
    wram_exec [esFinAlignBody, hbr'.regs_src, hbr'.regs_zeroP, hbr'.regs_oneP, hI.t0_eq, hvs_v]
    · intro hby
      exact ⟨hI.skip hkn hby rfl (esBaseRegs_of_eq hbr' (fun i _ _ => by wram_simp))
        (by wram_simp [hvs_v]) (fun j => by simp (disch := decide) only [set_regs_fFib])
        (Or.inl hvs), by omega⟩
  · have hvs_v : k ≠ source.val := fun h => hvs (Fin.ext (by simp [v₀, hsrc_s, h]))
    have hdv_m : z'.mem (base + (9 * n + 1) + k) = esDistOf n base z' v₀ := rfl
    by_cases hltD : esDistOf n base z' v₀ < capD + 1
    · wram_exec [esFinAlignBody, hbr'.regs_src, hbr'.regs_distBase, hbr'.regs_capD,
        hbr'.regs_oneP, hI.t0_eq, hvs_v, hdv_m, hltD]
      · refine WP.name fun z_a hz_a => ?_
        have hba : z_a.Bounded w := by
          subst hz_a
          have := hI.frame.bounded
          wram_bounded
          all_goals wram_omega
        obtain ⟨z_s, t_s, z₁, hsc_ex, hinc_ex, hI₁, ht_s⟩ :=
          esFinAlignBody_scan_step hVal hkn hD_s htri htight_ex hI hvs hltD hba
            (esBaseRegs_of_eq hbr' (fun i _ _ => by
              subst hz_a
              wram_simp))
            (fun j => by
              subst hz_a
              simp (disch := decide) only [set_regs_fFib])
            (by
              subst hz_a
              rfl)
            (by
              subst hz_a
              wram_simp [hI.t0_eq])
            (by
              subst hz_a
              wram_simp [esDistOf, v₀])
        exact WP.of_execWithin hsc_ex (WP.of_execWithin hinc_ex fun _ => ⟨hI₁, by omega⟩)
    · wram_exec [esFinAlignBody, hbr'.regs_src, hbr'.regs_distBase, hbr'.regs_capD,
        hbr'.regs_oneP, hbr'.regs_zeroP, hI.t0_eq, hvs_v, hdv_m, hltD]
      · intro hby
        exact ⟨hI.skip hkn hby rfl (esBaseRegs_of_eq hbr' (fun i _ _ => by wram_simp))
          (by wram_simp) (fun j => by simp (disch := decide) only [set_regs_fFib])
          (Or.inr (by
            dsimp only [v₀] at hltD
            omega)), by omega⟩

private theorem esFinAlignLoop_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    (hsrc_s : s'.source = source) (hD_s : s'.capD = capD)
    (hpos_s' : ∀ eid a, s'.edges eid = some a → 0 < a.weight)
    (hFz : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z)
    (hdist_ex : ∀ v : Fin n, esDistOf n base z v = exactTruncatedDist s' v)
    (hcur_hd : ∀ v : Fin n, esInCurOf n base z v = esInHeadOf n base z v) :
    ∃ y t, ExecWithin w esFinAlignLoop z y t ∧
      ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x y ∧
      ESRepairInv n mCap capD base s' inLists (IndexedMinPQ.empty n) y ∧
      t ≤ 48 * n + esInCredit * mCap + 10 := by
  have htri : ∀ e arc, s'.edges e = some arc →
      exactTruncatedDist s' arc.dst ≤ exactTruncatedDist s' arc.src + arc.weight := by
    intro e arc hopt
    by_cases hle : exactTruncatedDist s' arc.src + arc.weight ≤ s'.capD
    · exact exactTruncatedDist_le_of_weightedReach
        (WeightedReach.step e arc (weightedReach_exactTruncatedDist (by omega)) hopt rfl rfl
          (hpos_s' e arc hopt) hle)
    · have := exactTruncatedDist_le s' arc.dst
      omega
  have htight_ex : ∀ v : Fin n, v ≠ s'.source → exactTruncatedDist s' v ≤ capD →
      ∃ e ∈ inLists v, ∃ arc, s'.edges e = some arc ∧
        exactTruncatedDist s' arc.src + arc.weight = exactTruncatedDist s' v := by
    intro v hvs hle
    have hle_s' : exactTruncatedDist s' v ≤ s'.capD := by
      rw [hD_s]
      exact hle
    have hrv := weightedReach_exactTruncatedDist (s := s') (v := v) hle_s'
    generalize hdv : exactTruncatedDist s' v = dv at hrv
    cases hrv with
    | refl => exact absurd rfl hvs
    | @step u _ d₀ eid arc hru hopt hsrc hdst _ _ =>
      have hm := hFz.graph.edges_match eid
      rw [hopt] at hm
      have hin_e : eid ∈ inLists v :=
        (hFz.graph.in_mem v eid).mpr ⟨hm.left, by rw [hm.right.right.right.left, hdst]⟩
      have hdu_le := exactTruncatedDist_le_of_weightedReach hru
      have htr := htri eid arc hopt
      rw [hsrc, hdst] at htr
      refine ⟨eid, hin_e, arc, hopt, ?_⟩
      rw [hsrc]
      omega
  -- Induct over the suffix `[k, n)` of vertices remaining to be aligned.
  let I3 := ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x
  have hloop3 : ∀ k z', I3 k z' → ∃ y t', ExecWithin w (Code.loop (.lt esT0 esN) esFinAlignBody)
      z' y t' ∧ I3 n y ∧
      t' ≤ 48 * (n - k) + esInCredit * (∑ v ∈ Finset.univ.filter (fun v : Fin n => k ≤ v.val),
        (inLists v).length) + 2 := by
    intro k
    induction hr : n - k generalizing k with
    | zero =>
      intro z' hI
      have hle_n := hI.le_n
      have hkn : k = n := by omega
      subst hkn
      exact ⟨z', 2, .loop_exit (by simp [Cond.holds_lt, hI.t0_eq, hI.frame.baseRegs.regs_n]),
        hI, by omega⟩
    | succ d ih =>
      intro z' hI
      have hkn : k < n := by omega
      let v₀ : Fin n := ⟨k, hkn⟩
      obtain ⟨z₁, t₁, hs_ex, hI₁, ht₁⟩ := esFinAlignBody_step hSpace hVal hkn hsrc_s hD_s htri
        htight_ex hI
      obtain ⟨y, t₂, hr_ex, hIy, ht₂⟩ := ih (k + 1) (by omega) z₁ hI₁
      have hflt : Finset.univ.filter (fun v : Fin n => k ≤ v.val) =
          insert v₀ (Finset.univ.filter (fun v : Fin n => k + 1 ≤ v.val)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, v₀]
        omega
      have hnm : v₀ ∉ Finset.univ.filter (fun v : Fin n => k + 1 ≤ v.val) := by simp [v₀]
      have hsum_step : (∑ v ∈ Finset.univ.filter (fun v : Fin n => k ≤ v.val),
        (inLists v).length) = (inLists v₀).length +
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => k + 1 ≤ v.val), (inLists v).length := by
        rw [hflt, Finset.sum_insert hnm]
      refine ⟨y, t₁ + t₂ + 2,
        .loop_iter (by simp [Cond.holds_lt, hI.t0_eq, hI.frame.baseRegs.regs_n, hkn]) hs_ex hr_ex,
        hIy, ?_⟩
      dsimp only [v₀] at hsum_step
      rw [hsum_step, Nat.mul_add, Nat.mul_add]
      omega
  refine WP.bounded hFz.bounded ?_
  wram_exec [esFinAlignLoop, hFz.baseRegs.regs_zeroP]
  · refine WP.name fun z₀ hz₀ => ?_
    have hI0 : I3 0 z₀ := by
      subst hz₀
      exact ⟨Nat.zero_le n, hFz.set esT0 0 (by decide) (hVal.of_le (by omega)),
        by wram_simp, hdist_ex, fun v _ => hcur_hd v, fun _ hv => by omega⟩
    obtain ⟨y, t_l, hl_ex, hIy, htl⟩ := hloop3 0 z₀ hI0
    have hsum_le : ∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ v.val),
        (inLists v).length ≤ mCap := by
      have hall : Finset.univ.filter (fun v : Fin n => 0 ≤ v.val) = Finset.univ := by
        ext
        simp
      rw [hall]
      exact sum_inLists_length_le hFz.graph
    refine WP.of_execWithin hl_ex fun _ =>
      ⟨hIy.frame, ⟨by rw [hIy.dist_exact, exactTruncatedDist_source],
          fun v => by
            rw [hIy.dist_exact, ← hD_s]
            exact exactTruncatedDist_le s' v,
          fun e arc hopt => by
            rw [hIy.dist_exact, hIy.dist_exact]
            exact htri e arc hopt,
          fun _ _ h => by simp [IndexedMinPQ.empty] at h,
          fun v => by
            obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hIy.cur_aligned v v.isLt
            exact ⟨pre, suf, hsp, hind, hpre, fun h1 _ h3 => hpar h1 h3⟩⟩, ?_⟩
    stride_omega

private theorem esFinalize_potential_le {n mCap capD WMax w base : ℕ}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {y : Data rES}
    (hlock : y.regs esLocked = 1) (hpf0 : FibonacciHeap.potential (y.comap fFib) = 0)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (y.comap fFib))
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists y)
    (hR : ESRepairInv n mCap capD base s' inLists (IndexedMinPQ.empty n) y) :
    evenShiloachPotential n mCap capD base y ≤
      (esVertCredit n * n + (esOutCredit n + 3 * esInCredit) * mCap) * (capD + 1) := by
  rw [esPotential_eq_locked hlock hfib hG.in_ind hG.out_ind, hpf0,
    IndexedMinPQ.dom_empty, Finset.card_empty]
  have hv_le : ∑ v : Fin n, (capD + 1 - esDistOf n base y v) ≤ n * (capD + 1) :=
    (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans (by simp)
  have ho_le : ∑ v : Fin n, (outLists v).length * (capD + 1 - esDistOf n base y v) ≤
      mCap * (capD + 1) := by
    calc _ ≤ ∑ v : Fin n, (outLists v).length * (capD + 1) :=
          Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (∑ v : Fin n, (outLists v).length) * (capD + 1) := (Finset.sum_mul ..).symm
      _ ≤ mCap * (capD + 1) := Nat.mul_le_mul_right _ (sum_outLists_length_le hG)
  have hi_le : ∑ v : Fin n, (2 * (inLists v).length * (capD + 1 - esDistOf n base y v) +
      (walkList (esInNextOf n mCap base y) mCap (esInCurOf n base y v)).length) ≤
      3 * mCap * (capD + 1) := by
    have hterm : ∀ v : Fin n,
        2 * (inLists v).length * (capD + 1 - esDistOf n base y v) +
        (walkList (esInNextOf n mCap base y) mCap (esInCurOf n base y v)).length ≤
        3 * (inLists v).length * (capD + 1) := fun v => by
      obtain ⟨pre, suf, hsp, hind, _, _⟩ := hR.cur_split v
      have hw : (walkList (esInNextOf n mCap base y) mCap (esInCurOf n base y v)).length =
          suf.length := hind.walkList_mCap ▸ rfl
      have hsl : suf.length ≤ (inLists v).length := by
        rw [hsp, List.length_append]
        omega
      have h2 := Nat.mul_le_mul_left (2 * (inLists v).length)
        (Nat.sub_le (capD + 1) (esDistOf n base y v))
      have h1 := hsl.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos capD))
      rw [hw]
      nlinarith only [h1, h2]
    calc _ ≤ ∑ v : Fin n, 3 * (inLists v).length * (capD + 1) :=
          Finset.sum_le_sum fun v _ => hterm v
      _ = 3 * (∑ v : Fin n, (inLists v).length) * (capD + 1) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ ≤ 3 * mCap * (capD + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_inLists_length_le hG))
  have hm1 := Nat.mul_le_mul_left (esVertCredit n) hv_le
  have hm2 := Nat.mul_le_mul_left (esOutCredit n) ho_le
  have hm3 := Nat.mul_le_mul_left esInCredit hi_le
  have hring : esVertCredit n * (n * (capD + 1)) + esOutCredit n * (mCap * (capD + 1)) +
      esInCredit * (3 * mCap * (capD + 1)) =
      (esVertCredit n * n + (esOutCredit n + 3 * esInCredit) * mCap) * (capD + 1) := by ring
  omega

private theorem esFinalize_init_relax0 {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x x₁ x₂ : Data rES}
    (hx₂ : x₂ = ((x₁.set esT1 (base + (9 * n + 1) + source.val)).write
      (base + (9 * n + 1) + source.val) 0).set esT0 0)
    (hsrc_s' : s'.source = source) (hD_s' : s'.capD = capD)
    (hFx₁ : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x₁)
    (hx₁_dist : ∀ v : Fin n, esDistOf n base x₁ v = capD + 1)
    (hx₁_cur : ∀ v : Fin n, esInCurOf n base x₁ v = esInHeadOf n base x₁ v) :
    ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x₂ ∧
      x₂.regs esT0 = 0 ∧
      (∀ v : Fin n, esInCurOf n base x₂ v = esInHeadOf n base x₂ v) ∧
      (∀ v : Fin n, esDistOf n base x₂ v ≤ capD + 1) ∧
      (∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base x₂ v) ∧
      (∀ v d, WeightedReach s' v d → d ≤ 0 → esDistOf n base x₂ v ≤ d) := by
  subst hx₂
  have hd_eq : ∀ v : Fin n,
      esDistOf n base (((x₁.set esT1 (base + (9 * n + 1) + source.val)).write
        (base + (9 * n + 1) + source.val) 0).set esT0 0) v =
      if v = source then 0 else capD + 1 := fun v => by
    simp only [esDistOf]
    by_cases hv : v = source
    · subst hv
      simp only [↓reduceIte, Data.set_mem, Data.write_mem, Function.update_self]
    · have hne : v.val ≠ source.val := Fin.val_ne_of_ne hv
      have hne_addr : base + (9 * n + 1) + v.val ≠ base + (9 * n + 1) + source.val := by omega
      simp only [hv, ↓reduceIte, Data.set_mem, Data.write_mem, Function.update_of_ne hne_addr]
      exact hx₁_dist v
  have hbx₂ : (((x₁.set esT1 (base + (9 * n + 1) + source.val)).write
      (base + (9 * n + 1) + source.val) 0).set esT0 0).Bounded w := by
    have := hFx₁.bounded
    wram_bounded
    all_goals wram_omega
  refine ⟨hFx₁.step hbx₂
    (esBaseRegs_of_eq hFx₁.baseRegs (fun i _ _ => by wram_simp))
    (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
    (fun a ha => by rcases ha with h | ⟨h1, h2⟩ | h <;> wram_simp),
    by wram_simp,
    fun v => by
      simp only [esInCurOf, esInHeadOf]
      wram_simp [show x₁.mem (base + (11 * n + 1) + v.val) =
        x₁.mem (base + (10 * n + 1) + v.val) from hx₁_cur v],
    fun v => by
      rw [hd_eq]
      split_ifs <;> omega,
    fun v => by
      rw [hd_eq]
      split_ifs with hv
      · subst hv
        rw [← hsrc_s', exactTruncatedDist_source]
      · rw [← hD_s']
        exact exactTruncatedDist_le s' v,
    fun v d hr hd0 => by
      cases hr with
      | refl =>
        rw [hd_eq]
        simp [hsrc_s']
      | step _ _ _ _ _ _ hwp _ => omega⟩

private theorem esFinalizeCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES}
    (hinv : ESInv n mCap capD WMax w base source s x) (hval : decrementalValid WMax s .finalize) :
    ∃ y t, ExecWithin w esFinalizeCode x y t ∧
      ESInv n mCap capD WMax w base source { s with locked := true } y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + 10 + evenShiloachPotential n mCap capD base y ≤
        evenShiloachCharge s .finalize + evenShiloachPotential n mCap capD base x := by
  obtain ⟨hb, hsrc_s, hD_s, hbr, hfib, _, loaded, inLists, outLists, hG, hU, _⟩ := hinv
  have hlock_s : s.locked = false := hval
  have hpf_zero : FibonacciHeap.potential (x.comap fFib) = 0 := (hU hlock_s).right
  let s' : DecrementalSSSPState n mCap := { s with locked := true }
  have hsrc_s' : s'.source = source := hsrc_s
  have hD_s' : s'.capD = capD := hD_s
  have hG_s' : ESGraphInv n mCap WMax base s' loaded inLists outLists x :=
    ⟨hG.in_ind, hG.out_ind, hG.in_mem, hG.out_mem, hG.loaded_bounds, hG.edges_match⟩
  have hpos_s' : ∀ eid arc, s'.edges eid = some arc → 0 < arc.weight := fun eid arc hopt => by
    have hm := hG_s'.edges_match eid
    rw [hopt] at hm
    have h1 := (hG_s'.loaded_bounds eid hm.left).right.right.left
    have h2 := hm.right.right.right.right
    omega
  have hFinF_x : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x :=
    ⟨hb, hbr, fun _ => rfl, hfib, hG_s', Modifies.refl _ _⟩
  -- Phase 1: initialize `dist[v] := capD + 1` and `inCur[v] := inHead[v]` for all `v`.
  obtain ⟨x₁, hx₁_ex, hFx₁, hx₁_dist, hx₁_cur⟩ := esFinInitLoop_exec hSpace hVal hFinF_x
  -- Phase 2: set up the `capD`-round bounded Bellman–Ford relaxation loop invariant.
  let RelaxInv (k : ℕ) (z : Data rES) : Prop :=
    k ≤ capD ∧ ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z ∧
    z.regs esT0 = k ∧
    (∀ v : Fin n, esInCurOf n base z v = esInHeadOf n base z v) ∧
    (∀ v : Fin n, esDistOf n base z v ≤ capD + 1) ∧
    (∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base z v) ∧
    (∀ v d, WeightedReach s' v d → d ≤ k → esDistOf n base z v ≤ d)
  have hrounds := esCountLoop_exec (w := w) (rIdx := esT0) (rLim := esCapD)
    (body := ram_exact[⟪esFinRelaxRound⟫; esT0 ← esT0 + esOneP])
    (N := capD) (stepT := 22 * mCap + 6) (I := RelaxInv)
    (fun _ _ hI => hI.left)
    (fun _ _ hI => hI.right.right.left)
    (fun _ _ hI => hI.right.left.baseRegs.regs_capD)
    (fun k z ⟨_, hFz, ht0, hcur, hdl, hge, hcomp⟩ hkD => by
      obtain ⟨z₁, hr_ex, hF1, ht01, hc1, hd1, hge1, hcomp1⟩ :=
        esFinRelaxRound_exec hSpace hVal hD_s' hpos_s' hFz ht0 hcur hdl hge hcomp
      let z₂ := z₁.set esT0 (k + 1)
      have hinc : ExecWithin w (ram_exact[esT0 ← esT0 + esOneP] : Code .exact rES) z₁ z₂ 1 := by
        dsimp only [z₂]
        wram_exec [ht01, hF1.baseRegs.regs_oneP]
      exact ⟨z₂, (hr_ex.seq hinc).mono (by omega), hkD,
        hF1.set esT0 (k + 1) (by decide) (hVal.of_le (by omega)),
        by simp [z₂], hc1, hd1, hge1, hcomp1⟩)
  -- Phase 3: execute initialization, relaxation, cursor alignment, and lock transition.
  refine WP.bounded hb ?_
  wram_exec [esFinalizeCode]
  · refine WP.of_execWithin hx₁_ex ?_
    wram_exec [hFx₁.baseRegs.regs_distBase, hFx₁.baseRegs.regs_src, hFx₁.baseRegs.regs_zeroP]
    · refine WP.name fun x₂ hx₂ => ?_
      have hI0 : RelaxInv 0 x₂ :=
        ⟨Nat.zero_le capD,
          esFinalize_init_relax0 hSpace hx₂ hsrc_s' hD_s' hFx₁ hx₁_dist hx₁_cur⟩
      obtain ⟨x₃, hr_ex, ⟨_, hF3, _, hc3, hd3, hge3, hcomp3⟩⟩ := hrounds 0 x₂ hI0
      have hex3 : ∀ v : Fin n, esDistOf n base x₃ v = exactTruncatedDist s' v := fun v => by
        have h1 := hge3 v
        have h2 := hd3 v
        by_cases hle : exactTruncatedDist s' v ≤ capD
        · have hle_s' : exactTruncatedDist s' v ≤ s'.capD := by
            rw [hD_s']
            exact hle
          have h3 := hcomp3 v _ (weightedReach_exactTruncatedDist hle_s') hle
          omega
        · have := exactTruncatedDist_le s' v
          omega
      refine WP.of_execWithin hr_ex ?_
      obtain ⟨x₄, t_al, hal_ex, hF4, hR4, htal⟩ :=
        esFinAlignLoop_exec hSpace hVal hsrc_s' hD_s' hpos_s' hF3 hex3 hc3
      apply WP.seq
      refine WP.of_execWithin hal_ex ?_
      wram_exec [hF4.baseRegs.regs_oneP]
      · intro hby
        have hbr_y : ESBaseRegs n mCap capD source base (x₄.set esLocked 1) :=
          esBaseRegs_of_eq hF4.baseRegs (fun i _ _ => by wram_simp)
        have hfib_y : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n)
            ((x₄.set esLocked 1).comap fFib) :=
          fibInv_of_es_mem_regs (x := x₄) hby (fun j _ => set_regs_fFib (by decide) j)
            (fun _ _ => rfl) hF4.fib
        have hG_y : ESGraphInv n mCap WMax base s' loaded inLists outLists (x₄.set esLocked 1) :=
          esGraph_of_fib (x := x₄) (fun _ _ => rfl) hF4.graph
        have hpf0 : FibonacciHeap.potential ((x₄.set esLocked 1).comap fFib) = 0 :=
          (FibonacciHeap.potential_supported fun j _ => by
            simp (disch := decide) only [Data.comap, Function.comp_apply, set_regs_fFib,
              hF4.fibRegs]).trans hpf_zero
        have hpot_y := esFinalize_potential_le (by simp) hpf0 hfib_y hG_y
          ⟨hR4.dist_source, hR4.dist_le, hR4.tri, hR4.q_spec, hR4.cur_split⟩
        refine ⟨⟨hby, hsrc_s, hD_s, hbr_y, hfib_y, by simp, loaded, inLists, outLists, hG_y,
          by simp, fun _ => ⟨hR4.dist_source, hR4.dist_le, hR4.tri, hR4.q_spec,
            hR4.cur_split⟩⟩,
          hF4.mod, ?_⟩
        simp only [evenShiloachCharge, hD_s, Nat.sub_zero, esInCredit] at hpot_y htal ⊢
        nlinarith only [hpot_y, htal]

/-! ### Bellman Uniqueness, Query Execution, Dispatcher, and `evenShiloachImpl` -/

/-- **Bellman Optimality Fixed-Point Uniqueness:**
Any distance assignment `dist : Fin n → ℕ` with `dist source = 0`, `dist v ≤ capD + 1`,
the triangle inequality on all active edges, and a tight active incoming parent for every
non-source vertex with `dist v ≤ capD` equals `exactTruncatedDist s` everywhere. -/
theorem exactTruncatedDist_eq_of_bellman {n mCap : ℕ} {s : DecrementalSSSPState n mCap}
    {dist : Fin n → ℕ}
    (hPos : ∀ eid arc, s.edges eid = some arc → 0 < arc.weight)
    (hSrc : dist s.source = 0)
    (hCap : ∀ v, dist v ≤ s.capD + 1)
    (hTri : ∀ eid arc, s.edges eid = some arc → dist arc.dst ≤ dist arc.src + arc.weight)
    (hPar : ∀ v, v ≠ s.source → dist v ≤ s.capD →
      ∃ eid arc, s.edges eid = some arc ∧ arc.dst = v ∧ dist arc.src + arc.weight = dist v) :
    ∀ v, dist v = exactTruncatedDist s v := by
  -- Lower bound: `dist` is bounded above by every valid walk weight.
  have hle : ∀ v d, WeightedReach s v d → dist v ≤ d := by
    intro v d hr
    induction hr with
    | refl => rw [hSrc]
    | step eid arc _ hopt hsrc hdst _ _ ih =>
      have ht := hTri eid arc hopt
      rw [hsrc, hdst] at ht
      omega
  -- Upper bound: reconstruct a tight walk by strong induction on `dist v`.
  have hge : ∀ k v, dist v = k → exactTruncatedDist s v ≤ dist v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hdv
      by_cases hvs : v = s.source
      · subst hvs
        rw [exactTruncatedDist_source]
        omega
      · by_cases hlt : dist v ≤ s.capD
        · obtain ⟨eid, arc, hopt, hdst, htight⟩ := hPar v hvs hlt
          have hw := hPos eid arc hopt
          have hu_lt : dist arc.src < k := by omega
          have hu_le : exactTruncatedDist s arc.src ≤ dist arc.src :=
            ih (dist arc.src) hu_lt arc.src rfl
          have hu_cap : exactTruncatedDist s arc.src ≤ s.capD := by omega
          have hru := weightedReach_exactTruncatedDist hu_cap
          have hrv := WeightedReach.step eid arc hru hopt rfl hdst hw (by omega)
          have := exactTruncatedDist_le_of_weightedReach hrv
          omega
        · have := exactTruncatedDist_le s v
          omega
  intro v
  have h1 : exactTruncatedDist s v ≤ dist v := hge (dist v) v rfl
  have h2 : dist v ≤ exactTruncatedDist s v := by
    by_cases hlt : exactTruncatedDist s v ≤ s.capD
    · exact hle v _ (weightedReach_exactTruncatedDist hlt)
    · have := hCap v
      omega
  omega

private theorem esRepairInv_dist_eq_exact {n mCap capD WMax base : ℕ}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES} (hD : s.capD = capD)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hR : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x) :
    ∀ v : Fin n, esDistOf n base x v = exactTruncatedDist s v := by
  apply exactTruncatedDist_eq_of_bellman
  · intro eid arc hopt
    have hm := hG.edges_match eid
    rw [hopt] at hm
    obtain ⟨hmem, _, _, _, hwt⟩ := hm
    have hb := hG.loaded_bounds eid hmem
    omega
  · exact hR.dist_source
  · intro v
    rw [hD]
    exact hR.dist_le v
  · exact hR.tri
  · intro v hvs hle
    obtain ⟨pre, suf, hsplit, _, _, hpar⟩ := hR.cur_split v
    obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar hvs rfl (by omega)
    have hmem_in : e ∈ inLists v := by
      rw [hsplit, hsuf]
      simp
    have hdst_eq : esDstOf n mCap base x e = v.val := ((hG.in_mem v e).mp hmem_in).right
    have hm := hG.edges_match e
    rw [hopt] at hm
    exact ⟨e, arc, hopt, Fin.ext (by omega), htight⟩

private theorem esQueryDistCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {x : Data rES} (v : Fin n)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s (.queryDist v)) (harg : x.regs esArg0 = v.val) :
    ∃ y, Exec w esQueryDistCode x y 2 ∧ y.mem = x.mem ∧ y.regs esOut = exactTruncatedDist s v ∧
      ESInv n mCap capD WMax w base source s y ∧
      evenShiloachPotential n mCap capD base y = evenShiloachPotential n mCap capD base x := by
  have ⟨hb, _, hD, hbr, _, _, loaded, inLists, outLists, hG, _, hR⟩ := hinv
  have hv := v.isLt
  have hfit_addr : Fits w (base + (9 * n + 1) + v.val) :=
    (hbr.regs_frontier ▸ hb.left esFrontier).of_le (by wram_omega)
  let y := (x.set esT0 (base + (9 * n + 1) + v.val)).set esOut (esDistOf n base x v)
  have hexec : Exec w esQueryDistCode x y 2 := by
    apply WP.Exact.exec
    wram_exec [esQueryDistCode, hbr.regs_distBase, harg, esDistOf, y]
    rfl
  have hreg_p : ∀ i : Fin rES, esInputReg i = false → y.regs i = x.regs i := fun i hi => by
    have h1 : i ≠ esOut := fun h => by
      subst h
      simp [esInputReg] at hi
    have h2 : i ≠ esT0 := fun h => by
      subst h
      simp [esInputReg] at hi
    simp [y, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]
  have hy_bnd : y.Bounded w := by
    refine ⟨fun i => ?_, hb.right⟩
    by_cases h1 : i = esOut
    · subst h1
      simp only [y, Data.set_regs_self, esDistOf]
      exact hb.right _
    · by_cases h2 : i = esT0
      · subst h2
        simp only [y, Data.set_regs_of_ne h1, Data.set_regs_self]
        exact hfit_addr
      · simp only [y, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]
        exact hb.left i
  refine ⟨y, hexec, rfl, ?_, esInv_supported hreg_p (fun _ _ => rfl) hy_bnd hinv,
    evenShiloachPotential_supported hreg_p (fun _ _ => rfl)⟩
  simp only [y, Data.set_regs_self]
  exact esRepairInv_dist_eq_exact hD hG (hR hval) v

private theorem esDispatchCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (o : DecrementalSSSPOp n mCap)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s o) (harg : evenShiloachArgMatch o x.regs) :
    ∃ y m, Exec w esDispatchCode x y m ∧
      evenShiloachDecode o y.regs = some ((decrementalSSSPSpec n mCap WMax).stepFn s o).snd ∧
      ESInv n mCap capD WMax w base source ((decrementalSSSPSpec n mCap WMax).stepFn s o).fst y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      m + evenShiloachPotential n mCap capD base y ≤
        evenShiloachCharge s o + evenShiloachPotential n mCap capD base x := by
  have hcond (r : Fin rES) : (Cond.eq r esZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hinv.baseRegs.regs_zeroP]
  cases o with
  | queryDist v =>
    obtain ⟨ht2, ht1, ht0, hv⟩ := harg
    obtain ⟨y, he, hm, hout, hinv_y, hpot⟩ := esQueryDistCode_exec v hinv hval hv
    refine ⟨y, 2 + 1 + 1 + 1, Exec.branch_pos ((hcond esTag2).mpr ht2)
        (Exec.branch_pos ((hcond esTag1).mpr ht1) (Exec.branch_pos ((hcond esTag0).mpr ht0) he)),
      by simp [evenShiloachDecode, decrementalSSSPSpec, decrementalStep, hout], hinv_y,
      hm ▸ Modifies.refl _ _,
      by simp [evenShiloachCharge, hpot]⟩
  | loadEdge eid u v wt =>
    obtain ⟨ht2, ht1, ht0, h0, h1, h2, h3⟩ := harg
    obtain ⟨y, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ :=
      esLoadEdgeCode_exec hVal eid u v wt hinv hval h0 h1 h2 h3
    refine ⟨y, m + 2 + 1 + 1, Exec.branch_pos ((hcond esTag2).mpr ht2)
        (Exec.branch_pos ((hcond esTag1).mpr ht1) (Exec.branch_neg (mt (hcond esTag0).mp ht0) he)),
      rfl, hinv_y, hmod, ?_⟩
    simp only [evenShiloachCharge, hpot]
    omega
  | finalize =>
    obtain ⟨ht2, ht1, ht0⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ := esFinalizeCode_exec hSpace hVal hinv hval
    refine ⟨y, m + 1 + 2 + 1, Exec.branch_pos ((hcond esTag2).mpr ht2)
        (Exec.branch_neg (mt (hcond esTag1).mp ht1) (Exec.branch_pos ((hcond esTag0).mpr ht0) he)),
      rfl, hinv_y, hmod, by omega⟩
  | deleteEdge eid =>
    obtain ⟨ht2, ht1, ht0, h0⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ :=
      esDeleteEdgeCode_exec hSpace hVal eid hinv hval h0
    refine ⟨y, m + 2 + 2 + 1, Exec.branch_pos ((hcond esTag2).mpr ht2)
        (Exec.branch_neg (mt (hcond esTag1).mp ht1)
          (Exec.branch_neg (mt (hcond esTag0).mp ht0) he)),
      rfl, hinv_y, hmod, ?_⟩
    simp only [evenShiloachCharge]
    omega
  | increaseWeight eid newW =>
    obtain ⟨ht2, h0, h1⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ :=
      esIncreaseWeightCode_exec hSpace hVal eid newW hinv hval h0 h1
    refine ⟨y, m + 2, Exec.branch_neg (mt (hcond esTag2).mp ht2) he,
      rfl, hinv_y, hmod, ?_⟩
    simp only [evenShiloachCharge]
    omega

/-- Uniform `SubroutineCode .exact rES 4` bundle for Even-Shiloach decremental bounded-distance
weighted SSSP, reusing canonical `FibonacciHeap.code` for orphan prioritization. -/
def evenShiloachSubroutine : SubroutineCode .exact rES 4 where
  allocSpan := esAllocSpan
  initSetup := esInitSetup
  code := esDispatchCode
  frontierReg := esFrontier
  baseReg := esBase
  initParams := ![esN, esMCap, esCapD, esSrc]
  curReg := esCur
  zeroReg := esZ
  oneReg := esO
  incCur := .exactBin .add esCur esCur esO
  input := esInputReg
  output := esOut

/-- Frontier register of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_frontierReg :
    evenShiloachSubroutine.frontierReg = ⟨47, by decide⟩ := by rfl

/-- Initialization parameter registers `![n, mCap, capD, source]` of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_initParams :
    evenShiloachSubroutine.initParams =
      ![⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨45, by decide⟩] := by rfl

/-- Persistent base-address register of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_baseReg :
    evenShiloachSubroutine.baseReg = ⟨46, by decide⟩ := by rfl

/-- Input/scratch register mask of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_input (i : Fin rES) :
    evenShiloachSubroutine.input i = decide ((17 ≤ i.val ∧ i.val < 42) ∨ 61 ≤ i.val) := by rfl

/-- Primary output register of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_output :
    evenShiloachSubroutine.output = ⟨68, by decide⟩ := by rfl

/-- **Headline 1A (`EvenShiloach` WordRAM Amortized Certificate + Worst-Case `O(1)` Query):**
For any `n`, `mCap`, `capD`, `WMax`, `source : Fin n`, `base`, and word width `w` admitting
the arena footprint (`evenShiloachSpace n mCap = 13 * n + 6 * mCap + 1`) and value envelope,
`evenShiloachSubroutine` realizes `decrementalSSSPSpec n mCap WMax` over `Basis.exact` (lifting
to `Basis.standard` via `.toStandard`) with `0` initial potential, `O(1)` edge loading, one-time
`O((n + mCap) · (capD + 1) · (log n + 1))` `finalize` preprocessing + potential fund, `O(log n)`
amortized `deleteEdge` / `increaseWeight` charge, and **worst-case `≤ 12` instructions** on every
`queryDist` call (`Modifies ∅`, `ΔΦ = 0`). -/
def evenShiloachImpl {n mCap capD WMax w base : ℕ} (source : Fin n)
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8)) :
    WordRAM.StateTransitionImpl evenShiloachSubroutine (decrementalSSSPSpec n mCap WMax) w base
      ![n, mCap, capD, source.val] (DecrementalSSSPState.empty n mCap capD source) :=
  WordRAM.StateTransitionImpl.ofFn (space := evenShiloachSpace n mCap) (spanTime := 22)
    (setupTime := 45)
    (initPotential := 0)
    (charge := evenShiloachCharge)
    (rep := ESInv n mCap capD WMax w base source)
    (potential := evenShiloachPotential n mCap capD base)
    (encode := evenShiloachEncode)
    (argMatch := evenShiloachArgMatch)
    (decode := evenShiloachDecode)
    (bounded := ESInv.bounded)
    (arguments_fit := fun o hv i _ => esArguments_fit hVal o hv i)
    (encode_matches := esEncode_matches)
    (rep_supported := fun hreg hmem hb' h => esInv_supported hreg hmem hb' h)
    (potential_supported := fun hreg hmem _ => evenShiloachPotential_supported hreg hmem)
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j <;> decide)
    (incCur_eval := esIncCur_eval)
    (span_exec := fun _ => esAllocSpan_exec hSpace)
    (setup_exec := esInitSetup_exec hSpace hVal)
    (step_exec := esDispatchCode_exec hSpace hVal)

section EvenShiloachInterface

variable {n mCap capD WMax w base : ℕ} (source : Fin n)
  (hSpace : Fits w (base + evenShiloachSpace n mCap))
  (hVal : Fits w (2 * capD + WMax + n + mCap + 8))

/-- Space footprint of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_space :
    (evenShiloachImpl source hSpace hVal).space = evenShiloachSpace n mCap := by rfl

/-- Span-allocation instruction bound (`22`) of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_spanTime :
    (evenShiloachImpl source hSpace hVal).spanTime = 22 := by rfl

/-- Setup instruction bound (`45`) of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_setupTime :
    (evenShiloachImpl source hSpace hVal).setupTime = 45 := by rfl

/-- Fresh-initialization instruction bound (`67`) of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_initTime :
    (evenShiloachImpl source hSpace hVal).initTime = 67 := by rfl

/-- Amortized per-operation charge of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_charge :
    (evenShiloachImpl source hSpace hVal).charge = evenShiloachCharge := by rfl

/-- Initial potential (`0`) of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_initPotential :
    (evenShiloachImpl source hSpace hVal).initPotential = 0 := by rfl

/-- Standalone argument encoder of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_encode :
    (evenShiloachImpl source hSpace hVal).encode = evenShiloachEncode := by rfl

/-- Inline argument-matching predicate of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_argMatch :
    (evenShiloachImpl source hSpace hVal).argMatch = evenShiloachArgMatch := by rfl

/-- Output register decoder of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_decode :
    (evenShiloachImpl source hSpace hVal).decode = evenShiloachDecode := by rfl

/-- Canonical native `ResultType` layout for `DecrementalSSSPOp`. -/
@[expose] def evenShiloachResultType {n mCap : ℕ} : DecrementalSSSPOp n mCap → ResultType
  | .queryDist _ => .nat
  | _ => .unit

/-- Paid 1-instruction canonical `NativeResultRecoding` for standalone `Basis.standard`
`evenShiloachImpl` execution via `.toStandard.toAmortized` / `.toStandard.run_client_amortized`. -/
def evenShiloachResultRecoding :
    NativeResultRecoding (decrementalSSSPSpec n mCap WMax).Result .standard rES w
      (evenShiloachImpl source hSpace hVal).toStandard.decode
      (evenShiloachImpl source hSpace hVal).toStandard.rep
      (evenShiloachImpl source hSpace hVal).toStandard.potential :=
  NativeResultRecoding.ofCanonical esOut (fun _ => esOut) evenShiloachResultType
    (fun o => by cases o <;> rfl)
    (fun {s x} o a _ hd => by
      cases o with
      | queryDist _ =>
        change some (x.regs esOut) = some a at hd
        cases hd
        rfl
      | _ =>
        cases a
        rfl)

/-- Instruction budget (`1`) of `evenShiloachResultRecoding`. -/
@[simp] theorem evenShiloachResultRecoding_time :
    (evenShiloachResultRecoding source hSpace hVal).time = 1 := by rfl

/-- Runtime readiness proof for `evenShiloachResultRecoding`, discharging the precondition of
`StateTransitionImpl.toAmortized` and `StateTransitionImpl.run_client_amortized`. -/
theorem evenShiloachResultRecoding_ready {s x o y m}
    (_hr : (evenShiloachImpl source hSpace hVal).toStandard.rep s x)
    (_hv : (decrementalSSSPSpec n mCap WMax).valid s o)
    (_harg : (evenShiloachImpl source hSpace hVal).toStandard.argMatch o x.regs)
    (_he : Exec w evenShiloachSubroutine.toStandard.code x y m) :
    (evenShiloachResultRecoding source hSpace hVal).ready o y := trivial

end EvenShiloachInterface

/-- **Headline 1A-Query (Worst-Case `O(1)` Read-Only `queryDist` Certificate):**
Every admissible `queryDist v` call on `evenShiloachImpl` executes in **exact `5 ≤ 12` WordRAM
instructions** without modifying memory (`y.mem = x.mem`) or changing potential, preserving
`rep s y` and returning `exactTruncatedDist s v`. -/
theorem evenShiloach_queryDist_worstCase {n mCap capD WMax w base : ℕ} (source : Fin n)
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (v : Fin n)
    (hRep : (evenShiloachImpl source hSpace hVal).rep s x)
    (hValOp : (decrementalSSSPSpec n mCap WMax).valid s (.queryDist v))
    (hArg : (evenShiloachImpl source hSpace hVal).argMatch (.queryDist v) x.regs) :
    ∃ y k, Exec w evenShiloachSubroutine.code x y k ∧ k ≤ 12 ∧ y.mem = x.mem ∧
      (evenShiloachImpl source hSpace hVal).rep s y ∧
      (evenShiloachImpl source hSpace hVal).potential y =
        (evenShiloachImpl source hSpace hVal).potential x ∧
      (evenShiloachImpl source hSpace hVal).decode (.queryDist v) y.regs =
        some (exactTruncatedDist s v) := by
  have hcond (r : Fin rES) : (Cond.eq r esZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hRep.baseRegs.regs_zeroP]
  obtain ⟨ht2, ht1, ht0, hv⟩ := hArg
  obtain ⟨y, he, hm, hout, hinv_y, hpot⟩ := esQueryDistCode_exec v hRep hValOp hv
  exact ⟨y, 5,
    Exec.branch_pos ((hcond esTag2).mpr ht2)
      (Exec.branch_pos ((hcond esTag1).mpr ht1) (Exec.branch_pos ((hcond esTag0).mpr ht0) he)),
    by omega, hm, hinv_y, hpot, by
      change evenShiloachDecode (.queryDist v) y.regs = some (exactTruncatedDist s v)
      simp [evenShiloachDecode, hout]⟩

end Cslib.DataStructure.DynamicGraph
