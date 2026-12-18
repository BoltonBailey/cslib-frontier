/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.DFS.Visit
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.DFS.ForwardDFS
import CslibFrontier.Algorithms.WordRAM.DFS.Transpose
import CslibFrontier.Algorithms.WordRAM.DFS.Kosaraju
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# End-to-end Word-RAM topological sort and Kosaraju SCC programs

## Main definitions

* `Cslib.Algorithms.WordRAM.DFS.sccIndexCode`: combined forward DFS, transpose, and Kosaraju
  peeling pass (`220 * N + 92 * Mc + 42` instructions).
* `Cslib.Algorithms.WordRAM.DFS.Graph`, `Cslib.Algorithms.WordRAM.DFS.Graph.m`,
  `Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR`, `Cslib.Algorithms.WordRAM.DFS.Graph.wordBound`.
* `Cslib.Algorithms.WordRAM.DFS.topoWords`, `Cslib.Algorithms.WordRAM.DFS.sccWords`.
* `Cslib.Algorithms.WordRAM.DFS.topoCode`, `Cslib.Algorithms.WordRAM.DFS.topoProgram`.
* `Cslib.Algorithms.WordRAM.DFS.sccCode`, `Cslib.Algorithms.WordRAM.DFS.sccProgram`.

## Main results

* `Cslib.Algorithms.WordRAM.DFS.sccIndexCode_spec`.
* `Cslib.Algorithms.WordRAM.DFS.Graph.csrAt_init`,
  `Cslib.Algorithms.WordRAM.DFS.Graph.inputFits_encodeCSR`.
* `Cslib.Algorithms.WordRAM.DFS.topoCode_spec`,
  `Cslib.Algorithms.WordRAM.DFS.computesListInTime_topoProgram`.
* `Cslib.Algorithms.WordRAM.DFS.sccCode_spec`,
  `Cslib.Algorithms.WordRAM.DFS.computesListInTime_sccProgram`.
* `Cslib.Algorithms.WordRAM.DFS.not_readsWidth_sccIndexCode`,
  `Cslib.Algorithms.WordRAM.DFS.not_readsWidth_topoProgram`,
  `Cslib.Algorithms.WordRAM.DFS.not_readsWidth_sccProgram`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DFS

open Cslib.WordRAM
open Cslib.Algorithms.Lean.DFS

namespace Reg
/-- Arc count `m` (end-to-end programs). -/
private abbrev mArcs : Fin 28 := ⟨2, by decide⟩
end Reg

open Reg

attribute [local wram_arith] kOffAddr kEdgeAddr kRevOffAddr kRevEdgeAddr kCurAddr kVisAddr kOrdAddr
  kStkAddr kCompAddr kTopAddr kFinAddr

/-! ### Forward DFS, transpose and Kosaraju peeling as one pass (`O(N + M)`) -/

/-- Kosaraju's strongly connected components on the CSR graph at `kOffAddr wb`: forward DFS
finishing order, CSR transpose, and peeling the transpose in reverse finishing order, writing the
topological component index of every vertex to `kCompAddr wb N Mc`. -/
def sccIndexCode : Code .standard 28 :=
  forwardDFSCode.seq
    (transposeCSRCode.seq
      ((ram[ finB ← ordB + nVerts ]).seq kosarajuIndexCode))

/-- `sccIndexCode` does not read the word width. -/
theorem not_readsWidth_sccIndexCode : ¬ sccIndexCode.ReadsWidth := by
  simp [sccIndexCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    not_readsWidth_forwardDFSCode, not_readsWidth_transposeCSRCode,
    not_readsWidth_kosarajuIndexCode]

/-- `sccIndexCode` is `rand`-free. -/
theorem isRandFree_sccIndexCode : sccIndexCode.IsRandFree := by
  simp [sccIndexCode, Code.IsRandFree,
    isRandFree_forwardDFSCode, isRandFree_transposeCSRCode,
    isRandFree_kosarajuIndexCode]

/-- **Kosaraju's algorithm on the word RAM in `O(N + M)` instructions.** From the scratch layout
based at `wb` (with a CSR graph `adj` of at most `Mc` arcs at `kOffAddr wb`), `sccIndexCode`
writes `indexComponents (sccs adj (List.finRange N)) u` to `kCompAddr wb N Mc + u` for every
vertex `u`, leaving memory below `wb` unchanged. -/
theorem sccIndexCode_spec {N w : ℕ} (hN : 0 < N) (adj : Fin N → List (Fin N))
    (wb Mc : ℕ) (hmc : csrOffset adj N ≤ Mc)
    (hfit : Fits w (kTopAddr wb N Mc + Mc + 4)) {x : Data 28}
    (hregs : DfsRegs (kOffAddr wb) (kEdgeAddr wb N) (kVisAddr wb N Mc) (kOrdAddr wb N Mc)
      (kStkAddr wb N Mc) x)
    (hNv : x.regs nVerts = N) (hcur : x.regs curB = kCurAddr wb N Mc)
    (hroff : x.regs revOffB = kRevOffAddr wb N Mc)
    (hredge : x.regs revEdgeB = kRevEdgeAddr wb N Mc)
    (hordB : x.regs ordB = kOrdAddr wb N Mc) (hcompB : x.regs compB = kCompAddr wb N Mc)
    (hcsr : CSRAt adj (kOffAddr wb) (kEdgeAddr wb N) x.mem) :
    ∃ y, ExecWithin w sccIndexCode x y (220 * N + 92 * Mc + 42) ∧
      (∀ u : Fin N, y.mem (kCompAddr wb N Mc + u.val) =
        indexComponents (sccs adj (List.finRange N)) u) ∧
      (∀ a, a < wb → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → r ≠ offB → r ≠ edgeB → r ≠ finB → y.regs r = x.regs r) := by
  refine WP.exists_execWithin ?_
  unfold sccIndexCode
  wram_call (forwardDFSCode_spec hN adj wb Mc hmc hfit hregs hNv hcsr)
    with s₁ ⟨hs₁_olen, hs₁_omem, hs₁_csr, hs₁_out, hs₁_fr⟩
  wram_call (transposeCSRCode_spec adj wb Mc hmc hfit ..)
    [hs₁_fr, hregs.czero, hregs.cone, hNv, hregs.hoff, hregs.hedge, hcur, hroff, hredge, hs₁_csr]
    with s₂ ⟨hs₂_rcsr, hs₂_off, hs₂_edge, hs₂_out, hs₂_fr⟩
  have hs₂_fr0 : ∀ r : Fin 28, r.val < 18 → r ≠ offB → r ≠ edgeB → s₂.regs r = x.regs r :=
    fun r hr hno hne => (hs₂_fr r hr hno hne).trans (hs₁_fr r hr)
  have htop_le : kOrdAddr wb N Mc + N ≤ kTopAddr wb N Mc + Mc + 4 := by wram_omega
  wram_exec * [hs₂_fr0, hordB, hNv]
  have hfin_eq : kOrdAddr wb N Mc + N = kFinAddr wb N Mc := by wram_omega
  have hs₃_dregs : DfsRegs (kRevOffAddr wb N Mc) (kRevEdgeAddr wb N Mc)
      (kVisAddr wb N Mc) (kFinAddr wb N Mc) (kStkAddr wb N Mc)
      (s₂.set finB (kOrdAddr wb N Mc + N)) := by
    constructor <;> wram_simp [hs₂_fr0, hs₂_off, hs₂_edge, hregs.czero, hregs.cone,
      hregs.cthree, hregs.hvis, hregs.hstk, hfin_eq]
  have hs₃_omem : ∀ idx (hidx : idx < N),
      (s₂.set finB (kOrdAddr wb N Mc + N)).mem (kOrdAddr wb N Mc + (N - 1 - idx)) =
        ((topologicalSort adj (List.finRange N))[idx]'(by
          rw [length_topologicalSort_finRange]; exact hidx)).val :=
    fun idx hidx => by
      mem_upd
      rw [hs₂_out _ (by wram_omega)]
      exact hs₁_omem idx hidx
  wram_call (kosarajuIndexCode_spec hN adj wb Mc hmc hfit hs₃_dregs ..)
    [hs₂_fr0, hNv, hordB, hcompB, hs₂_rcsr, hs₁_olen, hs₃_omem]
    with y ⟨hy_comp, hy_out, hy_fr⟩
  refine ⟨by omega, hy_comp, fun a ha => ?_,
    fun r hr h1 h2 h3 => (hy_fr r hr).trans (by wram_simp [hs₂_fr0 r hr h1 h2])⟩
  rw [hy_out a (by wram_omega)]
  mem_upd
  rw [hs₂_out a (by wram_omega), hs₁_out a (by wram_omega)]

/-! ### Graphs in CSR form -/

/-- A directed multigraph on `Fin n` given by successor lists; parallel arcs and self-loops are
allowed. -/
structure Graph where
  /-- Number of vertices. -/
  n : ℕ
  /-- Successor lists. -/
  adj : Fin n → List (Fin n)

namespace Graph

/-- Number of arcs `∑ u, (G.adj u).length`. -/
@[expose] def m (G : Graph) : ℕ := csrOffset G.adj G.n

/-- **CSR (offset-array) input encoding** `[n, m, off 0, …, off n] ++ arcs`, where
`off u = csrOffset G.adj u` counts the arcs leaving vertices below `u` and `arcs` lists the
successors of `0, …, n - 1` in successor-list order. -/
@[expose] def encodeCSR (G : Graph) : List ℕ :=
  G.n :: G.m :: ((List.range (G.n + 1)).map (csrOffset G.adj) ++
    (List.finRange G.n).flatMap fun u => (G.adj u).map Fin.val)

/-- Linear word-size envelope `16 * (n + m + 1)` covering the input and the scratch layout. -/
@[expose] def wordBound (G : Graph) : ℕ := 16 * (G.n + G.m + 1)

/-- Two size words, one offset per vertex and a final offset, then one word per arc. -/
theorem length_encodeCSR (G : Graph) : G.encodeCSR.length = 2 + (G.n + 1) + G.m := by
  simp only [encodeCSR, List.length_cons, List.length_append, List.length_map, List.length_range,
    List.length_flatMap, m, csrOffset,
    List.take_of_length_le (by simp : (List.finRange G.n).length ≤ G.n)]
  omega

/-- The CSR input encoding installs `G.adj` as a CSR graph at `kOffAddr 3`. -/
theorem csrAt_init (G : Graph) :
    CSRAt G.adj (kOffAddr 3) (kEdgeAddr 3 G.n) (Data.init G.encodeCSR : Data 28).mem := by
  have hoffs : ((List.range (G.n + 1)).map (csrOffset G.adj)).length = G.n + 1 := by simp
  refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
  · rw [kOffAddr, Nat.add_comm 3 u, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [encodeCSR, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [hoffs]; omega)]
    simp [Nat.lt_succ_of_le hu]
  · have hadr : kEdgeAddr 3 G.n + csrOffset G.adj u.val + k =
        G.n + 1 + (csrOffset G.adj u.val + k) + 3 := by wram_omega
    rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [encodeCSR, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [hoffs]; omega), hoffs, Nat.add_sub_cancel_left,
      getElem?_csrOffset G.adj (fun _ => Fin.val) u k hk]
    rfl

/-- The size words bound every offset and every vertex identifier in the CSR encoding. -/
theorem le_of_mem_encodeCSR (G : Graph) {v : ℕ} (hv : v ∈ G.encodeCSR) :
    v ≤ max G.n G.m := by
  simp only [encodeCSR, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap] at hv
  rcases hv with rfl | rfl | ⟨a, ha, rfl⟩ | ⟨u, -, e, -, rfl⟩
  · exact le_max_left ..
  · exact le_max_right ..
  · exact (csrOffset_mono G.adj (Nat.le_of_lt_succ ha)).trans (le_max_right ..)
  · exact e.isLt.le.trans (le_max_left ..)

/-- Every word of `G.encodeCSR`, and its length, fits any word width admitting
`G.wordBound`. -/
theorem inputFits_encodeCSR (G : Graph) {w : ℕ} (hfit : Fits w G.wordBound) :
    InputFits w G.encodeCSR := by
  unfold wordBound at hfit
  refine ⟨?_, fun v hv => ?_⟩
  · rw [length_encodeCSR]
    fits
  · have := G.le_of_mem_encodeCSR hv
    fits

end Graph

attribute [local wram_arith] Graph.wordBound

/-! ### End-to-end programs -/

/-- Load the constants, `n`, `m`, and the scratch layout based at `wb = 3` with `Mc = m`,
directly above the CSR input. -/
private def setupCode : Code .standard 28 := ram[
  cZero ← #0; cOne ← #1; cThree ← #3;
  nVerts ← *cOne; addr ← cOne + cOne; mArcs ← *addr;
  offB ← cThree;
  edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  revOffB ← edgeB + mArcs;
  revEdgeB ← revOffB + nVerts; revEdgeB ← revEdgeB + cOne;
  curB ← revEdgeB + mArcs;
  visB ← curB + nVerts; visB ← visB + cOne;
  ordB ← visB + nVerts;
  finB ← ordB;
  stkB ← ordB + nVerts; stkB ← stkB + nVerts;
  compB ← stkB + nVerts; compB ← compB + nVerts; compB ← compB + nVerts ]

private abbrev SetupAt (G : Graph) (s : Data 28) : Prop :=
  s.mem = (Data.init G.encodeCSR : Data 28).mem ∧ s.regs outReg = 0 ∧ s.regs nVerts = G.n ∧
    DfsRegs (kOffAddr 3) (kEdgeAddr 3 G.n) (kVisAddr 3 G.n G.m) (kOrdAddr 3 G.n G.m)
      (kStkAddr 3 G.n G.m) s ∧
    s.regs curB = kCurAddr 3 G.n G.m ∧ s.regs revOffB = kRevOffAddr 3 G.n G.m ∧
    s.regs revEdgeB = kRevEdgeAddr 3 G.n G.m ∧ s.regs ordB = kOrdAddr 3 G.n G.m ∧
    s.regs compB = kCompAddr 3 G.n G.m

private theorem setupCode_spec (G : Graph) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ s, ExecWithin w setupCode (Data.init G.encodeCSR) s 23 ∧ SetupAt G s := by
  unfold Graph.wordBound at hfit
  have hm1 : (Data.init G.encodeCSR : Data 28).mem 1 = G.n := rfl
  have hm2 : (Data.init G.encodeCSR : Data 28).mem 2 = G.m := rfl
  wram_exec * [setupCode, Data.init_regs, hm1, hm2]
  refine ⟨rfl, by wram_simp [Data.init_regs], ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp <;> wram_omega

/-- One step of the reversed copy `out[i] := ord[N - 1 - i]`. -/
private def revCopyBody : Code .standard 28 := ram[
  addr ← nVerts - cOne; addr ← addr - iReg; addr ← ordB + addr; vReg ← *addr;
  addr ← outReg + iReg; addr ← addr + cOne; *addr ← vReg; iReg ← iReg + cOne ]

private theorem revCopyLoop_spec {N w : ℕ} (O P : ℕ) (hOP : O + N ≤ P)
    (hfit : Fits w (P + N + 1)) (f : ℕ → ℕ) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = N),
      (∀ q, q < N → x.mem (O + (N - 1 - q)) = f q) →
      (∀ q, q < k → x.mem (P + 1 + q) = f q) →
      x.regs cOne = 1 → x.regs nVerts = N → x.regs ordB = O → x.regs outReg = P →
      x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) revCopyBody) x y (10 * rem + 2) ∧
        (∀ q, q < N → y.mem (P + 1 + q) = f q) ∧
        (∀ a, a ≤ P → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, _, hcp, _, hNv, _, _, hi => by
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun q hq => hcp q (by omega),
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hord, hcp, hc1, hNv, hO, hP, hi => by
    have hlt : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    have hm : x.mem (O + (N - 1 - k)) = f k := hord k (by omega)
    refine WP.exists_execWithin (WP.loop_iter hlt ?_)
    wram_exec * [revCopyBody]
    wram_call (revCopyLoop_spec O P hOP hfit f rem (k + 1) _ (by omega)
        (fun q hq => by update_simp using hord q hq)
        (fun q hq => by
          rcases eq_or_ne q k with rfl | hqk
          · rw [Nat.add_right_comm]
            update_simp
          · update_simp using hcp q (by omega)) ..)
      [hc1, hNv, hO, hP] with y ⟨hy_cp, hy_low, hy_fr⟩
    refine ⟨by omega, hy_cp, fun a ha => ?_, fun r hr => (hy_fr r hr).trans (by wram_simp)⟩
    rw [hy_low a ha]
    update_simp

/-- Topological-sort output: `topologicalSort G.adj (List.finRange G.n)` (the vertices in reverse
DFS finishing order) as vertex numbers. -/
@[expose] def topoWords (G : Graph) : List ℕ :=
  (topologicalSort G.adj (List.finRange G.n)).map Fin.val

/-- Strongly-connected-component output: the topological component index
`indexComponents (sccs G.adj (List.finRange G.n)) v` of each vertex `v = 0, …, n - 1`. -/
@[expose] def sccWords (G : Graph) : List ℕ :=
  (List.finRange G.n).map (indexComponents (sccs G.adj (List.finRange G.n)))

/-- Structured topological sort: setup, forward DFS, and reversed copy of the finishing order. -/
def topoCode : Code .standard 28 :=
  setupCode.seq
    (Code.branch (.eq nVerts cZero)
      (ram[ *cZero ← cZero ])
      (forwardDFSCode.seq
        ((ram[ outReg ← ordB + nVerts; *outReg ← nVerts; iReg ← cZero ]).seq
          (Code.loop (.lt iReg nVerts) revCopyBody))))

/-- Structured strongly-connected-component indexing: setup, then `sccIndexCode`. -/
def sccCode : Code .standard 28 :=
  setupCode.seq
    (Code.branch (.eq nVerts cZero)
      (ram[ *cZero ← cZero ])
      (sccIndexCode.seq (ram[ outReg ← compB - cOne; *outReg ← nVerts ])))

/-- Flat topological-sort program returning `topoWords G` via `ExecutesList`. -/
def topoProgram : Program .standard 28 := topoCode.program outReg

/-- Flat strongly-connected-component program returning `sccWords G` via `ExecutesList`. -/
def sccProgram : Program .standard 28 := sccCode.program outReg

private theorem setup_branch_spec (G : Graph) {w B : ℕ} (hfit : Fits w G.wordBound)
    (pos : Code .standard 28) (words : List ℕ) (hB : 25 ≤ B)
    (hnil : G.n = 0 → words = [])
    (hpos : 0 < G.n → ∀ s : Data 28, SetupAt G s →
      ∃ y, ExecWithin w pos s y (B - 25) ∧
        outputList y.mem (y.regs outReg) = words ∧ Fits w (y.regs outReg + words.length)) :
    ∃ y, ExecWithin w (setupCode.seq (Code.branch (.eq nVerts cZero) (ram[ *cZero ← cZero ]) pos))
        (Data.init G.encodeCSR) y B ∧
      outputList y.mem (y.regs outReg) = words ∧ Fits w (y.regs outReg + words.length) := by
  refine WP.exists_execWithin ?_
  wram_call (setupCode_spec G hfit) with s hs
  obtain ⟨_, hs_out, hs_n, hs_r, _⟩ := id hs
  by_cases hn0 : G.n = 0
  · wram_exec * [hs_r.czero, hn0]
    refine ⟨?_, ?_⟩
    · rw [Data.write_regs, hs_out, hnil hn0, outputList_eq_iff]
      exact ⟨Data.write_mem_self _ _ _, Block.holdsList_nil _ _⟩
    · simpa only [Data.write_regs, hs_out, hnil hn0, List.length_nil, Nat.add_zero] using
        fits_zero w
  · wram_exec * [hs_r.czero, hn0]
    wram_call (hpos (Nat.pos_of_ne_zero hn0) s hs) with y ⟨hy_list, hy_fit⟩
    exact ⟨by omega, hy_list, hy_fit⟩

private theorem fits_top (G : Graph) {w : ℕ} (hfit : Fits w G.wordBound) :
    Fits w (kTopAddr 3 G.n G.m + G.m + 4) := by
  simp only [kTopAddr, Graph.wordBound] at hfit ⊢
  fits

/-- **Linear-time topological sort on the word RAM.** From the CSR input `G.encodeCSR`, `topoCode`
leaves `topoWords G` (the reverse DFS finishing order, which by
`Cslib.Algorithms.Lean.DFS.isTopologicalOrder_topologicalSort_iff` is a topological order exactly
when `G` is acyclic) at the address in `outReg`, within `128 * (G.n + G.m + 1) - 1` instructions at
every word width `w` with `Fits w G.wordBound`. -/
theorem topoCode_spec (G : Graph) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w topoCode (Data.init G.encodeCSR) y (128 * (G.n + G.m + 1) - 1) ∧
      outputList y.mem (y.regs outReg) = topoWords G ∧
      Fits w (y.regs outReg + (topoWords G).length) := by
  refine setup_branch_spec G hfit _ (topoWords G) (by omega)
    (fun hn0 => List.eq_nil_of_length_eq_zero
      (by simp [topoWords, length_topologicalSort_finRange, hn0]))
    fun hN s ⟨hs_mem, _, hs_n, hs_r, _, _, _, hs_ord, _⟩ => ?_
  set O := kOrdAddr 3 G.n G.m
  set P := O + G.n with hP_def
  have hP_fit : Fits w (P + G.n + 1) := by wram_omega
  have hlen : (topoWords G).length = G.n := by simp [topoWords, length_topologicalSort_finRange]
  refine WP.exists_execWithin ?_
  wram_call (forwardDFSCode_spec hN G.adj 3 G.m le_rfl (fits_top G hfit) hs_r hs_n
      (hs_mem ▸ G.csrAt_init))
    with s₁ ⟨-, hs₁_omem, -, -, hs₁_fr⟩
  wram_exec * [hs₁_fr, hs_ord, hs_n, hs_r.czero, ← hP_def]
  wram_call (revCopyLoop_spec O P le_rfl hP_fit (fun q => (topoWords G).getD q 0) G.n 0 _ (by omega)
      (fun q hq => by
        update_simp
        rw [hs₁_omem q hq, List.getD_eq_getElem _ 0 (by rw [hlen]; exact hq)]
        simp [topoWords])
      (fun q hq => absurd hq (Nat.not_lt_zero q)) ..)
    [hs₁_fr, hs_r.cone, hs_n, hs_ord] with y ⟨hy_cp, hy_low, hy_fr⟩
  have hy_out : y.regs outReg = P := (hy_fr outReg (by decide)).trans (by wram_simp)
  refine ⟨by omega, ?_, by rw [hlen, hy_out]; fits⟩
  rw [hy_out, outputList_eq_iff]
  exact ⟨by simp [hy_low P le_rfl, hlen],
    fun i => (hy_cp i.val (hlen ▸ i.isLt)).trans (List.getD_eq_getElem _ 0 i.isLt)⟩

/-- **Linear-time Kosaraju strongly connected components on the word RAM.** From the CSR input
`G.encodeCSR`, `sccCode` leaves `sccWords G` (each vertex's topological component index in
`Cslib.Algorithms.Lean.DFS.sccs`; by
`Cslib.Algorithms.Lean.DFS.IsSCCCondensation.indexComponents_eq_iff` two vertices receive the same
index exactly when they are strongly connected) at the address in `outReg`, within
`256 * (G.n + G.m + 1) - 1` instructions at every word width `w` with `Fits w G.wordBound`. -/
theorem sccCode_spec (G : Graph) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w sccCode (Data.init G.encodeCSR) y (256 * (G.n + G.m + 1) - 1) ∧
      outputList y.mem (y.regs outReg) = sccWords G ∧
      Fits w (y.regs outReg + (sccWords G).length) := by
  refine setup_branch_spec G hfit _ (sccWords G) (by omega)
    (fun hn0 => by simp [sccWords, hn0])
    fun hN s ⟨hs_mem, _, hs_n, hs_r, hs_cur, hs_roff, hs_redge, hs_ord, hs_comp⟩ => ?_
  set C := kCompAddr 3 G.n G.m with hC_def
  set P := C - 1 with hP_def
  have hC : C = P + 1 := by wram_omega
  have hP_fit : Fits w (P + G.n + 1) := by wram_omega
  have hlen : (sccWords G).length = G.n := by simp [sccWords]
  refine WP.exists_execWithin ?_
  wram_call (sccIndexCode_spec hN G.adj 3 G.m le_rfl (fits_top G hfit) hs_r hs_n hs_cur hs_roff
      hs_redge hs_ord hs_comp (hs_mem ▸ G.csrAt_init))
    with s₁ ⟨hs₁_comp, -, hs₁_fr⟩
  wram_exec * [hs₁_fr, hs_comp, hs_r.cone, hs_n, ← hP_def]
  refine ⟨?_, by wram_simp [hlen]; fits⟩
  rw [outputList_eq_iff]
  refine ⟨by wram_simp [hlen], fun i => ?_⟩
  change ((s₁.set outReg P).write P G.n).mem (P + 1 + i.val) = (sccWords G)[i.val]
  update_simp
  simp [← hC, hC_def, hs₁_comp ⟨i.val, hlen ▸ i.isLt⟩, sccWords]

/-- `topoProgram` computes `topoWords` in `O(n + m)` instructions
(`Program.ComputesListInTime`). -/
theorem computesListInTime_topoProgram :
    topoProgram.ComputesListInTime (fun _ G => G.encodeCSR)
      (fun G _ => 128 * (G.n + G.m + 1)) (fun G w => Fits w G.wordBound) topoWords := by
  intro G w hfit _
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hylist, hyfit⟩ := topoCode_spec G hfit
  exact ⟨steps + 1, hylist ▸ hexec.executesList outReg (by rwa [hylist]), by dsimp only; omega⟩

/-- `sccProgram` computes `sccWords` in `O(n + m)` instructions
(`Program.ComputesListInTime`). -/
theorem computesListInTime_sccProgram :
    sccProgram.ComputesListInTime (fun _ G => G.encodeCSR)
      (fun G _ => 256 * (G.n + G.m + 1)) (fun G w => Fits w G.wordBound) sccWords := by
  intro G w hfit _
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hylist, hyfit⟩ := sccCode_spec G hfit
  exact ⟨steps + 1, hylist ▸ hexec.executesList outReg (by rwa [hylist]), by dsimp only; omega⟩

private theorem not_readsWidth_setupCode : ¬ setupCode.ReadsWidth := by decide +kernel

private theorem isRandFree_setupCode : setupCode.IsRandFree := by decide +kernel

/-- `topoProgram` does not read the word width. -/
theorem not_readsWidth_topoProgram : ¬ topoProgram.ReadsWidth :=
  Code.not_readsWidth_program (c := topoCode) (by
    have hrev : ¬ revCopyBody.ReadsWidth := by decide +kernel
    simp [topoCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
      not_readsWidth_setupCode, not_readsWidth_forwardDFSCode, hrev]) outReg

/-- `topoProgram` is `rand`-free. -/
theorem isRandFree_topoProgram : topoProgram.IsRandFree :=
  Code.isRandFree_program.2 (by
    have hrev : revCopyBody.IsRandFree := by decide +kernel
    simp [topoCode, Code.IsRandFree, isRandFree_setupCode, isRandFree_forwardDFSCode, hrev])

/-- `sccProgram` does not read the word width. -/
theorem not_readsWidth_sccProgram : ¬ sccProgram.ReadsWidth :=
  Code.not_readsWidth_program (c := sccCode) (by
    simp [sccCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
      not_readsWidth_setupCode, not_readsWidth_sccIndexCode]) outReg

/-- `sccProgram` is `rand`-free. -/
theorem isRandFree_sccProgram : sccProgram.IsRandFree :=
  Code.isRandFree_program.2 (by
    simp [sccCode, Code.IsRandFree, isRandFree_setupCode, isRandFree_sccIndexCode])

end Cslib.Algorithms.WordRAM.DFS
