/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Bounds
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Spec
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.ValidProg

/-!
# Uniform Word-RAM programs for bipartite matching and König vertex cover

Uniform `Basis.exact` flat programs and `O((m + r + 1) ^ 5)` / `O((n + 1) ^ 5)` runtime bounds for
maximum bipartite matching with König minimum vertex cover (`exists_bipartiteMatching_program`) and
perfect matching decision (`exists_perfectMatching_program`) by reduction to `ekProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.EdmondsKarp.encodeBipartiteMatrix`, `encodeBipartiteInput`,
  `bmMatchAddr`, `bmCovLAddr`, `bmCovRAddr`: input encoding and output matching/cover addresses.

## Main results

* `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_bipartiteMatching_program`,
  `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_perfectMatching_program`: uniform exact-basis
  bipartite matching and perfect matching programs.

## References

* [Koenig1931]
* [CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientResult_pure)

/-! ### Uniform bipartite matching, König vertex cover, and perfect matching -/

section UniformBipartite

/-- Row-major `0`/`1` encoding of `G : Fin m × Fin r → Bool`. -/
@[expose] def encodeBipartiteMatrix {m r : ℕ} (G : Fin m × Fin r → Bool) : List ℕ :=
  (List.finRange m).flatMap fun u => (List.finRange r).map fun v => if G (u, v) then 1 else 0

/-- Word-RAM input `m :: r :: encodeBipartiteMatrix G`: left count at address `1`, right count at
`2`, and `G (u, v)` (`0` or `1`) at `3 + u * r + v`. -/
@[expose] def encodeBipartiteInput {m r : ℕ} (G : Fin m × Fin r → Bool) : List ℕ :=
  m :: r :: encodeBipartiteMatrix G

private abbrev bmNodes (m r : ℕ) : ℕ := 2 + (m + r)
private abbrev bmMatBase (m r : ℕ) : ℕ := 3 + m * r
private abbrev bmScrBase (m r : ℕ) : ℕ :=
  bmMatBase m r + bmNodes m r * bmNodes m r
private abbrev bmCovLBase (m r : ℕ) : ℕ :=
  bmScrBase m r + ekScratch (bmNodes m r)
private abbrev bmCovRBase (m r : ℕ) : ℕ := bmCovLBase m r + m
private abbrev bmScratch (m r : ℕ) : ℕ :=
  bmNodes m r * bmNodes m r + ekScratch (bmNodes m r) + m + r

/-- Output address of the matching indicator for `(u, v)` (`1` iff `(u, v) ∈ M`). -/
@[expose] def bmMatchAddr (m r u v : ℕ) : ℕ :=
  3 + m * r + (2 + (m + r)) * (2 + (m + r)) + (2 + u) * (2 + (m + r)) + (2 + m + v)

/-- Output address of the König left-cover indicator for `u` (`1` iff `u ∈ C.left`). -/
@[expose, scoped grind =] def bmCovLAddr (m r u : ℕ) : ℕ :=
  3 + m * r + 2 * ((2 + (m + r)) * (2 + (m + r))) + 2 * (2 + (m + r)) + u

/-- Output address of the König right-cover indicator for `v` (`1` iff `v ∈ C.right`). -/
@[expose, scoped grind =] def bmCovRAddr (m r v : ℕ) : ℕ :=
  3 + m * r + 2 * ((2 + (m + r)) * (2 + (m + r))) + 2 * (2 + (m + r)) + m + v

private abbrev bmWorkspace (m r : ℕ) : ℕ :=
  3 + m * r + 2 * ((2 + (m + r)) * (2 + (m + r))) + 2 * (2 + (m + r)) + m + r

@[local simp]
private theorem length_encodeBipartiteMatrix {m r : ℕ} (G : Fin m × Fin r → Bool) :
    (encodeBipartiteMatrix G).length = m * r := by
  simp [encodeBipartiteMatrix, List.length_flatMap]

private theorem bmInit_mem_edge {m r : ℕ} (G : Fin m × Fin r → Bool) (u : Fin m) (v : Fin r) :
    (Memory.State.init (encodeBipartiteInput G)).mem (3 + u.val * r + v.val) =
      if G (u, v) then 1 else 0 :=
  Nat.add_assoc 3 _ _ ▸
    Data.init_mem_flatMap_finRange (r := 0) [m, r] (fun u' v' => if G (u', v') then 1 else 0) u v

local macro "bm_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [Fits, bmWorkspace, bmScratch, bmCovRAddr, bmCovLAddr, bmMatchAddr,
    bmCovRBase, bmCovLBase, bmScrBase, bmMatBase, bmNodes, ekScratch, CtxFits] at *
  first | omega | nlinarith))

attribute [local wram_arith] bmNodes bmMatBase bmScrBase bmCovLBase bmCovRBase bmScratch
  bmWorkspace ekScratch bmMatchAddr

private theorem inputFits_encodeBipartiteInput {m r w : ℕ} (G : Fin m × Fin r → Bool)
    (hw : Fits w (bmWorkspace m r)) : InputFits w (encodeBipartiteInput G) := by
  refine ⟨by
      simp only [encodeBipartiteInput, List.length_cons, length_encodeBipartiteMatrix]
      bm_omega,
    fun x hx => ?_⟩
  simp only [encodeBipartiteInput, encodeBipartiteMatrix, List.mem_cons, List.mem_flatMap,
    List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨_, _, _, _, rfl⟩ <;> (try split_ifs) <;> bm_omega

private def bmSrcBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  let ((m, r), u) := d
  Memory.write (bmMatBase m r + (2 + u)) 1

private def bmSnkBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  let ((m, r), v) := d
  Memory.write (bmMatBase m r + (2 + m + v) * bmNodes m r + 1) 1

private def bmEdgeInnerBody (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit := do
  let (((m, r), u), v) := d
  let g ← Memory.read (3 + u * r + v)
  let cap := if g = 0 then 0 else 1
  Memory.write (bmMatBase m r + (2 + u) * bmNodes m r + (2 + m + v)) cap

private def bmEdgeOuterBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((m, r), u) := d
  let _ ← Memory.read 0
  forRangeProg bmEdgeInnerBody ((m, r), u) r

private def bmCovRBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((m, r), v) := d
  let nv := bmNodes m r
  let dv ← Memory.read (bmScrBase m r + nv * nv + (2 + m + v))
  let bit := if dv < nv then 1 else 0
  Memory.write (bmCovRBase m r + v) bit

private def bmCovLInnerBody (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit := do
  let (((m, r), u), v) := d
  let nv := bmNodes m r
  let g ← Memory.read (3 + u * r + v)
  let dv ← Memory.read (bmScrBase m r + nv * nv + (2 + m + v))
  if g ≠ 0 ∧ dv = nv then
    Memory.write (bmCovLBase m r + u) 1
  else
    pure ()

private def bmCovLOuterBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((m, r), u) := d
  let nv := bmNodes m r
  let du ← Memory.read (bmScrBase m r + nv * nv + (2 + u))
  let bit := if du = nv then 1 else 0
  Memory.write (bmCovLBase m r + u) bit
  forRangeProg bmCovLInnerBody ((m, r), u) r

private def bmMain (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let (m, r) := d
  let nv := bmNodes m r
  let _ ← Memory.alloc (bmScratch m r)
  fillConstProg (bmMatBase m r) 0 (nv * nv)
  forRangeProg bmSrcBody (m, r) m
  forRangeProg bmSnkBody (m, r) r
  forRangeProg bmEdgeOuterBody (m, r) m
  let res ← ekProg (⟨nv, bmMatBase m r, bmScrBase m r, 1⟩, (0, 1))
  forRangeProg bmCovRBody (m, r) r
  forRangeProg bmCovLOuterBody (m, r) m
  pure res

private def bmProg (_ : Unit) : Memory.Prog ℕ := do
  let m ← Memory.read 1
  let r ← Memory.read 2
  bmMain (m, r)

private def pmProg (_ : Unit) : Memory.Prog ℕ := do
  let m ← Memory.read 1
  let r ← Memory.read 2
  let res ← bmMain (m, r)
  if m = r ∧ res = m then pure 1 else pure 0

private theorem realizes_bmRange {body : (ℕ × ℕ) × ℕ → Memory.Prog Unit}
    {bound : ℕ × ℕ → ℕ}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode
      (fun w ((m, r), i) _ => Fits w (bmWorkspace m r) ∧ i < bound (m, r)) (fun _ _ => 0))
    (hcost : ∀ d s, 1 ≤ memoryCost (body d) s) :
    Realizes .exact (fun (d, n) => forRangeProg body d n)
      WordEncoding.encode WordEncoding.encode
      (fun w ((m, r), cnt) _ => cnt = bound (m, r) ∧ Fits w (bmWorkspace m r)) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless hbody hcost
    fun _ _ _ _ _ ⟨hcnt, hw⟩ _ hi _ => ⟨hw, hcnt ▸ hi⟩

private theorem realizes_bmNestedRange
    {inner : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog Unit}
    {outer : (ℕ × ℕ) × ℕ → Memory.Prog Unit}
    (hinner : Realizes .exact inner WordEncoding.encode WordEncoding.encode
      (fun w (((m, r), u), v) _ => Fits w (bmWorkspace m r) ∧ u < m ∧ v < r) (fun _ _ => 0))
    (hinnerCost : ∀ d s, 1 ≤ memoryCost (inner d) s)
    (houter : Realizes .exact (fun (d, n) => forRangeProg inner d n)
        WordEncoding.encode WordEncoding.encode
        (fun w (((m, r), u), cnt) _ => cnt = r ∧ u < m ∧ Fits w (bmWorkspace m r))
        (fun _ _ => 0) →
      Realizes .exact outer WordEncoding.encode WordEncoding.encode
        (fun w ((m, r), u) _ => Fits w (bmWorkspace m r) ∧ u < m) (fun _ _ => 0))
    (houterCost : ∀ d s, 1 ≤ memoryCost (outer d) s) :
    Realizes .exact (fun (d, n) => forRangeProg outer d n)
      WordEncoding.encode WordEncoding.encode
      (fun w ((m, r), cnt) _ => cnt = m ∧ Fits w (bmWorkspace m r)) (fun _ _ => 0) :=
  realizes_bmRange (bound := Prod.fst)
    (houter (realizes_forRangeProg_stateless hinner hinnerCost
      fun _ _ _ _ _ ⟨hcnt, hu, hw⟩ _ hv _ => ⟨hw, hu, hcnt ▸ hv⟩))
    houterCost

private theorem bmMain_realizes :
    Realizes .exact bmMain (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (bmWorkspace d.1 d.2) ∧ Fits w (ekBound (2 + (d.1 + d.2)) 1))
      (fun _ _ => 0) := by
  have hsrc := realizes_bmRange (body := bmSrcBody) (bound := Prod.fst)
    (by
      unfold bmSrcBody
      realize <;> bm_omega)
    (fun _ _ => by prog_cost [bmSrcBody])
  have hsnk := realizes_bmRange (body := bmSnkBody) (bound := Prod.snd)
    (by
      unfold bmSnkBody
      realize <;> (
        obtain ⟨hw, hv⟩ := h
        have := List.mul_add_lt_sq (show 2 + d.1.1 + d.2 < bmNodes d.1.1 d.1.2 by bm_omega)
          (show 1 < bmNodes d.1.1 d.1.2 by bm_omega)
        bm_omega))
    (fun _ _ => by prog_cost [bmSnkBody])
  have hedge := realizes_bmNestedRange (inner := bmEdgeInnerBody) (outer := bmEdgeOuterBody)
    (by
      unfold bmEdgeInnerBody
      realize <;> (
        obtain ⟨hw, hu, hv⟩ := h
        have := Nat.mul_comm d.1.1.2 d.1.2 ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hv
        have := List.mul_add_lt_sq (show 2 + d.1.2 < bmNodes d.1.1.1 d.1.1.2 by bm_omega)
          (show 2 + d.1.1.1 + d.2 < bmNodes d.1.1.1 d.1.1.2 by bm_omega)
        bm_omega))
    (fun _ _ => by prog_cost [bmEdgeInnerBody])
    (fun hi => by
      unfold bmEdgeOuterBody
      realize [hi] <;> first | exact h.1 | exact h.2)
    (fun _ _ => by prog_cost [bmEdgeOuterBody])
  have hcovR := realizes_bmRange (body := bmCovRBody) (bound := Prod.snd)
    (by
      unfold bmCovRBody
      realize <;> bm_omega)
    (fun _ _ => by prog_cost [bmCovRBody])
  have hcovL := realizes_bmNestedRange (inner := bmCovLInnerBody) (outer := bmCovLOuterBody)
    (by
      unfold bmCovLInnerBody
      realize <;> (
        obtain ⟨hw, hu, hv⟩ := h
        have := Nat.mul_comm d.1.1.2 d.1.2 ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hv
        bm_omega))
    (fun _ _ => by prog_cost [bmCovLInnerBody])
    (fun hi => by
      unfold bmCovLOuterBody
      realize [hi] <;> bm_omega)
    (fun _ _ => by prog_cost [bmCovLOuterBody])
  unfold bmMain
  realize [realizes_fillConstProg_of_fits, hsrc, hsnk, hedge, ekProg_realizes, hcovR, hcovL] <;>
    bm_omega

private theorem bmProg_realizes :
    Realizes .exact bmProg (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (bmWorkspace (st.mem 1) (st.mem 2)) ∧
        Fits w (ekBound (2 + (st.mem 1 + st.mem 2)) 1)) (fun _ _ => 0) := by
  unfold bmProg
  realize [bmMain_realizes] <;> bm_omega

private theorem pmProg_realizes :
    Realizes .exact pmProg (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (bmWorkspace (st.mem 1) (st.mem 2)) ∧
        Fits w (ekBound (2 + (st.mem 1 + st.mem 2)) 1)) (fun _ _ => 0) := by
  unfold pmProg
  realize [bmMain_realizes] <;> bm_omega

private theorem bmCost_le (m r : ℕ) :
    ((bmNodes m r * bmNodes m r + m + r + (1 + 2 * r) * m) +
      (ekCost (bmNodes m r) + (2 * r + ((2 + 3 * r) * m + 0)))) + (bmScratch m r + 1) ≤
      5200 * (m + r + 1) ^ 5 := by
  have := Internal.ekCost_three_mul_le (nv := bmNodes m r) (k := m + r + 1) (by bm_omega)
  have := Nat.pow_le_pow_right (n := m + r + 1) (by omega) (by decide : 2 ≤ 5)
  have := Nat.one_le_pow 5 (m + r + 1) (by omega)
  dsimp only [bmScratch, bmNodes, ekScratch] at *
  nlinarith

private theorem bipartiteFinEquiv_val {m r : ℕ} :
    (bipartiteFinEquiv m r .source).val = 0 ∧
    (bipartiteFinEquiv m r .sink).val = 1 ∧
    (∀ u : Fin m, (bipartiteFinEquiv m r (.left u)).val = 2 + u.val) ∧
    (∀ v : Fin r, (bipartiteFinEquiv m r (.right v)).val = 2 + m + v.val) :=
  ⟨rfl, rfl, fun _ => by simp [bipartiteFinEquiv, bipartiteVertexEquiv],
    fun _ => by simp [bipartiteFinEquiv, bipartiteVertexEquiv, Nat.add_assoc]⟩

private def bmBuildProg (m r : ℕ) : Memory.Prog Unit := do
  fillConstProg (bmMatBase m r) 0 (bmNodes m r * bmNodes m r)
  forRangeProg bmSrcBody (m, r) m
  forRangeProg bmSnkBody (m, r) r
  forRangeProg bmEdgeOuterBody (m, r) m

@[local grind =]
private def bmCapF (m r : ℕ) (E : ℕ → ℕ → ℕ) (k₁ k₂ ku kv x y : ℕ) : ℕ :=
  if (x = 0 ∧ 2 ≤ y ∧ y < 2 + k₁) ∨ (2 + m ≤ x ∧ x < 2 + m + k₂ ∧ y = 1) then 1
  else if (2 ≤ x ∧ x < 2 + ku ∧ 2 + m ≤ y ∧ y < 2 + m + r) ∨
      (x = 2 + ku ∧ 2 + m ≤ y ∧ y < 2 + m + kv) then E (x - 2) (y - (2 + m))
  else 0

private abbrev BmMatInv (m r : ℕ) (E : ℕ → ℕ → ℕ) (fr k₁ k₂ ku kv : ℕ) (t : Memory.State) : Prop :=
  t.frontier = fr ∧ ∀ x y : Fin (bmNodes m r),
    t.mem (bmMatBase m r + x.val * bmNodes m r + y.val) = bmCapF m r E k₁ k₂ ku kv x.val y.val

private theorem bmCapF_eq_bipartiteFinNetwork_cap {m r : ℕ} (G : Fin m × Fin r → Bool)
    {mem : ℕ → ℕ}
    (hG : ∀ u : Fin m, ∀ v : Fin r, mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0)
    (x y : Fin (bmNodes m r)) :
    bmCapF m r (fun u v => if mem (3 + u * r + v) = 0 then 0 else 1) m r m 0 x.val y.val =
      (bipartiteFinNetwork G).cap x y := by
  obtain ⟨hsrc0, hsnk1, hleft, hright⟩ := bipartiteFinEquiv_val (m := m) (r := r)
  have hxval := congrArg Fin.val ((bipartiteFinEquiv m r).apply_symm_apply x).symm
  have hyval := congrArg Fin.val ((bipartiteFinEquiv m r).apply_symm_apply y).symm
  change _ = (bipartiteNetwork G).cap
    ((bipartiteFinEquiv m r).symm x) ((bipartiteFinEquiv m r).symm y)
  generalize (bipartiteFinEquiv m r).symm x = bx at hxval ⊢
  generalize (bipartiteFinEquiv m r).symm y = by_ at hyval ⊢
  cases bx <;> cases by_ <;>
    simp only [hsrc0, hsnk1, hleft, hright, capacitatedBipartiteNetwork] at hxval hyval ⊢ <;> grind

private theorem bmBuild_spec {w m r : ℕ} (G : Fin m × Fin r → Bool) {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfr : bmWorkspace m r ≤ st.frontier)
    (hw : Fits w (bmWorkspace m r))
    (hG : ∀ u : Fin m, ∀ v : Fin r, st.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0) :
    Memory.FramedTriple w st (bmBuildProg m r)
      (bmNodes m r * bmNodes m r + m + r + (1 + 2 * r) * m)
      (Set.Ico (bmMatBase m r) (bmScrBase m r))
      fun () st4 => st4.frontier = st.frontier ∧
        ∀ x y : Fin (bmNodes m r),
          st4.mem (bmMatBase m r + x.val * bmNodes m r + y.val) =
            (bipartiteFinNetwork G).cap x y := by
  let E (u v : ℕ) := if st.mem (3 + u * r + v) = 0 then 0 else 1
  rw [bmBuildProg]
  refine Memory.FramedTriple.mono
    (c := bmNodes m r * bmNodes m r + (1 * m + (1 * r + (1 + 2 * r) * m))) ?_ (by omega)
    fun () st4 (h : BmMatInv m r E st.frontier m r m 0 st4) =>
      ⟨h.1, fun x y => (h.2 x y).trans (bmCapF_eq_bipartiteFinNetwork_cap G hG x y)⟩
  refine (fillConstProg_spec hwf (fits_zero w) (by bm_omega) (by bm_omega)).call subset_rfl
    fun () t1 ⟨ht1_fr, _, hzero⟩ hm1 => ?_
  refine (forRangeProg_framed_triple (c := 1) (fun k t => BmMatInv m r E st.frontier k 0 0 0 t)
    ⟨ht1_fr, fun x y => by
      rw [Nat.add_assoc, hzero _ (List.mul_add_lt_sq x.isLt y.isLt)]
      grind⟩
    (fun k hk t ⟨ht_fr, ht_mat⟩ _ => by
      have : 2 + k < bmNodes m r * bmNodes m r :=
        Nat.lt_of_lt_of_le (by wram_omega) (Nat.le_mul_self _)
      rw [bmSrcBody]
      framed_triple
      exact ⟨ht_fr, by
        rw [show bmMatBase m r + (2 + k) = bmMatBase m r + 0 * bmNodes m r + (2 + k) by omega]
        exact Internal.rowMajor_update_eq (a := 0) (b := 2 + k) (by bm_omega) ht_mat
          fun x y _ _ => by grind⟩)
    fun _ h _ => h).call subset_rfl fun () t2 hI2 hm2 => ?_
  refine (forRangeProg_framed_triple (c := 1) (fun k t => BmMatInv m r E st.frontier m k 0 0 t) hI2
    (fun k hk t ⟨ht_fr, ht_mat⟩ _ => by
      have := List.mul_add_lt_sq (show 2 + m + k < bmNodes m r by wram_omega)
        (show 1 < bmNodes m r by wram_omega)
      rw [bmSnkBody]
      framed_triple
      exact ⟨ht_fr, Internal.rowMajor_update_eq (a := 2 + m + k) (b := 1) (by bm_omega) ht_mat
        fun x y _ _ => by grind⟩)
    fun _ h _ => h).call subset_rfl fun () t3 hI3 hm3 => ?_
  refine forRangeProg_framed_triple (fun ku t => BmMatInv m r E st.frontier m r ku 0 t) hI3
    (fun ku hku t ⟨ht_fr, ht_mat⟩ hmod_o => by
      rw [bmEdgeOuterBody]
      framed_triple
      · exact forRangeProg_framed_triple
          (fun kv t' => BmMatInv m r E st.frontier m r ku kv t') ⟨ht_fr, ht_mat⟩
          (fun kv hkv t' ⟨ht'_fr, ht'_mat⟩ hmod_i => by
            have := Nat.mul_comm r ku ▸ Nat.mul_add_lt_mul_of_lt_of_lt hku hkv
            have := List.mul_add_lt_sq (show 2 + ku < bmNodes m r by wram_omega)
              (show 2 + m + kv < bmNodes m r by wram_omega)
            have hg : t'.mem (3 + ku * r + kv) = st.mem (3 + ku * r + kv) :=
              ((((hm1.trans hm2).trans hm3).trans hmod_o).trans hmod_i).2 _
                (by bm_omega) (by region_omega)
            have hfit_cap : Fits w (if t'.mem (3 + ku * r + kv) = 0 then 0 else 1) := by
              split_ifs <;> bm_omega
            rw [bmEdgeInnerBody]
            framed_triple
            exact ⟨ht'_fr, Internal.rowMajor_update_eq (a := 2 + ku) (b := 2 + m + kv)
              (by bm_omega) ht'_mat fun x y _ _ => by grind⟩)
          fun _ ⟨ht'_fr, ht'_mat⟩ _ => ⟨ht'_fr, fun x y => (ht'_mat x y).trans (by grind)⟩
      · omega)
    fun _ h _ => h

private theorem bmCovR_spec {w m r : ℕ} {st : Memory.State}
    (hfr : bmWorkspace m r ≤ st.frontier) (hw : Fits w (bmWorkspace m r)) :
    Memory.FramedTriple w st (forRangeProg bmCovRBody (m, r) r) (2 * r)
      (Set.Ico (bmCovRBase m r) (bmCovRBase m r + r))
      fun () st' => st'.frontier = st.frontier ∧
        ∀ v : Fin r, st'.mem (bmCovRBase m r + v.val) =
          if st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) < bmNodes m r
          then 1 else 0 :=
  forRangeProg_framed_triple
    (fun k t => t.frontier = st.frontier ∧ ∀ v : Fin r, v.val < k →
      t.mem (bmCovRBase m r + v.val) =
        if st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) < bmNodes m r
        then 1 else 0)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk t ⟨ht_fr, hcov⟩ hmod => by
      have hread := hmod.2 (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + k))
        (by bm_omega) (by region_omega)
      have hfit_bit : Fits w (if st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + k)) <
          bmNodes m r then 1 else 0) := by split_ifs <;> bm_omega
      rw [bmCovRBody]
      framed_triple [hread]
      exact ⟨ht_fr, fun v hv => (eq_or_ne v.val k).elim (fun h => by simp [h]) fun h => by
        simpa [Function.update_of_ne (show bmCovRBase m r + v.val ≠ bmCovRBase m r + k by omega)]
          using hcov v (by omega)⟩)
    fun _ ⟨ht_fr, hcov⟩ _ => ⟨ht_fr, fun v => hcov v v.isLt⟩

private theorem bmCovL_spec {w m r : ℕ} (G : Fin m × Fin r → Bool) {st : Memory.State}
    (hfr : bmWorkspace m r ≤ st.frontier) (hw : Fits w (bmWorkspace m r))
    (hG : ∀ u : Fin m, ∀ v : Fin r, st.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0) :
    Memory.FramedTriple w st (forRangeProg bmCovLOuterBody (m, r) m) ((2 + 3 * r) * m)
      (Set.Ico (bmCovLBase m r) (bmCovRBase m r))
      fun () st' => st'.frontier = st.frontier ∧
        ∀ u : Fin m, st'.mem (bmCovLBase m r + u.val) =
          if st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + u.val)) = bmNodes m r ∨
             ∃ v : Fin r, G (u, v) = true ∧
               st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) = bmNodes m r
          then 1 else 0 := by
  let S := Set.Ico (bmCovLBase m r) (bmCovRBase m r)
  let dist (idx : ℕ) := st.mem (bmScrBase m r + bmNodes m r * bmNodes m r + idx)
  let covLPre (u : Fin m) (kv : ℕ) := dist (2 + u.val) = bmNodes m r ∨
    ∃ v : Fin r, v.val < kv ∧ G (u, v) = true ∧ dist (2 + m + v.val) = bmNodes m r
  refine forRangeProg_framed_triple
    (fun ku t => t.frontier = st.frontier ∧ ∀ u : Fin m, u.val < ku →
      t.mem (bmCovLBase m r + u.val) = if covLPre u r then 1 else 0)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun ku hku t ⟨ht_fr, hcov⟩ hmod_o => by
      have hfit_bit : Fits w (if dist (2 + ku) = bmNodes m r then 1 else 0) := by
        split_ifs <;> bm_omega
      rw [bmCovLOuterBody]
      framed_triple [show t.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + ku)) =
        dist (2 + ku) from hmod_o.2 _ (by bm_omega) (by region_omega)]
      · refine Memory.FramedTriple.weaken (c := 3 * r) (S₁ := {bmCovLBase m r + ku}) ?_
          (by region_omega) fun _ _ h _ => h
        exact forRangeProg_framed_triple
          (fun kv t' => t'.frontier = st.frontier ∧
            t'.mem (bmCovLBase m r + ku) = if covLPre ⟨ku, hku⟩ kv then 1 else 0)
          ⟨ht_fr, by simp [covLPre]⟩
          (fun kv hkv t' ⟨ht'_fr, hcur⟩ hmod_i => by
            have := Nat.mul_comm r ku ▸ Nat.mul_add_lt_mul_of_lt_of_lt hku hkv
            have hread (a : ℕ) (ha_fr : a < st.frontier) (ha_S : a ∉ S) : t'.mem a = st.mem a :=
              (hmod_i.2 a (by bm_omega) (by region_omega)).trans <|
                (Function.update_of_ne (by region_omega) ..).trans (hmod_o.2 a ha_fr ha_S)
            rw [bmCovLInnerBody]
            framed_triple [
              (hread (3 + ku * r + kv) (by bm_omega) (by region_omega)).trans
                (hG ⟨ku, hku⟩ ⟨kv, hkv⟩),
              show t'.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + kv)) =
                dist (2 + m + kv) from hread _ (by bm_omega) (by region_omega)]
            all_goals exact ⟨ht'_fr, by
              simp only [Function.update_self, hcur, covLPre, Fin.exists_val_lt_succ hkv]
              split_ifs <;> grind⟩)
          fun t' ⟨ht'_fr, ht'_ku⟩ hmod_i =>
            ⟨ht'_fr, fun u hu => (eq_or_ne u.val ku).elim
              (fun huk => (Fin.ext huk : u = ⟨ku, hku⟩) ▸ ht'_ku) fun hne =>
                (hmod_i.2 _ (by bm_omega) (by region_omega)).trans <|
                  (Function.update_of_ne (by omega) ..).trans (hcov u (by omega))⟩
      · omega)
    fun _ ⟨ht_fr, hcov⟩ _ =>
      ⟨ht_fr, fun u => by simpa only [covLPre, Fin.isLt, true_and] using hcov u u.isLt⟩

private theorem bipartiteFinNetwork_cap_le_one {m r : ℕ} (G : Fin m × Fin r → Bool)
    (x y : Fin (bmNodes m r)) : (bipartiteFinNetwork G).cap x y ≤ 1 := by
  change (bipartiteNetwork G).cap ((bipartiteFinEquiv m r).symm x)
    ((bipartiteFinEquiv m r).symm y) ≤ 1
  cases (bipartiteFinEquiv m r).symm x <;> cases (bipartiteFinEquiv m r).symm y <;>
    simp only [capacitatedBipartiteNetwork] <;> (try split_ifs) <;> omega

private theorem bmMatch_mem_decode {m r : ℕ} {G : Fin m × Fin r → Bool}
    {st5 st6 st7 : Memory.State} (hfr5 : bmWorkspace m r ≤ st5.frontier)
    (hfr6 : bmWorkspace m r ≤ st6.frontier)
    (hmod_r : Memory.Modifies (Set.Ico (bmCovRBase m r) (bmCovRBase m r + r)) st5 st6)
    (hmod_l : Memory.Modifies (Set.Ico (bmCovLBase m r) (bmCovRBase m r)) st6 st7)
    (fFin : (bipartiteFinNetwork G).Flow)
    (hflow : ∀ x y : Fin (bmNodes m r),
      st5.mem (bmScrBase m r + x.val * bmNodes m r + y.val) = fFin x y)
    (u : Fin m) (v : Fin r) :
    st7.mem (bmMatchAddr m r u.val v.val) =
      if (u, v) ∈ flowToMatching (fFin.ofReindex (bipartiteFinEquiv m r)) then 1 else 0 := by
  obtain ⟨_, _, hleft, hright⟩ := bipartiteFinEquiv_val (m := m) (r := r)
  have := List.mul_add_lt_sq (show 2 + u.val < bmNodes m r by have := u.isLt; wram_omega)
    (show 2 + m + v.val < bmNodes m r by have := v.isLt; wram_omega)
  have hfl := hflow (bipartiteFinEquiv m r (.left u)) (bipartiteFinEquiv m r (.right v))
  rw [hmod_l.2 _ (by bm_omega) (by region_omega), hmod_r.2 _ (by bm_omega) (by region_omega),
    show bmMatchAddr m r u.val v.val =
      bmScrBase m r + (2 + u.val) * bmNodes m r + (2 + m + v.val) from rfl,
    ← hleft u, ← hright v, hfl]
  have hle1 := (fFin.ofReindex (bipartiteFinEquiv m r)).le_cap (.left u) (.right v)
  simp only [capacitatedBipartiteNetwork, flowToMatching, Finset.mem_filter, Finset.mem_univ,
    true_and] at hle1 ⊢
  change (fFin.ofReindex (bipartiteFinEquiv m r)) (.left u) (.right v) =
    if 0 < (fFin.ofReindex (bipartiteFinEquiv m r)) (.left u) (.right v) then 1 else 0
  split_ifs at hle1 ⊢ <;> omega

private theorem bmCov_mem_decode {m r : ℕ} {G : Fin m × Fin r → Bool}
    {st5 st6 st7 : Memory.State} (hfr5 : bmWorkspace m r ≤ st5.frontier)
    (hfr6 : bmWorkspace m r ≤ st6.frontier)
    (hmod_r : Memory.Modifies (Set.Ico (bmCovRBase m r) (bmCovRBase m r + r)) st5 st6)
    (hmod_l : Memory.Modifies (Set.Ico (bmCovLBase m r) (bmCovRBase m r)) st6 st7)
    (hdist_le : ∀ x : Fin (bmNodes m r),
      st5.mem (distAddr ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩ x.val) ≤ bmNodes m r)
    (hR_cov : ∀ v : Fin r, st6.mem (bmCovRBase m r + v.val) =
      if st5.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) < bmNodes m r
      then 1 else 0)
    (hL_cov : ∀ u : Fin m, st7.mem (bmCovLBase m r + u.val) =
      if st6.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + u.val)) = bmNodes m r ∨
         ∃ v : Fin r, G (u, v) = true ∧
           st6.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (2 + m + v.val)) = bmNodes m r
      then 1 else 0) :
    let CFin : Finset (Fin (bmNodes m r)) := Finset.univ.filter fun x =>
      st5.mem (distAddr ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩ x.val) < bmNodes m r
    let S := Network.cutOfReindex (bipartiteFinEquiv m r) CFin
    (∀ u : Fin m, st7.mem (bmCovLAddr m r u.val) =
        if u ∈ (cutToVertexCover G S).left then 1 else 0) ∧
      (∀ v : Fin r, st7.mem (bmCovRAddr m r v.val) =
        if v ∈ (cutToVertexCover G S).right then 1 else 0) := by
  intro CFin S
  obtain ⟨_, _, hleft, hright⟩ := bipartiteFinEquiv_val (m := m) (r := r)
  have hS (b : BipartiteVertex (Fin m) (Fin r)) :
      st6.mem (bmScrBase m r + bmNodes m r * bmNodes m r + (bipartiteFinEquiv m r b).val) =
        bmNodes m r ↔ b ∉ S := by
    have := (bipartiteFinEquiv m r b).isLt
    have := hdist_le (bipartiteFinEquiv m r b)
    rw [hmod_r.2 _ (by bm_omega) (by region_omega)]
    simp only [S, Network.cutOfReindex, CFin, Finset.mem_filter, Finset.mem_univ, true_and,
      distAddr] at this ⊢
    omega
  refine ⟨fun u => ?_, fun v => ?_⟩
  · rw [show bmCovLAddr m r u.val = bmCovLBase m r + u.val by bm_omega, hL_cov u]
    simp only [cutToVertexCover, Finset.mem_filter, Finset.mem_univ, true_and, ← hleft u,
      ← hright, hS]
  · have := v.isLt
    rw [show bmCovRAddr m r v.val = bmCovRBase m r + v.val by bm_omega,
      hmod_l.2 _ (by bm_omega) (by region_omega), hR_cov v, ← hright v]
    simp [S, Network.cutOfReindex, CFin, distAddr, cutToVertexCover]

private theorem bmMain_eq_do (m r : ℕ) :
    bmMain (m, r) = (do
      let _ ← Memory.alloc (bmScratch m r)
      bmBuildProg m r
      let res ← ekProg (⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩, (0, 1))
      forRangeProg bmCovRBody (m, r) r
      forRangeProg bmCovLOuterBody (m, r) m
      pure res) := by
  simp only [bmMain, bmBuildProg, bind_assoc]

private theorem bmMain_framed {w m r : ℕ} (G : Fin m × Fin r → Bool) {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfr : st.frontier = 3 + m * r)
    (hw : Fits w (bmWorkspace m r)) (hwB : Fits w (ekBound (bmNodes m r) 1))
    (hG : ∀ u : Fin m, ∀ v : Fin r, st.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0) :
    Memory.FramedTriple w st (bmMain (m, r)) (5200 * (m + r + 1) ^ 5) Set.univ fun res st' =>
      ∃ (M : Finset (Fin m × Fin r)) (C : VertexCover (Fin m) (Fin r)),
        IsMaxMatching G M ∧ IsMinVertexCover G C ∧ M.card = C.size ∧ res = M.card ∧
        (∀ u : Fin m, ∀ v : Fin r,
          st'.mem (bmMatchAddr m r u.val v.val) = if (u, v) ∈ M then 1 else 0) ∧
        (∀ u : Fin m, st'.mem (bmCovLAddr m r u.val) = if u ∈ C.left then 1 else 0) ∧
        (∀ v : Fin r, st'.mem (bmCovRAddr m r v.val) = if v ∈ C.right then 1 else 0) := by
  have hlt_mr (u : Fin m) (v : Fin r) : u.val * r + v.val < m * r :=
    Nat.mul_comm r u.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt
  rw [bmMain_eq_do]
  refine (Memory.FramedTriple.alloc_bind (by bm_omega) ?_).mono (bmCost_le m r) fun _ _ => id
  set st0 : Memory.State := ⟨clear st.mem st.frontier (bmScratch m r), st.frontier + bmScratch m r⟩
  have hwf0 : Memory.WellFormed w st0 :=
    hwf.step (o := .alloc (bmScratch m r)) (show Fits w (st.frontier + bmScratch m r) by bm_omega)
  have hfr0 : bmWorkspace m r ≤ st0.frontier := by dsimp only [st0]; bm_omega
  have hG0 (u : Fin m) (v : Fin r) : st0.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0 :=
    (clear_of_not_owns fun h => absurd (hfr ▸ h.1)
      (not_le.mpr (by dsimp only; have := hlt_mr u v; omega))).trans (hG u v)
  have hbuild := bmBuild_spec G hwf0 hfr0 hw hG0
  obtain ⟨_, st4, -, hst4_eq, hbuild_eq, hmod_b, hfr4_eq, hmat4⟩ := hbuild.exists_eq
  have hfr4 : bmWorkspace m r ≤ st4.frontier := hfr4_eq.symm ▸ hfr0
  have hwf4 : Memory.WellFormed w st4 := hst4_eq ▸ wellFormed_clientState hwf0 hbuild.validHistory
  obtain ⟨hsrc0, hsnk1, _, _⟩ := bipartiteFinEquiv_val (m := m) (r := r)
  have hEk := ekProg_framedTriple (w := w) (mb := bmMatBase m r) (sb := bmScrBase m r) (B := 1)
    (bipartiteFinNetwork G) (bipartiteFinNetwork_s_ne_t G) (bipartiteFinNetwork_cap_le_one G)
    ⟨by bm_omega, by bm_omega, hwB⟩ hwf4 (by bm_omega) hmat4
  rw [show (bipartiteFinNetwork G).s.val = 0 from hsrc0,
    show (bipartiteFinNetwork G).t.val = 1 from hsnk1] at hEk
  obtain ⟨res, st5, -, -, hEk_eq, hmod_ek, fFin, hflow, hdist_le, _, hmin, _, hval, hres⟩ :=
    hEk.exists_eq
  have hfr5 : bmWorkspace m r ≤ st5.frontier := hfr4.trans hmod_ek.1
  obtain ⟨_, st6, -, -, hR_eq, hmod_r, hfr6_eq, hR_cov⟩ := (bmCovR_spec hfr5 hw).exists_eq
  have hfr6 : bmWorkspace m r ≤ st6.frontier := hfr6_eq.symm ▸ hfr5
  have hG6 (u : Fin m) (v : Fin r) :
      st6.mem (3 + u.val * r + v.val) = if G (u, v) then 1 else 0 := by
    have := hlt_mr u v
    rw [hmod_r.2 _ (by bm_omega) (by region_omega), hmod_ek.2 _ (by bm_omega) (by region_omega),
      hmod_b.2 _ (by bm_omega) (by region_omega), hG0]
  obtain ⟨_, st7, -, -, hL_eq, hmod_l, _, hL_cov⟩ := (bmCovL_spec G hfr6 hw hG6).exists_eq
  framed_triple
  set CFin : Finset (Fin (bmNodes m r)) := Finset.univ.filter fun x =>
    st5.mem (distAddr ⟨bmNodes m r, bmMatBase m r, bmScrBase m r, 1⟩ x.val) < bmNodes m r
  let f := fFin.ofReindex (bipartiteFinEquiv m r)
  let S := Network.cutOfReindex (bipartiteFinEquiv m r) CFin
  obtain ⟨hM_max, hC_min, hMC_eq⟩ := bipartiteMatching_of_maxFlow_minCut (f := f)
    (Network.isCut_cutOfReindex (bipartiteFinEquiv m r) hmin.1)
    ((Network.Flow.value_ofReindex (bipartiteFinEquiv m r) fFin).trans <| hval.trans <|
      congrArg Nat.cast (Network.cutCapacity_cutOfReindex (bipartiteFinEquiv m r)
        (bipartiteNetwork G) CFin).symm)
  obtain ⟨hcovL_dec, hcovR_dec⟩ := bmCov_mem_decode hfr5 hfr6 hmod_r hmod_l hdist_le hR_cov hL_cov
  exact ⟨flowToMatching f, cutToVertexCover G S, hM_max, hC_min, hMC_eq,
    Int.ofNat.inj ((congrArg Nat.cast hres).trans <| hval.symm.trans <|
      (Network.Flow.value_ofReindex (bipartiteFinEquiv m r) fFin).symm.trans
        (card_flowToMatching_coe f).symm),
    fun u v => bmMatch_mem_decode hfr5 hfr6 hmod_r hmod_l fFin hflow u v, hcovL_dec, hcovR_dec⟩

private theorem exists_bm_run {body : ℕ → ℕ → Memory.Prog ℕ}
    (hreal : Realizes .exact
      (fun _ : Unit => Memory.read 1 >>= fun m => Memory.read 2 >>= fun r => body m r)
      (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (bmWorkspace (st.mem 1) (st.mem 2)) ∧
        Fits w (ekBound (2 + (st.mem 1 + st.mem 2)) 1)) (fun _ _ => 0))
    (hvh : ∀ {m r w : ℕ} {st : Memory.State},
      (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (bmMain (m, r))) →
      (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (body m r))) :
    ∃ R C₀ pc : ℕ, ∃ prog : Program .exact R,
      ∀ {m r w : ℕ} (G : Fin m × Fin r → Bool), Fits w (ekBound (2 + (m + r)) 1) →
        let st := Memory.State.init (encodeBipartiteInput G)
        ∃ y steps, ∃ (M : Finset (Fin m × Fin r)) (cov : VertexCover (Fin m) (Fin r)),
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt ((Memory.spec 0).clientResult st (body m r)) ∧
          y.mem = ((Memory.spec 0).clientState st (body m r)).mem ∧
          steps + 1 ≤ C₀ * (memoryCost (body m r) st + 3) + 1 ∧
          memoryCost (bmMain (m, r)) st ≤ 5200 * (m + r + 1) ^ 5 ∧
          IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧
          (Memory.spec 0).clientResult st (bmMain (m, r)) = M.card ∧
          (∀ u : Fin m, ∀ v : Fin r,
            ((Memory.spec 0).clientState st (bmMain (m, r))).mem (bmMatchAddr m r u.val v.val) =
              if (u, v) ∈ M then 1 else 0) ∧
          (∀ u : Fin m,
            ((Memory.spec 0).clientState st (bmMain (m, r))).mem (bmCovLAddr m r u.val) =
              if u ∈ cov.left then 1 else 0) ∧
          (∀ v : Fin r,
            ((Memory.spec 0).clientState st (bmMain (m, r))).mem (bmCovRAddr m r v.val) =
              if v ∈ cov.right then 1 else 0) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    hreal.exists_standard_init_program_state_from_words 0
  refine ⟨R, C₀, pc, prog, fun {m r w} G hwB => ?_⟩
  have hw : Fits w (bmWorkspace m r) := by
    dsimp only [ekBound] at hwB
    bm_omega
  have hfr : (Memory.State.init (encodeBipartiteInput G)).frontier = 3 + m * r := by
    simp only [Memory.State.init, encodeBipartiteInput, List.length_cons,
      length_encodeBipartiteMatrix]
    omega
  have hlen : Fits w ((encodeBipartiteInput G).length + 1) := by
    simp only [encodeBipartiteInput, List.length_cons, length_encodeBipartiteMatrix]
    bm_omega
  obtain ⟨hvh_m, hmc_m, -, M, cov, hM, hC, hMC, hres, hm_mem, hcl_mem, hcr_mem⟩ :=
    framedTriple_iff_realization.mp (bmMain_framed G
      (Memory.wellFormed_init (inputFits_encodeBipartiteInput G hw) hlen)
      hfr hw hwB (bmInit_mem_edge G))
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeBipartiteInput G) (fun j => Fin.elim0 j) (Nat.zero_le _) hlen
      (inputFits_encodeBipartiteInput G hw) ⟨hw, hwB⟩
      (validHistory_read_bind (hfr.symm ▸ by omega)
        (validHistory_read_bind (hfr.symm ▸ by omega) (hvh hvh_m)))
  have h1 : (Memory.State.init (encodeBipartiteInput G)).mem 1 = m := rfl
  have h2 : (Memory.State.init (encodeBipartiteInput G)).mem 2 = r := rfl
  rw [clientState_width w, clientState_bind_read, clientState_bind_read, h1, h2] at hmem
  rw [clientResult_width w, clientResult_bind_read, clientResult_bind_read, h1, h2] at hhalt
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h1, h2] at hbound
  exact ⟨y, steps, M, cov, hruns, hhalt, congrArg Memory.State.mem hmem,
    hbound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1),
    hmc_m, hM, hC, hMC, hres, hm_mem, hcl_mem, hcr_mem⟩

/-- **Maximum bipartite matching and König vertex cover on the Word-RAM** ([Koenig1931];
[CLRS2009], Section 26.3): one uniform flat program over `Basis.exact` that, on
`encodeBipartiteInput G` for any `G : Fin m × Fin r → Bool`, halts within `C * (m + r + 1) ^ 5`
instructions at every word width fitting `ekBound (2 + (m + r)) 1`. It returns the maximum
matching cardinality `M.card = C.size`, stores `M` at `bmMatchAddr`, and stores a minimum König
vertex cover `C` at `bmCovLAddr` and `bmCovRAddr`. -/
theorem exists_bipartiteMatching_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {m r w : ℕ} (G : Fin m × Fin r → Bool),
        Fits w (ekBound (2 + (m + r)) 1) →
        ∃ (y : Data R) (steps res : ℕ) (M : Finset (Fin m × Fin r))
          (cov : VertexCover (Fin m) (Fin r)),
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (m + r + 1) ^ 5 ∧
          IsMaxMatching G M ∧ IsMinVertexCover G cov ∧ M.card = cov.size ∧ res = M.card ∧
          (∀ u : Fin m, ∀ v : Fin r,
            y.mem (bmMatchAddr m r u.val v.val) = if (u, v) ∈ M then 1 else 0) ∧
          (∀ u : Fin m, y.mem (bmCovLAddr m r u.val) = if u ∈ cov.left then 1 else 0) ∧
          (∀ v : Fin r, y.mem (bmCovRAddr m r v.val) = if v ∈ cov.right then 1 else 0) := by
  obtain ⟨R, C₀, pc, prog, hrun⟩ :=
    exists_bm_run (body := fun m r => bmMain (m, r)) bmProg_realizes id
  refine ⟨R, 5203 * C₀ + 1, pc, by omega, prog, fun {m r w} G hwB => ?_⟩
  obtain ⟨y, steps, M, cov, hruns, hhalt, hymem, hbound, hmc, hM, hC, hMC, hres, hm, hcl, hcr⟩ :=
    hrun G hwB
  exact ⟨y, steps, _, M, cov, hruns, hhalt,
    Internal.step_bound_of_cost_le (Nat.one_le_pow _ _ (by omega)) hbound hmc (by omega),
    hM, hC, hMC, hres, fun u v => hymem.symm ▸ hm u v,
    fun u => hymem.symm ▸ hcl u, fun v => hymem.symm ▸ hcr v⟩

/-- **Bipartite perfect matching decision on the Word-RAM:** one uniform flat program over
`Basis.exact` that, on `encodeBipartiteInput G` for any `G : Fin n × Fin n → Bool`, halts within
`C * (n + 1) ^ 5` instructions at every word width fitting `ekBound (2 + (n + n)) 1`, returning `1`
iff `Cslib.Circuits.BipartiteMatching.HasPerfectMatching G` and `0` otherwise. -/
theorem exists_perfectMatching_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : Fin n × Fin n → Bool),
        Fits w (ekBound (2 + (n + n)) 1) →
        ∃ (y : Data R) (steps res : ℕ),
          Runs w prog (State.init (encodeBipartiteInput G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 5 ∧
          (res = 1 ↔ Cslib.Circuits.BipartiteMatching.HasPerfectMatching G) ∧
          res ≤ 1 := by
  obtain ⟨R, C₀, pc, prog, hrun⟩ := exists_bm_run
    (body := fun m r => bmMain (m, r) >>= fun res => if m = r ∧ res = m then pure 1 else pure 0)
    pmProg_realizes fun h => validHistory_bind_step h
      (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))
  refine ⟨R, 168000 * C₀ + 1, pc, by omega, prog, fun {n w} G hwB => ?_⟩
  obtain ⟨y, steps, M, _, hruns, hhalt, _, hbound, hmc_main, hM, _, _, hres, _, _, _⟩ := hrun G hwB
  have hres_pm : (Memory.spec 0).clientResult (Memory.State.init (encodeBipartiteInput G))
      (bmMain (n, n) >>= fun res => if n = n ∧ res = n then pure 1 else pure 0) =
      if M.card = n then 1 else 0 := by
    rw [clientResult_bind, hres]
    split_ifs <;> simp_all [clientResult_pure]
  have hmc : memoryCost (bmMain (n, n) >>= fun res =>
      if n = n ∧ res = n then pure 1 else pure 0) (Memory.State.init (encodeBipartiteInput G)) ≤
      166400 * (n + 1) ^ 5 := by
    have : (n + n + 1) ^ 5 ≤ 32 * (n + 1) ^ 5 := by
      simpa [mul_pow] using Nat.pow_le_pow_left (show n + n + 1 ≤ 2 * (n + 1) by omega) 5
    nlinarith [memoryCost_bind_le (k₂ := 0) hmc_main
      (q := fun res => if n = n ∧ res = n then pure 1 else pure 0)
      fun _ _ => by rw [memoryCost_ite]; split_ifs <;> exact le_refl 0]
  refine ⟨y, steps, _, hruns, hhalt,
    Internal.step_bound_of_cost_le (Nat.one_le_pow _ _ (by omega)) hbound hmc (by omega), ?_,
    by rw [hres_pm]; split_ifs <;> omega⟩
  rw [hres_pm, hasPerfectMatching_iff_exists_matching_card, Fintype.card_fin]
  refine ⟨fun h => ⟨M, hM.1, by split_ifs at h with hc; exact hc⟩, fun ⟨M', hM', hcard⟩ => ?_⟩
  have := hM.2 M' hM'
  have : M.card ≤ n := by
    simpa [VertexCover.size] using card_le_size_of_matching_vertexCover hM.1
      (C := ⟨Finset.univ, ∅⟩) fun u _ _ => .inl (Finset.mem_univ u)
  exact ite_eq_left (by omega)

end UniformBipartite

end Cslib.Algorithms.WordRAM.EdmondsKarp
