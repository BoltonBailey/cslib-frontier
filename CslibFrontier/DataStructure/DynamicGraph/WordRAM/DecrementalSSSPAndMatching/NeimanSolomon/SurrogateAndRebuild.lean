/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.SettleLow
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Neiman–Solomon Dynamic Matching: Surrogate Swaps and Epoch-Shrink Rebuild

This module proves Word-RAM execution correctness for full vertex settling (`nsSettleCode_exec`),
combining the Markov surrogate-swap loop (`nsSurrogateLoop_exec`) for high-degree pending vertices
with `nsSettleLowCode_exec`, and for the epoch-shrink rebuild routine (`nsShrinkRebuildCode_exec`),
which recomputes `delta` and settles all over-degree free endpoints whenever `2 * mCur < mEpoch`,
charging its entire scan work against the dropped epoch-drift potential `neimanSolomonPotential`.

## Main results

* `Cslib.DataStructure.DynamicGraph.nsSettleCode_exec`: settles an arbitrary pending vertex in
  `O(delta + degB)` instructions via direct free match, surrogate swap (when `deg(u) > 2 * delta`),
  and low-degree settling.
* `Cslib.DataStructure.DynamicGraph.nsDelta_le_sqrt_bound`: compares epoch thresholds across
  halving/doubling boundaries.
* `Cslib.DataStructure.DynamicGraph.nsShrinkRebuildCode_exec`: restores `mEpoch ≤ 2 * mCur` and
  `deg(f) ≤ 2 * delta` for every free vertex while amortizing rebuild time against potential drop.

## Implementation notes

* The rebuild loop tracks `nsViolSum` (total degree of over-degree free vertices) as an internal
  charging potential: each call to `nsCheckFreeVertCode` either skips in `O(1)` time or eliminates
  a violating free vertex `u`, dropping `nsViolSum` by at least `deg(u) > 2 * delta` and paying for
  both `nsMarkNotFreeCode` and `nsSettleCode`.
* All active-invariant field accesses project named fields of `structure NSActiveInv`
  (`bounded`, `baseRegs`, `graphInv`), and `NSShrinkLoopInv.done` / `nsShrinkRebuild_done_step` /
  `nsShrinkRebuild_final_deg_ok` avoid `let` bindings in their statements.
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ### High-Degree Surrogate Swap and Full Vertex Settling -/

private theorem nsDelta_le_mCap {mEpoch mCap : ℕ} (hle : mEpoch ≤ 2 * mCap + 2) :
    Nat.sqrt (2 * mEpoch) + 1 ≤ 2 * mCap + 4 := by
  have hsq : Nat.sqrt (2 * mEpoch) ≤ 2 * mCap + 3 := by
    by_contra h
    have h1 : 2 * mCap + 4 ≤ Nat.sqrt (2 * mEpoch) := by omega
    have h2 := (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le (2 * mEpoch))
    nlinarith only [h2, hle]
  omega

private theorem NSActiveInv.surrogateSwap {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u a₀ b₀ : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (hma0 : mate a₀ = some b₀) (hb0_nr : b₀ ∉ restP)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hby : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles vfree y)
    (hMy : NSMateInv n mCap base handles
      (Function.update (Function.update (Function.update mate u (some a₀)) a₀ (some u)) b₀ none)
      y) :
    NSActiveInv n mCap w base handles
      (Function.update (Function.update (Function.update mate u (some a₀)) a₀ (some u)) b₀ none)
      vfree (insert b₀ restP) y := by
  obtain ⟨_, hu_vf⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, _, hM, hvf, hpm, hlen1, hlen3⟩ := hA
  have hba0 := hM.mate_symm a₀ b₀ hma0
  have hb0_vf : vfree b₀ = false := Bool.eq_false_iff.mpr fun h => by
    have := ((hvf b₀).mp h).left
    simp [hba0] at this
  have ha0_vf : vfree a₀ = false := Bool.eq_false_iff.mpr fun h => by
    have := ((hvf a₀).mp h).left
    simp [hma0] at this
  refine nsActiveInv_mk hby hbr hdel hle1 hreg hGy hMy (fun v => ?_) (fun p hp => ?_) hlen1
    (fun c d hcd fu fv hne hfu hfv h1 hm1 h2 hm2 => ?_)
  · clear hu_no_free
    by_cases hv1 : v = b₀ <;> by_cases hv2 : v = a₀ <;> by_cases hv3 : v = u <;> subst_vars
    all_goals simp [*]
  · rcases Finset.mem_insert.mp hp with rfl | hpr
    · simp
    · have hpm0 := hpm p (Finset.mem_insert_of_mem hpr)
      have hp1 : p ≠ b₀ := fun e => hb0_nr (e ▸ hpr)
      have hp2 : p ≠ u := fun e => hun (e ▸ hpr)
      have hp3 : p ≠ a₀ := fun e => by simp [e, hma0] at hpm0
      simp [hp1, hp2, hp3, hpm0]
  · by_cases hc1 : c = b₀
    · subst hc1
      simp at hcd
    · by_cases hc2 : c = a₀
      · subst hc2
        simp only [Function.update_of_ne hc1, Function.update_self, Option.some.injEq] at hcd
        subst hcd
        exact nsActive_no_len3_of_zero_free hu_no_free c fv fu hfv h2 hm2
      · by_cases hc3 : c = u
        · subst hc3
          exact nsActive_no_len3_of_zero_free hu_no_free d fu fv hfu h1 hm1
        · update_simp at hcd
          exact hlen3 c d hcd fu fv hne hfu hfv h1 hm1 h2 hm2

private structure NSSurrScanInv (n mCap w base : ℕ)
    (adjLists : Fin n → List (Fin (2 * mCap))) (u : Fin n) (x : Data rNS)
    (rem : List (Fin (2 * mCap))) (z : Data rNS) : Prop where
  bnd : z.Bounded w
  mem : z.mem = x.mem
  regs : ∀ i : Fin rNS, i.val ≤ 27 → z.regs i = x.regs i
  t0 : z.regs nsT0 = u.val
  ind : IndList (nsAdjNextOf n mCap base x) (z.regs nsT1) rem
  sub : ∀ h ∈ rem, h ∈ adjLists u

private theorem nsSurrogateBody_swap_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u a₀ b₀ : Fin n} {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {restP : Finset (Fin n)} {x z : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_ne : a₀ ≠ u) (hma0 : mate a₀ = some b₀) (hb0_nr : b₀ ∉ restP)
    (hto0 : nsHeToOf n mCap base x h₀ = a₀.val)
    (hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm))
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hlt_d : nsDegOf n base x b₀ < x.regs nsDelta)
    (hS : NSSurrScanInv n mCap w base adjLists u x (h₀ :: rest) z) :
    ∃ z₁, ExecWithin w nsSurrogateBody z z₁ 22 ∧ z₁.regs nsT1 = 0 ∧ z₁.regs nsT0 = b₀.val ∧
      NSBaseRegs n mCap base z₁ ∧ NSActiveInv n mCap w base handles
        (Function.update (Function.update (Function.update mate u (some a₀)) a₀ (some u)) b₀ none)
        vfree (insert b₀ restP) z₁ ∧ NSFrame n mCap base x z₁ := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  have ⟨_, hbr, _, _, hG, hM, _, _, _, _⟩ := hA
  have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
  obtain ⟨ht1_eq, _, _⟩ := hS.ind.cons_inv
  have ⟨hh0_lt, ha0_lt, hb0_lt, hu_lt⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨h₀.isLt, a₀.isLt, b₀.isLt, u.isLt⟩
  have hba0 := hM.mate_symm a₀ b₀ hma0
  have hma0_m : z.mem (base + a₀.val) = b₀.val + 1 := by
    simpa [nsMateOf, hma0, hS.mem] using hM.mate_eq a₀
  refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
  wram_exec * [nsSurrogateBody, ht1_eq,
    show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from (congrFun hS.mem _).trans hto0,
    hma0_m, (congrFun hS.mem _ : z.mem (base + n + b₀.val) = nsDegOf n base x b₀),
    hS.regs nsDelta (by decide),
    show x.mem (base + n + b₀.val) < (2 * x.regs nsMEpoch).sqrt + 1 from hA.delta_eq ▸ hlt_d]
  · intro hby
    have hreg_p (i : Fin rNS) (hi : i.val ≤ 27) :
        ((((((((((((((((((z.set nsT5 h₀.val).set nsT6 (base + 5 * n + 2 * mCap + h₀.val)).set
          nsT2 a₀.val).set nsT6 (base + a₀.val)).set nsT3 (b₀.val + 1)).set nsT3 b₀.val).set
          nsT6 (base + n + b₀.val)).set nsT4 (nsDegOf n base x b₀)).set
          nsT6 (base + u.val)).set nsT7 (a₀.val + 1)).write (base + u.val) (a₀.val + 1)).set
          nsT6 (base + a₀.val)).set nsT7 (u.val + 1)).write (base + a₀.val) (u.val + 1)).set
          nsT6 (base + b₀.val)).write (base + b₀.val) 0).set nsT0 b₀.val).set nsT1 0).regs i =
          x.regs i := by
      simp (disch := first | decide | omega) only [Data.write_regs, nsSet_regs_of_gt]
      exact hS.regs i hi
    have hab_ne : a₀ ≠ b₀ := fun e => hM.mate_irrefl a₀ (e ▸ hma0)
    have hub_ne : u ≠ b₀ := fun e => by simp [e, hba0] at hu_mate
    have ⟨hne1, hne2, hne3⟩ : _ ∧ _ ∧ _ :=
      ⟨Fin.val_ne_of_ne ha0_ne, Fin.val_ne_of_ne hab_ne, Fin.val_ne_of_ne hub_ne⟩
    have hM1 := nsSwap_mateInv ha0_ne.symm hu_mate hma0 hedge_ua hM
      (hreg_p nsMatchCnt (by decide)) (by wram_simp) (by wram_simp) (by wram_simp)
      (fun v hv1 hv2 hv3 => by
        wram_simp [hS.mem, Fin.val_ne_of_ne hv1, Fin.val_ne_of_ne hv2, Fin.val_ne_of_ne hv3])
    exact ⟨by omega, by wram_simp, by wram_simp,
      nsBaseRegs_of_eq hbr fun i hi => hreg_p i (by omega),
      hA.surrogateSwap hun hma0 hb0_nr hu_no_free hby (fun i hi => hreg_p i (by omega))
        (nsGraphInv_of_mem (hreg_p nsMCur (by decide))
          (fun a ha _ => by wram_simp [hS.mem]) hG) hM1,
      NSFrame.of_reg_mem (fun i hi _ => hreg_p i hi) (fun v => by wram_simp [nsDegOf, hS.mem])
        (fun a h1 _ => by wram_simp [hS.mem])
        (fun a ha => by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          wram_simp [hS.mem])⟩

private theorem nsSurrogateLoop_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hall_m : ∀ h ∈ adjLists u, ∀ e w, handles ⟨h.val / 2, by omega⟩ = some e →
      w = (if h.val % 2 = 0 then e.hi else e.lo) → (mate w).isSome)
    (fuel : ℕ) (rem : List (Fin (2 * mCap))) (z : Data rNS)
    (hS : NSSurrScanInv n mCap w base adjLists u x rem z)
    (hex : ∃ h ∈ rem.take fuel, ∃ e w b, handles ⟨h.val / 2, by omega⟩ = some e ∧
      w = (if h.val % 2 = 0 then e.hi else e.lo) ∧
      mate w = some b ∧ nsDegOf n base x b < x.regs nsDelta) :
    ∃ z₁ a₀ b₀, ExecWithin w (.loop (.lt nsZeroP nsT1) nsSurrogateBody) z z₁ (16 * fuel + 10) ∧
      mate a₀ = some b₀ ∧ nsDegOf n base x b₀ < x.regs nsDelta ∧
      z₁.regs nsT0 = b₀.val ∧ b₀ ∉ restP ∧ NSActiveInv n mCap w base handles
        (Function.update (Function.update (Function.update mate u (some a₀)) a₀ (some u)) b₀ none)
        vfree (insert b₀ restP) z₁ ∧ NSFrame n mCap base x z₁ := by
  have ⟨_, hbr, _, _, hG, hM, _, hpm, _, _⟩ := hA
  induction fuel generalizing rem z with
  | zero => simp at hex
  | succ k ih =>
    cases rem with
    | nil => simp at hex
    | cons h₀ rest =>
      have hbrz : NSBaseRegs n mCap base z :=
        nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
      obtain ⟨ht1_eq, _, hind_r⟩ := hS.ind.cons_inv
      have hh0_in : h₀ ∈ adjLists u := hS.sub h₀ (List.mem_cons_self ..)
      have hown0 : nsAdjOwner handles h₀ = some u := (hAdjDll.mem_iff u h₀).mp hh0_in
      obtain ⟨e₀, a₀, hopt0, ha0_def, ha0_ne, hto0, _, _⟩ := nsHeTo_of_adjOwner hG hown0
      obtain ⟨b₀, hma0⟩ := Option.isSome_iff_exists.mp (hall_m h₀ hh0_in e₀ a₀ hopt0 ha0_def)
      have ⟨hh0_lt, ha0_lt, hb0_lt⟩ : _ ∧ _ ∧ _ := ⟨h₀.isLt, a₀.isLt, b₀.isLt⟩
      have hb0_nr : b₀ ∉ restP := fun h => by
        have := hpm b₀ (Finset.mem_insert_of_mem h)
        simp [hM.mate_symm a₀ b₀ hma0] at this
      have hcond : (Cond.lt nsZeroP nsT1).Holds z := by
        simp [Cond.holds_lt, hbrz.regs_zeroP, ht1_eq]
      by_cases hlt_d : nsDegOf n base x b₀ < x.regs nsDelta
      · -- Found a low-degree mate `b₀`: swap `(a₀, b₀)` to `(u, a₀)` and exit loop.
        have hedge_ua :
            ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm) :=
          ⟨⟨h₀.val / 2, by omega⟩, hopt0.trans (congrArg some
            ((UndirectedEdge.mkUnordered_symm ha0_ne).symm ▸
              nsAdjOwner_mkUnordered hopt0 hown0 ha0_def ha0_ne))⟩
        obtain ⟨z₁, hz₁_ex, hzt1, hzt0', hbr1, hA1, hFr1⟩ :=
          nsSurrogateBody_swap_step hSpace hVal hA hun ha0_ne hma0 hb0_nr hto0 hedge_ua
            hu_no_free hlt_d hS
        exact ⟨z₁, a₀, b₀, (ExecWithin.loop_iter hcond hz₁_ex
          (.loop_exit (by simp [Cond.holds_lt, hbr1.regs_zeroP, hzt1]))).mono (by omega),
          hma0, hlt_d, hzt0', hb0_nr, hA1, hFr1⟩
      · -- High-degree mate: advance to next incident half-edge in `rest`.
        have hex_rest : ∃ h ∈ rest.take k, ∃ e w b, handles ⟨h.val / 2, by omega⟩ = some e ∧
            w = (if h.val % 2 = 0 then e.hi else e.lo) ∧
            mate w = some b ∧ nsDegOf n base x b < x.regs nsDelta := by
          obtain ⟨h, hm, e, w, b, ho, hw, hmw, hlt⟩ := hex
          simp only [List.take_succ_cons, List.mem_cons] at hm
          rcases hm with rfl | hmr
          · obtain rfl : e = e₀ := Option.some.inj (ho.symm.trans hopt0)
            obtain rfl : w = a₀ := hw.trans ha0_def.symm
            obtain rfl : b = b₀ := Option.some.inj (hmw.symm.trans hma0)
            exact absurd hlt hlt_d
          · exact ⟨h, hmr, e, w, b, ho, hw, hmw, hlt⟩
        have hma0_m : z.mem (base + a₀.val) = b₀.val + 1 := by
          simpa [nsMateOf, hma0, hS.mem] using hM.mate_eq a₀
        obtain ⟨z₁, hz₁_ex, hI₁⟩ : ∃ z₁, ExecWithin w nsSurrogateBody z z₁ 14 ∧
            NSSurrScanInv n mCap w base adjLists u x rest z₁ := by
          refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
          wram_exec * [nsSurrogateBody, ht1_eq,
            show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from
              (congrFun hS.mem _).trans hto0,
            hma0_m, (congrFun hS.mem _ : z.mem (base + n + b₀.val) = nsDegOf n base x b₀),
            hS.regs nsDelta (by decide),
            show ¬ x.mem (base + n + b₀.val) < (2 * x.regs nsMEpoch).sqrt + 1 from
              hA.delta_eq ▸ hlt_d]
          · intro hby
            exact ⟨by omega, hby, hS.mem, fun i hi => by
                simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
                exact hS.regs i hi,
              by regs_frame, by simpa [hS.mem, nsAdjNextOf] using hind_r,
              fun h hh => hS.sub h (List.mem_cons_of_mem h₀ hh)⟩
        obtain ⟨z₂, a₁, b₁, hz₂_ex, rest2⟩ := ih rest z₁ hI₁ hex_rest
        exact ⟨z₂, a₁, b₁, (ExecWithin.loop_iter hcond hz₁_ex hz₂_ex).mono (by omega), rest2⟩

private theorem nsSettle_neighbors_matched {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x)
    (hvf : ∀ v, vfree v = true ↔ mate v = none ∧ v ∉ insert u restP)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hNoPendAdj : ∀ p ∈ restP, ∀ hne : p ≠ u,
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered p u hne)) :
    ∀ h ∈ adjLists u, ∀ e w, handles ⟨h.val / 2, by omega⟩ = some e →
      w = (if h.val % 2 = 0 then e.hi else e.lo) → (mate w).isSome := by
  intro h hh e w hopt hw
  have ho : nsAdjOwner handles h = some u := (hAdjDll.mem_iff u h).mp hh
  obtain ⟨e', w', ho', hw', hw_ne, _, _, _⟩ := nsHeTo_of_adjOwner hG ho
  obtain rfl : e = e' := Option.some.inj (hopt.symm.trans ho')
  obtain rfl : w = w' := hw.trans hw'.symm
  have hedge_wu : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered w u hw_ne) :=
    ⟨⟨h.val / 2, by omega⟩, hopt.trans (congrArg some (nsAdjOwner_mkUnordered hopt ho hw' hw_ne))⟩
  cases hmw : mate w with
  | some _ => rfl
  | none =>
    by_cases hwr : w ∈ restP
    · exact absurd hedge_wu (hNoPendAdj w hwr hw_ne)
    · exact absurd hedge_wu (hu_no_free w hw_ne ((hvf w).mpr ⟨hmw, by simp [hw_ne, hwr]⟩))

private theorem nsSettle_post_of_low {n mCap w base degB : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)}
    {mate mate' : Fin n → Option (Fin n)} {vfree vfree' : Fin n → Bool}
    {u v : Fin n} {restP restP' : Finset (Fin n)} {x y : Data rNS} {t : ℕ}
    (hvf : ∀ v, vfree v = true ↔ mate v = none ∧ v ∉ insert u restP)
    (hsub : restP' ⊆ restP) (ht : t ≤ 95 * x.regs nsDelta + 28 * degB + 125)
    (hAy : NSActiveInv n mCap w base handles mate' vfree' restP' y)
    (hFr : NSFrame n mCap base x y) (hvnr : v ∉ restP)
    (hdv : nsDegOf n base x v ≤ 2 * x.regs nsDelta)
    (hvf_y : ∀ f, vfree' f = true → f = v ∨ vfree f = true) :
    ∃ m' vf' rp', rp' ⊆ restP ∧ t ≤ 95 * x.regs nsDelta + 28 * degB + 125 ∧
      NSActiveInv n mCap w base handles m' vf' rp' y ∧ NSFrame n mCap base x y ∧
      (∀ f, vf' f = true → vfree f = true ∨ nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
      (∀ p ∈ restP, vf' p = false) :=
  ⟨mate', vfree', restP', hsub, ht, hAy, hFr,
    fun f hf => (hvf_y f hf).elim (fun h => Or.inr (by
      rw [h, hFr.deg_eq, hFr.delta_eq]
      exact hdv)) Or.inl,
    fun p hp => by
      cases hvp : vfree' p with
      | false => rfl
      | true =>
        exact (hvf_y p hvp).elim (fun h => absurd (h ▸ hp) hvnr)
          (fun ho => absurd (Finset.mem_insert_of_mem hp) ((hvf p).mp ho).right)⟩

theorem nsSettleCode_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ht0 : x.regs nsT0 = u.val) (hME_le : x.regs nsMEpoch ≤ 2 * mCap + 2)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (hNoPendAdj : ∀ p ∈ restP, ∀ hne : p ≠ u,
    ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered p u hne)) :
    ∃ y mate' vfree' restP', restP' ⊆ restP ∧
    ExecWithin w nsSettleCode x y (95 * x.regs nsDelta + 28 * degB + 125) ∧
    NSActiveInv n mCap w base handles mate' vfree' restP' y ∧ NSFrame n mCap base x y ∧
    (∀ f, vfree' f = true → vfree f = true ∨ nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
    (∀ p ∈ restP, vfree' p = false) := by
  let Q (y : Data rNS) (t : ℕ) : Prop :=
    ∃ mate' vfree' restP', restP' ⊆ restP ∧ t ≤ 95 * x.regs nsDelta + 28 * degB + 125 ∧
      NSActiveInv n mCap w base handles mate' vfree' restP' y ∧ NSFrame n mCap base x y ∧
      (∀ f, vfree' f = true → vfree f = true ∨ nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
      (∀ p ∈ restP, vfree' p = false)
  suffices hwp : WP w nsSettleCode x Q by
    obtain ⟨y, t, he, m', vf', rp', hsub, ht, rest⟩ := hwp
    exact ⟨y, m', vf', rp', hsub, he.mono ht, rest⟩
  have ⟨hb, hbr, hdel, hle1, hG, hM, hvf, _, _, _⟩ := hA
  have hu_lt := u.isLt
  have hdel_le : x.regs nsDelta ≤ 2 * mCap + 4 := hdel ▸ nsDelta_le_mCap hME_le
  by_cases hfh_pos : 0 < nsFreeHeadOf n base x u
  · -- Fast path: `u` has a free neighbor, so delegate directly to `nsSettleLow_posFree_exec`.
    refine WP.bounded hb ?_
    wram_exec * [nsSettleCode, show 0 < x.mem (base + 3 * n + u.val) from hfh_pos]
    · refine WP.name fun z₀ hz₀ => ?_
      have hbz0 : z₀.Bounded w := by
        subst hz₀
        wram_bounded
        wram_omega
      subst hz₀
      have hreg0 (i : Fin rNS) (hi : i.val ≤ 27) :
          ((x.set nsT6 (base + 3 * n + u.val)).set nsT1 (x.mem (base + 3 * n + u.val))).regs i =
            x.regs i := by simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      obtain ⟨y, m', vf', hy_ex, hAy, hFr, hvf_y⟩ :=
        nsSettleLow_posFree_exec hSpace hVal
          (nsActiveInv_of_mem_eq hA hbz0 (fun i hi => hreg0 i (by omega)) rfl)
          hun (by regs_frame) hFreeDeg hfh_pos
      refine WP.of_execWithin hy_ex fun _ =>
        ⟨m', vf', restP, Finset.Subset.refl _, by omega, hAy,
          (NSFrame.of_mem_eq hreg0 rfl).trans hFr, fun f hf => Or.inl (hvf_y f hf),
          fun p hp => by
            cases hvp : vf' p with
            | false => rfl
            | true => exact absurd (Finset.mem_insert_of_mem hp) ((hvf p).mp (hvf_y p hvp)).right⟩
  · have hfh0 : nsFreeHeadOf n base x u = 0 := by omega
    have hu_no_free := (nsFreeHead_zero_iff hG u).mp hfh0
    by_cases hhigh : x.regs nsDelta + x.regs nsDelta < nsDegOf n base x u
    · -- High-degree case: run surrogate swap to hand off to a low-degree mate `b₀`, then settle.
      obtain ⟨adjLists, hAdjDll, hDeg⟩ := hG.adj_dll
      have hall_m := nsSettle_neighbors_matched hG hvf hAdjDll hu_no_free hNoPendAdj
      have hex_low := nsMarkov_low_deg hG hM hAdjDll hDeg hdel hle1 (by omega) hall_m
      refine WP.bounded hb ?_
      wram_exec * [nsSettleCode, show x.mem (base + 3 * n + u.val) = 0 from hfh0,
        show (2 * x.regs nsMEpoch).sqrt + 1 + ((2 * x.regs nsMEpoch).sqrt + 1) <
          x.mem (base + n + u.val) from hdel ▸ hhigh]
      · refine WP.name fun z₀ hz₀ => ?_
        have hbz0 : z₀.Bounded w := by
          subst hz₀
          wram_bounded <;> wram_omega
        subst hz₀
        have hI0 : NSSurrScanInv n mCap w base adjLists u x (adjLists u) _ :=
          ⟨hbz0, rfl, fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt],
            by regs_frame,
            by
              wram_simp [nsAdjHeadOf]
              exact hAdjDll.ind u,
            fun _ h => h⟩
        obtain ⟨z₁, _, b₀, hz₁_ex, _, hb0_deg, hz1_t0, hb0_nr, hA1, hFr1⟩ :=
          nsSurrogateLoop_exec hSpace hVal hA hun hAdjDll hu_no_free hall_m
            (2 * x.regs nsDelta + 1) (adjLists u) _ hI0 hex_low
        obtain ⟨y, mate', vfree', restP', hsub, hy_ex, hAy, hFr2, hvf_y⟩ :=
          nsSettleLowCode_exec hSpace hVal hA1 hb0_nr hz1_t0
            (fun f hf => (hFr1.deg_eq f).symm ▸ hFreeDeg f hf)
        have hdb := hFr1.deg_eq b₀
        exact WP.of_execWithin hz₁_ex (WP.of_execWithin hy_ex fun _ => nsSettle_post_of_low hvf
          hsub (by omega) hAy (hFr1.trans hFr2) hb0_nr (by omega) hvf_y)
    · -- Low-degree case (`deg(u) ≤ 2 * delta`): call `nsSettleLowCode` directly.
      refine WP.bounded hb ?_
      wram_exec * [nsSettleCode, show x.mem (base + 3 * n + u.val) = 0 from hfh0,
        show ¬ (2 * x.regs nsMEpoch).sqrt + 1 + ((2 * x.regs nsMEpoch).sqrt + 1) <
          x.mem (base + n + u.val) from hdel ▸ hhigh]
      · refine WP.name fun z₀ hz₀ => ?_
        obtain ⟨hbz0, hm0, hreg0⟩ := nsScratch5_props hb (by wram_omega) (by fits) (by wram_omega)
          (hb.right _) (by fits) hz₀
        obtain ⟨y, mate', vfree', restP', hsub, hy_ex, hAy, hFr2, hvf_y⟩ :=
          nsSettleLowCode_exec hSpace hVal
            (nsActiveInv_of_mem_eq hA hbz0 (fun i hi => hreg0 i (by omega)) hm0)
            hun ((hreg0 nsT0 (by decide)).trans ht0)
            (fun f hf => (congrFun hm0 _).trans_le (hFreeDeg f hf))
        have hdu_eq : nsDegOf n base z₀ u = nsDegOf n base x u := congrFun hm0 _
        exact WP.of_execWithin hy_ex fun _ => nsSettle_post_of_low hvf hsub (by omega) hAy
          ((NSFrame.of_mem_eq (fun i hi => hreg0 i (by omega)) hm0).trans hFr2) hun
          (by omega) hvf_y

/-! ### Violation-Sum Charging and Epoch-Shrink Rebuild -/

private def nsViolSum {n : ℕ} (deg : Fin n → ℕ) (delta : ℕ) (vfree : Fin n → Bool) : ℕ :=
  ∑ v ∈ Finset.univ.filter fun v : Fin n => vfree v = true ∧ 2 * delta < deg v, deg v

private theorem nsViolSum_le_sum_deg {n : ℕ} (deg : Fin n → ℕ) (delta : ℕ) (vfree : Fin n → Bool) :
    nsViolSum deg delta vfree ≤ ∑ v : Fin n, deg v :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem NSActiveInv.markPending {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {x z₁ : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree ∅ x) (hvu : vfree u = true)
    (hb1 : z₁.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → z₁.regs i = x.regs i)
    (hG1 : NSGraphInv n mCap base handles (Function.update vfree u false) z₁)
    (hM1 : NSMateInv n mCap base handles mate z₁) :
    NSActiveInv n mCap w base handles mate (Function.update vfree u false) (insert u ∅) z₁ := by
  obtain ⟨_, hbr, hdel, hle1, _, _, hvf, _, hlen1, hlen3⟩ := hA
  exact nsActiveInv_mk hb1 hbr hdel hle1 hreg hG1 hM1
    (fun v => by
      by_cases hv : v = u
      · subst hv
        simp
      · simp [hv, hvf v])
    (fun p hp => (Finset.mem_singleton.mp hp).symm ▸ ((hvf u).mp hvu).left)
    (fun a b hab ha hb => hlen1 a b hab (nsUpdate_false_true ha).left (nsUpdate_false_true hb).left)
    (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 =>
      hlen3 a b hab fu fv hne (nsUpdate_false_true hfu).left (nsUpdate_false_true hfv).left
        h1 hm1 h2 hm2)

private theorem nsViolSum_drop_of_settle {n mCap base : ℕ} {vfree vfree' : Fin n → Bool}
    {u : Fin n} {x y : Data rNS} (hFr : NSFrame n mCap base x y)
    (hvu : vfree u = true) (hgt : 2 * x.regs nsDelta < nsDegOf n base x u)
    (hviol_sub : ∀ f, vfree' f = true → 2 * y.regs nsDelta < nsDegOf n base y f →
      vfree f = true ∧ f ≠ u) :
    nsViolSum (nsDegOf n base y) (y.regs nsDelta) vfree' + nsDegOf n base x u ≤
      nsViolSum (nsDegOf n base x) (x.regs nsDelta) vfree := by
  let Sx := Finset.univ.filter fun v : Fin n =>
    vfree v = true ∧ 2 * x.regs nsDelta < nsDegOf n base x v
  let Sy := Finset.univ.filter fun v : Fin n =>
    vfree' v = true ∧ 2 * y.regs nsDelta < nsDegOf n base y v
  have hsubS : Sy ⊆ Sx.erase u := fun f hf => by
    simp only [Sy, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hf ⊢
    obtain ⟨h1, h2⟩ := hviol_sub f hf.left hf.right
    exact ⟨h2, h1, hFr.delta_eq ▸ hFr.deg_eq f ▸ hf.right⟩
  calc nsViolSum (nsDegOf n base y) (y.regs nsDelta) vfree' + nsDegOf n base x u
      = (∑ v ∈ Sy, nsDegOf n base x v) + nsDegOf n base x u :=
        congrArg (· + _) (Finset.sum_congr rfl fun v _ => hFr.deg_eq v)
    _ ≤ (∑ v ∈ Sx.erase u, nsDegOf n base x v) + nsDegOf n base x u :=
        Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubS) _
    _ = ∑ v ∈ Sx, nsDegOf n base x v := Finset.sum_erase_add Sx _ (by simp [Sx, hvu, hgt])

private theorem nsCheckFreeVertCode_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree ∅ x)
    (ht0 : x.regs nsT0 = u.val) (hME_le : x.regs nsMEpoch ≤ 2 * mCap + 2)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (hDegB_ge : 2 * x.regs nsDelta ≤ degB) (hDegB_le : degB ≤ 4 * x.regs nsDelta + 2) :
    ∃ y mate' vfree' t, ExecWithin w nsCheckFreeVertCode x y t ∧
    NSActiveInv n mCap w base handles mate' vfree' ∅ y ∧ NSFrame n mCap base x y ∧
    (∀ f, vfree' f = true → nsDegOf n base y f ≤ degB) ∧
    (∀ f, vfree' f = true → 2 * y.regs nsDelta < nsDegOf n base y f → vfree f = true ∧ f ≠ u) ∧
    t + 360 * nsViolSum (nsDegOf n base y) (y.regs nsDelta) vfree' ≤
    360 * nsViolSum (nsDegOf n base x) (x.regs nsDelta) vfree + 16 := by
  let Q (y : Data rNS) (t : ℕ) : Prop :=
    ∃ mate' vfree', NSActiveInv n mCap w base handles mate' vfree' ∅ y ∧ NSFrame n mCap base x y ∧
      (∀ f, vfree' f = true → nsDegOf n base y f ≤ degB) ∧
      (∀ f, vfree' f = true → 2 * y.regs nsDelta < nsDegOf n base y f → vfree f = true ∧ f ≠ u) ∧
      t + 360 * nsViolSum (nsDegOf n base y) (y.regs nsDelta) vfree' ≤
        360 * nsViolSum (nsDegOf n base x) (x.regs nsDelta) vfree + 16
  suffices hwp : WP w nsCheckFreeVertCode x Q by
    obtain ⟨y, t, he, m', vf', rest⟩ := hwp
    exact ⟨y, m', vf', t, he, rest⟩
  have ⟨hb, hbr, hdel, _, hG, hM, _, _, _, _⟩ := hA
  have hu_lt := u.isLt
  have hdel_le : x.regs nsDelta ≤ 2 * mCap + 4 := hdel ▸ nsDelta_le_mCap hME_le
  have hvf_u_mem : x.mem (base + 4 * n + u.val) = if vfree u then 0 else 1 := hG.vfree_eq u
  have hno_chg : ∀ (y : Data rNS) (t : ℕ), t ≤ 16 → y.Bounded w → y.mem = x.mem →
      (∀ i : Fin rNS, i.val ≤ 27 → y.regs i = x.regs i) →
      (vfree u = false ∨ nsDegOf n base x u ≤ 2 * x.regs nsDelta) → Q y t :=
      fun y t ht hby hym hyr hok => by
    have hd_eq : nsDegOf n base y = nsDegOf n base x := funext fun _ => congrFun hym _
    exact ⟨mate, vfree, nsActiveInv_of_mem_eq hA hby (fun i hi => hyr i (by omega)) hym,
      NSFrame.of_mem_eq hyr hym, fun f hf => congrFun hd_eq f ▸ hFreeDeg f hf,
      fun f hf hgt => ⟨hf, fun e => by
        subst e
        rw [hyr nsDelta (by decide), hd_eq] at hgt
        rcases hok with h | h
        · simp [h] at hf
        · omega⟩,
      by
        rw [hd_eq, hyr nsDelta (by decide)]
        omega⟩
  refine WP.bounded hb ?_
  cases hvu : vfree u with
  | false =>
    simp only [hvu, Bool.false_eq_true, ↓reduceIte] at hvf_u_mem
    wram_exec * [nsCheckFreeVertCode, hvf_u_mem]
    · exact fun hby => hno_chg _ _ (by omega) hby rfl
        (fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt]) (Or.inl hvu)
  | true =>
    simp only [hvu, ↓reduceIte] at hvf_u_mem
    by_cases hgt : x.regs nsDelta + x.regs nsDelta < nsDegOf n base x u
    · -- Violating free vertex `u`: mark not-free and settle, paying via `nsViolSum` drop.
      wram_exec * [nsCheckFreeVertCode, hvf_u_mem,
        show (2 * x.regs nsMEpoch).sqrt + 1 + ((2 * x.regs nsMEpoch).sqrt + 1) <
          x.mem (base + n + u.val) from hdel ▸ hgt]
      · refine WP.name fun z₀ hz₀ => ?_
        obtain ⟨hbz0, hm0, hreg0⟩ := nsScratch5_props hb (by wram_omega) (by fits) (by wram_omega)
          (hb.right _) (by fits) hz₀
        have ht0_0 : z₀.regs nsT0 = u.val := (hreg0 nsT0 (by decide)).trans ht0
        obtain ⟨z₁, h1_ex, h1_b, h1_r, h1_rt, h1_m, h1_G⟩ :=
          nsFreeToggle_of_eq false nsT0 (Or.inl rfl) hSpace hVal (u := u) hbr hG hvu hbz0
            (fun i hi => hreg0 i (by omega)) hm0 ht0_0
        have hA1 := hA.markPending hvu h1_b (fun i hi => h1_r i (by omega)) h1_G
          (nsMateInv_of_mem (h1_r nsMatchCnt (by decide))
            (fun a _ h2 => h1_m a (Or.inl (by omega))) hM)
        obtain ⟨y, mate', vfree', restP', hsub, h2_ex, hAy, hFr2, hvf_y, _⟩ :=
          nsSettleCode_exec hSpace hVal (degB := degB) hA1 (by simp)
            ((h1_rt nsT0 (Or.inl rfl)).trans ht0_0)
            ((h1_r nsMEpoch (by decide)).symm ▸ hME_le)
            (fun f hf => (h1_m _ (Or.inl (by linarith [f.isLt]))).trans_le
              (hFreeDeg f (nsUpdate_false_true hf).left))
            (fun p hp => absurd hp (Finset.notMem_empty p))
        obtain rfl : restP' = ∅ := Finset.subset_empty.mp hsub
        refine WP.of_execWithin h1_ex (WP.of_execWithin h2_ex fun _ => ?_)
        have hFr := (NSFrame.of_reg_mem (fun i hi _ => h1_r i hi)
          (fun v => h1_m _ (Or.inl (by linarith [v.isLt])))
          (fun a h1 h2 => h1_m a (Or.inr (Or.inl (by omega)))) (nsMod_free h1_m)).trans hFr2
        have hviol_sub : ∀ f, vfree' f = true → 2 * y.regs nsDelta < nsDegOf n base y f →
            vfree f = true ∧ f ≠ u := fun f hf hgtf =>
          (hvf_y f hf).elim nsUpdate_false_true (fun hle => by omega)
        have hviol_drop := nsViolSum_drop_of_settle hFr hvu (by omega) hviol_sub
        have hdl1 : z₁.regs nsDelta = x.regs nsDelta := h1_r nsDelta (by decide)
        refine ⟨mate', vfree', hAy, hFr, fun f hf =>
            (hvf_y f hf).elim (fun h1 => hFr.deg_eq f ▸ hFreeDeg f (nsUpdate_false_true h1).left)
              (fun hle => by
                rw [hFr.delta_eq] at hle
                omega),
          hviol_sub, ?_⟩
        have hdel_pos : 1 ≤ x.regs nsDelta := by omega
        rw [hdl1]
        omega
    · wram_exec * [nsCheckFreeVertCode, hvf_u_mem,
        show ¬ (2 * x.regs nsMEpoch).sqrt + 1 + ((2 * x.regs nsMEpoch).sqrt + 1) <
          x.mem (base + n + u.val) from hdel ▸ hgt]
      · exact fun hby => hno_chg _ _ (by omega) hby rfl
          (fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt])
          (Or.inr (by omega))

private structure NSShrinkLoopInv (n mCap w base : ℕ)
    (handles : Fin mCap → Option (UndirectedEdge n)) {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x)
    (k : ℕ) (mk : Fin n → Option (Fin n)) (vfk : Fin n → Bool) (z : Data rNS) : Prop where
  le_m : k ≤ x.regs nsMCur
  arg1 : z.regs nsArg1 = k
  mCur : z.regs nsMCur = x.regs nsMCur
  mEpoch : z.regs nsMEpoch = x.regs nsMCur
  delta : z.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1
  deg_eq : ∀ v : Fin n, nsDegOf n base z v = nsDegOf n base x v
  act_eq : ∀ i < x.regs nsMCur, nsActOf n base z i = nsActOf n base x i
  heTo_eq : ∀ h : Fin (2 * mCap), nsHeToOf n mCap base z h = nsHeToOf n mCap base x h
  mod : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem z.mem
  active : NSActiveInv n mCap w base handles mk vfk ∅ z
  freeDeg : ∀ f, vfk f = true → nsDegOf n base z f ≤ 4 * (Nat.sqrt (2 * x.regs nsMCur) + 1) + 2
  done : ∀ (i : ℕ), i < k → ∀ (hm : i < x.regs nsMCur) (e : UndirectedEdge n),
    handles ⟨nsActOf n base x i, hG.act_lt i hm⟩ = some e →
      (vfk e.lo = true → nsDegOf n base z e.lo ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) ∧
      (vfk e.hi = true → nsDegOf n base z e.hi ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1))

private theorem nsShrinkCheckEndpt_step {n mCap w base m : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)}
    {mk' : Fin n → Option (Fin n)} {vf' : Fin n → Bool} {z' z_w : Data rNS} (u' : Fin n)
    (hm_le : m ≤ mCap) (hA' : NSActiveInv n mCap w base handles mk' vf' ∅ z')
    (hme' : z'.regs nsMEpoch = m) (hdl' : z'.regs nsDelta = Nat.sqrt (2 * m) + 1)
    (hfd' : ∀ f, vf' f = true → nsDegOf n base z' f ≤ 4 * (Nat.sqrt (2 * m) + 1) + 2)
    (hbw : z_w.Bounded w) (hrw : ∀ i : Fin rNS, i.val ≤ 22 → z_w.regs i = z'.regs i)
    (hmw : z_w.mem = z'.mem) (ht0w : z_w.regs nsT0 = u'.val) :
    ∃ z_out m_out vf_out t_c, ExecWithin w nsCheckFreeVertCode z_w z_out t_c ∧
      NSActiveInv n mCap w base handles m_out vf_out ∅ z_out ∧
      NSFrame n mCap base z_w z_out ∧
      (∀ f, vf_out f = true → nsDegOf n base z_out f ≤ 4 * (Nat.sqrt (2 * m) + 1) + 2) ∧
      (∀ f, vf_out f = true → 2 * z_out.regs nsDelta < nsDegOf n base z_out f →
        vf' f = true ∧ f ≠ u') ∧
      t_c + 360 * nsViolSum (nsDegOf n base z_out) (Nat.sqrt (2 * m) + 1) vf_out ≤
        360 * nsViolSum (nsDegOf n base z') (Nat.sqrt (2 * m) + 1) vf' + 16 := by
  let delNew := Nat.sqrt (2 * m) + 1
  have hdw : z_w.regs nsDelta = delNew := (hrw nsDelta (by decide)).trans hdl'
  have hdegw : nsDegOf n base z_w = nsDegOf n base z' := funext fun _ => congrFun hmw _
  obtain ⟨z_out, m_out, vf_out, t_c, hex, hAo, hFro, hfdo, hsubo, hpoto⟩ :=
    nsCheckFreeVertCode_exec hSpace hVal (degB := 4 * delNew + 2) (u := u')
      (nsActiveInv_of_mem_eq hA' hbw hrw hmw) ht0w
      (by
        rw [hrw nsMEpoch (by decide), hme']
        omega)
      (fun f hf => congrFun hdegw f ▸ hfd' f hf) (by omega) (by omega)
  rw [hFro.delta_eq, hdw, hdegw] at hpoto
  exact ⟨z_out, m_out, vf_out, t_c, hex, hAo, hFro, hfdo, hsubo, hpoto⟩

private theorem nsShrinkRebuild_done_step {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree vfk vf₂ vf₃ : Fin n → Bool}
    {x z z₂ z₃ : Data rNS} {hG : NSGraphInv n mCap base handles vfree x}
    {k : ℕ} {e₀ : UndirectedEdge n} (hkm : k < x.regs nsMCur)
    (hopt : handles ⟨nsActOf n base x k, hG.act_lt k hkm⟩ = some e₀)
    (hdl2 : z₂.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1)
    (hdl_y : z₃.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1)
    (hdegz : ∀ v : Fin n, nsDegOf n base z v = nsDegOf n base x v)
    (hdeg32 : ∀ v : Fin n, nsDegOf n base z₃ v = nsDegOf n base z₂ v)
    (hdeg_y : ∀ v : Fin n, nsDegOf n base z₃ v = nsDegOf n base x v)
    (hsub2 : ∀ f, vf₂ f = true → 2 * z₂.regs nsDelta < nsDegOf n base z₂ f →
      vfk f = true ∧ f ≠ e₀.hi)
    (hsub3 : ∀ f, vf₃ f = true → 2 * z₃.regs nsDelta < nsDegOf n base z₃ f →
      vf₂ f = true ∧ f ≠ e₀.lo)
    (hdonez : ∀ (i : ℕ) (_hi : i < k) (hm : i < x.regs nsMCur) (e : UndirectedEdge n),
      handles ⟨nsActOf n base x i, hG.act_lt i hm⟩ = some e →
        (vfk e.lo = true → nsDegOf n base z e.lo ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) ∧
        (vfk e.hi = true → nsDegOf n base z e.hi ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1))) :
    ∀ (i : ℕ) (_hi : i < k + 1) (hm : i < x.regs nsMCur) (e : UndirectedEdge n),
      handles ⟨nsActOf n base x i, hG.act_lt i hm⟩ = some e →
        (vf₃ e.lo = true → nsDegOf n base z₃ e.lo ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) ∧
        (vf₃ e.hi = true → nsDegOf n base z₃ e.hi ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) := by
  intro i hi hm e he
  have hstep (v : Fin n) (hvf3 : vf₃ v = true)
      (hgt : 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1) < nsDegOf n base z₃ v) :
      vfk v = true ∧ v ≠ e₀.lo ∧ v ≠ e₀.hi := by
    obtain ⟨h2, hne_lo⟩ := hsub3 v hvf3 (hdl_y.symm ▸ hgt)
    obtain ⟨h1, hne_hi⟩ := hsub2 v h2 (hdl2.symm ▸ hdeg32 v ▸ hgt)
    exact ⟨h1, hne_lo, hne_hi⟩
  by_cases hik : i = k
  · subst hik
    obtain rfl : e = e₀ := Option.some.inj (he.symm.trans hopt)
    exact ⟨fun hf => by
        by_contra h
        exact (hstep e.lo hf (by omega)).right.left rfl,
      fun hf => by
        by_contra h
        exact (hstep e.hi hf (by omega)).right.right rfl⟩
  · obtain ⟨hlo_d, hhi_d⟩ := hdonez i (by omega) hm e he
    have hkeep (v : Fin n)
        (hd : vfk v = true → nsDegOf n base z v ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1))
        (hvf3 : vf₃ v = true) : nsDegOf n base z₃ v ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1) := by
      by_contra hgt
      have := hd (hstep v hvf3 (by omega)).left
      have := hdegz v
      have := hdeg_y v
      omega
    exact ⟨hkeep e.lo hlo_d, hkeep e.hi hhi_d⟩

private theorem nsShrinkRebuildBody_lo_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree vfk vf₂ : Fin n → Bool}
    {mk m₂ : Fin n → Option (Fin n)} {x z z₁ z₂ : Data rNS}
    {hG : NSGraphInv n mCap base handles vfree x}
    {k : ℕ} {e₀ : UndirectedEdge n} (hkm : k < x.regs nsMCur)
    (hopt : handles ⟨nsActOf n base x k, hG.act_lt k hkm⟩ = some e₀)
    (hI : NSShrinkLoopInv n mCap w base handles hG k mk vfk z)
    (hreg1 : ∀ i : Fin rNS, i.val ≤ 26 → z₁.regs i = z.regs i) (hm1 : z₁.mem = z.mem)
    (hA2 : NSActiveInv n mCap w base handles m₂ vf₂ ∅ z₂)
    (hFr2 : NSFrame n mCap base z₁ z₂) (ha2_z2 : z₂.regs nsArg2 = e₀.lo.val)
    (hfd2 : ∀ f, vf₂ f = true → nsDegOf n base z₂ f ≤ 4 * (Nat.sqrt (2 * x.regs nsMCur) + 1) + 2)
    (hsub2 : ∀ f, vf₂ f = true → 2 * z₂.regs nsDelta < nsDegOf n base z₂ f →
      vfk f = true ∧ f ≠ e₀.hi) :
    WP w (ram_exact[ nsT0 ← nsArg2; ⟪nsCheckFreeVertCode⟫; nsArg1 ← nsArg1 + nsOneP ]) z₂
      fun z₃ t₂ => ∃ m₃ vf₃,
        NSShrinkLoopInv n mCap w base handles hG (k + 1) m₃ vf₃ z₃ ∧
        t₂ + 360 * nsViolSum (nsDegOf n base z₃) (Nat.sqrt (2 * x.regs nsMCur) + 1) vf₃ ≤
          360 * nsViolSum (nsDegOf n base z₂) (Nat.sqrt (2 * x.regs nsMCur) + 1) vf₂ + 20 := by
  let m := x.regs nsMCur
  let delNew := Nat.sqrt (2 * m) + 1
  have hmc_le := nsGraphInv_mCur_le hG
  have hlo_lt := e₀.lo.isLt
  have hme2 : z₂.regs nsMEpoch = m :=
    hFr2.mEpoch_eq.trans ((hreg1 nsMEpoch (by decide)).trans hI.mEpoch)
  have hdl2 : z₂.regs nsDelta = delNew :=
    hFr2.delta_eq.trans ((hreg1 nsDelta (by decide)).trans hI.delta)
  refine WP.bounded hA2.bounded ?_
  wram_exec [ha2_z2]
  · refine WP.name fun z₂' hz₂' => ?_
    have hbz2' : z₂'.Bounded w := by
      subst hz₂'
      have := hA2.bounded
      wram_bounded
      exact ha2_z2 ▸ hA2.bounded.left nsArg2
    subst hz₂'
    have hreg2' (i : Fin rNS) (hi : i.val ≤ 27) : (z₂.set nsT0 e₀.lo.val).regs i = z₂.regs i := by
      simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
    obtain ⟨z₃, m₃, vf₃, t_c2, hc2_ex, hA3, hFr3, hfd3, hsub3, hpot3⟩ :=
      nsShrinkCheckEndpt_step hSpace hVal e₀.lo hmc_le hA2 hme2 hdl2 hfd2
        hbz2' (fun i hi => hreg2' i (by omega)) rfl (by wram_simp)
    refine WP.of_execWithin hc2_ex ?_
    have hbr3 := hA3.baseRegs
    have hFr23 := hFr2.trans ((NSFrame.of_mem_eq hreg2' rfl).trans hFr3)
    have ha1_3 : z₃.regs nsArg1 = k :=
      (hFr23.args_eq nsArg1 (Or.inr (Or.inl rfl))).trans ((hreg1 nsArg1 (by decide)).trans hI.arg1)
    wram_exec *
    · intro hby
      have hreg_y (i : Fin rNS) (hi : i.val ≤ 22) :
          (z₃.set nsArg1 (k + 1)).regs i = z₃.regs i :=
        Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg1) _
      have hmc_y : z₃.regs nsMCur = m :=
        hFr23.mCur_eq.trans ((hreg1 nsMCur (by decide)).trans hI.mCur)
      have hme_y : z₃.regs nsMEpoch = m :=
        hFr23.mEpoch_eq.trans ((hreg1 nsMEpoch (by decide)).trans hI.mEpoch)
      have hdl_y : z₃.regs nsDelta = delNew :=
        hFr23.delta_eq.trans ((hreg1 nsDelta (by decide)).trans hI.delta)
      have hdeg_y : ∀ v, nsDegOf n base z₃ v = nsDegOf n base x v :=
        fun v => (hFr23.deg_eq v).trans ((congrFun hm1 _).trans (hI.deg_eq v))
      exact ⟨m₃, vf₃, ⟨hkm, by wram_simp, (hreg_y nsMCur (by decide)).trans hmc_y,
          (hreg_y nsMEpoch (by decide)).trans hme_y, (hreg_y nsDelta (by decide)).trans hdl_y,
          hdeg_y,
          fun i hi => (hFr23.act_eq _ (by omega) (by omega)).trans
            ((congrFun hm1 _).trans (hI.act_eq i hi)),
          fun h => (hFr23.act_eq _ (by omega) (by
            have := h.isLt
            omega)).trans ((congrFun hm1 _).trans (hI.heTo_eq h)),
          esModifies_trans hI.mod (hm1 ▸ hFr23.mod),
          nsActiveInv_of_mem_eq hA3 hby hreg_y rfl, hfd3,
          nsShrinkRebuild_done_step (hG := hG) hkm hopt hdl2 hdl_y hI.deg_eq hFr3.deg_eq hdeg_y
            hsub2 hsub3 hI.done⟩,
        by
          change _ + 360 * nsViolSum (nsDegOf n base z₃) _ vf₃ ≤ _
          omega⟩

private theorem nsShrinkRebuildBody_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {x z : Data rNS} {hG : NSGraphInv n mCap base handles vfree x}
    {k : ℕ} {mk : Fin n → Option (Fin n)} {vfk : Fin n → Bool}
    (hkm : k < x.regs nsMCur) (hI : NSShrinkLoopInv n mCap w base handles hG k mk vfk z) :
    ∃ z₃ m₃ vf₃ t₁, ExecWithin w nsShrinkRebuildBody z z₃ t₁ ∧
      NSShrinkLoopInv n mCap w base handles hG (k + 1) m₃ vf₃ z₃ ∧
      t₁ + 360 * nsViolSum (nsDegOf n base z₃) (Nat.sqrt (2 * x.regs nsMCur) + 1) vf₃ ≤
        360 * nsViolSum (nsDegOf n base z) (Nat.sqrt (2 * x.regs nsMCur) + 1) vfk + 48 := by
  let m := x.regs nsMCur
  let delNew := Nat.sqrt (2 * m) + 1
  have hmc_le := nsGraphInv_mCur_le hG
  let eid : Fin mCap := ⟨nsActOf n base x k, hG.act_lt k hkm⟩
  obtain ⟨e₀, hopt⟩ := Option.isSome_iff_exists.mp (hG.act_mem k hkm).left
  obtain ⟨hto0, hto1⟩ := hG.heTo_eq eid e₀ hopt
  have ⟨heid_lt, hlo_lt, hhi_lt⟩ : _ ∧ _ ∧ _ := ⟨eid.isLt, e₀.lo.isLt, e₀.hi.isLt⟩
  have hbz := hI.active.bounded
  have hbrz := hI.active.baseRegs
  have hact_k : z.mem (base + 5 * n + k) = eid.val := hI.act_eq k hkm
  have h2e : eid.val + eid.val = 2 * eid.val := by omega
  have hto0_z : z.mem (base + 5 * n + 2 * mCap + (eid.val + eid.val)) = e₀.hi.val :=
    h2e.symm ▸ (hI.heTo_eq ⟨2 * eid.val, by omega⟩).trans hto0
  have hto1_z : z.mem (base + 5 * n + 2 * mCap + (eid.val + eid.val + 1)) = e₀.lo.val :=
    h2e.symm ▸ (hI.heTo_eq ⟨2 * eid.val + 1, by omega⟩).trans hto1
  suffices hwp : WP w nsShrinkRebuildBody z fun z₃ t₁ =>
      ∃ m₃ vf₃, NSShrinkLoopInv n mCap w base handles hG (k + 1) m₃ vf₃ z₃ ∧
        t₁ + 360 * nsViolSum (nsDegOf n base z₃) delNew vf₃ ≤
          360 * nsViolSum (nsDegOf n base z) delNew vfk + 48 by
    obtain ⟨z₃, t₁, he₁, m₃, vf₃, hI₃, hp₁⟩ := hwp
    exact ⟨z₃, m₃, vf₃, t₁, he₁, hI₃, hp₁⟩
  refine WP.bounded hbz ?_
  wram_exec * [nsShrinkRebuildBody, hI.arg1, hact_k, hto0_z, hto1_z]
  · refine WP.name fun z₁ hz₁ => ?_
    have hbz1 : z₁.Bounded w := by
      subst hz₁
      wram_bounded <;> wram_omega
    have hreg1 (i : Fin rNS) (hi : i.val ≤ 26) : z₁.regs i = z.regs i := by
      subst hz₁
      simp (disch := first | decide | omega) only
        [Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg2), nsSet_regs_of_gt]
    subst hz₁
    obtain ⟨z₂, m₂, vf₂, t_c1, hc1_ex, hA2, hFr2, hfd2, hsub2, hpot2⟩ :=
      nsShrinkCheckEndpt_step hSpace hVal e₀.hi hmc_le hI.active hI.mEpoch hI.delta hI.freeDeg
        hbz1 (fun i hi => hreg1 i (by omega)) rfl (by wram_simp)
    refine WP.of_execWithin hc1_ex
      ((nsShrinkRebuildBody_lo_step hSpace hVal hkm hopt hI hreg1 rfl hA2 hFr2
        ((hFr2.args_eq nsArg2 (Or.inr (Or.inr rfl))).trans (by wram_simp)) hfd2 hsub2).mono
        fun z₃ t₂ ⟨m₃, vf₃, hI₃, hp₂⟩ _ => ⟨m₃, vf₃, hI₃, by
          dsimp only [delNew, m] at hpot2 hp₂ ⊢
          omega⟩)

private theorem nsShrinkRebuild_loop_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {x : Data rNS} {hG : NSGraphInv n mCap base handles vfree x}
    (k : ℕ) (mk : Fin n → Option (Fin n)) (vfk : Fin n → Bool) (z : Data rNS)
    (hI : NSShrinkLoopInv n mCap w base handles hG k mk vfk z) :
    ∃ y mate' vfree' t, ExecWithin w (.loop (.lt nsArg1 nsMCur) nsShrinkRebuildBody) z y t ∧
      NSShrinkLoopInv n mCap w base handles hG (x.regs nsMCur) mate' vfree' y ∧
      t + 360 * nsViolSum (nsDegOf n base y) (Nat.sqrt (2 * x.regs nsMCur) + 1) vfree' ≤
        360 * nsViolSum (nsDegOf n base z) (Nat.sqrt (2 * x.regs nsMCur) + 1) vfk +
          50 * (x.regs nsMCur - k) + 4 := by
  induction hr : x.regs nsMCur - k generalizing k mk vfk z with
  | zero =>
    obtain rfl : k = x.regs nsMCur := by
      have := hI.le_m
      omega
    exact ⟨z, mk, vfk, 2, .loop_exit (by simp [Cond.holds_lt, hI.arg1, hI.mCur]), hI, by omega⟩
  | succ d ih =>
    have hkm : k < x.regs nsMCur := by omega
    obtain ⟨z₃, m₃, vf₃, t₁, hs_ex, hI₃, hp₁⟩ := nsShrinkRebuildBody_step hSpace hVal hkm hI
    obtain ⟨y, mate', vfree', t₂, hr_ex, hIy, hp₂⟩ := ih (k + 1) m₃ vf₃ z₃ hI₃ (by omega)
    exact ⟨y, mate', vfree', t₁ + t₂ + 2,
      .loop_iter (by simp [Cond.holds_lt, hI.arg1, hI.mCur, hkm]) hs_ex hr_ex, hIy, by omega⟩

private theorem nsShrinkRebuild_final_deg_ok {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree vfree' : Fin n → Bool}
    {x y : Data rNS} (hG : NSGraphInv n mCap base handles vfree x)
    (hdl_y : y.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1)
    (hdeg_y : ∀ v : Fin n, nsDegOf n base y v = nsDegOf n base x v)
    (hdone_y : ∀ (i : ℕ), i < x.regs nsMCur → ∀ (hm : i < x.regs nsMCur) (e : UndirectedEdge n),
      handles ⟨nsActOf n base x i, hG.act_lt i hm⟩ = some e →
        (vfree' e.lo = true → nsDegOf n base y e.lo ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) ∧
        (vfree' e.hi = true → nsDegOf n base y e.hi ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1))) :
    ∀ f, vfree' f = true → nsDegOf n base y f ≤ 2 * y.regs nsDelta := by
  intro f hf
  rw [hdl_y]
  by_contra hgt
  obtain ⟨adjL, hAdjDll, hDeg⟩ := hG.adj_dll
  have hpos : 0 < (adjL f).length := by
    rw [← hDeg f, ← hdeg_y f]
    omega
  cases hL : adjL f with
  | nil => simp [hL] at hpos
  | cons h₀ _ =>
    have hown : nsAdjOwner handles h₀ = some f := (hAdjDll.mem_iff f h₀).mp (by simp [hL])
    obtain ⟨e₀, _, hopt0, _, _, _, _, _⟩ := nsHeTo_of_adjOwner hG hown
    let eid₀ : Fin mCap := ⟨h₀.val / 2, by omega⟩
    obtain ⟨hpos_lt, hact_eq⟩ := hG.pos_mem eid₀ (by simp [eid₀, hopt0])
    have heid_eq : (⟨nsActOf n base x (nsPosOf n mCap base x eid₀),
        hG.act_lt _ hpos_lt⟩ : Fin mCap) = eid₀ := Fin.ext hact_eq
    obtain ⟨hlo_ok, hhi_ok⟩ := hdone_y (nsPosOf n mCap base x eid₀) hpos_lt hpos_lt e₀
      (by
        rw [heid_eq]
        exact hopt0)
    simp only [nsAdjOwner, hopt0] at hown
    by_cases hp : h₀.val % 2 = 0 <;> simp only [hp, ↓reduceIte, Option.some.injEq] at hown
    · have := hown ▸ hlo_ok (hown ▸ hf)
      omega
    · have := hown ▸ hhi_ok (hown ▸ hf)
      omega

theorem nsDelta_le_sqrt_bound {mEpoch mCard : ℕ} (hle : mEpoch ≤ 2 * mCard + 2) :
    Nat.sqrt (2 * mEpoch) + 1 ≤ 2 * Nat.sqrt (2 * mCard) + 3 := by
  have hsq : Nat.sqrt (2 * mEpoch) ≤ 2 * Nat.sqrt (2 * mCard) + 2 := by
    by_contra h
    have h1 : 2 * Nat.sqrt (2 * mCard) + 3 ≤ Nat.sqrt (2 * mEpoch) := by omega
    have h2 := (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le (2 * mEpoch))
    have h3 := Nat.lt_succ_sqrt (2 * mCard)
    nlinarith only [h2, h3, hle]
  omega

private theorem nsShrinkRebuild_initInv {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {x z₁ z₂ : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree ∅ x)
    (hME_le : x.regs nsMEpoch ≤ 2 * x.regs nsMCur + 2)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ 2 * x.regs nsDelta)
    (hbz2 : z₂.Bounded w) (hbr1 : NSBaseRegs n mCap base z₁)
    (hreg2 : ∀ i : Fin rNS, i.val ≤ 22 → z₂.regs i = z₁.regs i)
    (hm2_x : z₂.mem = x.mem) (ha1 : z₂.regs nsArg1 = 0)
    (hmc1' : z₁.regs nsMCur = x.regs nsMCur) (hme1' : z₁.regs nsMEpoch = x.regs nsMCur)
    (hmt1' : z₁.regs nsMatchCnt = x.regs nsMatchCnt)
    (hdl1' : z₁.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1) :
    NSShrinkLoopInv n mCap w base handles hA.graphInv 0 mate vfree z₂ := by
  have ⟨_, _, hdel, _, hG, hM, hvf, hpm, hlen1, hlen3⟩ := hA
  have hmc2 : z₂.regs nsMCur = x.regs nsMCur := (hreg2 nsMCur (by decide)).trans hmc1'
  have hme2 : z₂.regs nsMEpoch = x.regs nsMCur := (hreg2 nsMEpoch (by decide)).trans hme1'
  have hdl2 : z₂.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1 :=
    (hreg2 nsDelta (by decide)).trans hdl1'
  have hdeg_init : ∀ f, vfree f = true →
      nsDegOf n base x f ≤ 4 * (Nat.sqrt (2 * x.regs nsMCur) + 1) + 2 := fun f hf => by
    have h1 : nsDegOf n base x f ≤ 2 * (Nat.sqrt (2 * x.regs nsMEpoch) + 1) := hdel ▸ hFreeDeg f hf
    have h2 := nsDelta_le_sqrt_bound hME_le
    omega
  have hA2 : NSActiveInv n mCap w base handles mate vfree ∅ z₂ :=
    ⟨hbz2, nsBaseRegs_of_eq hbr1 (fun i hi => hreg2 i (by omega)),
      by rw [hdl2, hme2],
      by
        rw [hmc2, hme2]
        omega,
      nsGraphInv_of_mem hmc2 (fun _ _ _ => congrFun hm2_x _) hG,
      nsMateInv_of_mem ((hreg2 nsMatchCnt (by decide)).trans hmt1')
        (fun _ _ _ => congrFun hm2_x _) hM,
      hvf, hpm, hlen1, hlen3⟩
  exact ⟨Nat.zero_le _, ha1, hmc2, hme2, hdl2, fun _ => congrFun hm2_x _,
    fun _ _ => congrFun hm2_x _, fun _ => congrFun hm2_x _, hm2_x.symm ▸ Modifies.refl _ _, hA2,
    fun f hf => (congrFun hm2_x _).trans_le (hdeg_init f hf), fun _ h _ => by omega⟩

theorem nsShrinkRebuildCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {x : Data rNS} (hA : NSActiveInv n mCap w base handles mate vfree ∅ x)
    (hME_le : x.regs nsMEpoch ≤ 2 * x.regs nsMCur + 2)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ 2 * x.regs nsDelta) :
    ∃ y mate' vfree' t, ExecWithin w nsShrinkRebuildCode x y t ∧
    NSActiveInv n mCap w base handles mate' vfree' ∅ y ∧
    y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMCur ≤ 2 * y.regs nsMEpoch ∧
    y.regs nsMEpoch ≤ 2 * y.regs nsMCur ∧
    (∀ f, vfree' f = true → nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
    t + neimanSolomonPotential y ≤ neimanSolomonPotential x + 20 := by
  have ⟨hb, hbr, _, hle1, hG, _, _, _, _, _⟩ := hA
  have hmc_le := nsGraphInv_mCur_le hG
  suffices hwp : WP w nsShrinkRebuildCode x fun y t =>
      ∃ mate' vfree', NSActiveInv n mCap w base handles mate' vfree' ∅ y ∧
        y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMCur ≤ 2 * y.regs nsMEpoch ∧
        y.regs nsMEpoch ≤ 2 * y.regs nsMCur ∧
        (∀ f, vfree' f = true → nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
        Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
        t + neimanSolomonPotential y ≤ neimanSolomonPotential x + 20 by
    obtain ⟨y, t, he, mate', vfree', rest⟩ := hwp
    exact ⟨y, mate', vfree', t, he, rest⟩
  refine WP.bounded hb ?_
  have hfit_2m : Fits w (x.regs nsMCur + x.regs nsMCur) := hVal.of_le (by omega)
  by_cases hsh : x.regs nsMCur + x.regs nsMCur < x.regs nsMEpoch
  · -- Epoch shrank below half: recompute `delta`, scan active edges, and pay from potential drop.
    let m := x.regs nsMCur
    let delNew := Nat.sqrt (2 * m) + 1
    wram_exec * [nsShrinkRebuildCode, hG.mCur_eq ▸ hsh, hG.mCur_eq ▸ hfit_2m]
    · refine WP.name fun z₀ hz₀ => ?_
      have hbz0 : z₀.Bounded w := by
        subst hz₀
        wram_bounded
        exact hG.mCur_eq ▸ hfit_2m
      have hbr0 : NSBaseRegs n mCap base z₀ := by
        subst hz₀
        exact nsBaseRegs_of_eq hbr fun i hi =>
          Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsT0) _
      subst hz₀
      obtain ⟨z₁, h1_ex, _, hm1, hbr1, hmc1, hmt1, hme1, hdl1, _⟩ :=
        nsRecomputeDeltaCode_exec hVal hbz0 hbr0 (by
          wram_simp
          exact hmc_le)
      wram_simp at h1_ex hmc1 hmt1 hme1 hdl1
      refine WP.of_execWithin h1_ex ?_
      wram_exec *
      · refine WP.name fun z₂ hz₂ => ?_
        have hbz2 : z₂.Bounded w := by
          subst hz₂
          wram_bounded
          exact hVal.of_le (by omega)
        subst hz₂
        have hreg2 (i : Fin rNS) (hi : i.val ≤ 22) : (z₁.set nsArg1 0).regs i = z₁.regs i :=
          Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg1) _
        have hI0 := nsShrinkRebuild_initInv hA hME_le hFreeDeg hbz2 hbr1 hreg2 hm1
          (by wram_simp) hmc1 hme1 hmt1 hdl1
        obtain ⟨y, mate', vfree', t_l, hl_ex, hIy, hpot_l⟩ :=
          nsShrinkRebuild_loop_exec hSpace hVal 0 mate vfree _ hI0
        refine WP.of_execWithin hl_ex fun _ => ?_
        have hviol0 : nsViolSum (nsDegOf n base (z₁.set nsArg1 0)) delNew vfree ≤ 2 * m := by
          refine (nsViolSum_le_sum_deg ..).trans ?_
          have hsum : ∑ v : Fin n, nsDegOf n base (z₁.set nsArg1 0) v =
              ∑ v : Fin n, nsDegOf n base x v :=
            Finset.sum_congr rfl fun v _ => congrFun hm1 _
          rw [hsum, nsGraphInv_sum_deg hG]
        have hpot_x : nsPotConst * (m + 1) ≤ neimanSolomonPotential x := by
          simp only [neimanSolomonPotential, show ¬ x.regs nsMEpoch ≤ x.regs nsMCur by omega,
            ↓reduceIte]
          exact Nat.mul_le_mul_left nsPotConst (by
            dsimp only [m]
            omega)
        have hpot_y : neimanSolomonPotential y = 0 := by
          simp [neimanSolomonPotential, hIy.mCur, hIy.mEpoch]
        have hsq_le := nsSqrt_two_le_succ m
        have hmc_y := hIy.mCur
        have hme_y := hIy.mEpoch
        refine ⟨mate', vfree', hIy.active, hmc_y, by omega, by omega,
          nsShrinkRebuild_final_deg_ok hG hIy.delta hIy.deg_eq hIy.done, hIy.mod, ?_⟩
        rw [hpot_y]
        unfold nsPotConst at hpot_x
        dsimp only [delNew, m] at hviol0 hpot_x hsq_le
        omega
  · -- No rebuild needed: preserve active state and potential in `O(1)` instructions.
    wram_exec * [nsShrinkRebuildCode, hG.mCur_eq ▸ hsh, hG.mCur_eq ▸ hfit_2m]
    · rw [← hG.mCur_eq]
      intro hby
      have hreg (i : Fin rNS) (hi : i.val ≤ 27) :
          ((x.set nsT0 (x.regs nsMCur + x.regs nsMCur)).set nsT6 0).regs i = x.regs i := by
        simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      have hmc_y := hreg nsMCur (by decide)
      have hme_y := hreg nsMEpoch (by decide)
      have hdl_y := hreg nsDelta (by decide)
      refine ⟨mate, vfree, nsActiveInv_of_mem_eq hA hby (fun i hi => hreg i (by omega)) rfl,
        hmc_y, by omega, by omega, fun f hf => hdl_y.symm ▸ hFreeDeg f hf, Modifies.refl _ _, by
          rw [neimanSolomonPotential_supported fun i hi => hreg i (by
            simp [nsInputReg] at hi
            omega)]
          omega⟩

end Cslib.DataStructure.DynamicGraph
