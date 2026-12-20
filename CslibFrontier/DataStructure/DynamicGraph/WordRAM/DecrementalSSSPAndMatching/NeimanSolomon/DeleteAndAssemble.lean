/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.Spec
import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.InsertEdge
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.FinCases

/-!
# Neiman–Solomon Dynamic Matching: Edge Deletion, Dispatch, and Headline Certificates

This module proves Word-RAM execution correctness for `deleteEdge` (`nsDeleteEdgeCode_exec`) and
the unified 2-bit dispatcher (`nsDispatchCode_exec`), and assembles the public fully dynamic
`(3/2)`-approximate matching implementation (`neimanSolomonImpl`), native result recoding
(`neimanSolomonResultRecoding`), the amortized `O(√(|E| + 1))` bound on operation sequences
(`neimanSolomon_runsOps_amortized`), and worst-case `O(1)` query certificates
(`neimanSolomon_matchedMate_worstCase`, `neimanSolomon_matchingSize_worstCase`).

This is an amortized variant after Neiman and Solomon. It is not [NeimanSolomon2016] Theorem 3.2,
whose `O(√(n + m))` bound holds in the worst case for each update.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.neimanSolomonImpl`: amortized `StateTransitionImpl` certificate
  for `neimanSolomonSubroutine` realizing `dynamicMatchingSpec n mCap`.
* `Cslib.DataStructure.DynamicGraph.neimanSolomonResultType`, `neimanSolomonResultRecoding`:
  paid 7-instruction canonical native result recoding for standalone `Basis.standard` execution.

## Main results

* `Cslib.DataStructure.DynamicGraph.two_mul_opt_le_three_mul_card_of_no_len3_aug`:
  short-augmenting-path `(3/2)`-approximation theorem ([NeimanSolomon2016] §2, [HopcroftKarp1973]).
* `Cslib.DataStructure.DynamicGraph.neimanSolomonResultRecoding_ready`: preserves the two opcode
  tag registers across `neimanSolomonSubroutine.toStandard.code`.
* `Cslib.DataStructure.DynamicGraph.neimanSolomon_runsOps_amortized`: every valid operation
  sequence from the empty graph runs within the sum of the amortized charges
  `neimanSolomonCharge`, plus one `halt` per operation.
* `Cslib.DataStructure.DynamicGraph.neimanSolomon_matchedMate_worstCase`: exact `5 ≤ 10`-instruction
  read-only `matchedMate` certificate.
* `Cslib.DataStructure.DynamicGraph.neimanSolomon_matchingSize_worstCase`: exact `3 ≤ 8`-instruction
  read-only `matchingSize` certificate.

## Implementation notes

* Internal proof and program modules (`Program`, `InitAndQueries`, `FreeToggleAndEpoch`,
  `SettleLow`, `SurrogateAndRebuild`, `InsertEdge`) are imported privately here so only
  `NeimanSolomon.Spec` and the assembled public interface are re-exported to downstream callers.
* All active-invariant and quiescent-invariant field accesses project named fields of
  `structure NSActiveInv` and `structure NSInv` (`bounded`, `baseRegs`, `mateInv`, `vfree_iff`,
  `pend_unmatched`).
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ### Edge Deletion Execution and Graph Invariant Preservation -/

private theorem nsDeletePreCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {x : Data rNS} (eid : Fin mCap) (e : UndirectedEdge n) (pos : ℕ) (lastEid : Fin mCap)
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (ha0 : x.regs nsArg0 = eid.val) (hmc_pos : 0 < x.regs nsMCur) (hmc_le : x.regs nsMCur ≤ mCap)
    (hpos_lt : pos < x.regs nsMCur) (hpos_eq : nsPosOf n mCap base x eid = pos)
    (hlast_eq : nsActOf n base x (x.regs nsMCur - 1) = lastEid.val)
    (hto0 : nsHeToOf n mCap base x ⟨2 * eid.val, by omega⟩ = e.hi.val)
    (hto1 : nsHeToOf n mCap base x ⟨2 * eid.val + 1, by omega⟩ = e.lo.val)
    (hlo_d : 0 < nsDegOf n base x e.lo) (hhi_d : 0 < nsDegOf n base x e.hi) :
    ∃ z₁, ExecWithin w nsDeletePreCode x z₁ 25 ∧ z₁.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 25 → i ≠ nsMCur → z₁.regs i = x.regs i) ∧
    z₁.regs nsMCur = x.regs nsMCur - 1 ∧ z₁.regs nsArg1 = e.lo.val ∧ z₁.regs nsArg2 = e.hi.val ∧
    z₁.regs nsT0 = 2 * eid.val ∧ z₁.regs nsT1 = 2 * eid.val + 1 ∧
    z₁.regs nsT3 = e.lo.val ∧ z₁.regs nsT4 = 2 * eid.val ∧ (∀ v : Fin n, nsDegOf n base z₁ v =
    nsDegOf n base x v - if v = e.lo ∨ v = e.hi then 1 else 0) ∧
    (∀ i < x.regs nsMCur - 1, nsActOf n base z₁ i =
    if i = pos then lastEid.val else nsActOf n base x i) ∧
    (∀ i : Fin mCap, nsPosOf n mCap base z₁ i =
    if i = lastEid then pos else nsPosOf n mCap base x i) ∧
    (∀ a, a < base + n ∨ (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨
    base + 5 * n + 2 * mCap ≤ a → z₁.mem a = x.mem a) ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem z₁.mem := by
  have ⟨heid_lt, hlo_lt, hhi_lt, hlast_lt, hne_lh⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨eid.isLt, e.lo.isLt, e.hi.isLt, lastEid.isLt, ne_of_lt e.lt⟩
  have h2e : eid.val + eid.val = 2 * eid.val := by omega
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec * [nsDeletePreCode,
    show x.mem (base + 5 * n + 2 * mCap + (eid.val + eid.val)) = e.hi.val from h2e.symm ▸ hto0,
    show x.mem (base + 5 * n + 2 * mCap + (eid.val + eid.val + 1)) = e.lo.val from h2e.symm ▸ hto1,
    show x.mem (base + 5 * n + mCap + eid.val) = pos from hpos_eq,
    show x.mem (base + 5 * n + (x.regs nsMCur - 1)) = lastEid.val from hlast_eq]
  · intro hby
    refine ⟨le_rfl, hby, fun i hi hne => by
        simp (disch := first | decide | omega) only [Data.write_regs, Data.set_regs_of_ne hne,
          Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg1),
          Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg2), nsSet_regs_of_gt],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [h2e], by wram_simp [h2e],
      by wram_simp, by wram_simp [h2e], fun v => ?_, fun i hi => ?_, fun i => ?_,
      fun a ha => by rcases ha with ha | ⟨h1, h2⟩ | ha <;> wram_simp,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
        wram_simp⟩
    · refine (nsDegOf_update_pair (e := e) (f := (· - 1)) (x := x)
        (by wram_simp [Fin.val_ne_of_ne hne_lh])
        (by wram_simp [Fin.val_ne_of_ne hne_lh.symm])
        (fun u h1 h2 => by wram_simp [Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2]) v).trans
        (by split_ifs <;> omega)
    · by_cases h : i = pos <;> simp only [h, ↓reduceIte, nsActOf] <;> wram_simp
    · by_cases h : i = lastEid
      · subst h
        wram_simp [nsPosOf]
      · simp only [h, ↓reduceIte, nsPosOf]
        wram_simp [Fin.val_ne_of_ne h]
  all_goals exact Nat.succ_le_of_lt (by assumption)

private theorem nsDelete_handles_sub {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} (heid_some : s.handles eid = some e)
    {i : Fin mCap} {e' : UndirectedEdge n}
    (hi : Function.update s.handles eid none i = some e') :
    s.handles i = some e' ∧ e' ≠ e := by
  by_cases hie : i = eid
  · subst hie
    simp at hi
  · simp only [Function.update_of_ne hie] at hi
    exact ⟨hi, fun he => hie (s.handles_inj i eid e (he ▸ hi) heid_some)⟩

private theorem nsDelete_len1_sub {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} (heid_some : s.handles eid = some e)
    (vf : Fin n → Bool) (hsub : ∀ v, vf v = true → s.mate v = none)
    (a b : Fin n) (hab : a ≠ b) (ha : vf a = true) (hb : vf b = true) :
    ¬∃ i, Function.update s.handles eid none i = some (UndirectedEdge.mkUnordered a b hab) := by
  rintro ⟨i, hi⟩
  obtain ⟨his, _⟩ := nsDelete_handles_sub heid_some hi
  have h1 := s.no_len1_aug _ ((s.mem_edgeSet_iff _).mpr ⟨i, his⟩)
  have hma := hsub a ha
  have hmb := hsub b hb
  simp only [UndirectedEdge.mkUnordered] at h1
  split_ifs at h1 <;> simp [hma, hmb] at h1

private theorem nsDelete_len3_sub {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} (heid_some : s.handles eid = some e)
    (m : Fin n → Option (Fin n)) (vf : Fin n → Bool)
    (hm : ∀ u v, m u = some v → s.mate u = some v) (hfv_s : ∀ v, vf v = true → s.mate v = none)
    (a b : Fin n) (hab : m a = some b) (fu fv : Fin n) (hne : fu ≠ fv)
    (hfu : vf fu = true) (hfv : vf fv = true)
    (h1 : min fu a < max fu a)
    (hm1 : ∃ i, Function.update s.handles eid none i = some ⟨min fu a, max fu a, h1⟩)
    (h2 : min fv b < max fv b) :
    ¬∃ i, Function.update s.handles eid none i = some ⟨min fv b, max fv b, h2⟩ := by
  rintro ⟨i2, hi2⟩
  obtain ⟨i1, hi1⟩ := hm1
  exact s.no_len3_aug a b (hm a b hab) fu fv hne (Option.isNone_iff_eq_none.mpr (hfv_s fu hfu))
    (Option.isNone_iff_eq_none.mpr (hfv_s fv hfv))
    h1 ((s.mem_edgeSet_iff _).mpr ⟨i1, (nsDelete_handles_sub heid_some hi1).left⟩)
    h2 ((s.mem_edgeSet_iff _).mpr ⟨i2, (nsDelete_handles_sub heid_some hi2).left⟩)

private theorem nsDeleteUnmatch_settle_hi_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles' : Fin mCap → Option (UndirectedEdge n)}
    {m6a : Fin n → Option (Fin n)} {vf6a : Fin n → Bool} {rp6a : Finset (Fin n)}
    {e : UndirectedEdge n} {z₅ z6a : Data rNS}
    (hA6a : NSActiveInv n mCap w base handles' m6a vf6a rp6a z6a)
    (hsub6a : rp6a ⊆ {e.hi}) (hvf6a_rp : ∀ p ∈ ({e.hi} : Finset (Fin n)), vf6a p = false)
    (hmc_le : z₅.regs nsMCur ≤ mCap) (hME_le5 : z₅.regs nsMEpoch ≤ 2 * z₅.regs nsMCur + 2)
    (hmc6a' : z6a.regs nsMCur = z₅.regs nsMCur) (hme6a' : z6a.regs nsMEpoch = z₅.regs nsMEpoch)
    (hdl6a' : z6a.regs nsDelta = z₅.regs nsDelta) (ha2_6a : z6a.regs nsArg2 = e.hi.val)
    (hfd6a : ∀ f, vf6a f = true → nsDegOf n base z6a f ≤ 2 * z6a.regs nsDelta)
    (hmod56a : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z6a.mem) :
    WP w (ram_exact[
        nsT6 ← nsMateBase + nsArg2; nsT2 ← *nsT6;
        if nsT2 = nsZeroP then [ nsT0 ← nsArg2; ⟪nsSettleCode⟫ ] else [ nsT6 ← nsZeroP ] ])
      z6a fun z₇ t₂ => ∃ m₇ vf₇,
        NSActiveInv n mCap w base handles' m₇ vf₇ ∅ z₇ ∧
        z₇.regs nsMCur = z₅.regs nsMCur ∧ z₇.regs nsMEpoch = z₅.regs nsMEpoch ∧
        z₇.regs nsDelta = z₅.regs nsDelta ∧
        (∀ f, vf₇ f = true → nsDegOf n base z₇ f ≤ 2 * z₇.regs nsDelta) ∧
        Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z₇.mem ∧
        t₂ ≤ 151 * z₅.regs nsDelta + 135 := by
  have hbr6a := hA6a.baseRegs
  have hhi_lt := e.hi.isLt
  refine WP.bounded hA6a.bounded ?_
  cases hmhi : m6a e.hi with
  | none =>
    have hrp_eq : rp6a = insert e.hi ∅ := by
      by_cases hmem : e.hi ∈ rp6a
      · exact Finset.Subset.antisymm hsub6a (Finset.singleton_subset_iff.mpr hmem)
      · have hvf_hi : vf6a e.hi = true := (hA6a.vfree_iff e.hi).mpr ⟨hmhi, hmem⟩
        simp [hvf6a_rp e.hi (Finset.mem_singleton_self e.hi)] at hvf_hi
    wram_exec * [show z6a.mem (base + e.hi.val) = 0 by
      simpa [nsMateOf, hmhi] using hA6a.mateInv.mate_eq e.hi]
    · refine WP.name fun z6b hz6b => ?_
      obtain ⟨hbz6b, hm6b, hreg6b⟩ := nsScratch3_props hA6a.bounded
        (by wram_omega) (by fits) (by fits) hz6b
      obtain ⟨z₇, m₇, vf₇, rp₇, hsub7, hs2_ex, hA₇, hFr7, hvf7, _⟩ :=
        nsSettleCode_exec hSpace hVal (degB := 2 * z₅.regs nsDelta)
          (nsActiveInv_of_mem_eq (hrp_eq ▸ hA6a) hbz6b (fun i hi => hreg6b i (by omega)) hm6b)
          (by simp) (hz6b.symm ▸ by wram_simp)
          (by
            rw [hreg6b nsMEpoch (by decide)]
            omega)
          (fun f hf => (congrFun hm6b _).trans_le (hdl6a' ▸ hfd6a f hf))
          (fun p hp => absurd hp (Finset.notMem_empty p))
      obtain rfl : rp₇ = ∅ := Finset.subset_empty.mp hsub7
      refine WP.of_execWithin hs2_ex fun _ =>
        ⟨m₇, vf₇, hA₇, hFr7.mCur_eq.trans ((hreg6b nsMCur (by decide)).trans hmc6a'),
          hFr7.mEpoch_eq.trans ((hreg6b nsMEpoch (by decide)).trans hme6a'),
          hFr7.delta_eq.trans ((hreg6b nsDelta (by decide)).trans hdl6a'),
          fun f hf => (hvf7 f hf).elim (fun h1 => by
            rw [hFr7.deg_eq f, hFr7.delta_eq, hreg6b nsDelta (by decide)]
            exact (congrFun hm6b _).trans_le (hfd6a f h1)) id,
          esModifies_trans hmod56a (hm6b ▸ hFr7.mod), by
            rw [hreg6b nsDelta (by decide)]
            omega⟩
  | some w_hi =>
    obtain rfl : rp6a = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      obtain rfl := Finset.mem_singleton.mp (hsub6a hp)
      have := hA6a.pend_unmatched e.hi hp
      simp [hmhi] at this
    wram_exec * [hA6a.mateInv.mem_ne_zero_of_some hmhi]
    · intro hby
      have hreg7 (i : Fin rNS) (hi : i.val ≤ 27) :
          (((z6a.set nsT6 (base + e.hi.val)).set nsT2 (z6a.mem (base + e.hi.val))).set
            nsT6 0).regs i = z6a.regs i := by
        simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      exact ⟨m6a, vf6a, nsActiveInv_of_mem_eq hA6a hby (fun i hi => hreg7 i (by omega)) rfl,
        (hreg7 nsMCur (by decide)).trans hmc6a', (hreg7 nsMEpoch (by decide)).trans hme6a',
        (hreg7 nsDelta (by decide)).trans hdl6a',
        fun f hf => (hreg7 nsDelta (by decide)).symm ▸ hfd6a f hf, hmod56a, by omega⟩

private theorem nsDeleteUnmatch_pre_activeInv {n mCap w base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n}
    {z₅ z₆ : Data rNS} (heid_some : s.handles eid = some e) (hmat : s.mate e.lo = some e.hi)
    (hbz6 : z₆.Bounded w) (hbr5 : NSBaseRegs n mCap base z₅)
    (hdel5 : z₅.regs nsDelta = Nat.sqrt (2 * z₅.regs nsMEpoch) + 1)
    (hle1_5 : z₅.regs nsMCur ≤ 2 * z₅.regs nsMEpoch)
    (hG5 : NSGraphInv n mCap base (Function.update s.handles eid none)
      (fun u => (s.mate u).isNone) z₅)
    (hM_mem : ∀ u, nsMateOf base z₅ u = match s.mate u with | none => 0 | some v => v.val + 1)
    (hM_cnt : 2 * z₅.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card)
    (hreg6 : ∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMatchCnt → z₆.regs i = z₅.regs i)
    (hmt6 : z₆.regs nsMatchCnt = z₅.regs nsMatchCnt - 1)
    (hmlo : z₆.mem (base + e.lo.val) = 0) (hmhi : z₆.mem (base + e.hi.val) = 0)
    (hm_other : ∀ v : Fin n, v ≠ e.lo → v ≠ e.hi →
      z₆.mem (base + v.val) = z₅.mem (base + v.val))
    (hm_hi : ∀ a, base + n ≤ a → z₆.mem a = z₅.mem a) :
    NSActiveInv n mCap w base (Function.update s.handles eid none)
      (Function.update (Function.update s.mate e.lo none) e.hi none)
      (fun u => (s.mate u).isNone) (insert e.lo {e.hi}) z₆ := by
  let handles' := Function.update s.handles eid none
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  let m6 := Function.update (Function.update s.mate e.lo none) e.hi none
  have hne_lh : e.lo ≠ e.hi := ne_of_lt e.lt
  have hhi_m : s.mate e.hi = some e.lo := s.mate_symm e.lo e.hi hmat
  have hM6s := nsUnmatch_mateInv (y := z₆) hmat
    ⟨hM_mem, hM_cnt, s.mate_symm, s.mate_irrefl,
      fun u v hlt huv => (s.mem_edgeSet_iff _).mp (s.mate_mem_edges u v hlt huv)⟩
    hmt6 hmlo hmhi hm_other
  have hM6 : NSMateInv n mCap base handles' m6 z₆ :=
    ⟨hM6s.mate_eq, hM6s.matchCnt_eq, hM6s.mate_symm, hM6s.mate_irrefl, fun u v hlt huv => by
      obtain ⟨i, hi⟩ := hM6s.mate_mem u v hlt huv
      have hie : i ≠ eid := fun he => by
        rw [he, heid_some, Option.some.injEq] at hi
        have hl := (congrArg UndirectedEdge.lo hi).symm
        subst hl
        simp [m6, hne_lh] at huv
      exact ⟨i, by simp [handles', hie, hi]⟩⟩
  exact nsActiveInv_mk hbz6 hbr5 hdel5 hle1_5
    (fun i hi => hreg6 i (by omega) (nsReg_ne hi (by decide)))
    (nsGraphInv_of_mem (hreg6 nsMCur (by decide) (by decide)) (fun a h1 _ => hm_hi a h1) hG5) hM6
    (fun v => by
      by_cases h1 : v = e.hi <;> by_cases h2 : v = e.lo
      · exact absurd (h2.symm.trans h1) hne_lh
      · subst h1
        simp [hhi_m]
      · subst h2
        simp [hmat]
      · simp [h1, h2, Option.isNone_iff_eq_none])
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | h2
      · simp [hne_lh]
      · simp [Finset.mem_singleton.mp h2])
    (nsDelete_len1_sub heid_some vf0 (fun _ => Option.isNone_iff_eq_none.mp))
    (nsDelete_len3_sub heid_some m6 vf0 (fun u v huv => by
      by_cases h1 : u = e.hi <;> by_cases h2 : u = e.lo <;> simp_all [m6])
      (fun _ => Option.isNone_iff_eq_none.mp))

private theorem nsDeleteUnmatch_matched_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n} {z₅ : Data rNS}
    (heid_some : s.handles eid = some e) (hmat : s.mate e.lo = some e.hi)
    (hb5 : z₅.Bounded w) (hbr5 : NSBaseRegs n mCap base z₅)
    (hdel5 : z₅.regs nsDelta = Nat.sqrt (2 * z₅.regs nsMEpoch) + 1)
    (hle1_5 : z₅.regs nsMCur ≤ 2 * z₅.regs nsMEpoch)
    (hME_le5 : z₅.regs nsMEpoch ≤ 2 * z₅.regs nsMCur + 2)
    (hG5 : NSGraphInv n mCap base (Function.update s.handles eid none)
      (fun u => (s.mate u).isNone) z₅)
    (hM_mem : ∀ u, nsMateOf base z₅ u = match s.mate u with | none => 0 | some v => v.val + 1)
    (hM_cnt : 2 * z₅.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card)
    (ha1_5 : z₅.regs nsArg1 = e.lo.val) (ha2_5 : z₅.regs nsArg2 = e.hi.val)
    (hdeg_free5 : ∀ f, s.mate f = none → nsDegOf n base z₅ f ≤ 2 * z₅.regs nsDelta) :
    WP w nsDeleteUnmatchCode z₅ fun z₇ t₁ => ∃ m₇ vf₇,
      NSActiveInv n mCap w base (Function.update s.handles eid none) m₇ vf₇ ∅ z₇ ∧
      z₇.regs nsMCur = z₅.regs nsMCur ∧ z₇.regs nsMEpoch = z₅.regs nsMEpoch ∧
      z₇.regs nsDelta = z₅.regs nsDelta ∧
      (∀ f, vf₇ f = true → nsDegOf n base z₇ f ≤ 2 * z₇.regs nsDelta) ∧
      Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z₇.mem ∧
      t₁ ≤ 310 * z₅.regs nsDelta + 280 := by
  let handles' := Function.update s.handles eid none
  have ⟨hlo_lt, hhi_lt, hne_lh⟩ : _ ∧ _ ∧ _ := ⟨e.lo.isLt, e.hi.isLt, ne_of_lt e.lt⟩
  have hmc_le : z₅.regs nsMCur ≤ mCap := nsGraphInv_mCur_le hG5
  have hmt_pos : 0 < z₅.regs nsMatchCnt := by
    have hmem : e.lo ∈ Finset.univ.filter fun u : Fin n => (s.mate u).isSome := by simp [hmat]
    have := Finset.card_pos.mpr ⟨e.lo, hmem⟩
    omega
  have hmlo_eq : z₅.mem (base + e.lo.val) = e.hi.val + 1 := by
    simpa [nsMateOf, hmat] using hM_mem e.lo
  have hno_e : ∀ hne : e.hi ≠ e.lo,
      ¬∃ i, handles' i = some (UndirectedEdge.mkUnordered e.hi e.lo hne) := by
    rintro hne ⟨i, hi⟩
    refine (nsDelete_handles_sub heid_some hi).right ?_
    rcases e with ⟨lo, hi', hlt⟩
    simp only [UndirectedEdge.mkUnordered, not_lt.mpr hlt.le, ↓reduceDIte]
  refine WP.bounded hb5 ?_
  wram_exec * [nsDeleteUnmatchCode, hmlo_eq]
  · refine WP.name fun z₆ hz₆ => ?_
    have hbz6 : z₆.Bounded w := by
      subst hz₆
      wram_bounded
      all_goals first
        | wram_omega
        | exact (hb5.left nsMatchCnt).of_le (Nat.sub_le _ _)
    have hreg6 (i : Fin rNS) (hi : i.val ≤ 27) (hne : i ≠ nsMatchCnt) : z₆.regs i = z₅.regs i := by
      subst hz₆
      simp (disch := first | decide | omega) only [Data.write_regs, Data.set_regs_of_ne hne,
        nsSet_regs_of_gt]
    have hmod56 : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z₆.mem := by
      subst hz₆
      intro a ha
      simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
      wram_simp
    have hdeg6 (f : Fin n) : nsDegOf n base z₆ f = nsDegOf n base z₅ f := by
      subst hz₆
      wram_simp [nsDegOf]
    have hme6 : z₆.regs nsMEpoch = z₅.regs nsMEpoch := hreg6 nsMEpoch (by decide) (by decide)
    have hdl6 : z₆.regs nsDelta = z₅.regs nsDelta := hreg6 nsDelta (by decide) (by decide)
    subst hz₆
    have hA6 := nsDeleteUnmatch_pre_activeInv heid_some hmat hbz6 hbr5 hdel5 hle1_5 hG5 hM_mem
      hM_cnt hreg6 (by wram_simp)
      (by
        have := Fin.val_ne_of_ne hne_lh
        wram_simp)
      (by wram_simp)
      (fun v h1 h2 => by
        have h1' := Fin.val_ne_of_ne h1
        have h2' := Fin.val_ne_of_ne h2
        wram_simp [h1', h2'])
      (fun a ha => by wram_simp)
    -- Settle `e.lo`, then conditionally settle `e.hi` if still unmatched.
    obtain ⟨z6a, m6a, vf6a, rp6a, hsub6a, hs1_ex, hA6a, hFr6a, hvf6a, hvf6a_rp⟩ :=
      nsSettleCode_exec hSpace hVal (degB := 2 * z₅.regs nsDelta) hA6 (by simp [hne_lh])
        (by wram_simp) (by omega)
        (fun f hf => (hdeg6 f).trans_le (hdeg_free5 f (Option.isNone_iff_eq_none.mp hf)))
        (fun p hp hne => by
          obtain rfl := Finset.mem_singleton.mp hp
          exact hno_e hne)
    have hdl6a' : z6a.regs nsDelta = z₅.regs nsDelta := hFr6a.delta_eq.trans hdl6
    refine WP.of_execWithin hs1_ex
      ((nsDeleteUnmatch_settle_hi_exec hSpace hVal hA6a hsub6a hvf6a_rp hmc_le hME_le5
        (hFr6a.mCur_eq.trans (hreg6 nsMCur (by decide) (by decide)))
        (hFr6a.mEpoch_eq.trans hme6) hdl6a'
        ((hFr6a.args_eq nsArg2 (Or.inr (Or.inr rfl))).trans
          ((hreg6 nsArg2 (by decide) (by decide)).trans ha2_5))
        (fun f hf => (hvf6a f hf).elim (fun h0 => by
          rw [hFr6a.deg_eq f, hdl6a', hdeg6 f]
          exact hdeg_free5 f (Option.isNone_iff_eq_none.mp h0)) id)
        (esModifies_trans hmod56 hFr6a.mod)).mono fun _ _ ⟨m₇, vf₇, h1, h2, h3, h4, h5, h6, h7⟩ _ =>
          ⟨m₇, vf₇, h1, h2, h3, h4, h5, h6, by omega⟩)

private theorem nsDeletePostCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n} {z₅ : Data rNS}
    (heid_some : s.handles eid = some e) (hb5 : z₅.Bounded w) (hbr5 : NSBaseRegs n mCap base z₅)
    (hdel5 : z₅.regs nsDelta = Nat.sqrt (2 * z₅.regs nsMEpoch) + 1)
    (hle1_5 : z₅.regs nsMCur ≤ 2 * z₅.regs nsMEpoch)
    (hME_le5 : z₅.regs nsMEpoch ≤ 2 * z₅.regs nsMCur + 2)
    (hG5 : NSGraphInv n mCap base (Function.update s.handles eid none)
      (fun u => (s.mate u).isNone) z₅)
    (hM_mem : ∀ u, nsMateOf base z₅ u = match s.mate u with | none => 0 | some v => v.val + 1)
    (hM_cnt : 2 * z₅.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card)
    (ha1_5 : z₅.regs nsArg1 = e.lo.val) (ha2_5 : z₅.regs nsArg2 = e.hi.val)
    (hdeg_free5 : ∀ f, s.mate f = none → nsDegOf n base z₅ f ≤ 2 * z₅.regs nsDelta) :
    ∃ y s' t, ExecWithin w nsDeletePostCode z₅ y t ∧
    s'.handles = Function.update s.handles eid none ∧ NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem y.mem ∧
    t + neimanSolomonPotential y ≤ 310 * z₅.regs nsDelta + 310 + neimanSolomonPotential z₅ := by
  let handles' := Function.update s.handles eid none
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  have ⟨hlo_lt, hhi_lt⟩ : _ ∧ _ := ⟨e.lo.isLt, e.hi.isLt⟩
  have hwp1 : WP w nsDeleteUnmatchCode z₅ fun z₇ t₁ => ∃ m₇ vf₇,
      NSActiveInv n mCap w base handles' m₇ vf₇ ∅ z₇ ∧
      z₇.regs nsMCur = z₅.regs nsMCur ∧ z₇.regs nsMEpoch = z₅.regs nsMEpoch ∧
      z₇.regs nsDelta = z₅.regs nsDelta ∧
      (∀ f, vf₇ f = true → nsDegOf n base z₇ f ≤ 2 * z₇.regs nsDelta) ∧
      Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z₇.mem ∧
      t₁ ≤ 310 * z₅.regs nsDelta + 280 := by
    by_cases hmat : s.mate e.lo = some e.hi
    · exact nsDeleteUnmatch_matched_exec hSpace hVal heid_some hmat hb5 hbr5 hdel5 hle1_5 hME_le5
        hG5 hM_mem hM_cnt ha1_5 ha2_5 hdeg_free5
    · have hmlo_ne : z₅.mem (base + e.lo.val) ≠ e.hi.val + 1 := by
        have hm_eq := hM_mem e.lo
        cases hm : s.mate e.lo with
        | none =>
          simp only [nsMateOf, hm] at hm_eq
          omega
        | some v =>
          simp only [nsMateOf, hm] at hm_eq
          exact fun h => hmat
            (hm.trans (congrArg some (Fin.ext (Nat.succ.inj (hm_eq.symm.trans h)))))
      refine WP.bounded hb5 ?_
      wram_exec * [nsDeleteUnmatchCode, hmlo_ne]
      · intro hby
        have hreg7 (i : Fin rNS) (hi : i.val ≤ 27) :
            ((((z₅.set nsT6 (base + e.lo.val)).set nsT2 (z₅.mem (base + e.lo.val))).set nsT3
              (e.hi.val + 1)).set nsT6 0).regs i = z₅.regs i := by
          simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
        exact ⟨s.mate, vf0, nsActiveInv_mk hby hbr5 hdel5 hle1_5 (fun i hi => hreg7 i (by omega))
            (nsGraphInv_of_mem (hreg7 nsMCur (by decide)) (fun _ _ _ => rfl) hG5)
            ⟨hM_mem, (congrArg (2 * ·) (hreg7 nsMatchCnt (by decide))).trans hM_cnt, s.mate_symm,
              s.mate_irrefl, fun u v hlt huv => by
                obtain ⟨i, hi⟩ := (s.mem_edgeSet_iff _).mp (s.mate_mem_edges u v hlt huv)
                have hie : i ≠ eid := fun he => by
                  rw [he, heid_some, Option.some.injEq] at hi
                  exact hmat (congrArg UndirectedEdge.lo hi ▸ congrArg UndirectedEdge.hi hi ▸ huv)
                exact ⟨i, by simp [handles', hie, hi]⟩⟩
            (fun v => by simp [vf0, Option.isNone_iff_eq_none]) (fun _ h => nomatch h)
            (nsDelete_len1_sub heid_some vf0 (fun _ => Option.isNone_iff_eq_none.mp))
            (nsDelete_len3_sub heid_some s.mate vf0 (fun _ _ h => h)
              (fun _ => Option.isNone_iff_eq_none.mp)),
          hreg7 nsMCur (by decide), hreg7 nsMEpoch (by decide), hreg7 nsDelta (by decide),
          fun f hf => (hreg7 nsDelta (by decide)).symm ▸
            hdeg_free5 f (Option.isNone_iff_eq_none.mp hf),
          Modifies.refl _ _, by omega⟩
  obtain ⟨z₇, t₁, h1_ex, m₇, vf₇, hA₇, hmc7, hme7, hdl7, hfd7, hmod7, ht1⟩ := hwp1
  obtain ⟨y, m', vf', t₂, h2_ex, hAy, hmcy, hle1y, hle2y, hfdy, hmody, hpoty⟩ :=
    nsShrinkRebuildCode_exec hSpace hVal hA₇ (by omega) hfd7
  obtain ⟨s', hs'h, _, hs'inv⟩ := nsActiveInv_to_state hAy hle2y
    (fun f hf => hfdy f ((hAy.vfree_iff f).mpr ⟨hf, by simp⟩))
  have hpot7 : neimanSolomonPotential z₇ = neimanSolomonPotential z₅ := by
    simp [neimanSolomonPotential, hmc7, hme7]
  exact ⟨y, s', t₁ + t₂, h1_ex.seq h2_ex, hs'h, hs'inv, esModifies_trans hmod7 hmody, by
    rw [hpot7] at hpoty
    omega⟩

private theorem nsDelete_act_pos_inv {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x z₅ : Data rNS} (eid lastEid : Fin mCap)
    (e : UndirectedEdge n) (pos : ℕ)
    (hG : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x)
    (heid_some : s.handles eid = some e)
    (hpos_lt : pos < x.regs nsMCur) (hpos_eq : nsPosOf n mCap base x eid = pos)
    (hact_pos : nsActOf n base x pos = eid.val)
    (hlast_eq : nsActOf n base x (x.regs nsMCur - 1) = lastEid.val)
    (hlast_some : (s.handles lastEid).isSome = true)
    (hlast_pos : nsPosOf n mCap base x lastEid = x.regs nsMCur - 1)
    (hmc5 : z₅.regs nsMCur = x.regs nsMCur - 1)
    (hact_z5 : ∀ i < x.regs nsMCur - 1, nsActOf n base z₅ i =
      if i = pos then lastEid.val else nsActOf n base x i)
    (hpos_z5 : ∀ i : Fin mCap, nsPosOf n mCap base z₅ i =
      if i = lastEid then pos else nsPosOf n mCap base x i)
    (hact_lt5 : ∀ i < z₅.regs nsMCur, nsActOf n base z₅ i < mCap) :
    (∀ i (hi : i < z₅.regs nsMCur),
      (Function.update s.handles eid none ⟨nsActOf n base z₅ i, hact_lt5 i hi⟩).isSome = true ∧
      nsPosOf n mCap base z₅ ⟨nsActOf n base z₅ i, hact_lt5 i hi⟩ = i) ∧
    (∀ i : Fin mCap, (Function.update s.handles eid none i).isSome = true →
      nsPosOf n mCap base z₅ i < z₅.regs nsMCur ∧
      nsActOf n base z₅ (nsPosOf n mCap base z₅ i) = i.val) := by
  let handles' := Function.update s.handles eid none
  have hlast_eq_iff : lastEid = eid ↔ pos = x.regs nsMCur - 1 :=
    ⟨fun h => hpos_eq.symm.trans (h ▸ hlast_pos),
     fun h => Fin.ext (hlast_eq.symm.trans (h ▸ hact_pos))⟩
  constructor
  · intro i hi
    have hi' : i < x.regs nsMCur - 1 := hmc5 ▸ hi
    by_cases hip : i = pos
    · subst hip
      have hne_le : lastEid ≠ eid := fun h => by
        have := hlast_eq_iff.mp h
        omega
      have hfin : (⟨nsActOf n base z₅ i, hact_lt5 i hi⟩ : Fin mCap) = lastEid :=
        Fin.ext (by simpa using hact_z5 i hi')
      exact ⟨hfin.symm ▸ by simpa [handles', hne_le] using hlast_some,
        hfin.symm ▸ by simpa using hpos_z5 lastEid⟩
    · have hi0 : i < x.regs nsMCur := by omega
      let a : Fin mCap := ⟨nsActOf n base x i, hG.act_lt i hi0⟩
      have hfin : (⟨nsActOf n base z₅ i, hact_lt5 i hi⟩ : Fin mCap) = a :=
        Fin.ext (by simpa [hip] using hact_z5 i hi')
      obtain ⟨ha_some, ha_pos⟩ := hG.act_mem i hi0
      have ha_ne_e : a ≠ eid := fun h => hip (ha_pos.symm.trans ((congrArg _ h).trans hpos_eq))
      have ha_ne_l : a ≠ lastEid := fun h => by
        have : i = x.regs nsMCur - 1 := ha_pos.symm.trans ((congrArg _ h).trans hlast_pos)
        omega
      exact ⟨hfin.symm ▸ by simpa [handles', ha_ne_e] using ha_some,
        hfin.symm ▸ (hpos_z5 a).trans (by simpa [ha_ne_l] using ha_pos)⟩
  · intro i hi
    have hie : i ≠ eid := fun h => by
      subst h
      simp at hi
    simp only [Function.update_of_ne hie] at hi
    by_cases hil : i = lastEid
    · subst hil
      have hpos_lt' : pos < x.regs nsMCur - 1 := by
        have := mt hlast_eq_iff.mpr hie
        omega
      have hp : nsPosOf n mCap base z₅ i = pos := by simpa using hpos_z5 i
      exact ⟨by omega, hp.symm ▸ by simpa using hact_z5 pos hpos_lt'⟩
    · obtain ⟨hplt, haeq⟩ := hG.pos_mem i hi
      have hne_last : nsPosOf n mCap base x i ≠ x.regs nsMCur - 1 := fun h =>
        hil (Fin.ext (hlast_eq.symm.trans ((congrArg (nsActOf n base x) h).symm.trans haeq)).symm)
      have hne_pos : nsPosOf n mCap base x i ≠ pos := fun h =>
        hie (Fin.ext (haeq.symm.trans ((congrArg (nsActOf n base x) h).trans hact_pos)))
      have hp : nsPosOf n mCap base z₅ i = nsPosOf n mCap base x i := by simpa [hil] using hpos_z5 i
      refine ⟨by omega, ?_⟩
      rw [hp, hact_z5 _ (by omega)]
      simpa [hne_pos] using haeq

private theorem nsDelete_graphInv {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x z₁ z₅ : Data rNS}
    {adjL fl₅ : Fin n → List (Fin (2 * mCap))} (eid lastEid : Fin mCap) (e : UndirectedEdge n)
    (pos : ℕ) (hG : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x)
    (heid_some : s.handles eid = some e)
    (hpos_lt : pos < x.regs nsMCur) (hpos_eq : nsPosOf n mCap base x eid = pos)
    (hact_pos : nsActOf n base x pos = eid.val)
    (hlast_eq : nsActOf n base x (x.regs nsMCur - 1) = lastEid.val)
    (hlast_some : (s.handles lastEid).isSome = true)
    (hlast_pos : nsPosOf n mCap base x lastEid = x.regs nsMCur - 1)
    (hmc5 : z₅.regs nsMCur = x.regs nsMCur - 1)
    (hm1_o : ∀ a, a < base + n ∨ (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨
      base + 5 * n + 2 * mCap ≤ a → z₁.mem a = x.mem a)
    (hm5_to_1 : ∀ a, a < base + 2 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₅.mem a = z₁.mem a)
    (hact1 : ∀ i < x.regs nsMCur - 1, nsActOf n base z₁ i =
      if i = pos then lastEid.val else nsActOf n base x i)
    (hpos1 : ∀ i : Fin mCap, nsPosOf n mCap base z₁ i =
      if i = lastEid then pos else nsPosOf n mCap base x i)
    (hDeg : ∀ v, nsDegOf n base x v = (adjL v).length)
    (hh0_in : ⟨2 * eid.val, by
      have := eid.isLt
      omega⟩ ∈ adjL e.lo)
    (hh1_in : ⟨2 * eid.val + 1, by
      have := eid.isLt
      omega⟩ ∈ adjL e.hi)
    (hdeg_z5 : ∀ v, nsDegOf n base z₅ v =
      nsDegOf n base x v - if v = e.lo ∨ v = e.hi then 1 else 0)
    (hdll_a5 : DLLInv n (2 * mCap) (nsAdjHeadOf n base z₅) (nsAdjPrevOf n mCap base z₅)
      (nsAdjNextOf n mCap base z₅) (nsAdjOwner (Function.update s.handles eid none))
      (Function.update (Function.update adjL e.lo ((adjL e.lo).erase
        ⟨2 * eid.val, by
          have := eid.isLt
          omega⟩)) e.hi ((adjL e.hi).erase
        ⟨2 * eid.val + 1, by
          have := eid.isLt
          omega⟩)))
    (hdll_f5 : DLLInv n (2 * mCap) (nsFreeHeadOf n base z₅) (nsFreePrevOf n mCap base z₅)
      (nsFreeNextOf n mCap base z₅)
      (nsFreeOwner (Function.update s.handles eid none) (fun u => (s.mate u).isNone)) fl₅) :
    NSGraphInv n mCap base (Function.update s.handles eid none)
      (fun u => (s.mate u).isNone) z₅ := by
  let handles' := Function.update s.handles eid none
  have hmc_le := nsGraphInv_mCur_le hG
  have hact_z5 (i : ℕ) (hi : i < x.regs nsMCur - 1) :
      nsActOf n base z₅ i = if i = pos then lastEid.val else nsActOf n base x i :=
    (hm5_to_1 _ (Or.inr (Or.inl (by omega)))).trans (hact1 i hi)
  have hpos_z5 (i : Fin mCap) :
      nsPosOf n mCap base z₅ i = if i = lastEid then pos else nsPosOf n mCap base x i :=
    (hm5_to_1 _ (Or.inr (Or.inl ⟨by linarith [i.isLt], by linarith [i.isLt]⟩))).trans (hpos1 i)
  have hcard' : (Finset.univ.filter fun i : Fin mCap => (handles' i).isSome).card =
      x.regs nsMCur - 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin mCap => (handles' i).isSome) =
        (Finset.univ.filter fun i : Fin mCap => (s.handles i).isSome).erase eid := by
      ext i
      by_cases h : i = eid <;> simp [handles', h]
    rw [hfilt, Finset.card_erase_of_mem (by simp [heid_some]), ← hG.mCur_eq]
  have hact_lt5 : ∀ i < z₅.regs nsMCur, nsActOf n base z₅ i < mCap := fun i hi => by
    rw [hact_z5 i (hmc5 ▸ hi)]
    split_ifs
    · exact lastEid.isLt
    · exact hG.act_lt i (by omega)
  obtain ⟨hact_m5, hpos_m5⟩ := nsDelete_act_pos_inv eid lastEid e pos hG heid_some hpos_lt hpos_eq
    hact_pos hlast_eq hlast_some hlast_pos hmc5 hact_z5 hpos_z5 hact_lt5
  refine ⟨fun i j e' hi hj =>
      s.handles_inj i j e' (nsDelete_handles_sub heid_some hi).left
        (nsDelete_handles_sub heid_some hj).left,
    hmc5.trans hcard'.symm, hact_lt5, hact_m5, hpos_m5, fun i e' he' => ?_,
    fun u => (hm5_to_1 _ (Or.inr (Or.inl ⟨by linarith [u.isLt], by linarith [u.isLt]⟩))).trans
      ((hm1_o _ (Or.inr (Or.inl ⟨by linarith [u.isLt], by linarith [u.isLt]⟩))).trans
        (hG.vfree_eq u)),
    ⟨_, hdll_a5, fun v => by
      have hne_lh : e.lo ≠ e.hi := ne_of_lt e.lt
      rw [hdeg_z5 v, hDeg v]
      by_cases h1' : v = e.hi <;> by_cases h2' : v = e.lo
      · exact absurd (h2'.symm.trans h1') hne_lh
      · subst h1'
        simp [hne_lh.symm, List.length_erase_of_mem hh1_in]
      · subst h2'
        simp [hne_lh, List.length_erase_of_mem hh0_in]
      · simp [h1', h2']⟩,
    ⟨fl₅, hdll_f5⟩⟩
  have hie : i ≠ eid := fun h => by
    subst h
    simp at he'
  obtain ⟨h0e, h1e⟩ := hG.heTo_eq i e' (by simpa [hie] using he')
  have := i.isLt
  exact ⟨(hm5_to_1 _ (Or.inr (Or.inl (by omega)))).trans
      ((hm1_o _ (Or.inr (Or.inr (by omega)))).trans h0e),
    (hm5_to_1 _ (Or.inr (Or.inl (by omega)))).trans
      ((hm1_o _ (Or.inr (Or.inr (by omega)))).trans h1e)⟩

private theorem nsDeleteEdgeCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (eid : Fin mCap)
    (hinv : NSInv n mCap w base s x) (hval : dynamicMatchingValid s (.deleteEdge eid))
    (ha0 : x.regs nsArg0 = eid.val) : ∃ y s' t, ExecWithin w nsDeleteEdgeCode x y t ∧
    s'.handles = Function.update s.handles eid none ∧ NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
    t + 4 + neimanSolomonPotential y ≤
    neimanSolomonCharge s (.deleteEdge eid) + neimanSolomonPotential x := by
  obtain ⟨hb, hbr, hdel, hle1, hle2, hG, hM, hdeg_free⟩ := hinv
  obtain ⟨e, heid_some⟩ := Option.isSome_iff_exists.mp hval
  have ⟨heid_lt, hlo_lt, hhi_lt⟩ : _ ∧ _ ∧ _ := ⟨eid.isLt, e.lo.isLt, e.hi.isLt⟩
  have hmc_eq_card : x.regs nsMCur = s.edgeSet.card := nsEdgeSet_card_eq_mCur hG
  have hmc_le : x.regs nsMCur ≤ mCap := nsGraphInv_mCur_le hG
  let pos := nsPosOf n mCap base x eid
  obtain ⟨hpos_lt, hact_pos⟩ := hG.pos_mem eid (by simp [heid_some])
  have hmc_pos : 0 < x.regs nsMCur := by omega
  let lastEid : Fin mCap := ⟨nsActOf n base x (x.regs nsMCur - 1), hG.act_lt _ (by omega)⟩
  obtain ⟨hlast_some, hlast_pos⟩ := hG.act_mem (x.regs nsMCur - 1) (by omega)
  let h0 : Fin (2 * mCap) := ⟨2 * eid.val, by omega⟩
  let h1 : Fin (2 * mCap) := ⟨2 * eid.val + 1, by omega⟩
  obtain ⟨adjL, hAdjDll, hDeg⟩ := hG.adj_dll
  obtain ⟨freeL, hFreeDll⟩ := hG.free_dll
  obtain ⟨hto0, hto1⟩ := hG.heTo_eq eid e heid_some
  have hh0_in : h0 ∈ adjL e.lo :=
    (hAdjDll.mem_iff e.lo h0).mpr (by simp [nsAdjOwner, h0, heid_some])
  have hh1_in : h1 ∈ adjL e.hi := (hAdjDll.mem_iff e.hi h1).mpr (by
    have hd : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by dsimp; omega)
    simp [nsAdjOwner, h1, hd, heid_some])
  -- Phase 1: swap-remove from `activeEdges`, decrement degrees, and pop from adjacency/free DLLs.
  obtain ⟨z₁, h1_ex, hb1, hr1, hmc1, ha1_1, ha2_1, ht0_1, ht1_1, ht3_1, ht4_1, hdeg1, hact1,
    hpos1, hm1_o, hmod1⟩ :=
    nsDeletePreCode_exec hSpace hVal eid e pos lastEid hb hbr ha0 hmc_pos hmc_le hpos_lt rfl rfl
      hto0 hto1 (hDeg e.lo ▸ List.length_pos_of_mem hh0_in)
      (hDeg e.hi ▸ List.length_pos_of_mem hh1_in)
  have hbr1 : NSBaseRegs n mCap base z₁ :=
    nsBaseRegs_of_eq hbr (fun i hi => hr1 i (by omega) (nsReg_ne hi (by decide)))
  obtain ⟨z₂, z₂', z₃, z₄, z₅, fl₅, h2_ex, h2'_ex, h3_ex, h4_ex, h5_ex, hb5, hbr5, hr51,
    hm5_to_1, hmod_15, hdll_a5, hdll_f5⟩ :=
    nsEdgeDllPair_exec false hSpace hVal eid e heid_some hb1 hbr1 ha1_1 ha2_1 ht0_1 ht1_1 ht3_1
      ht4_1 (fun a ha => hm1_o a (by rcases ha with ⟨_, _⟩ | _ <;> omega)) hG hAdjDll hFreeDll
  have hreg5 (i : Fin rNS) (hi : i.val ≤ 25) (hne : i ≠ nsMCur) : z₅.regs i = x.regs i :=
    (hr51 i (by omega)).trans (hr1 i hi hne)
  have hmc5 : z₅.regs nsMCur = x.regs nsMCur - 1 := (hr51 nsMCur (by decide)).trans hmc1
  have hme5 : z₅.regs nsMEpoch = x.regs nsMEpoch := hreg5 nsMEpoch (by decide) (by decide)
  have hdl5_x : z₅.regs nsDelta = x.regs nsDelta := hreg5 nsDelta (by decide) (by decide)
  have hdeg_z5 (v : Fin n) : nsDegOf n base z₅ v =
      nsDegOf n base x v - if v = e.lo ∨ v = e.hi then 1 else 0 :=
    (hm5_to_1 _ (Or.inl (by linarith [v.isLt]))).trans (hdeg1 v)
  have hG5 := nsDelete_graphInv eid lastEid e pos hG heid_some hpos_lt rfl hact_pos rfl
    hlast_some hlast_pos hmc5 hm1_o hm5_to_1 hact1 hpos1 hDeg hh0_in hh1_in hdeg_z5
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hdll_a5)
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hdll_f5)
  have hdel5 : z₅.regs nsDelta = Nat.sqrt (2 * z₅.regs nsMEpoch) + 1 :=
    hdl5_x.trans (hme5.symm ▸ hdel)
  -- Phase 2: unmatch if deleted edge was matched, settle endpoints, and shrink-rebuild if needed.
  obtain ⟨y, s', t_p, hp_ex, hs'h, hs'inv, hmod_p, hpot_p⟩ :=
    nsDeletePostCode_exec hSpace hVal heid_some hb5 hbr5 hdel5 (by omega) (by omega) hG5
      (fun u => (hm5_to_1 _ (Or.inl (by linarith [u.isLt]))).trans
        ((hm1_o _ (Or.inl (by linarith [u.isLt]))).trans (hM.mate_eq u)))
      ((congrArg (2 * ·) (hreg5 nsMatchCnt (by decide) (by decide))).trans hM.matchCnt_eq)
      ((hr51 nsArg1 (by decide)).trans ha1_1) ((hr51 nsArg2 (by decide)).trans ha2_1)
      (fun f hf => (hdeg_z5 f).trans_le ((Nat.sub_le ..).trans (hdl5_x.symm ▸ hdeg_free f hf)))
  have hpot_x5 : neimanSolomonPotential z₅ ≤ neimanSolomonPotential x + nsPotConst := by
    simp only [neimanSolomonPotential, hmc5, hme5]
    unfold nsPotConst
    split_ifs <;> omega
  have hdel5_bound : z₅.regs nsDelta ≤ 2 * Nat.sqrt (2 * s.edgeSet.card + 2) + 3 := by
    rw [hdel5]
    simpa [Nat.mul_add] using
      nsDelta_le_sqrt_bound (mEpoch := z₅.regs nsMEpoch) (mCard := s.edgeSet.card + 1) (by omega)
  have hall_ex : ExecWithin w nsDeleteEdgeCode x y (25 + (15 + (2 + (15 + (22 + (22 + t_p)))))) :=
    h1_ex.seq (h2_ex.seq (by
      simpa [appendCode] using
        execWithin_append h2'_ex (h3_ex.seq (h4_ex.seq (h5_ex.seq hp_ex)))))
  refine ⟨y, s', _, hall_ex, hs'h, hs'inv,
    esModifies_trans hmod1 (esModifies_trans hmod_15 hmod_p), ?_⟩
  unfold nsPotConst at hpot_x5
  dsimp only [neimanSolomonCharge]
  omega

/-! ### Unified Dispatcher, `StateTransitionImpl`, Native Result Recoding, and Headlines -/

private theorem nsDispatchCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (o : DynamicMatchingOp n mCap)
    (hinv : NSInv n mCap w base s x) (hval : (dynamicMatchingSpec n mCap).valid s o)
    (harg : neimanSolomonArgMatch o x.regs) : ∃ y s' a m, Exec w nsDispatchCode x y m ∧
    (dynamicMatchingSpec n mCap).step s o s' a ∧ neimanSolomonDecode o y.regs = some a ∧
    NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
    m + neimanSolomonPotential y ≤ neimanSolomonCharge s o + neimanSolomonPotential x := by
  have hcond (r : Fin rNS) : (Cond.eq r nsZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hinv.baseRegs.regs_zeroP]
  cases o with
  | matchingSize =>
    obtain ⟨ht1, ht0⟩ := harg
    obtain ⟨y, he, hm, hout, hinv_y, hpot⟩ := nsMatchingSizeCode_exec hinv
    refine ⟨y, s, (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2, 1 + 1 + 1,
      Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_pos ((hcond nsTag0).mpr ht0) he),
      ⟨rfl, rfl⟩, by
        simp only [neimanSolomonDecode]
        exact congrArg some hout,
      hinv_y, hm ▸ Modifies.refl _ _, by simp [neimanSolomonCharge, hpot]⟩
  | matchedMate u =>
    obtain ⟨ht1, ht0, h0⟩ := harg
    obtain ⟨y, he, hm, hdec, hinv_y, hpot⟩ := nsMatchedMateCode_exec u hinv h0
    refine ⟨y, s, s.mate u, 2 + 2 + 1,
      Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0) he),
      ⟨rfl, rfl⟩, hdec, hinv_y, hm ▸ Modifies.refl _ _, by simp [neimanSolomonCharge, hpot]⟩
  | insertEdge eid e =>
    obtain ⟨ht1, ht0, h0, h1, h2⟩ := harg
    obtain ⟨y, s', t, ⟨m, hm, he⟩, hs'h, hinv_y, hmod, hpot⟩ :=
      nsInsertEdgeCode_exec hSpace hVal eid e hinv hval h0 h1 h2
    refine ⟨y, s', (), m + 1 + 2,
      Exec.branch_neg (mt (hcond nsTag1).mp ht1) (Exec.branch_pos ((hcond nsTag0).mpr ht0) he),
      ⟨hs'h, rfl⟩, rfl, hinv_y, hmod, by omega⟩
  | deleteEdge eid =>
    obtain ⟨ht1, ht0, h0⟩ := harg
    obtain ⟨y, s', t, ⟨m, hm, he⟩, hs'h, hinv_y, hmod, hpot⟩ :=
      nsDeleteEdgeCode_exec hSpace hVal eid hinv hval h0
    refine ⟨y, s', (), m + 2 + 2,
      Exec.branch_neg (mt (hcond nsTag1).mp ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0) he),
      ⟨hs'h, rfl⟩, rfl, hinv_y, hmod, by omega⟩

/-- Uniform `SubroutineCode .exact rNS 2` bundle for Neiman-Solomon fully dynamic
`(3/2)`-approximate matching. -/
def neimanSolomonSubroutine : SubroutineCode .exact rNS 2 where
  allocSpan := nsAllocSpan
  initSetup := nsInitSetup
  code := nsDispatchCode
  frontierReg := nsFrontier
  baseReg := nsBase
  initParams := ![nsN, nsMCap]
  curReg := nsCur
  zeroReg := nsZ
  oneReg := nsO
  incCur := .exactBin .add nsCur nsCur nsO
  input := nsInputReg
  output := nsOut

/-- Frontier register of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_frontierReg :
    neimanSolomonSubroutine.frontierReg = ⟨3, by decide⟩ := by rfl

/-- Initialization parameter registers `![n, mCap]` of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_initParams :
    neimanSolomonSubroutine.initParams = ![⟨0, by decide⟩, ⟨1, by decide⟩] := by rfl

/-- Persistent base-address register of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_baseReg :
    neimanSolomonSubroutine.baseReg = ⟨2, by decide⟩ := by rfl

/-- Input/scratch register mask of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_input (i : Fin rNS) :
    neimanSolomonSubroutine.input i = decide (23 ≤ i.val) := by rfl

/-- Primary output register of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_output :
    neimanSolomonSubroutine.output = ⟨28, by decide⟩ := by rfl

/-- **Amortized Word-RAM certificate for dynamic `(3/2)`-approximate matching.** A variant after
Neiman and Solomon: the update charge is amortized, so this is not the worst-case update bound of
[NeimanSolomon2016] Theorem 3.2.

For any `n`, `mCap`, `base`, and word width `w` admitting the arena footprint
(`neimanSolomonSpace n mCap = 5 * n + 12 * mCap`) and value envelope, `neimanSolomonSubroutine`
realizes the relational `(3/2)`-approximate matching specification `dynamicMatchingSpec n mCap`
over `Basis.exact` (lifting to `Basis.standard` via `.toStandard`) with `0` initial potential,
`O(√(|E| + 1))` amortized WordRAM instruction charge per `insertEdge`/`deleteEdge` (strictly
independent of `n` in the sparse regime), and **worst-case `O(1)`** read-only queries (`≤ 10`
instructions for `matchedMate`, `≤ 8` instructions for `matchingSize`). -/
def neimanSolomonImpl {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32)) :
    WordRAM.StateTransitionImpl neimanSolomonSubroutine (dynamicMatchingSpec n mCap) w base
      ![n, mCap] (DynamicMatchingHandleState.empty n mCap) where
  space := neimanSolomonSpace n mCap
  spanTime := 18
  setupTime := 20
  initPotential := 0
  charge := neimanSolomonCharge
  rep := NSInv n mCap w base
  potential := neimanSolomonPotential
  encode := neimanSolomonEncode
  argMatch := neimanSolomonArgMatch
  decode := neimanSolomonDecode
  bounded := NSInv.bounded
  arguments_fit := fun o _ i _ => nsArguments_fit hVal o i
  encode_matches := nsEncode_matches
  rep_supported := fun hreg hmem hb' h => nsInv_supported hreg hmem hb' h
  potential_supported := fun hreg _ _ => neimanSolomonPotential_supported hreg
  clear_nodup := by decide
  params_not_clear := fun j => by fin_cases j <;> decide
  incCur_eval := nsIncCur_eval
  span_exec := fun _ => nsAllocSpan_exec hSpace
  setup_exec := nsInitSetup_exec hSpace hVal
  step_exec := nsDispatchCode_exec hSpace hVal

section NeimanSolomonInterface
variable {n mCap w base : ℕ}
  (hSpace : Fits w (base + neimanSolomonSpace n mCap))
  (hVal : Fits w (4 * n + 4 * mCap + 32))

/-- Space footprint of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_space :
    (neimanSolomonImpl hSpace hVal).space = neimanSolomonSpace n mCap := by rfl

/-- Span-allocation instruction bound (`18`) of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_spanTime :
    (neimanSolomonImpl hSpace hVal).spanTime = 18 := by rfl

/-- Setup instruction bound (`20`) of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_setupTime :
    (neimanSolomonImpl hSpace hVal).setupTime = 20 := by rfl

/-- Fresh-initialization instruction bound (`38`) of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_initTime :
    (neimanSolomonImpl hSpace hVal).initTime = 38 := by rfl

/-- Amortized per-operation charge of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_charge :
    (neimanSolomonImpl hSpace hVal).charge = neimanSolomonCharge := by rfl

/-- Initial potential (`0`) of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_initPotential :
    (neimanSolomonImpl hSpace hVal).initPotential = 0 := by rfl

/-- Standalone argument encoder of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_encode :
    (neimanSolomonImpl hSpace hVal).encode = neimanSolomonEncode := by rfl

/-- Inline argument-matching predicate of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_argMatch :
    (neimanSolomonImpl hSpace hVal).argMatch = neimanSolomonArgMatch := by rfl

/-- Output register decoder of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_decode :
    (neimanSolomonImpl hSpace hVal).decode = neimanSolomonDecode := by rfl

/-- Canonical native `ResultType` layout for `DynamicMatchingOp`. -/
@[expose] def neimanSolomonResultType {n mCap : ℕ} : DynamicMatchingOp n mCap → ResultType
  | .insertEdge _ _ | .deleteEdge _ => .unit
  | .matchedMate _ => .option (.fin n)
  | .matchingSize => .nat

private def nsNativeResultCode : Code .exact rNS := ram_exact[
  if nsTag1 = nsZeroP then [ if nsTag0 = nsZeroP then [ nsT0 ← nsZeroP ]
    else [ if nsOut = nsZeroP then [ nsT0 ← nsZeroP ]
      else [ nsT0 ← nsOut - nsOneP; nsOut ← nsOneP ] ] ] else [ nsT0 ← nsZeroP ] ]

private def nsNativeResultReady {n mCap : ℕ} : DynamicMatchingOp n mCap → Data rNS → Prop
  | .matchingSize, x => x.regs nsTag1 = 0 ∧ x.regs nsTag0 = 0
  | .matchedMate _, x => x.regs nsTag1 = 0 ∧ x.regs nsTag0 ≠ 0
  | .insertEdge _ _, x => x.regs nsTag1 ≠ 0 ∧ x.regs nsTag0 = 0
  | .deleteEdge _, x => x.regs nsTag1 ≠ 0 ∧ x.regs nsTag0 ≠ 0

private def nsResultRecodingExact :
    NativeResultRecoding (dynamicMatchingSpec n mCap).Result .exact rNS w
      (neimanSolomonImpl hSpace hVal).decode (neimanSolomonImpl hSpace hVal).rep
      (neimanSolomonImpl hSpace hVal).potential where
  code := nsNativeResultCode
  resultBank i := if i = 0 then nsOut else nsT0
  resultType := neimanSolomonResultType
  resultType_eq o := by cases o <;> rfl
  ready := nsNativeResultReady
  time := 7
  execute {s x} o a hrep hb hready hd := by
    have hzero := hrep.baseRegs.regs_zeroP
    have hone := hrep.baseRegs.regs_oneP
    have hcond (r : Fin rNS) : (Cond.eq r nsZeroP).Holds x ↔ x.regs r = 0 := by
      simp [Cond.Holds, hzero]
    have hpres_t0 (i : Fin rNS) (hi : nsInputReg i = false) : (x.set nsT0 0).regs i = x.regs i :=
      Data.set_regs_of_ne (fun h => by
        subst h
        simp [nsInputReg] at hi) _
    have hcopy0 : Exec w (.op (B := .exact) (.copy nsT0 nsZeroP)) x (x.set nsT0 0) 1 :=
      Exec.op (by simp [Op.eval_copy, hzero])
    cases o with
    | matchingSize =>
      obtain ⟨ht1, ht0⟩ := hready
      have he : Exec w nsNativeResultCode x (x.set nsT0 0) 3 :=
        Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_pos ((hcond nsTag0).mpr ht0) hcopy0)
      change some (x.regs nsOut) = some a at hd
      cases hd
      exact ⟨x.set nsT0 0, ⟨3, by omega, he⟩, by
          simp only [neimanSolomonResultType, ResultType.decode]
          rfl,
        nsInv_supported hpres_t0 (fun _ _ => rfl) (he.bounded hb) hrep,
        neimanSolomonPotential_supported hpres_t0, rfl⟩
    | insertEdge _ _ | deleteEdge _ =>
      have he : Exec w nsNativeResultCode x (x.set nsT0 0) 3 :=
        Exec.branch_neg (mt (hcond nsTag1).mp hready.1) hcopy0
      exact ⟨x.set nsT0 0, ⟨3, by omega, he⟩, by
          cases a
          rfl,
        nsInv_supported hpres_t0 (fun _ _ => rfl) (he.bounded hb) hrep,
        neimanSolomonPotential_supported hpres_t0, rfl⟩
    | matchedMate u =>
      obtain ⟨ht1, ht0⟩ := hready
      change (if x.regs nsOut = 0 then some none
        else if h : x.regs nsOut - 1 < n then some (some ⟨x.regs nsOut - 1, h⟩) else none) =
        some a at hd
      by_cases hout : x.regs nsOut = 0
      · have he : Exec w nsNativeResultCode x (x.set nsT0 0) 5 :=
          Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0)
            (Exec.branch_pos ((hcond nsOut).mpr hout) hcopy0))
        simp only [hout, ↓reduceIte] at hd
        cases hd
        exact ⟨x.set nsT0 0, ⟨5, by omega, he⟩, by
            have h0 : (x.set nsT0 0).regs nsOut = 0 := by
              rw [Data.set_regs_of_ne (by decide : nsOut ≠ nsT0), hout]
            simp only [neimanSolomonResultType, ResultType.decode, Function.comp_apply, ↓reduceIte,
              h0]
            rfl,
          nsInv_supported hpres_t0 (fun _ _ => rfl) (he.bounded hb) hrep,
          neimanSolomonPotential_supported hpres_t0, rfl⟩
      · simp only [hout, ↓reduceIte] at hd
        split_ifs at hd with hlt
        cases hd
        let y₂ := (x.set nsT0 (x.regs nsOut - 1)).set nsOut 1
        have he_sub : Exec w (ram_exact[ nsT0 ← nsOut - nsOneP; nsOut ← nsOneP ] : Code .exact rNS)
            x y₂ 2 := by
          apply WP.Exact.exec
          have hge : 1 ≤ x.regs nsOut := Nat.pos_of_ne_zero hout
          have hfit : Fits w (x.regs nsOut - 1) := (hb.left nsOut).of_le (Nat.sub_le _ _)
          wram_exec * [y₂]
          rfl
        have he : Exec w nsNativeResultCode x y₂ 7 :=
          Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0)
            (Exec.branch_neg (mt (hcond nsOut).mp hout) he_sub))
        have hpres : ∀ i : Fin rNS, nsInputReg i = false → y₂.regs i = x.regs i := fun i hi => by
          have h1 : i ≠ nsOut := fun h => by
            subst h
            simp [nsInputReg] at hi
          have h2 : i ≠ nsT0 := fun h => by
            subst h
            simp [nsInputReg] at hi
          simp [y₂, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]
        exact ⟨y₂, ⟨7, by omega, he⟩, by
            have hy0 : y₂.regs nsOut = 1 := Data.set_regs_self ..
            have hy1 : y₂.regs nsT0 = x.regs nsOut - 1 := by
              rw [Data.set_regs_of_ne (by decide : nsT0 ≠ nsOut), Data.set_regs_self]
            simp only [neimanSolomonResultType, ResultType.decode, Function.comp_apply,
              Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, hy0, hy1, hlt, ↓reduceDIte,
              Option.map_some]
            rfl,
          nsInv_supported hpres (fun _ _ => rfl) (he.bounded hb) hrep,
          neimanSolomonPotential_supported hpres, rfl⟩

/-- Paid 7-instruction canonical `NativeResultRecoding` for standalone `Basis.standard`
`neimanSolomonImpl` execution via `.toStandard.toAmortized` /
`.toStandard.run_client_demonic_amortized`. -/
def neimanSolomonResultRecoding :
    NativeResultRecoding (dynamicMatchingSpec n mCap).Result .standard rNS w
      (neimanSolomonImpl hSpace hVal).toStandard.decode
      (neimanSolomonImpl hSpace hVal).toStandard.rep
      (neimanSolomonImpl hSpace hVal).toStandard.potential :=
  (nsResultRecodingExact hSpace hVal).mapSimulates .exactStandard

/-- Instruction budget (`7`) of `neimanSolomonResultRecoding`. -/
@[simp] theorem neimanSolomonResultRecoding_time :
    (neimanSolomonResultRecoding hSpace hVal).time = 7 := by rfl

/-- `neimanSolomonSubroutine.toStandard.code` preserves the two opcode tag registers, discharging
the runtime readiness precondition of `neimanSolomonResultRecoding` for
`StateTransitionImpl.toAmortized` and `StateTransitionImpl.run_client_demonic_amortized`. -/
theorem neimanSolomonResultRecoding_ready {s x o y m}
    (_hr : (neimanSolomonImpl hSpace hVal).toStandard.rep s x)
    (_hv : (dynamicMatchingSpec n mCap).valid s o)
    (harg : (neimanSolomonImpl hSpace hVal).toStandard.argMatch o x.regs)
    (he : Exec w neimanSolomonSubroutine.toStandard.code x y m) :
    (neimanSolomonResultRecoding hSpace hVal).ready o y := by
  have ht1 : y.regs nsTag1 = x.regs nsTag1 := he.regs_eq (by decide)
  have ht0 : y.regs nsTag0 = x.regs nsTag0 := he.regs_eq (by decide)
  change neimanSolomonArgMatch o x.regs at harg
  change nsNativeResultReady o y
  cases o <;> simp only [neimanSolomonArgMatch, nsNativeResultReady, ht1, ht0] at harg ⊢
  all_goals tauto

end NeimanSolomonInterface

/-- **Amortized `O(√(|E| + 1))` updates.** Start from zeroed memory and the empty graph on `n`
vertices, and run any valid sequence `ops` of handle-addressed edge insertions, edge deletions and
queries. Initialization takes at most `38` instructions. The operations together take at most the
sum, over the transcript `tr`, of `neimanSolomonCharge s o + 1`, where `s` is the state just before
`o`. This is `800 * (Nat.sqrt (2 * |E| + 2) + 4) + 2401` for an update of a graph with `|E|` edges,
`11` for `matchedMate` and `9` for `matchingSize`; the `+ 1` is the final `halt`.

Every state of `tr` carries a matching with no augmenting path of length `1` or `3`, hence a
`(3/2)`-approximate one by `two_mul_opt_le_three_mul_card_of_no_len3_aug`.

The bound is on the total, not on each update: epoch rebuilds are paid for by the potential that
earlier operations left. This is an amortized variant after Neiman and Solomon, and not
[NeimanSolomon2016] Theorem 3.2, which bounds every update by `O(√(n + m))`. -/
theorem neimanSolomon_runsOps_amortized {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32))
    {d₀ : Data rNS} (hd₀ : d₀.Bounded w)
    (hbase : d₀.regs neimanSolomonSubroutine.frontierReg = base)
    (hparams : ∀ j, d₀.regs (neimanSolomonSubroutine.initParams j) = ![n, mCap] j)
    (hzero : ∀ a ∈ (Block.mk base (neimanSolomonSpace n mCap)).footprint, d₀.mem a = 0)
    (ops : List (DynamicMatchingOp n mCap))
    (hops : (dynamicMatchingSpec n mCap).ValidOpSeq
      (DynamicMatchingHandleState.empty n mCap) ops) :
    ∃ pc₀ x₀ t_init tr s_fin z t_ops,
      Runs w neimanSolomonSubroutine.initFreshProg ⟨0, d₀⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w neimanSolomonSubroutine.initFreshProg ⟨pc₀, x₀⟩ = .halt out) ∧
      (neimanSolomonImpl hSpace hVal).RunsOps (neimanSolomonImpl hSpace hVal).prepareRegs
        (DynamicMatchingHandleState.empty n mCap) x₀ ops tr s_fin z t_ops ∧
      tr.ops = ops ∧
      (dynamicMatchingSpec n mCap).ValidTranscript
        (DynamicMatchingHandleState.empty n mCap) tr s_fin ∧
      t_init ≤ 38 ∧
      t_ops ≤ (dynamicMatchingSpec n mCap).totalCostTranscript
        (fun s o => neimanSolomonCharge s o + 1) (DynamicMatchingHandleState.empty n mCap) tr := by
  obtain ⟨pc₀, x₀, t_init, tr, s_fin, z, t_ops, hinit, hhalt, _, hruns, htr, hvalid, _,
      ht_init, ht_ops⟩ :=
    (neimanSolomonImpl hSpace hVal).run_ops_exact_fresh hd₀ hbase hparams hzero ops hops
  exact ⟨pc₀, x₀, t_init, tr, s_fin, z, t_ops, hinit, hhalt, hruns, htr, hvalid, ht_init,
    (Nat.le_add_right _ _).trans ht_ops⟩

/-- **Headline 2A-Mate (Worst-Case `O(1)` Read-Only `matchedMate` Certificate):**
Every `matchedMate u` call on `neimanSolomonImpl` executes in **exact `5 ≤ 10` WordRAM
instructions** without modifying memory (`y.mem = x.mem`) or changing potential, preserving
`rep s y` and returning `s.mate u`. -/
theorem neimanSolomon_matchedMate_worstCase {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (u : Fin n)
    (hRep : (neimanSolomonImpl hSpace hVal).rep s x)
    (hArg : (neimanSolomonImpl hSpace hVal).argMatch (.matchedMate u) x.regs) :
    ∃ y k, Exec w neimanSolomonSubroutine.code x y k ∧ k ≤ 10 ∧ y.mem = x.mem ∧
      (neimanSolomonImpl hSpace hVal).rep s y ∧
      (neimanSolomonImpl hSpace hVal).potential y = (neimanSolomonImpl hSpace hVal).potential x ∧
      (neimanSolomonImpl hSpace hVal).decode (.matchedMate u) y.regs = some (s.mate u) := by
  change NSInv n mCap w base s x at hRep
  change neimanSolomonArgMatch (mCap := mCap) (.matchedMate u) x.regs at hArg
  have hcond (r : Fin rNS) : (Cond.eq r nsZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hRep.baseRegs.regs_zeroP]
  obtain ⟨ht1, ht0, h0⟩ := hArg
  obtain ⟨y, he, hm, hdec, hinv_y, hpot⟩ := nsMatchedMateCode_exec u hRep h0
  exact ⟨y, 5,
    Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0) he),
    by omega, hm, hinv_y, hpot, hdec⟩

/-- **Headline 2A-Size (Worst-Case `O(1)` Read-Only `matchingSize` Certificate):**
Every `matchingSize` call on `neimanSolomonImpl` executes in **exact `3 ≤ 8` WordRAM
instructions** without modifying memory (`y.mem = x.mem`) or changing potential, preserving
`rep s y` and returning `M.card`. -/
theorem neimanSolomon_matchingSize_worstCase {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS}
    (hRep : (neimanSolomonImpl hSpace hVal).rep s x)
    (hArg : (neimanSolomonImpl hSpace hVal).argMatch .matchingSize x.regs) :
    ∃ y k, Exec w neimanSolomonSubroutine.code x y k ∧ k ≤ 8 ∧ y.mem = x.mem ∧
      (neimanSolomonImpl hSpace hVal).rep s y ∧
      (neimanSolomonImpl hSpace hVal).potential y = (neimanSolomonImpl hSpace hVal).potential x ∧
      (neimanSolomonImpl hSpace hVal).decode .matchingSize y.regs =
        some ((Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2) := by
  change NSInv n mCap w base s x at hRep
  change neimanSolomonArgMatch (n := n) (mCap := mCap) .matchingSize x.regs at hArg
  have hcond (r : Fin rNS) : (Cond.eq r nsZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hRep.baseRegs.regs_zeroP]
  obtain ⟨ht1, ht0⟩ := hArg
  obtain ⟨y, he, hm, hout, hinv_y, hpot⟩ := nsMatchingSizeCode_exec hRep
  exact ⟨y, 3,
    Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_pos ((hcond nsTag0).mpr ht0) he),
    by omega, hm, hinv_y, hpot, by
      change neimanSolomonDecode (mCap := mCap) .matchingSize y.regs = _
      simp [neimanSolomonDecode, hout]⟩

/-! ### Short-Augmenting-Path `(3/2)`-Approximation Theorem -/

private def bergeEdgeCharge {n : ℕ} (s : DynamicMatchingState n) (e : UndirectedEdge n)
    (u : Fin n) : ℕ :=
  if e.lo = u ∨ e.hi = u then
    if (s.mate e.lo).isSome ∧ (s.mate e.hi).isSome then 1 else 2
  else 0

private def bergeCharge {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n)) (u : Fin n) : ℕ :=
  ∑ e ∈ M_opt, bergeEdgeCharge s e u

private theorem bergeCharge_sum_matched {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n)) (hSub : M_opt ⊆ s.edgeSet) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin n => (s.mate u).isSome), bergeCharge s M_opt u =
      2 * M_opt.card := by
  let matched : Finset (Fin n) := Finset.univ.filter fun u : Fin n => (s.mate u).isSome
  simp only [bergeCharge]
  rw [Finset.sum_comm]
  have heach : ∀ e ∈ M_opt, ∑ u ∈ matched, bergeEdgeCharge s e u = 2 := fun e he => by
    calc ∑ w ∈ matched, bergeEdgeCharge s e w
        = ∑ w : Fin n, if w ∈ matched then bergeEdgeCharge s e w else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ w ∈ ({e.lo, e.hi} : Finset (Fin n)), if w ∈ matched then bergeEdgeCharge s e w else 0 :=
          (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            simp [bergeEdgeCharge, Ne.symm hw.left, Ne.symm hw.right]).symm
      _ = 2 := by
          rw [Finset.sum_pair (ne_of_lt e.lt)]
          have h1 := s.no_len1_aug e (hSub he)
          by_cases hlo : (s.mate e.lo).isSome <;> by_cases hhi : (s.mate e.hi).isSome <;>
            simp [matched, bergeEdgeCharge, hlo, hhi] at h1 ⊢
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  omega

private theorem bergeCharge_le_two {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n))
    (hDisj : ∀ e₁ ∈ M_opt, ∀ e₂ ∈ M_opt, e₁ ≠ e₂ →
      e₁.lo ≠ e₂.lo ∧ e₁.lo ≠ e₂.hi ∧ e₁.hi ≠ e₂.lo ∧ e₁.hi ≠ e₂.hi)
    {u : Fin n} (hum : (s.mate u).isSome) :
    bergeCharge s M_opt u ≤ 2 ∧
      (bergeCharge s M_opt u = 2 → ∃ e ∈ M_opt, ∃ f : Fin n, (s.mate f).isNone ∧
        ((e.lo = u ∧ e.hi = f) ∨ (e.hi = u ∧ e.lo = f))) := by
  let S := M_opt.filter fun e => e.lo = u ∨ e.hi = u
  have hch_eq : bergeCharge s M_opt u = ∑ e ∈ S, bergeEdgeCharge s e u := by
    simp only [bergeCharge, S, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by
      by_cases h : e.lo = u ∨ e.hi = u <;> simp [bergeEdgeCharge, h]
  have hcard_le : S.card ≤ 1 := Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => by
    by_contra hne
    simp only [S, Finset.mem_filter] at h1 h2
    have := hDisj e₁ h1.left e₂ h2.left hne
    rcases h1.right with h1' | h1' <;> rcases h2.right with h2' | h2' <;> simp_all
  rcases Finset.eq_empty_or_nonempty S with hSem | ⟨e₀, he₀⟩
  · rw [hch_eq, hSem, Finset.sum_empty]
    exact ⟨by omega, by omega⟩
  · rw [hch_eq, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨he₀, fun e he => Finset.card_le_one.mp hcard_le e he e₀ he₀⟩, Finset.sum_singleton]
    simp only [S, Finset.mem_filter] at he₀
    refine ⟨by
        simp only [bergeEdgeCharge, he₀.right, ↓reduceIte]
        split_ifs <;> omega,
      fun h2 => ?_⟩
    simp only [bergeEdgeCharge, he₀.right, ↓reduceIte] at h2
    have hnot : ¬((s.mate e₀.lo).isSome ∧ (s.mate e₀.hi).isSome) := fun h => by simp [h] at h2
    rcases he₀.right with hl | hr
    · exact ⟨e₀, he₀.left, e₀.hi, by cases h : s.mate e₀.hi <;> simp_all, Or.inl ⟨hl, rfl⟩⟩
    · exact ⟨e₀, he₀.left, e₀.lo, by cases h : s.mate e₀.lo <;> simp_all, Or.inr ⟨hr, rfl⟩⟩

private theorem bergeCharge_pair_le_three {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n)) (hSub : M_opt ⊆ s.edgeSet)
    (hDisj : ∀ e₁ ∈ M_opt, ∀ e₂ ∈ M_opt, e₁ ≠ e₂ →
      e₁.lo ≠ e₂.lo ∧ e₁.lo ≠ e₂.hi ∧ e₁.hi ≠ e₂.lo ∧ e₁.hi ≠ e₂.hi)
    {u v : Fin n} (huv : s.mate u = some v) :
    bergeCharge s M_opt u + bergeCharge s M_opt v ≤ 3 := by
  have hvu := s.mate_symm u v huv
  have hu := bergeCharge_le_two s M_opt hDisj (u := u) (by simp [huv])
  have hv := bergeCharge_le_two s M_opt hDisj (u := v) (by simp [hvu])
  by_contra hgt
  obtain ⟨e₁, he₁, fu, hfu, hinc1⟩ := hu.right (by omega)
  obtain ⟨e₂, he₂, fv, hfv, hinc2⟩ := hv.right (by omega)
  have hne_e : e₁ ≠ e₂ := fun heq => by
    subst heq
    rcases hinc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    all_goals exact s.mate_irrefl v (by simp_all)
  have hne_f : fu ≠ fv := fun heq => by
    have := hDisj e₁ he₁ e₂ he₂ hne_e
    rcases hinc1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases hinc2 with ⟨_, h4⟩ | ⟨_, h4⟩ <;> simp_all
  have hmkEdge : ∀ (e : UndirectedEdge n) (a f : Fin n),
      e ∈ M_opt → ((e.lo = a ∧ e.hi = f) ∨ (e.hi = a ∧ e.lo = f)) →
      ∃ hlt : min f a < max f a, ⟨min f a, max f a, hlt⟩ ∈ s.edgeSet := fun e a f he hinc => by
    rcases e with ⟨lo, hi, h⟩
    rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [min_eq_right h.le, max_eq_left h.le, h], ?_⟩
      simpa [min_eq_right h.le, max_eq_left h.le] using hSub he
    · refine ⟨by simp [min_eq_left h.le, max_eq_right h.le, h], ?_⟩
      simpa [min_eq_left h.le, max_eq_right h.le] using hSub he
  obtain ⟨hmin1, hm1⟩ := hmkEdge e₁ u fu he₁ hinc1
  obtain ⟨hmin2, hm2⟩ := hmkEdge e₂ v fv he₂ hinc2
  exact s.no_len3_aug u v huv fu fv hne_f hfu hfv hmin1 hm1 hmin2 hm2

private def DynamicMatchingState.fMate {n : ℕ} (s : DynamicMatchingState n) (u : Fin n) : Fin n :=
  (s.mate u).getD u

private theorem DynamicMatchingState.fMate_invol {n : ℕ} (s : DynamicMatchingState n)
    {u : Fin n} (hu : u ∈ Finset.univ.filter fun u : Fin n => (s.mate u).isSome) :
    s.fMate u ∈ (Finset.univ.filter fun u : Fin n => (s.mate u).isSome) ∧
      s.fMate (s.fMate u) = u := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  cases h : s.mate u with
  | none => simp [h] at hu
  | some v =>
    have hvu := s.mate_symm u v h
    simp [DynamicMatchingState.fMate, h, hvu]

private theorem DynamicMatchingState.card_matched_even {n : ℕ} (s : DynamicMatchingState n) :
    2 * ((Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2) =
      (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card := by
  let matched : Finset (Fin n) := Finset.univ.filter fun u : Fin n => (s.mate u).isSome
  have hne : ∀ u ∈ matched, s.fMate u ≠ u := fun u hu => by
    simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    cases h : s.mate u with
    | none => simp [h] at hu
    | some v =>
      intro he
      have hvu : v = u := by simpa [DynamicMatchingState.fMate, h] using he
      exact s.mate_irrefl u (hvu ▸ h)
  have hsum := Finset.card_filter_add_card_filter_not (s := matched) (p := fun u => u < s.fMate u)
  have hcard_eq : (matched.filter fun u => u < s.fMate u).card =
      (matched.filter fun u => ¬u < s.fMate u).card :=
    Finset.card_bij (fun u _ => s.fMate u)
      (fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨(s.fMate_invol hu.left).left,
          (s.fMate_invol hu.left).right.symm ▸ not_lt_of_gt hu.right⟩)
      (fun u hu v hv h => by
        simp only [Finset.mem_filter] at hu hv
        rw [← (s.fMate_invol hu.left).right, h, (s.fMate_invol hv.left).right])
      (fun v hv => by
        simp only [Finset.mem_filter] at hv ⊢
        have hvne := hne v hv.left
        exact ⟨s.fMate v, ⟨(s.fMate_invol hv.left).left, by
            rw [(s.fMate_invol hv.left).right]
            exact lt_of_le_of_ne (not_lt.mp hv.right) hvne⟩,
          (s.fMate_invol hv.left).right⟩)
  change 2 * (matched.card / 2) = matched.card
  omega

/-- **Short-Augmenting-Path `(3/2)`-Approximation Theorem:**
Any matching `M` satisfying `no_len1_aug` and `no_len3_aug` satisfies
`2 * M_opt.card ≤ 3 * matchCard s` against every valid matching `M_opt ⊆ s.edgeSet`
([NeimanSolomon2016] §2, citing [HopcroftKarp1973]). -/
theorem two_mul_opt_le_three_mul_card_of_no_len3_aug {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n)) (hSub : M_opt ⊆ s.edgeSet)
    (hDisj : ∀ e₁ ∈ M_opt, ∀ e₂ ∈ M_opt, e₁ ≠ e₂ →
      e₁.lo ≠ e₂.lo ∧ e₁.lo ≠ e₂.hi ∧ e₁.hi ≠ e₂.lo ∧ e₁.hi ≠ e₂.hi) :
    2 * M_opt.card ≤
      3 * ((Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2) := by
  let matched : Finset (Fin n) := Finset.univ.filter fun u : Fin n => (s.mate u).isSome
  have hsum_ch : ∑ u ∈ matched, bergeCharge s M_opt u = 2 * M_opt.card :=
    bergeCharge_sum_matched s M_opt hSub
  have hsum_mate : ∑ u ∈ matched, bergeCharge s M_opt (s.fMate u) =
      ∑ u ∈ matched, bergeCharge s M_opt u :=
    Finset.sum_nbij s.fMate (fun u hu => (s.fMate_invol hu).left)
      (fun u hu v hv h => by
        rw [← (s.fMate_invol hu).right, h, (s.fMate_invol hv).right])
      (fun u hu => ⟨s.fMate u, (s.fMate_invol hu).left, (s.fMate_invol hu).right⟩) (fun _ _ => rfl)
  have hbound : 2 * (∑ u ∈ matched, bergeCharge s M_opt u) ≤ 3 * matched.card := by
    calc 2 * (∑ u ∈ matched, bergeCharge s M_opt u)
        = (∑ u ∈ matched, bergeCharge s M_opt u) +
          (∑ u ∈ matched, bergeCharge s M_opt (s.fMate u)) := by
            rw [hsum_mate]
            omega
      _ = ∑ u ∈ matched, (bergeCharge s M_opt u + bergeCharge s M_opt (s.fMate u)) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ _u ∈ matched, 3 := Finset.sum_le_sum fun u hu => by
          simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          cases h : s.mate u with
          | none => simp [h] at hu
          | some v =>
            simpa [DynamicMatchingState.fMate, h] using
              bergeCharge_pair_le_three s M_opt hSub hDisj h
      _ = 3 * matched.card := by
          rw [Finset.sum_const, smul_eq_mul]
          omega
  have heven : 2 * (matched.card / 2) = matched.card := s.card_matched_even
  change 2 * M_opt.card ≤ 3 * (matched.card / 2)
  omega

end Cslib.DataStructure.DynamicGraph
