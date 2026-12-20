/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.SurrogateAndRebuild
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.WramOmega

/-!
# Neiman–Solomon Dynamic Matching: Shared Edge DLL Pair Update and Edge Insertion

This module proves Word-RAM execution correctness for shared half-edge DLL push/pop pairs
(`nsEdgeDllPair_exec`), active-edge cardinality (`nsEdgeSet_card_eq_mCur`), and the complete
`insertEdge` routine (`nsInsertEdgeCode_exec`), which inserts a new undirected edge into the
swap-array, adjacency and free-neighbor DLLs, grows the epoch threshold when `2 * mEpoch < mCur`,
and repairs the matching via `nsInsertPostCode`.

## Main results

* `Cslib.DataStructure.DynamicGraph.nsEdgeSet_card_eq_mCur`: equality between register `nsMCur`
  and `s.edgeSet.card` under `NSGraphInv`.
* `Cslib.DataStructure.DynamicGraph.nsDegOf_update_pair`: pointwise characterization of updating
  two endpoint degrees.
* `Cslib.DataStructure.DynamicGraph.nsEdgeDllPair_exec`: unified adjacency + free-neighbor DLL
  update for both edge insertion (`isPush = true`) and deletion (`isPush = false`).
* `Cslib.DataStructure.DynamicGraph.nsInsertEdgeCode_exec`: complete amortized execution bound for
  `nsInsertEdgeCode` preserving `NSInv`.

## Implementation notes

* `nsEdgeDllPair_exec` parameterizes over `isPush : Bool` so `insertEdge` and `deleteEdge` reuse
  the same four-DLL framing proof (two adjacency list updates and two conditional free-list
  updates).
* `nsInsertPostCode_exec` factors the single-free-endpoint case into `nsInsertPost_oneFree_exec`
  and the two-free-endpoint direct-match case into `nsInsertPost_bothFree_exec`, projecting named
  fields of `structure NSActiveInv`.
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ### Active-Edge Cardinality and Post-Insertion Matching Repair -/

theorem nsEdgeSet_card_eq_mCur {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base s.handles vfree x) : x.regs nsMCur = s.edgeSet.card := by
  rw [hG.mCur_eq]
  refine Finset.card_bij (fun eid h => (s.handles eid).get (by simpa using h))
    (fun eid h => (s.mem_edgeSet_iff _).mpr ⟨eid, by simp⟩)
    (fun e₁ h₁ e₂ h₂ heq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h₁
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h₂
      simp only [ha, hb, Option.get_some] at heq
      exact s.handles_inj e₁ e₂ a ha (heq ▸ hb))
    (fun e he => by
      obtain ⟨eid, heid⟩ := (s.mem_edgeSet_iff e).mp he
      exact ⟨eid, by simp [heid], by simp [heid]⟩)

private theorem nsInsert_no_len1_ext {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} {a b : Fin n} (hab : a ≠ b)
    (ha : (s.mate a).isNone = true) (hb : (s.mate b).isNone = true)
    (hal : a ≠ e.lo) (hah : a ≠ e.hi) :
    ¬∃ i, Function.update s.handles eid (some e) i = some (UndirectedEdge.mkUnordered a b hab) := by
  rintro ⟨i, hi⟩
  by_cases hie : i = eid
  · subst hie
    simp only [Function.update_self, Option.some.injEq, UndirectedEdge.mkUnordered] at hi
    split_ifs at hi <;> cases hi <;> simp_all
  · simp only [Function.update_of_ne hie] at hi
    have hne_s := s.no_len1_aug _ ((s.mem_edgeSet_iff _).mpr ⟨i, hi⟩)
    simp only [Option.isNone_iff_eq_none] at ha hb
    simp only [UndirectedEdge.mkUnordered] at hne_s
    split_ifs at hne_s <;> simp [ha, hb] at hne_s

private theorem nsInsert_old_mem {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} (f w : Fin n) (hfl : f ≠ e.lo) (hfh : f ≠ e.hi)
    (h : min f w < max f w)
    (hi : ∃ i, Function.update s.handles eid (some e) i = some ⟨min f w, max f w, h⟩) :
    ⟨min f w, max f w, h⟩ ∈ s.edgeSet := by
  obtain ⟨i, hi⟩ := hi
  by_cases hie : i = eid
  · subst hie
    simp only [Function.update_self, Option.some.injEq] at hi
    have hne1 : f ≠ w := fun he => by
      subst he
      simp at h
    rw [← UndirectedEdge.mkUnordered_eq_minmax hne1 h] at hi
    simp only [UndirectedEdge.mkUnordered] at hi
    split_ifs at hi <;> cases hi <;> simp_all
  · simp only [Function.update_of_ne hie] at hi
    exact (s.mem_edgeSet_iff _).mpr ⟨i, hi⟩

private theorem nsInsertPost_oneFree_exec {n mCap w base : ℕ} {T : ℕ → ℕ → Prop}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n}
    {z₆ z₇ : Data rNS} {u₀ v₀ : Fin n} (huv : u₀ ≠ v₀) (hbr6 : NSBaseRegs n mCap base z₆)
    (hdel6 : z₆.regs nsDelta = Nat.sqrt (2 * z₆.regs nsMEpoch) + 1)
    (hle1_6 : z₆.regs nsMCur ≤ 2 * z₆.regs nsMEpoch)
    (hle2_6 : z₆.regs nsMEpoch ≤ 2 * z₆.regs nsMCur)
    (hG6 : NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (fun u => (s.mate u).isNone) z₆)
    (hM6 : NSMateInv n mCap base (Function.update s.handles eid (some e)) s.mate z₆)
    (hdeg_other : ∀ f, s.mate f = none → f ≠ e.lo → f ≠ e.hi →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta)
    (hdeg_end : ∀ f, s.mate f = none → (f = e.lo ∨ f = e.hi) →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta + 1)
    (hu_vf : (s.mate u₀).isNone = true) (hv_vf : (s.mate v₀).isNone = false)
    (he_eq : UndirectedEdge.mkUnordered u₀ v₀ huv = e)
    (hb7 : z₇.Bounded w) (hm7 : z₇.mem = z₆.mem)
    (hr7 : ∀ i : Fin rNS, i.val ≤ 27 → z₇.regs i = z₆.regs i) (ht0_7 : z₇.regs nsT0 = u₀.val)
    (hT : ∀ t₁ t₂, t₁ + t₂ ≤ 220 * z₆.regs nsDelta + 194 → T t₁ t₂) :
    WP w (nsMarkNotFreeCode nsT0) z₇ fun z₈ t₁ => WP w nsSettleCode z₈ fun y t₂ =>
      Data.Bounded w y → ∃ s' : DynamicMatchingHandleState n mCap,
        s'.handles = Function.update s.handles eid (some e) ∧
        NSInv n mCap w base s' y ∧
        Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₆.mem y.mem ∧
        T t₁ t₂ ∧ neimanSolomonPotential y ≤ neimanSolomonPotential z₆ := by
  let handles' := Function.update s.handles eid (some e)
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  have hmc_le : z₆.regs nsMCur ≤ mCap := nsGraphInv_mCur_le hG6
  have hu_m : s.mate u₀ = none := Option.isNone_iff_eq_none.mp hu_vf
  obtain ⟨z₈, h8_ex, hb8, hr8, hr8t, hm8, hG8⟩ :=
    nsFreeToggle_of_eq false nsT0 (Or.inl rfl) hSpace hVal (u := u₀) hbr6 hG6 hu_vf hb7 hr7 hm7
      ht0_7
  let vf8 := Function.update vf0 u₀ false
  have hvf8_sub : ∀ f, vf8 f = true → vf0 f = true ∧ f ≠ e.lo ∧ f ≠ e.hi := fun f hf => by
    obtain ⟨hf', hfu⟩ := nsUpdate_false_true hf
    have hfv : f ≠ v₀ := fun h => by simp [vf0, h, hv_vf] at hf'
    refine ⟨hf', ?_, ?_⟩
    all_goals
      intro h
      rw [← he_eq] at h
      simp only [UndirectedEdge.mkUnordered] at h
      split_ifs at h <;> simp_all
  have hA8 : NSActiveInv n mCap w base handles' s.mate vf8 (insert u₀ ∅) z₈ :=
    nsActiveInv_mk hb8 hbr6 hdel6 hle1_6 (fun i hi => hr8 i (by omega)) hG8
      (nsMateInv_of_mem (hr8 nsMatchCnt (by decide))
        (fun a _ h2 => hm8 a (Or.inl (by omega))) hM6)
      (fun v => by
        by_cases hv : v = u₀
        · subst hv
          simp [vf8]
        · simp [vf8, vf0, hv, Option.isNone_iff_eq_none])
      (fun p hp => (Finset.mem_singleton.mp hp).symm ▸ hu_m)
      (fun a b hab ha hb =>
        let ⟨ha0, hal, hah⟩ := hvf8_sub a ha
        nsInsert_no_len1_ext hab ha0 (hvf8_sub b hb).left hal hah)
      (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 =>
        let ⟨hf1, h1l, h1h⟩ := hvf8_sub fu hfu
        let ⟨hf2, h2l, h2h⟩ := hvf8_sub fv hfv
        s.no_len3_aug a b hab fu fv hne hf1 hf2 h1 (nsInsert_old_mem fu a h1l h1h h1 hm1)
          h2 (nsInsert_old_mem fv b h2l h2h h2 hm2))
  have hfd8 : ∀ f, vf8 f = true → nsDegOf n base z₈ f ≤ 2 * z₈.regs nsDelta := fun f hf => by
    obtain ⟨hf0, hne_l, hne_h⟩ := hvf8_sub f hf
    change z₈.mem (base + n + f.val) ≤ _
    rw [hm8 _ (Or.inl (by linarith [f.isLt])), hr8 nsDelta (by decide)]
    exact hdeg_other f (Option.isNone_iff_eq_none.mp hf0) hne_l hne_h
  obtain ⟨y, mate', vfree', restP', hsub, h9_ex, hAy, hFr9, hvf9, _⟩ :=
    nsSettleCode_exec hSpace hVal (degB := 2 * z₈.regs nsDelta) hA8 (by simp)
      ((hr8t nsT0 (Or.inl rfl)).trans ht0_7)
      (by
        rw [hr8 nsMEpoch (by decide)]
        omega)
      hfd8 (fun p hp => absurd hp (Finset.notMem_empty p))
  obtain rfl : restP' = ∅ := Finset.subset_empty.mp hsub
  have hmc_y : y.regs nsMCur = z₆.regs nsMCur := hFr9.mCur_eq.trans (hr8 nsMCur (by decide))
  have hme_y : y.regs nsMEpoch = z₆.regs nsMEpoch := hFr9.mEpoch_eq.trans (hr8 nsMEpoch (by decide))
  have hdeg_u6 : nsDegOf n base z₆ u₀ ≤ 2 * z₆.regs nsDelta + 1 :=
    hdeg_end u₀ hu_m (by
      rw [← he_eq]
      simp only [UndirectedEdge.mkUnordered]
      split_ifs <;> simp)
  obtain ⟨s', hs'_h, _, hs'_inv⟩ := nsActiveInv_to_state hAy (hmc_y.symm ▸ hme_y.symm ▸ hle2_6)
    (fun f hf => (hvf9 f ((hAy.vfree_iff f).mpr ⟨hf, by simp⟩)).elim
      (fun h8 => by
        rw [hFr9.deg_eq f, hFr9.delta_eq]
        exact hfd8 f h8) id)
  have h8d : z₈.regs nsDelta = z₆.regs nsDelta := hr8 nsDelta (by decide)
  exact WP.of_execWithin h8_ex (WP.of_execWithin h9_ex fun _ =>
    ⟨s', hs'_h, hs'_inv, esModifies_trans (nsMod_free hm8) hFr9.mod,
      hT _ _ (by omega), by simp [neimanSolomonPotential, hmc_y, hme_y]⟩)

private theorem nsInsertPost_bothFree_activeInv {n mCap w base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n}
    {z₆ y : Data rNS} (hby : y.Bounded w) (hbr6 : NSBaseRegs n mCap base z₆)
    (hdel6 : z₆.regs nsDelta = Nat.sqrt (2 * z₆.regs nsMEpoch) + 1)
    (hle1_6 : z₆.regs nsMCur ≤ 2 * z₆.regs nsMEpoch)
    (hreg_y : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = z₆.regs i)
    (hvlo : (s.mate e.lo).isNone = true) (hvhi : (s.mate e.hi).isNone = true)
    (hGy : NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (Function.update (Function.update (fun u => (s.mate u).isNone) e.lo false) e.hi false) y)
    (hMy : NSMateInv n mCap base (Function.update s.handles eid (some e))
      (Function.update (Function.update s.mate e.lo (some e.hi)) e.hi (some e.lo)) y) :
    NSActiveInv n mCap w base (Function.update s.handles eid (some e))
      (Function.update (Function.update s.mate e.lo (some e.hi)) e.hi (some e.lo))
      (Function.update (Function.update (fun u => (s.mate u).isNone) e.lo false) e.hi false)
      ∅ y := by
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  let vf' := Function.update (Function.update vf0 e.lo false) e.hi false
  have hvf_sub : ∀ f, vf' f = true → vf0 f = true ∧ f ≠ e.lo ∧ f ≠ e.hi := fun f hf =>
    let ⟨h1, hne_hi⟩ := nsUpdate_false_true hf
    let ⟨h2, hne_lo⟩ := nsUpdate_false_true h1
    ⟨h2, hne_lo, hne_hi⟩
  exact nsActiveInv_mk hby hbr6 hdel6 hle1_6 hreg_y hGy hMy
    (fun v => by
      by_cases h1 : v = e.hi <;> by_cases h2 : v = e.lo <;> subst_vars
      all_goals simp [Option.isNone_iff_eq_none, *])
    (fun _ h => nomatch h)
    (fun a b hab ha hb =>
      let ⟨ha0, hal, hah⟩ := hvf_sub a ha
      nsInsert_no_len1_ext hab ha0 (hvf_sub b hb).left hal hah)
    (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 => by
      obtain ⟨hf1, hf1l, hf1h⟩ := hvf_sub fu hfu
      obtain ⟨hf2, hf2l, hf2h⟩ := hvf_sub fv hfv
      by_cases ha : a = e.hi ∨ a = e.lo
      · have hne1 : fu ≠ a := fun h => by
          subst h
          simp at h1
        exact nsInsert_no_len1_ext hne1 hf1 (ha.elim (· ▸ hvhi) (· ▸ hvlo)) hf1l hf1h
          ((UndirectedEdge.mkUnordered_eq_minmax hne1 h1).symm ▸ hm1)
      · push Not at ha
        simp only [Function.update_of_ne ha.left, Function.update_of_ne ha.right] at hab
        exact s.no_len3_aug a b hab fu fv hne hf1 hf2 h1
          (nsInsert_old_mem fu a hf1l hf1h h1 hm1) h2 (nsInsert_old_mem fv b hf2l hf2h h2 hm2))

private theorem nsInsertPost_bothFree_exec {n mCap w base : ℕ} {T : ℕ → ℕ → Prop}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n}
    {z₆ z₇ : Data rNS} (hbr6 : NSBaseRegs n mCap base z₆)
    (hdel6 : z₆.regs nsDelta = Nat.sqrt (2 * z₆.regs nsMEpoch) + 1)
    (hle1_6 : z₆.regs nsMCur ≤ 2 * z₆.regs nsMEpoch)
    (hle2_6 : z₆.regs nsMEpoch ≤ 2 * z₆.regs nsMCur)
    (hG6 : NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (fun u => (s.mate u).isNone) z₆)
    (hM6 : NSMateInv n mCap base (Function.update s.handles eid (some e)) s.mate z₆)
    (ha1_6 : z₆.regs nsArg1 = e.lo.val) (ha2_6 : z₆.regs nsArg2 = e.hi.val)
    (hdeg_other : ∀ f, s.mate f = none → f ≠ e.lo → f ≠ e.hi →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta)
    (hdeg_end : ∀ f, s.mate f = none → (f = e.lo ∨ f = e.hi) →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta + 1)
    (hvlo : (s.mate e.lo).isNone = true) (hvhi : (s.mate e.hi).isNone = true)
    (hb7 : z₇.Bounded w) (hm7 : z₇.mem = z₆.mem)
    (hr7 : ∀ i : Fin rNS, i.val ≤ 27 → z₇.regs i = z₆.regs i) (ht0_7 : z₇.regs nsT0 = e.lo.val)
    (hT : ∀ t₁ t₂, t₁ + t₂ ≤ 220 * z₆.regs nsDelta + 194 → T t₁ t₂) :
    WP w (nsMarkNotFreeCode nsT0) z₇ fun z₈ t₁ =>
      WP w (ram_exact[ nsT0 ← nsArg2; ⟪nsMarkNotFreeCode nsT0⟫;
          ⟪nsMatchPairCode nsArg1 nsArg2⟫ ]) z₈ fun y t₂ =>
        Data.Bounded w y → ∃ s' : DynamicMatchingHandleState n mCap,
          s'.handles = Function.update s.handles eid (some e) ∧
          NSInv n mCap w base s' y ∧
          Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₆.mem y.mem ∧
          T t₁ t₂ ∧ neimanSolomonPotential y ≤ neimanSolomonPotential z₆ := by
  let handles' := Function.update s.handles eid (some e)
  have hne_lh : e.lo ≠ e.hi := ne_of_lt e.lt
  have hlo_m : s.mate e.lo = none := Option.isNone_iff_eq_none.mp hvlo
  have hhi_m : s.mate e.hi = none := Option.isNone_iff_eq_none.mp hvhi
  have hhi_lt := e.hi.isLt
  obtain ⟨z₈, h8_ex, hb8, hr8, _, hm8, hG8⟩ :=
    nsFreeToggle_of_eq false nsT0 (Or.inl rfl) hSpace hVal (u := e.lo) hbr6 hG6 hvlo hb7 hr7 hm7
      ht0_7
  refine WP.of_execWithin (by simpa using h8_ex) ?_
  wram_exec [show z₈.regs nsArg2 = e.hi.val from (hr8 nsArg2 (by decide)).trans ha2_6]
  · refine WP.name fun z₈' hz₈' => ?_
    have hbz8' : z₈'.Bounded w := by
      subst hz₈'
      wram_bounded
      exact hVal.of_le (by omega)
    subst hz₈'
    obtain ⟨z₉, h9_ex, hb9, hr9, _, hm9, hG9⟩ :=
      nsFreeToggle_of_eq false nsT0 (Or.inl rfl) hSpace hVal (u := e.hi)
        (nsBaseRegs_of_eq hbr6 fun i hi => hr8 i (by omega)) hG8
        (by simp [hne_lh.symm, hhi_m]) hbz8'
        (fun i hi => Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsT0) _) rfl (by wram_simp)
    have hreg9 (i : Fin rNS) (hi : i.val ≤ 27) : z₉.regs i = z₆.regs i :=
      (hr9 i hi).trans (hr8 i hi)
    have hedge' : ∃ i, handles' i = some (UndirectedEdge.mkUnordered e.lo e.hi hne_lh) :=
      ⟨eid, by
        rcases e with ⟨lo, hi, hlt⟩
        simp [handles', UndirectedEdge.mkUnordered, hlt]⟩
    obtain ⟨y, h10_ex, hby, hry, _, hmy, hMy⟩ :=
      nsMatchPairCode_exec nsArg1 nsArg2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hSpace hVal hb9
        (nsBaseRegs_of_eq hbr6 fun i hi => hreg9 i (by omega))
        ((hreg9 nsArg1 (by decide)).trans ha1_6) ((hreg9 nsArg2 (by decide)).trans ha2_6)
        hne_lh hlo_m hhi_m hedge'
        (nsMateInv_of_mem (hreg9 nsMatchCnt (by decide))
          (fun a _ h2 => (hm9 a (Or.inl (by omega))).trans (hm8 a (Or.inl (by omega)))) hM6)
    refine WP.of_execWithin (by simpa using h9_ex) (WP.of_execWithin h10_ex fun _ => ?_)
    have hreg_y (i : Fin rNS) (hi : i.val ≤ 21) : y.regs i = z₆.regs i :=
      (hry i (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide))
        (nsReg_ne hi (by decide))).trans (hreg9 i (by omega))
    have hAy := nsInsertPost_bothFree_activeInv hby hbr6 hdel6 hle1_6 hreg_y hvlo hvhi
      (nsGraphInv_of_mem (hry nsMCur (by decide) (by decide) (by decide))
        (fun a h1 _ => hmy a (Or.inr h1)) hG9) hMy
    obtain ⟨s', hs'_h, _, hs'_inv⟩ := nsActiveInv_to_state hAy
      ((hreg_y nsMCur (by decide)).symm ▸ (hreg_y nsMEpoch (by decide)).symm ▸ hle2_6)
      (fun f hf => by
        obtain ⟨h1, hfh⟩ := nsUpdate_false_true ((hAy.vfree_iff f).mpr ⟨hf, by simp⟩)
        obtain ⟨hf0, hfl⟩ := nsUpdate_false_true h1
        change y.mem (base + n + f.val) ≤ _
        rw [hmy _ (Or.inr (by omega)), hm9 _ (Or.inl (by linarith [f.isLt])),
          hm8 _ (Or.inl (by linarith [f.isLt])), hreg_y nsDelta (by decide)]
        exact hdeg_other f (Option.isNone_iff_eq_none.mp hf0) hfl hfh)
    have hd_lo6 := hdeg_end e.lo hlo_m (Or.inl rfl)
    have hd_hi8 : nsDegOf n base z₈ e.hi ≤ 2 * z₆.regs nsDelta + 1 :=
      (hm8 _ (Or.inl (by omega))).trans_le (hdeg_end e.hi hhi_m (Or.inr rfl))
    exact ⟨s', hs'_h, hs'_inv,
      esModifies_trans (nsMod_free hm8)
        (esModifies_trans (nsMod_free hm9) (fun a ha => hmy a (by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          omega))),
      hT _ _ (by omega),
      by simp [neimanSolomonPotential, hreg_y nsMCur (by decide), hreg_y nsMEpoch (by decide)]⟩

private theorem nsInsertPost_z7_props {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) {z₆ z₇ : Data rNS} {e : UndirectedEdge n}
    {v : Fin n} {v2 v3 : ℕ} (hb6 : z₆.Bounded w) (hv2 : v2 ≤ 1) (hv3 : v3 ≤ 1)
    (hz₇ : z₇ = ((((z₆.set nsT6 (base + 4 * n + e.lo.val)).set nsT2 v2).set
      nsT6 (base + 4 * n + e.hi.val)).set nsT3 v3).set nsT0 v.val) :
    z₇.Bounded w ∧ z₇.mem = z₆.mem ∧ (∀ i : Fin rNS, i.val ≤ 27 → z₇.regs i = z₆.regs i) ∧
      z₇.regs nsT0 = v.val := by
  have ⟨hlo, hhi, hv⟩ : _ ∧ _ ∧ _ := ⟨e.lo.isLt, e.hi.isLt, v.isLt⟩
  subst hz₇
  refine ⟨?_, rfl,
    fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt], by wram_simp⟩
  wram_bounded
  all_goals wram_omega

private theorem nsInsertPostCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n} {z₆ : Data rNS}
    (hb6 : z₆.Bounded w) (hbr6 : NSBaseRegs n mCap base z₆)
    (hdel6 : z₆.regs nsDelta = Nat.sqrt (2 * z₆.regs nsMEpoch) + 1)
    (hle1_6 : z₆.regs nsMCur ≤ 2 * z₆.regs nsMEpoch)
    (hle2_6 : z₆.regs nsMEpoch ≤ 2 * z₆.regs nsMCur)
    (hG6 : NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (fun u => (s.mate u).isNone) z₆)
    (hM6 : NSMateInv n mCap base (Function.update s.handles eid (some e)) s.mate z₆)
    (ha1_6 : z₆.regs nsArg1 = e.lo.val) (ha2_6 : z₆.regs nsArg2 = e.hi.val)
    (hdeg_other : ∀ f, s.mate f = none → f ≠ e.lo → f ≠ e.hi →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta)
    (hdeg_end : ∀ f, s.mate f = none → (f = e.lo ∨ f = e.hi) →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta + 1) :
    ∃ y s' t, ExecWithin w nsInsertPostCode z₆ y t ∧
    s'.handles = Function.update s.handles eid (some e) ∧ NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₆.mem y.mem ∧
    t ≤ 220 * z₆.regs nsDelta + 210 ∧ neimanSolomonPotential y ≤ neimanSolomonPotential z₆ := by
  let handles' := Function.update s.handles eid (some e)
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  have ⟨hlo_lt, hhi_lt, hne_lh⟩ : _ ∧ _ ∧ _ := ⟨e.lo.isLt, e.hi.isLt, ne_of_lt e.lt⟩
  have hvf_lo6 : z₆.mem (base + 4 * n + e.lo.val) = if vf0 e.lo then 0 else 1 := hG6.vfree_eq e.lo
  have hvf_hi6 : z₆.mem (base + 4 * n + e.hi.val) = if vf0 e.hi then 0 else 1 := hG6.vfree_eq e.hi
  suffices hwp : WP w nsInsertPostCode z₆ fun y t =>
      ∃ s' : DynamicMatchingHandleState n mCap, s'.handles = handles' ∧ NSInv n mCap w base s' y ∧
        Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₆.mem y.mem ∧
        t ≤ 220 * z₆.regs nsDelta + 210 ∧
        neimanSolomonPotential y ≤ neimanSolomonPotential z₆ by
    obtain ⟨y, t, he, s', rest⟩ := hwp
    exact ⟨y, s', t, he, rest⟩
  refine WP.bounded hb6 ?_
  -- Four cases on whether `e.lo` and `e.hi` are free before insertion.
  cases hvlo : vf0 e.lo <;> cases hvhi : vf0 e.hi
  · simp only [hvlo, hvhi, Bool.false_eq_true, ↓reduceIte] at hvf_lo6 hvf_hi6
    wram_exec * [nsInsertPostCode, hvf_lo6, hvf_hi6]
    · intro hby
      have hreg_y (i : Fin rNS) (hi : i.val ≤ 22) :
          (((((z₆.set nsT6 (base + 4 * n + e.lo.val)).set nsT2 1).set nsT6
            (base + 4 * n + e.hi.val)).set nsT3 1).set nsT6 0).regs i = z₆.regs i := by
        simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      have hne_end (f : Fin n) (hf : vf0 f = true) : f ≠ e.lo ∧ f ≠ e.hi :=
        ⟨fun h => by simp [h, hvlo] at hf, fun h => by simp [h, hvhi] at hf⟩
      have hAy : NSActiveInv n mCap w base handles' s.mate vf0 ∅ _ :=
        nsActiveInv_mk hby hbr6 hdel6 hle1_6 (fun i hi => hreg_y i (by omega))
          (nsGraphInv_of_mem (hreg_y nsMCur (by decide)) (fun _ _ _ => rfl) hG6)
          (nsMateInv_of_mem (hreg_y nsMatchCnt (by decide)) (fun _ _ _ => rfl) hM6)
          (fun v => by simp [vf0, Option.isNone_iff_eq_none]) (fun _ h => nomatch h)
          (fun a b hab ha hb =>
            nsInsert_no_len1_ext hab ha hb (hne_end a ha).left (hne_end a ha).right)
          (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 =>
            s.no_len3_aug a b hab fu fv hne hfu hfv h1
              (nsInsert_old_mem fu a (hne_end fu hfu).left (hne_end fu hfu).right h1 hm1)
              h2 (nsInsert_old_mem fv b (hne_end fv hfv).left (hne_end fv hfv).right h2 hm2))
      obtain ⟨s', hs'_h, _, hs'_inv⟩ := nsActiveInv_to_state hAy
        ((hreg_y nsMCur (by decide)).symm ▸ (hreg_y nsMEpoch (by decide)).symm ▸ hle2_6)
        (fun f hf => by
          have hvf0 : vf0 f = true := by simp [vf0, hf]
          rw [hreg_y nsDelta (by decide)]
          exact hdeg_other f hf (hne_end f hvf0).left (hne_end f hvf0).right)
      exact ⟨s', hs'_h, hs'_inv, Modifies.refl _ _, by omega,
        (neimanSolomonPotential_supported fun i hi => hreg_y i (by
          simp [nsInputReg] at hi
          omega)).le⟩
  · simp only [hvlo, hvhi, Bool.false_eq_true, ↓reduceIte] at hvf_lo6 hvf_hi6
    wram_exec * [nsInsertPostCode, hvf_lo6, hvf_hi6]
    · refine WP.name fun z₇ hz₇ => ?_
      obtain ⟨hb7, hm7, hr7, ht0_7⟩ := nsInsertPost_z7_props hSpace hb6 (by omega) (by omega) hz₇
      refine nsInsertPost_oneFree_exec hSpace hVal hne_lh.symm hbr6 hdel6 hle1_6 hle2_6
        hG6 hM6 hdeg_other hdeg_end hvhi hvlo (by
          rcases e with ⟨lo, hi, hlt⟩
          simp only [UndirectedEdge.mkUnordered, not_lt.mpr hlt.le, ↓reduceDIte])
        hb7 hm7 hr7 ht0_7 fun _ _ h => by omega
  · simp only [hvlo, hvhi, Bool.false_eq_true, ↓reduceIte] at hvf_lo6 hvf_hi6
    wram_exec * [nsInsertPostCode, hvf_lo6, hvf_hi6]
    · refine WP.name fun z₇ hz₇ => ?_
      obtain ⟨hb7, hm7, hr7, ht0_7⟩ := nsInsertPost_z7_props hSpace hb6 (by omega) (by omega) hz₇
      refine nsInsertPost_oneFree_exec hSpace hVal hne_lh hbr6 hdel6 hle1_6 hle2_6 hG6
        hM6 hdeg_other hdeg_end hvlo hvhi (by
          rcases e with ⟨lo, hi, hlt⟩
          simp only [UndirectedEdge.mkUnordered, hlt, ↓reduceDIte])
        hb7 hm7 hr7 ht0_7 fun _ _ h => by omega
  · simp only [hvlo, hvhi, ↓reduceIte] at hvf_lo6 hvf_hi6
    wram_exec * [nsInsertPostCode, hvf_lo6, hvf_hi6]
    · refine WP.name fun z₇ hz₇ => ?_
      obtain ⟨hb7, hm7, hr7, ht0_7⟩ := nsInsertPost_z7_props hSpace hb6 (by omega) (by omega) hz₇
      refine nsInsertPost_bothFree_exec hSpace hVal hbr6 hdel6 hle1_6 hle2_6 hG6 hM6
        ha1_6 ha2_6 hdeg_other hdeg_end hvlo hvhi hb7 hm7 hr7 ht0_7 fun _ _ h => by omega

/-! ### Shared Edge DLL Pair Primitives and Full `insertEdge` Execution -/

theorem nsDegOf_update_pair {n base : ℕ} {x y : Data rNS} {e : UndirectedEdge n}
    {f : ℕ → ℕ}
    (hlo : y.mem (base + n + e.lo.val) = f (x.mem (base + n + e.lo.val)))
    (hhi : y.mem (base + n + e.hi.val) = f (x.mem (base + n + e.hi.val)))
    (hother : ∀ v : Fin n, v ≠ e.lo → v ≠ e.hi →
      y.mem (base + n + v.val) = x.mem (base + n + v.val)) :
    ∀ v : Fin n, nsDegOf n base y v =
      if v = e.lo ∨ v = e.hi then f (nsDegOf n base x v) else nsDegOf n base x v := fun v => by
  by_cases h1 : v = e.hi
  · subst h1
    simp only [or_true, ↓reduceIte, nsDegOf]
    exact hhi
  · by_cases h2 : v = e.lo
    · subst h2
      simp only [true_or, ↓reduceIte, nsDegOf]
      exact hlo
    · simp only [h1, h2, or_self, ↓reduceIte, nsDegOf]
      exact hother v h2 h1

private theorem nsKeepT01_ne (i : Fin rNS) (hi : i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1) (r : Fin rNS)
    (hr : 37 ≤ r.val) : i ≠ r := fun e => by
  subst e
  rcases hi with h | rfl | rfl
  · omega
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)

private theorem nsInsertPreCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {x : Data rNS} (eid : Fin mCap) (e : UndirectedEdge n)
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (ha0 : x.regs nsArg0 = eid.val) (ha1 : x.regs nsArg1 = e.lo.val)
    (ha2 : x.regs nsArg2 = e.hi.val) (hmc_lt : x.regs nsMCur < mCap)
    (hlo_d : x.mem (base + n + e.lo.val) ≤ 2 * mCap)
    (hhi_d : x.mem (base + n + e.hi.val) ≤ 2 * mCap) :
    ∃ z₁, ExecWithin w nsInsertPreCode x z₁ 21 ∧ z₁.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMCur → z₁.regs i = x.regs i) ∧
    z₁.regs nsMCur = x.regs nsMCur + 1 ∧
    z₁.regs nsT0 = 2 * eid.val ∧ z₁.regs nsT1 = 2 * eid.val + 1 ∧
    z₁.regs nsT3 = e.lo.val ∧ z₁.regs nsT4 = 2 * eid.val ∧ (∀ v : Fin n, nsDegOf n base z₁ v =
    nsDegOf n base x v + if v = e.lo ∨ v = e.hi then 1 else 0) ∧ (∀ i < mCap, nsActOf n base z₁ i =
    if i = x.regs nsMCur then eid.val else nsActOf n base x i) ∧
    (∀ i : Fin mCap, nsPosOf n mCap base z₁ i =
    if i = eid then x.regs nsMCur else nsPosOf n mCap base x i) ∧
    (∀ h : Fin (2 * mCap), nsHeToOf n mCap base z₁ h = if h.val = 2 * eid.val then e.hi.val
    else if h.val = 2 * eid.val + 1 then e.lo.val else nsHeToOf n mCap base x h) ∧
    (∀ a, a < base + n ∨ (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨
    base + 5 * n + 4 * mCap ≤ a → z₁.mem a = x.mem a) ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem z₁.mem := by
  have ⟨heid_lt, hlo_lt, hhi_lt, hne_lh⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨eid.isLt, e.lo.isLt, e.hi.isLt, ne_of_lt e.lt⟩
  have h2e : eid.val + eid.val = 2 * eid.val := by omega
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec * [nsInsertPreCode]
  · intro hby
    refine ⟨le_rfl, hby, fun i hi hne => by
        simp (disch := first | decide | omega) only [Data.write_regs, Data.set_regs_of_ne hne,
          nsSet_regs_of_gt],
      by wram_simp, by wram_simp [h2e], by wram_simp [h2e], by wram_simp, by wram_simp [h2e],
      fun v => (nsDegOf_update_pair (e := e) (f := (· + 1)) (x := x)
        (by wram_simp [Fin.val_ne_of_ne hne_lh]) (by wram_simp [Fin.val_ne_of_ne hne_lh.symm])
        (fun u h1 h2 => by wram_simp [Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2]) v).trans
        (by split_ifs <;> omega),
      fun i hi => by
        by_cases h : i = x.regs nsMCur <;> simp only [h, ↓reduceIte, nsActOf] <;> wram_simp,
      fun i => by
        by_cases h : i = eid
        · subst h
          wram_simp [nsPosOf]
        · simp only [h, ↓reduceIte, nsPosOf]
          wram_simp [Fin.val_ne_of_ne h],
      fun h => by
        by_cases h1 : h.val = 2 * eid.val
        · simp only [h1, ↓reduceIte, nsHeToOf]
          wram_simp [h2e, h1]
        · by_cases h2 : h.val = 2 * eid.val + 1
          · simp only [h2, ↓reduceIte, nsHeToOf]
            wram_simp [h2e, h2]
            simp only [show 2 * eid.val + 1 ≠ 2 * eid.val by omega, ↓reduceIte]
          · simp only [h1, h2, ↓reduceIte, nsHeToOf]
            wram_simp [h2e],
      fun a ha => by rcases ha with ha | ⟨h1, h2⟩ | ha <;> wram_simp,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
        wram_simp⟩

private theorem nsDllOp_exec {n mCap w base : ℕ} (isPush isFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {v₀ : Fin n} {h₀ : Fin (2 * mCap)} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (ht3 : x.regs nsT3 = v₀.val) (ht4 : x.regs nsT4 = h₀.val)
    (hDll : DLLInv n (2 * mCap)
      (fun v => x.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
      (fun h => x.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
        h.val))
      (fun h => x.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
        h.val)) owner lists)
    (hOwn : owner h₀ = if isPush then none else some v₀) :
    ∃ y, ExecWithin w (if isPush then nsDllPushCode isFree else nsDllPopCode isFree) x y
        (if isPush then 14 else 15) ∧ y.Bounded w ∧
      (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧
      (∀ a, (if isFree then a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
          base + 5 * n + 12 * mCap ≤ a
        else a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
          base + 5 * n + 8 * mCap ≤ a) → y.mem a = x.mem a) ∧
      DLLInv n (2 * mCap)
        (fun v => y.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
        (fun h => y.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
          h.val))
        (fun h => y.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
          h.val))
        (Function.update owner h₀ (if isPush then some v₀ else none))
        (Function.update lists v₀ (if isPush then h₀ :: lists v₀ else (lists v₀).erase h₀)) := by
  cases isPush
  · simp only [Bool.false_eq_true, ↓reduceIte] at hOwn ⊢
    obtain ⟨y, he, hby, hry, hmy, hd⟩ :=
      nsDllPopCode_exec isFree hSpace (v₀ := v₀) (h₀ := h₀) hb hbr ht3 ht4 hDll hOwn
    exact ⟨y, he, hby, fun i hi => hry i (nsKeepT01_ne i hi nsT5 (by decide))
      (nsKeepT01_ne i hi nsT6 (by decide)) (nsKeepT01_ne i hi nsT7 (by decide)), hmy, hd⟩
  · simp only [↓reduceIte] at hOwn ⊢
    obtain ⟨y, he, hby, hry, hmy, hd⟩ :=
      nsDllPushCode_exec isFree hSpace hVal (v₀ := v₀) (h₀ := h₀) hb hbr ht3 ht4 hDll hOwn
    exact ⟨y, he, hby, fun i hi => hry i (nsKeepT01_ne i hi nsT6 (by decide))
      (nsKeepT01_ne i hi nsT7 (by decide)), hmy, hd⟩

private theorem nsFreeEndpt_exec {n mCap w base : ℕ} (isPush isLo : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {vSelf vOther : Fin n} {hNod : Fin (2 * mCap)} {vfSelf : Bool} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (haSelf : x.regs (if isLo then nsArg1 else nsArg2) = vSelf.val)
    (haOther : x.regs (if isLo then nsArg2 else nsArg1) = vOther.val)
    (htNod : x.regs (if isLo then nsT1 else nsT0) = hNod.val)
    (hvf_mem : x.mem (base + 4 * n + vSelf.val) = if vfSelf then 0 else 1)
    (hDll : DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
      (nsFreeNextOf n mCap base x) owner lists)
    (hOwn : vfSelf = true → owner hNod = if isPush then none else some vOther) :
    ∃ y fl', ExecWithin w (if isPush then (if isLo then nsPushFreeLoCode else nsPushFreeHiCode)
      else (if isLo then nsPopFreeLoCode else nsPopFreeHiCode)) x y 22 ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧
    (∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → y.mem a = x.mem a) ∧
    DLLInv n (2 * mCap) (nsFreeHeadOf n base y) (nsFreePrevOf n mCap base y)
      (nsFreeNextOf n mCap base y)
      (if vfSelf then Function.update owner hNod (if isPush then some vOther else none)
        else owner) fl' := by
  have ⟨hvS, hvO, hhN⟩ : _ ∧ _ ∧ _ := ⟨vSelf.isLt, vOther.isLt, hNod.isLt⟩
  let rSelf := if isLo then nsArg1 else nsArg2
  let rOther := if isLo then nsArg2 else nsArg1
  let rNod := if isLo then nsT1 else nsT0
  have hcode : (if isPush then (if isLo then nsPushFreeLoCode else nsPushFreeHiCode)
      else (if isLo then nsPopFreeLoCode else nsPopFreeHiCode)) =
      ram_exact[ nsT6 ← nsVFreeBase + rSelf; nsT2 ← *nsT6;
        if nsT2 = nsZeroP then [
          nsT3 ← rOther; nsT4 ← rNod;
          ⟪if isPush then nsDllPushCode true else nsDllPopCode true⟫
        ] else [ nsT6 ← nsZeroP ] ] := by
    cases isPush <;> cases isLo <;> rfl
  rw [hcode]
  cases vfSelf with
  | false =>
    suffices hwp : WP w _ x fun y t =>
        t ≤ 22 ∧ y.Bounded w ∧
        (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧ y.mem = x.mem by
      obtain ⟨y, t, he, ht, hby, hry, hmy⟩ := hwp
      refine ⟨y, lists, he.mono ht, hby, hry, fun a _ => congrFun hmy a, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact DLLInv.of_mem_eq (fun _ _ _ => congrFun hmy _) (fun _ _ _ => congrFun hmy _)
        (fun _ _ _ => congrFun hmy _) hDll
    simp only [Bool.false_eq_true, ↓reduceIte] at hvf_mem
    cases isLo <;>
    · simp only [rSelf, rOther, rNod, Bool.false_eq_true, ↓reduceIte] at haSelf ⊢
      refine WP.bounded hb ?_
      wram_exec * [hvf_mem]
      · exact fun hby => ⟨by omega, hby, fun i hi => by
          rcases hi with h | rfl | rfl
          · simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
          · wram_simp
          · wram_simp, rfl⟩
  | true =>
    have hown := hOwn rfl
    suffices hwp : WP w _ x fun y t =>
        ∃ fl', t ≤ 22 ∧ y.Bounded w ∧
        (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧
        (∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
          base + 5 * n + 12 * mCap ≤ a → y.mem a = x.mem a) ∧
        DLLInv n (2 * mCap) (nsFreeHeadOf n base y) (nsFreePrevOf n mCap base y)
          (nsFreeNextOf n mCap base y)
          (Function.update owner hNod (if isPush then some vOther else none)) fl' by
      obtain ⟨y, t, he, fl', ht, rest⟩ := hwp
      simp only [↓reduceIte]
      exact ⟨y, fl', he.mono ht, rest⟩
    simp only [↓reduceIte] at hvf_mem
    cases isLo <;>
    · simp only [rSelf, rOther, rNod, Bool.false_eq_true, ↓reduceIte] at haSelf haOther htNod ⊢
      refine WP.bounded hb ?_
      wram_exec * [hvf_mem]
      · refine WP.name fun z hz => ?_
        have hbz : z.Bounded w := by
          subst hz
          wram_bounded <;> wram_omega
        subst hz
        have hregz (i : Fin rNS) (hi : i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1) :
            ((((x.set nsT6 (base + 4 * n + vSelf.val)).set nsT2 0).set nsT3 vOther.val).set
              nsT4 hNod.val).regs i = x.regs i := by
          rcases hi with h | rfl | rfl
          · simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
          · wram_simp
          · wram_simp
        obtain ⟨y, hy_ex, hby, hry, hmy, hdll⟩ :=
          nsDllOp_exec isPush true hSpace hVal (v₀ := vOther) (h₀ := hNod) hbz
            (nsBaseRegs_of_eq hbr fun i hi => hregz i (Or.inl (by omega)))
            (by wram_simp) (by wram_simp) (nsDllInv_if true hDll) hown
        simp only [↓reduceIte] at hdll
        exact WP.of_execWithin hy_ex fun _ =>
          ⟨_, by cases isPush <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega,
            hby, fun i hi => (hry i hi).trans (hregz i hi),
            fun a ha => hmy a (by simpa using ha), hdll⟩

private theorem nsAdjPair_exec {n mCap w base : ℕ} (isPush : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {vLo vHi : Fin n} {h0 h1 : Fin (2 * mCap)} {x : Data rNS} (hne_v : vLo ≠ vHi)
    (hne_h : h0 ≠ h1) (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (ha2 : x.regs nsArg2 = vHi.val) (ht1 : x.regs nsT1 = h1.val)
    (ht3 : x.regs nsT3 = vLo.val) (ht4 : x.regs nsT4 = h0.val)
    (hDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
    (nsAdjNextOf n mCap base x) owner lists) (hOwn0 : owner h0 = if isPush then none else some vLo)
    (hOwn1 : owner h1 = if isPush then none else some vHi) : ∃ z₂ z₂' z₃,
    ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false) x z₂
    (if isPush then 14 else 15) ∧
    ExecWithin w (ram_exact[ nsT3 ← nsArg2; nsT4 ← nsT1 ] : Code .exact rNS) z₂ z₂' 2 ∧
    ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false) z₂' z₃
    (if isPush then 14 else 15) ∧ z₃.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → z₃.regs i = x.regs i) ∧
    (∀ a, a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
    base + 5 * n + 8 * mCap ≤ a → z₃.mem a = x.mem a) ∧
    DLLInv n (2 * mCap) (nsAdjHeadOf n base z₃) (nsAdjPrevOf n mCap base z₃)
    (nsAdjNextOf n mCap base z₃)
    (Function.update (Function.update owner h0 (if isPush then some vLo else none))
    h1 (if isPush then some vHi else none)) (Function.update (Function.update lists vLo
    (if isPush then h0 :: lists vLo else (lists vLo).erase h0))
    vHi (if isPush then h1 :: lists vHi else (lists vHi).erase h1)) := by
  have hvHi := vHi.isLt
  have hh1 := h1.isLt
  obtain ⟨z₂, h2_ex, hb2, hr2, hm2, hdll2⟩ :=
    nsDllOp_exec isPush false hSpace hVal hb hbr ht3 ht4 (nsDllInv_if false hDll) hOwn0
  let z₂' := (z₂.set nsT3 vHi.val).set nsT4 h1.val
  have h2'_ex : ExecWithin w (ram_exact[ nsT3 ← nsArg2; nsT4 ← nsT1 ] : Code .exact rNS) z₂ z₂' 2 :=
    ⟨2, le_rfl, (Exec.op (y := z₂.set nsT3 vHi.val)
        (by simp [Op.eval_copy, hr2 nsArg2 (Or.inl (by decide)), ha2])).seq
      (Exec.op (by simp [Op.eval_copy, z₂', Data.set_regs_of_ne (by decide : nsT1 ≠ nsT3),
        hr2 nsT1 (Or.inr (Or.inr rfl)), ht1]))⟩
  have hbz2' : z₂'.Bounded w := by
    dsimp only [z₂']
    wram_bounded <;> exact hVal.of_le (by omega)
  have hreg2' (i : Fin rNS) (hi : i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1) : z₂'.regs i = z₂.regs i := by
    rcases hi with h | rfl | rfl
    · simp (disch := first | decide | omega) only [z₂', nsSet_regs_of_gt]
    · simp [z₂']
    · simp [z₂']
  have hbr2' : NSBaseRegs n mCap base z₂' := nsBaseRegs_of_eq hbr fun i hi =>
    (hreg2' i (Or.inl (by omega))).trans (hr2 i (Or.inl (by omega)))
  obtain ⟨z₃, h3_ex, hb3, hr3, hm3, hdll3⟩ :=
    nsDllOp_exec isPush false hSpace hVal (v₀ := vHi) (h₀ := h1) hbz2' hbr2'
      (by simp [z₂']) (by simp [z₂']) hdll2 (by simp [Function.update_of_ne hne_h.symm, hOwn1])
  exact ⟨z₂, z₂', z₃, h2_ex, h2'_ex, h3_ex, hb3,
    fun i hi => (hr3 i hi).trans ((hreg2' i hi).trans (hr2 i hi)),
    fun a ha => (hm3 a (by simpa using ha)).trans (hm2 a (by simpa using ha)),
    by
      simp only [Function.update_of_ne hne_v.symm, Bool.false_eq_true, ↓reduceIte] at hdll3
      exact hdll3⟩

private theorem nsAdjDll_of_mem {n mCap base : ℕ} {x y : Data rNS}
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    (h : ∀ a, (base + 2 * n ≤ a ∧ a < base + 3 * n) ∨
      (base + 5 * n + 4 * mCap ≤ a ∧ a < base + 5 * n + 8 * mCap) → y.mem a = x.mem a)
    (hD : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) owner lists) :
    DLLInv n (2 * mCap) (nsAdjHeadOf n base y) (nsAdjPrevOf n mCap base y)
      (nsAdjNextOf n mCap base y) owner lists :=
  DLLInv.of_mem_eq (fun a h1 h2 => h a (Or.inl ⟨h1, by omega⟩))
    (fun a h1 h2 => h a (Or.inr ⟨by omega, by omega⟩))
    (fun a h1 h2 => h a (Or.inr ⟨by omega, by omega⟩)) hD

private theorem nsFreeDll_of_mem {n mCap base : ℕ} {x y : Data rNS}
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    (h : ∀ a, (base + 3 * n ≤ a ∧ a < base + 4 * n) ∨
      (base + 5 * n + 8 * mCap ≤ a ∧ a < base + 5 * n + 12 * mCap) → y.mem a = x.mem a)
    (hD : DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
      (nsFreeNextOf n mCap base x) owner lists) :
    DLLInv n (2 * mCap) (nsFreeHeadOf n base y) (nsFreePrevOf n mCap base y)
      (nsFreeNextOf n mCap base y) owner lists :=
  DLLInv.of_mem_eq (fun a h1 h2 => h a (Or.inl ⟨h1, by omega⟩))
    (fun a h1 h2 => h a (Or.inr ⟨by omega, by omega⟩))
    (fun a h1 h2 => h a (Or.inr ⟨by omega, by omega⟩)) hD

private theorem fin_half_ne_of_ne_pair {mCap : ℕ} {eid : Fin mCap} {h : Fin (2 * mCap)}
    (hh0 : h ≠ ⟨2 * eid.val, by omega⟩) (hh1 : h ≠ ⟨2 * eid.val + 1, by omega⟩) :
    (⟨h.val / 2, by omega⟩ : Fin mCap) ≠ eid := fun he => by
  have hd : h.val / 2 = eid.val := congrArg Fin.val he
  by_cases hp : h.val % 2 = 0
  · exact hh0 (Fin.ext (by
      dsimp
      omega))
  · exact hh1 (Fin.ext (by
      dsimp
      omega))

private theorem nsMem_frame_adj_free2 {n mCap base : ℕ} {z₁ z₃ z₄ z₅ : Data rNS}
    (hm3 : ∀ a, a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 8 * mCap ≤ a → z₃.mem a = z₁.mem a)
    (hm4 : ∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₄.mem a = z₃.mem a)
    (hm5 : ∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₅.mem a = z₄.mem a) :
    ∀ a, a < base + 2 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₅.mem a = z₁.mem a := fun a ha => by
  have ha1' : a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a := by rcases ha with h | ⟨h1, h2⟩ | h <;> omega
  have ha2' : a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 8 * mCap ≤ a := by rcases ha with h | ⟨h1, h2⟩ | h <;> omega
  exact (hm5 a ha1').trans ((hm4 a ha1').trans (hm3 a ha2'))

private theorem nsAdjOwner_update {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (eid : Fin mCap) (v : Option (UndirectedEdge n)) :
    Function.update (Function.update (nsAdjOwner handles)
      ⟨2 * eid.val, by
        have := eid.isLt
        omega⟩ (v.map (·.lo)))
      ⟨2 * eid.val + 1, by
        have := eid.isLt
        omega⟩ (v.map (·.hi)) =
      nsAdjOwner (Function.update handles eid v) := by
  have heid_lt := eid.isLt
  funext h
  by_cases hh1 : h = ⟨2 * eid.val + 1, by omega⟩
  · subst hh1
    have hd : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by
      dsimp
      omega)
    cases v <;> simp [nsAdjOwner, hd]
  · by_cases hh0 : h = ⟨2 * eid.val, by omega⟩
    · subst hh0
      cases v <;> simp [nsAdjOwner, hh1]
    · simp [Function.update_of_ne hh1, Function.update_of_ne hh0, nsAdjOwner,
        fin_half_ne_of_ne_pair hh0 hh1]

private theorem nsFreeOwner_update {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (vf : Fin n → Bool) (eid : Fin mCap) (e : UndirectedEdge n) (isIns : Bool)
    (hcur : handles eid = if isIns then none else some e) :
    (if vf e.hi then Function.update
        (if vf e.lo then Function.update (nsFreeOwner handles vf)
          ⟨2 * eid.val + 1, by
            have := eid.isLt
            omega⟩ (if isIns then some e.hi else none)
          else nsFreeOwner handles vf)
        ⟨2 * eid.val, by
          have := eid.isLt
          omega⟩ (if isIns then some e.lo else none)
     else if vf e.lo then Function.update (nsFreeOwner handles vf)
        ⟨2 * eid.val + 1, by
          have := eid.isLt
          omega⟩ (if isIns then some e.hi else none)
        else nsFreeOwner handles vf) =
      nsFreeOwner (Function.update handles eid (if isIns then some e else none)) vf := by
  have heid_lt := eid.isLt
  have h01 : (⟨2 * eid.val, by omega⟩ : Fin (2 * mCap)) ≠ ⟨2 * eid.val + 1, by omega⟩ :=
    fun he => by
      have := congrArg Fin.val he
      dsimp at this
      omega
  funext h
  by_cases hh0 : h = ⟨2 * eid.val, by omega⟩
  · subst hh0
    cases isIns <;> cases hvhi : vf e.hi <;> cases hvlo : vf e.lo <;>
      simp [h01, nsFreeOwner, hcur, hvhi]
  · by_cases hh1 : h = ⟨2 * eid.val + 1, by omega⟩
    · subst hh1
      have hd : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by
        dsimp
        omega)
      cases isIns <;> cases hvlo : vf e.lo <;> cases hvhi : vf e.hi <;>
        simp [hh0, nsFreeOwner, hd, hcur, hvlo]
    · cases isIns <;> cases vf e.hi <;> cases vf e.lo <;>
        simp [Function.update_of_ne hh0, Function.update_of_ne hh1, nsFreeOwner,
          fin_half_ne_of_ne_pair hh0 hh1]

private theorem nsInsert_handles_inj_card {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (eid : Fin mCap) (e : UndirectedEdge n)
    (hG : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x)
    (heid_none : s.handles eid = none) (he_notmem : e ∉ s.edgeSet) :
    (∀ e₁ e₂ e', Function.update s.handles eid (some e) e₁ = some e' →
      Function.update s.handles eid (some e) e₂ = some e' → e₁ = e₂) ∧
    (Finset.univ.filter fun i : Fin mCap =>
      (Function.update s.handles eid (some e) i).isSome).card = x.regs nsMCur + 1 := by
  let handles' := Function.update s.handles eid (some e)
  constructor
  · intro e₁ e₂ e' h1 h2
    by_cases he1 : e₁ = eid <;> by_cases he2 : e₂ = eid <;> subst_vars
    · rfl
    · simp only [Function.update_self, Option.some.injEq] at h1
      exact absurd ((s.mem_edgeSet_iff e).mpr ⟨e₂, h1 ▸ by simpa [he2] using h2⟩) he_notmem
    · simp only [Function.update_self, Option.some.injEq] at h2
      exact absurd ((s.mem_edgeSet_iff e).mpr ⟨e₁, h2 ▸ by simpa [he1] using h1⟩) he_notmem
    · exact s.handles_inj e₁ e₂ e' (by simpa [he1] using h1) (by simpa [he2] using h2)
  · rw [hG.mCur_eq]
    have hfe : (Finset.univ.filter fun i : Fin mCap => (handles' i).isSome) =
        insert eid (Finset.univ.filter fun i : Fin mCap => (s.handles i).isSome) := by
      ext i
      by_cases hi : i = eid <;> simp [handles', hi]
    rw [hfe, Finset.card_insert_of_notMem (by simp [heid_none])]

private theorem nsInsert_graphInv {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x z₁ z₆ : Data rNS}
    {adjL fl₅ : Fin n → List (Fin (2 * mCap))} (eid : Fin mCap) (e : UndirectedEdge n)
    (hG : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x)
    (heid_none : s.handles eid = none) (he_notmem : e ∉ s.edgeSet)
    (hmc_lt : x.regs nsMCur < mCap) (hmc6 : z₆.regs nsMCur = x.regs nsMCur + 1)
    (hm1_o : ∀ a, a < base + n ∨ (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨
      base + 5 * n + 4 * mCap ≤ a → z₁.mem a = x.mem a)
    (hm6_to_1 : ∀ a, a < base + 2 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₆.mem a = z₁.mem a)
    (hact1 : ∀ i < mCap, nsActOf n base z₁ i =
      if i = x.regs nsMCur then eid.val else nsActOf n base x i)
    (hpos1 : ∀ i : Fin mCap, nsPosOf n mCap base z₁ i =
      if i = eid then x.regs nsMCur else nsPosOf n mCap base x i)
    (hto1 : ∀ h : Fin (2 * mCap), nsHeToOf n mCap base z₁ h =
      if h.val = 2 * eid.val then e.hi.val
      else if h.val = 2 * eid.val + 1 then e.lo.val else nsHeToOf n mCap base x h)
    (hDeg : ∀ v, nsDegOf n base x v = (adjL v).length)
    (hdeg_z6 : ∀ v, nsDegOf n base z₆ v =
      nsDegOf n base x v + if v = e.lo ∨ v = e.hi then 1 else 0)
    (hdll_a6 : DLLInv n (2 * mCap) (nsAdjHeadOf n base z₆) (nsAdjPrevOf n mCap base z₆)
      (nsAdjNextOf n mCap base z₆) (nsAdjOwner (Function.update s.handles eid (some e)))
      (Function.update (Function.update adjL e.lo (⟨2 * eid.val, by
        have := eid.isLt
        omega⟩ :: adjL e.lo)) e.hi (⟨2 * eid.val + 1, by
        have := eid.isLt
        omega⟩ :: adjL e.hi)))
    (hdll_f6 : DLLInv n (2 * mCap) (nsFreeHeadOf n base z₆) (nsFreePrevOf n mCap base z₆)
      (nsFreeNextOf n mCap base z₆)
      (nsFreeOwner (Function.update s.handles eid (some e)) (fun u => (s.mate u).isNone)) fl₅) :
    NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (fun u => (s.mate u).isNone) z₆ := by
  have ⟨heid_lt, hne_lh⟩ : _ ∧ _ := ⟨eid.isLt, ne_of_lt e.lt⟩
  have hact_z6 (i : ℕ) (hi : i < mCap) :
      nsActOf n base z₆ i = if i = x.regs nsMCur then eid.val else nsActOf n base x i :=
    (hm6_to_1 _ (Or.inr (Or.inl (by omega)))).trans (hact1 i hi)
  have hpos_z6 (i : Fin mCap) :
      nsPosOf n mCap base z₆ i = if i = eid then x.regs nsMCur else nsPosOf n mCap base x i :=
    (hm6_to_1 _ (Or.inr (Or.inl ⟨by linarith [i.isLt], by linarith [i.isLt]⟩))).trans (hpos1 i)
  obtain ⟨hinj', hcard'⟩ := nsInsert_handles_inj_card eid e hG heid_none he_notmem
  refine ⟨hinj', hmc6.trans hcard'.symm,
    fun i hi => by
      rw [hact_z6 i (by omega)]
      split_ifs
      · exact heid_lt
      · exact hG.act_lt i (by omega),
    fun i hi => ?_, fun i hi => ?_, fun i e' he' => ?_,
    fun u => (hm6_to_1 _ (Or.inr (Or.inl ⟨by linarith [u.isLt], by linarith [u.isLt]⟩))).trans
      ((hm1_o _ (Or.inr (Or.inl ⟨by linarith [u.isLt], by linarith [u.isLt]⟩))).trans
        (hG.vfree_eq u)),
    ⟨_, hdll_a6, fun v => by
      rw [hdeg_z6 v, hDeg v]
      by_cases h1 : v = e.hi <;> by_cases h2 : v = e.lo <;> subst_vars
      all_goals simp [hne_lh.symm, *]⟩,
    ⟨fl₅, hdll_f6⟩⟩
  · rw [hmc6] at hi
    by_cases him : i = x.regs nsMCur
    · subst him
      have hact_m : nsActOf n base z₆ (x.regs nsMCur) = eid.val := by simpa using hact_z6 _ hmc_lt
      have heid_i : (⟨nsActOf n base z₆ (x.regs nsMCur), hact_m.symm ▸ heid_lt⟩ :
          Fin mCap) = eid := Fin.ext hact_m
      exact ⟨by simp [heid_i], heid_i.symm ▸ by simpa using hpos_z6 eid⟩
    · have hi0 : i < x.regs nsMCur := by omega
      have hact_i : nsActOf n base z₆ i = nsActOf n base x i := by
        simpa [him] using hact_z6 i (by omega)
      have heid_i : (⟨nsActOf n base z₆ i, hact_i.symm ▸ hG.act_lt i hi0⟩ : Fin mCap) =
          ⟨nsActOf n base x i, hG.act_lt i hi0⟩ := Fin.ext hact_i
      have hne_eid : (⟨nsActOf n base x i, hG.act_lt i hi0⟩ : Fin mCap) ≠ eid := fun he => by
        have := (hG.act_mem i hi0).left
        simp [he, heid_none] at this
      exact ⟨heid_i.symm ▸ by simp [hne_eid, (hG.act_mem i hi0).left], by
        rw [heid_i, hpos_z6]
        simpa [hne_eid] using (hG.act_mem i hi0).right⟩
  · by_cases hie : i = eid
    · subst hie
      have hp : nsPosOf n mCap base z₆ i = x.regs nsMCur := by simpa using hpos_z6 i
      exact ⟨by omega, hp.symm ▸ by simpa using hact_z6 _ hmc_lt⟩
    · obtain ⟨hplt, haeq⟩ := hG.pos_mem i (by simpa [hie] using hi)
      have hp : nsPosOf n mCap base z₆ i = nsPosOf n mCap base x i := by simpa [hie] using hpos_z6 i
      refine ⟨by omega, ?_⟩
      rw [hp, hact_z6 _ (by omega)]
      simpa [show nsPosOf n mCap base x i ≠ x.regs nsMCur by omega] using haeq
  · by_cases hie : i = eid
    · subst hie
      obtain rfl : e = e' := Option.some.inj (by simpa using he')
      exact ⟨(hm6_to_1 _ (Or.inr (Or.inl (by omega)))).trans
          (by simpa [nsHeToOf] using hto1 ⟨2 * i.val, by omega⟩),
        (hm6_to_1 _ (Or.inr (Or.inl (by omega)))).trans
          (by simpa [nsHeToOf, show 2 * i.val + 1 ≠ 2 * i.val by omega] using
            hto1 ⟨2 * i.val + 1, by omega⟩)⟩
    · obtain ⟨h0e, h1e⟩ := hG.heTo_eq i e' (by simpa [hie] using he')
      have hne_v := Fin.val_ne_of_ne hie
      have hi_lt := i.isLt
      exact ⟨(hm6_to_1 _ (Or.inr (Or.inl (by omega)))).trans (by
          change nsHeToOf n mCap base z₁ ⟨2 * i.val, by omega⟩ = e'.hi.val
          rw [hto1 ⟨2 * i.val, by omega⟩]
          simpa [show 2 * i.val ≠ 2 * eid.val by omega,
            show 2 * i.val ≠ 2 * eid.val + 1 by omega] using h0e),
        (hm6_to_1 _ (Or.inr (Or.inl (by omega)))).trans (by
          change nsHeToOf n mCap base z₁ ⟨2 * i.val + 1, by omega⟩ = e'.lo.val
          rw [hto1 ⟨2 * i.val + 1, by omega⟩]
          simpa [hne_v, show 2 * i.val + 1 ≠ 2 * eid.val by omega] using h1e)⟩

private theorem nsGraphInv_mCur_lt_of_none {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vf : Fin n → Bool} {x : Data rNS}
    {eid : Fin mCap} (hG : NSGraphInv n mCap base handles vf x) (hnone : handles eid = none) :
    x.regs nsMCur < mCap := by
  rw [hG.mCur_eq]
  simpa using Finset.card_lt_card
    (s := Finset.univ.filter fun i : Fin mCap => (handles i).isSome)
    (Finset.ssubset_univ_iff.mpr fun h => by
      have : eid ∈ Finset.univ.filter fun i : Fin mCap => (handles i).isSome := by
        rw [h]
        exact Finset.mem_univ eid
      simp [hnone] at this)

theorem nsEdgeDllPair_exec {n mCap w base : ℕ} (isPush : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vf : Fin n → Bool}
    {adjL freeL : Fin n → List (Fin (2 * mCap))} (eid : Fin mCap) (e : UndirectedEdge n)
    {x z₁ : Data rNS} (hcur : handles eid = if isPush then none else some e)
    (hb1 : z₁.Bounded w) (hbr1 : NSBaseRegs n mCap base z₁)
    (ha1_1 : z₁.regs nsArg1 = e.lo.val) (ha2_1 : z₁.regs nsArg2 = e.hi.val)
    (ht0_1 : z₁.regs nsT0 = 2 * eid.val) (ht1_1 : z₁.regs nsT1 = 2 * eid.val + 1)
    (ht3_1 : z₁.regs nsT3 = e.lo.val) (ht4_1 : z₁.regs nsT4 = 2 * eid.val)
    (hm1_x : ∀ a, (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨ base + 5 * n + 4 * mCap ≤ a →
      z₁.mem a = x.mem a)
    (hG : NSGraphInv n mCap base handles vf x)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjL)
    (hFreeDll : DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
      (nsFreeNextOf n mCap base x) (nsFreeOwner handles vf) freeL) :
    ∃ z₂ z₂' z₃ z₄ z₅ fl₅,
      ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false) z₁ z₂
        (if isPush then 14 else 15) ∧
      ExecWithin w (ram_exact[ nsT3 ← nsArg2; nsT4 ← nsT1 ] : Code .exact rNS) z₂ z₂' 2 ∧
      ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false) z₂' z₃
        (if isPush then 14 else 15) ∧
      ExecWithin w (if isPush then nsPushFreeLoCode else nsPopFreeLoCode) z₃ z₄ 22 ∧
      ExecWithin w (if isPush then nsPushFreeHiCode else nsPopFreeHiCode) z₄ z₅ 22 ∧
      z₅.Bounded w ∧ NSBaseRegs n mCap base z₅ ∧
      (∀ i : Fin rNS, i.val ≤ 27 → z₅.regs i = z₁.regs i) ∧
      (∀ a, a < base + 2 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
        base + 5 * n + 12 * mCap ≤ a → z₅.mem a = z₁.mem a) ∧
      Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₁.mem z₅.mem ∧
      DLLInv n (2 * mCap) (nsAdjHeadOf n base z₅) (nsAdjPrevOf n mCap base z₅)
        (nsAdjNextOf n mCap base z₅)
        (nsAdjOwner (Function.update handles eid (if isPush then some e else none)))
        (Function.update (Function.update adjL e.lo
          (if isPush then ⟨2 * eid.val, by
              have := eid.isLt
              omega⟩ :: adjL e.lo
           else (adjL e.lo).erase ⟨2 * eid.val, by
              have := eid.isLt
              omega⟩)) e.hi
          (if isPush then ⟨2 * eid.val + 1, by
              have := eid.isLt
              omega⟩ :: adjL e.hi
           else (adjL e.hi).erase ⟨2 * eid.val + 1, by
              have := eid.isLt
              omega⟩)) ∧
      DLLInv n (2 * mCap) (nsFreeHeadOf n base z₅) (nsFreePrevOf n mCap base z₅)
        (nsFreeNextOf n mCap base z₅)
        (nsFreeOwner (Function.update handles eid (if isPush then some e else none)) vf) fl₅ := by
  have ⟨heid_lt, hlo_lt, hhi_lt, hne_lh⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨eid.isLt, e.lo.isLt, e.hi.isLt, ne_of_lt e.lt⟩
  let h0 : Fin (2 * mCap) := ⟨2 * eid.val, by omega⟩
  let h1 : Fin (2 * mCap) := ⟨2 * eid.val + 1, by omega⟩
  have h01 : h0 ≠ h1 := fun he => by
    have := congrArg Fin.val he
    dsimp [h0, h1] at this
    omega
  have hd : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by
    dsimp
    omega)
  have hAdj1 := nsAdjDll_of_mem
    (fun a ha => hm1_x a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)) hAdjDll
  have hFree1 := nsFreeDll_of_mem
    (fun a ha => hm1_x a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)) hFreeDll
  -- Update the two adjacency DLLs, then conditionally update the two free-neighbor DLLs.
  obtain ⟨z₂, z₂', z₃, h2_ex, h2'_ex, h3_ex, hb3, hr3, hm3_nonadj, hdll_a3⟩ :=
    nsAdjPair_exec isPush hSpace hVal hne_lh h01 hb1 hbr1 ha2_1 ht1_1 ht3_1 ht4_1 hAdj1
      (by cases isPush <;> simp [nsAdjOwner, h0, hcur])
      (by cases isPush <;> simp [nsAdjOwner, h1, hd, hcur])
  have hbr3 : NSBaseRegs n mCap base z₃ :=
    nsBaseRegs_of_eq hbr1 (fun i hi => hr3 i (Or.inl (by omega)))
  have hdll_f3 := nsFreeDll_of_mem
    (fun a ha => hm3_nonadj a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)) hFree1
  have ha1_3 : z₃.regs nsArg1 = e.lo.val := (hr3 nsArg1 (Or.inl (by decide))).trans ha1_1
  have ha2_3 : z₃.regs nsArg2 = e.hi.val := (hr3 nsArg2 (Or.inl (by decide))).trans ha2_1
  obtain ⟨z₄, fl₄, h4_ex, hb4, hr4, hm4, hdll_f4⟩ :=
    nsFreeEndpt_exec isPush true hSpace hVal (vSelf := e.lo) (vOther := e.hi) (hNod := h1)
      (vfSelf := vf e.lo) hb3 hbr3 ha1_3 ha2_3
      ((hr3 nsT1 (Or.inr (Or.inr rfl))).trans ht1_1)
      ((hm3_nonadj _ (Or.inr (Or.inl (by omega)))).trans
        ((hm1_x _ (Or.inl (by omega))).trans (hG.vfree_eq e.lo))) hdll_f3
      (fun hv => by cases isPush <;> simp [nsFreeOwner, h1, hd, hcur, hv])
  have hbr4 : NSBaseRegs n mCap base z₄ :=
    nsBaseRegs_of_eq hbr3 (fun i hi => hr4 i (Or.inl (by omega)))
  obtain ⟨z₅, fl₅, h5_ex, hb5, hr5, hm5, hdll_f5⟩ :=
    nsFreeEndpt_exec isPush false hSpace hVal (vSelf := e.hi) (vOther := e.lo) (hNod := h0)
      (vfSelf := vf e.hi) hb4 hbr4
      ((hr4 nsArg2 (Or.inl (by decide))).trans ha2_3)
      ((hr4 nsArg1 (Or.inl (by decide))).trans ha1_3)
      ((hr4 nsT0 (Or.inr (Or.inl rfl))).trans ((hr3 nsT0 (Or.inr (Or.inl rfl))).trans ht0_1))
      ((hm4 _ (Or.inr (Or.inl (by omega)))).trans
        ((hm3_nonadj _ (Or.inr (Or.inl (by omega)))).trans
          ((hm1_x _ (Or.inl (by omega))).trans (hG.vfree_eq e.hi)))) hdll_f4
      (fun hv => by
        cases isPush <;> cases vf e.lo <;>
          simp [Function.update_of_ne h01, nsFreeOwner, h0, hcur, hv])
  have hadj_own := nsAdjOwner_update handles eid (if isPush then some e else none)
  have hfree_own := nsFreeOwner_update handles vf eid e isPush hcur
  refine ⟨z₂, z₂', z₃, z₄, z₅, fl₅, h2_ex, h2'_ex, h3_ex, h4_ex, h5_ex, hb5,
    nsBaseRegs_of_eq hbr4 (fun i hi => hr5 i (Or.inl (by omega))),
    fun i hi => (hr5 i (Or.inl hi)).trans ((hr4 i (Or.inl hi)).trans (hr3 i (Or.inl hi))),
    nsMem_frame_adj_free2 hm3_nonadj hm4 hm5,
    esModifies_trans (nsMod_dll false hm3_nonadj)
      (esModifies_trans (nsMod_dll true hm4) (nsMod_dll true hm5)),
    nsAdjDll_of_mem (fun a ha =>
      (hm5 a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)).trans
        (hm4 a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)))
      (by
        rw [← hadj_own]
        cases isPush <;> simpa only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
          Option.map_none, h0, h1, Function.update_of_ne hne_lh.symm] using hdll_a3),
    by
      rw [← hfree_own]
      cases isPush <;> simpa only [Bool.false_eq_true, ↓reduceIte, h0, h1] using hdll_f5⟩

theorem nsInsertEdgeCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (eid : Fin mCap) (e : UndirectedEdge n)
    (hinv : NSInv n mCap w base s x) (hval : dynamicMatchingValid s (.insertEdge eid e))
    (ha0 : x.regs nsArg0 = eid.val) (ha1 : x.regs nsArg1 = e.lo.val)
    (ha2 : x.regs nsArg2 = e.hi.val) : ∃ y s' t, ExecWithin w nsInsertEdgeCode x y t ∧
    s'.handles = Function.update s.handles eid (some e) ∧ NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
    t + 3 + neimanSolomonPotential y ≤
    neimanSolomonCharge s (.insertEdge eid e) + neimanSolomonPotential x := by
  obtain ⟨hb, hbr, hdel, hle1, hle2, hG, hM, hdeg_free⟩ := hinv
  obtain ⟨heid_none, he_notmem⟩ := hval
  let handles' := Function.update s.handles eid (some e)
  have hmc_eq_card : x.regs nsMCur = s.edgeSet.card := nsEdgeSet_card_eq_mCur hG
  have hmc_lt : x.regs nsMCur < mCap := nsGraphInv_mCur_lt_of_none hG heid_none
  obtain ⟨adjL, hAdjDll, hDeg⟩ := hG.adj_dll
  obtain ⟨freeL, hFreeDll⟩ := hG.free_dll
  -- Phase 1: pre-insert into swap-array, `heTo`, degrees, and adjacency/free-neighbor DLLs.
  obtain ⟨z₁, h1_ex, hb1, hr1, hmc1, ht0_1, ht1_1, ht3_1, ht4_1, hdeg1, hact1, hpos1, hto1, hm1_o,
    hmod1⟩ := nsInsertPreCode_exec hSpace hVal eid e hb hbr ha0 ha1 ha2 hmc_lt
      ((nsGraphInv_deg_le hG e.lo).trans (by omega))
      ((nsGraphInv_deg_le hG e.hi).trans (by omega))
  have hbr1 : NSBaseRegs n mCap base z₁ :=
    nsBaseRegs_of_eq hbr (fun i hi => hr1 i (by omega) (nsReg_ne hi (by decide)))
  obtain ⟨z₂, z₂', z₃, z₄, z₅, fl₅, h2_ex, h2'_ex, h3_ex, h4_ex, h5_ex, hb5, hbr5, hr51, hm5_to_1,
    hmod_15, hdll_a5, hdll_f5⟩ :=
    nsEdgeDllPair_exec true hSpace hVal eid e heid_none hb1 hbr1
      ((hr1 nsArg1 (by decide) (by decide)).trans ha1)
      ((hr1 nsArg2 (by decide) (by decide)).trans ha2) ht0_1 ht1_1 ht3_1 ht4_1
      (fun a ha => hm1_o a (Or.inr ha)) hG hAdjDll hFreeDll
  have hreg5 (i : Fin rNS) (hi : i.val ≤ 27) (hne : i ≠ nsMCur) : z₅.regs i = x.regs i :=
    (hr51 i hi).trans (hr1 i hi hne)
  have hmc5 : z₅.regs nsMCur = x.regs nsMCur + 1 := (hr51 nsMCur (by decide)).trans hmc1
  have hme5 : z₅.regs nsMEpoch = x.regs nsMEpoch := hreg5 nsMEpoch (by decide) (by decide)
  have hdl5 : z₅.regs nsDelta = x.regs nsDelta := hreg5 nsDelta (by decide) (by decide)
  -- Phase 2: grow epoch threshold if `2 * mEpoch < mCur`, then repair the matching.
  obtain ⟨z₆, h6_ex, hb6, hm6, hbr6, hmc6, hmt6, hdel6, hdel_mono, hle1_6, hle2_6, hpot6, harg6⟩ :=
    nsUpdateEpochGrowCode_exec hVal hb5 hbr5 (by omega)
      (hdl5.trans (hdel.trans (by rw [hme5]))) (by omega) (by omega)
  have hm6_to_1 (a : ℕ) (ha : a < base + 2 * n ∨
      (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨ base + 5 * n + 12 * mCap ≤ a) :
      z₆.mem a = z₁.mem a := (congrFun hm6 a).trans (hm5_to_1 a ha)
  have hdeg_z6 (v : Fin n) : nsDegOf n base z₆ v =
      nsDegOf n base x v + if v = e.lo ∨ v = e.hi then 1 else 0 :=
    (hm6_to_1 _ (Or.inl (by linarith [v.isLt]))).trans (hdeg1 v)
  have hG6 := nsInsert_graphInv eid e hG heid_none he_notmem hmc_lt (hmc6.trans hmc5) hm1_o hm6_to_1
    hact1 hpos1 hto1 hDeg hdeg_z6
    (nsAdjDll_of_mem (fun a _ => congrFun hm6 a) (by simpa only [↓reduceIte] using hdll_a5))
    (nsFreeDll_of_mem (fun a _ => congrFun hm6 a) (by simpa only [↓reduceIte] using hdll_f5))
  have hM6 : NSMateInv n mCap base handles' s.mate z₆ :=
    ⟨fun u => (hm6_to_1 _ (Or.inl (by linarith [u.isLt]))).trans
        ((hm1_o _ (Or.inl (by linarith [u.isLt]))).trans (hM.mate_eq u)),
     (congrArg (2 * ·)
        (hmt6.trans (hreg5 nsMatchCnt (by decide) (by decide)))).trans hM.matchCnt_eq,
     hM.mate_symm, hM.mate_irrefl, fun u v hlt huv => by
       obtain ⟨i, hi⟩ := hM.mate_mem u v hlt huv
       have hne : i ≠ eid := fun he => by
         rw [he, heid_none] at hi
         cases hi
       exact ⟨i, by simp [handles', hne, hi]⟩⟩
  have hmod_x6 : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem z₆.mem :=
    esModifies_trans hmod1 (esModifies_trans hmod_15 (hm6.symm ▸ Modifies.refl _ _))
  have hpot_x6 : neimanSolomonPotential z₆ ≤ neimanSolomonPotential x + nsPotConst :=
    hpot6.trans (by
      simp only [neimanSolomonPotential, hmc5, hme5]
      unfold nsPotConst
      split_ifs <;> omega)
  have hdel6_bound : z₆.regs nsDelta ≤ 2 * Nat.sqrt (2 * s.edgeSet.card + 2) + 3 := by
    rw [hdel6]
    have hbd := nsDelta_le_sqrt_bound (mEpoch := z₆.regs nsMEpoch) (mCard := s.edgeSet.card + 1)
      (by omega)
    simpa [Nat.mul_add] using hbd
  have hdel_le6 : x.regs nsDelta ≤ z₆.regs nsDelta := hdl5 ▸ hdel_mono
  obtain ⟨y, s', t_p, hp_ex, hs'h, hs'inv, hmod_p, ht_p, hpot_p⟩ :=
    nsInsertPostCode_exec hSpace hVal hb6 hbr6 hdel6 hle1_6 hle2_6 hG6 hM6
      ((harg6 nsArg1 (Or.inr (Or.inl rfl))).trans
        ((hreg5 nsArg1 (by decide) (by decide)).trans ha1))
      ((harg6 nsArg2 (Or.inr (Or.inr rfl))).trans
        ((hreg5 nsArg2 (by decide) (by decide)).trans ha2))
      (fun f hf hfl hfh => by
        have h1 := hdeg_z6 f
        simp only [hfl, hfh, or_self, ↓reduceIte, Nat.add_zero] at h1
        have h2 := hdeg_free f hf
        omega)
      (fun f hf _ => by
        have h1 := hdeg_z6 f
        have h2 := hdeg_free f hf
        split_ifs at h1
        omega)
  have hall_ex : ExecWithin w nsInsertEdgeCode x y
      (21 + (14 + (2 + (14 + (22 + (22 + ((7 * Nat.sqrt (2 * z₅.regs nsMCur) + 14) + t_p))))))) :=
    h1_ex.seq (h2_ex.seq (by
      simpa [appendCode] using
        execWithin_append h2'_ex (h3_ex.seq (h4_ex.seq (h5_ex.seq (h6_ex.seq hp_ex))))))
  have hsq_z5 : Nat.sqrt (2 * z₅.regs nsMCur) ≤ Nat.sqrt (2 * s.edgeSet.card + 2) := by
    rw [hmc5, hmc_eq_card, Nat.mul_add]
  refine ⟨y, s', _, hall_ex, hs'h, hs'inv, esModifies_trans hmod_x6 hmod_p, ?_⟩
  unfold nsPotConst at hpot_x6
  dsimp only [neimanSolomonCharge]
  omega

end Cslib.DataStructure.DynamicGraph
