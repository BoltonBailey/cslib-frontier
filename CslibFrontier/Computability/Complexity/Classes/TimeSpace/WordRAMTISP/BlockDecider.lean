/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Defs
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockLang
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Embedding
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockQueryComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Upper Bound for `(RAMBlockLang p A_pow B_pow K_w)ᶜ` in `RAMTISP`

Combines the quasilinear static guard (`ramBlockStaticGuard_inO`), guarded initial write-table
construction (`ramBlockInitTable_guarded_inO`), uniform trajectory encoding bounds
(`ramBlockDecider_traj_bounds`), and counted multi-tape Turing-machine iteration
(`ramBlockDecider_iter_inO`) to prove that `ramBlockDecider` decides `RAMBlockLang` in time
`O((N + 1) * (N.size + 1) ^ D * (⌊(N + 1) ^ (B_pow / A_pow)⌋ + 1))` and space
`O((N + 1) * (N.size + 1) ^ D)`, and transfers the complement into `RAMTISP .additive` via
`TISP_subset_RAMTISP_additive` and `compl_mem_RAMTISP`.

## Main results

* `Cslib.WordRAM.ramBlockLang_compl_mem_RAMTISP`: for every additive word-RAM program `p` and
  `0 < A_pow`, `(RAMBlockLang p A_pow B_pow K_w)ᶜ` lies in `RAMTISP .additive` with time
  `(N + 1) * (N.size + 1) ^ D * (Nat.nthRoot A_pow ((N + 1) ^ B_pow) + 1)` and space
  `(N + 1) * (N.size + 1) ^ D`.

## Implementation notes

* All internal simulation and query-complexity modules (`BlockStep`, `BlockSim`, `BlockQueryComp`)
  are imported privately so `WordRAMTISP.Basic` only exposes `ramBlockLang_compl_mem_RAMTISP` and
  the public language definitions.
* `InitTableGatherBounds` and `BlockTrajBounds` bundle the intermediate list-length and encoding
  bounds as named `Prop`-valued structures, avoiding `let`-bindings in theorem statements and
  nested `.2.2` projections.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (weaken_same)

private abbrev TMCompO {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool)
    (T S : γ → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

/-! ### 1. Guarded initial write-table construction in `QComp` -/

section InitTableComplexity

/-- Named length and element-encoding bounds on the two gathers feeding `ramBlockInitTable`. -/
private structure InitTableGatherBounds {r : ℕ} (K_w : ℕ) (q : RAMBlockQuery r) : Prop where
  base_length :
    (gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
      (q.endSnap.writes.map RAMWriteEntry.addr)).length = q.endSnap.writes.length
  start_length :
    (gatherByKey q.w (none : Option ℕ)
      (q.startSnap.writes.map fun e => (e.addr, some e.val))
      (q.endSnap.writes.map RAMWriteEntry.addr)).length = q.endSnap.writes.length
  base_listMax :
    listMax (fun v => (encNat v).length)
      (gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
        (q.endSnap.writes.map RAMWriteEntry.addr)) ≤ (K_w + 1) * QS q
  start_listMax :
    listMax (fun o => (encOption encNat o).length)
      (gatherByKey q.w (none : Option ℕ)
        (q.startSnap.writes.map fun e => (e.addr, some e.val))
        (q.endSnap.writes.map RAMWriteEntry.addr)) ≤ (K_w + 1) * QS q
  endAddrs_listMax :
    listMax (fun a => (encNat a).length)
      (q.endSnap.writes.map RAMWriteEntry.addr) ≤ (K_w + 1) * QS q

private theorem encNat_le_of_fits {r K_w : ℕ} {q : RAMBlockQuery r} {x : ℕ}
    (hw : q.w ≤ K_w * QS q) (hx : Fits q.w x) : (encNat x).length ≤ (K_w + 2) * QS q :=
  (length_encNat_le_of_lt_two_pow hx).trans (hw.trans (by nlinarith [Nat.succ_pos (QN q).size]))

private theorem ramBlockInitTable_gathers_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ,
      QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then
          q.endSnap.writes.map RAMWriteEntry.addr else []) (encList encNat) D ∧
      QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then
          gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
            (q.endSnap.writes.map RAMWriteEntry.addr) else []) (encList encNat) D ∧
      QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then
          gatherByKey q.w (none : Option ℕ)
            (q.startSnap.writes.map fun e => (e.addr, some e.val))
            (q.endSnap.writes.map RAMWriteEntry.addr) else [])
        (encList (encOption encNat)) D := by
  obtain ⟨Dg, hg0⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Dm1, hDm1, hendAddrs⟩ := qcomp_streamMap_writes (K_w := K_w) hg0 (qlin_endWrites r)
    q_endWrites_enc_le (f := RAMWriteEntry.addr)
    ((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').of_enc_eq fun _ => rfl)
    fun q h => let hok := (ramBlockStaticGuard_iff q).mp h
      listMax_encRAMWriteEntry_le hok.w_le hok.end_wf.addr_fit hok.end_wf.val_fit
  have hg := qcomp_lift hDm1 hg0
  obtain ⟨Dm2, hDm2, hstPairs⟩ := qcomp_streamMap_writes (K_w := K_w) hg (qlin_startWrites r)
    q_startWrites_enc_le (f := fun e => (e.addr, some e.val))
    (((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').prod
      ((MultiTapeTM.ComputableInPolyTime.optionSome encNat).comp
        (encRAMWriteEntry_val_polyTime MultiTapeTM.ComputableInPolyTime.id'))).of_enc_eq
      fun _ => rfl) fun q h => let hok := (ramBlockStaticGuard_iff q).mp h
      listMax_encRAMWriteEntry_le hok.w_le hok.start_wf.addr_fit hok.start_wf.val_fit
  have hg_m := qcomp_lift hDm2 hg
  have hend_m := qcomp_lift hDm2 hendAddrs
  have hend_bd : ∀ q : RAMBlockQuery r, ramBlockStaticGuard A_pow B_pow K_w q = true →
      ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, (encNat a).length ≤ (K_w + 2) * QS q :=
    fun q h _ ha => let ⟨e, he, h'⟩ := List.mem_map.mp ha
      h' ▸ encNat_le_of_fits ((ramBlockStaticGuard_iff q).mp h).w_le
        (((ramBlockStaticGuard_iff q).mp h).end_wf.addr_fit e he)
  obtain ⟨Dgbk, _, hgbk⟩ := qcomp_gatherByKey (K_w := K_w) (none : Option ℕ) hg_m hstPairs
    hend_m (fun q h => ((ramBlockStaticGuard_iff q).mp h).w_le)
    (fun q _ => by simpa using q_startWrites_len_le q)
    (fun q _ => by simpa using q_endWrites_len_le q)
    (fun q h _ hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      have hok := (ramBlockStaticGuard_iff q).mp h
      refine ⟨encNat_le_of_fits hok.w_le (hok.start_wf.addr_fit e he), ?_⟩
      have := (length_encNat_le_of_lt_two_pow (hok.start_wf.val_fit e he)).trans hok.w_le
      rw [encOption_some, List.length_cons]
      nlinarith [Nat.succ_pos (QN q).size]) hend_bd
  have htab_g : QComp (fun q : RAMBlockQuery r =>
      if ramBlockStaticGuard A_pow B_pow K_w q then q.inputTotalLen :: q.inputPrefix else [])
      (encList encNat) Dm2 :=
    qcomp_ite hg_m (qcomp_of_lin (weaken_same (T' := QN)
      ((MultiTapeTM.ComputableInOWithOutput.delimit' (encRAMBlockQuery_inputTotalLen_inO r)).append
        (encRAMBlockQuery_inputPrefix_inO r) fun _ => (encList_cons encNat _ _).symm) 4 fun q => by
        have := encRAMBlockQuery_inputTotalLen_length_le r q
        have := encRAMBlockQuery_inputPrefix_length_le r q
        dsimp only [QN]
        omega)) (qcomp_const [] Dm2)
  obtain ⟨Dgbi, hDgbi, hgbi⟩ := qcomp_gatherByIndex (K_w := K_w) 0 hg_m htab_g hend_m
    (fun q h => ((ramBlockStaticGuard_iff q).mp h).w_le)
    (fun q _ => by simpa using Nat.succ_le_succ (q_inputPrefix_len_le q))
    (fun q _ => by simpa using q_endWrites_len_le q)
    (fun q h v hv =>
      let hok := (ramBlockStaticGuard_iff q).mp h
      encNat_le_of_fits hok.w_le
        ((List.mem_cons.mp hv).elim (fun he => he ▸ hok.inputTotalLen_fits)
          (hok.inputPrefix_fits v))) hend_bd
  let D := max Dgbi Dgbk
  exact ⟨D, qcomp_lift (le_trans hDgbi (le_max_left _ _)) hend_m,
    qcomp_lift (le_max_left _ _) hgbi, qcomp_lift (le_max_right _ _) hgbk⟩

private theorem ramBlockInitTable_gather_bounds {r A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r)
    (h : ramBlockStaticGuard A_pow B_pow K_w q = true) :
    InitTableGatherBounds K_w q := by
  have hok := (ramBlockStaticGuard_iff q).mp h
  have hw_le : q.w ≤ (K_w + 1) * QS q :=
    hok.w_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ K_w))
  have hend_lt : ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, a < 2 ^ q.w := fun _ ha =>
    let ⟨e, he, h'⟩ := List.mem_map.mp ha; h' ▸ hok.end_wf.addr_fit e he
  have hgbi_eq := gatherByIndex_eq q.w 0 (q.inputTotalLen :: q.inputPrefix)
    (q.endSnap.writes.map RAMWriteEntry.addr)
    (Nat.succ_le_of_lt (lt_of_le_of_lt hok.inputPrefix_len_le hok.inputTotalLen_fits)) hend_lt
  have hgbk_eq := gatherByKey_eq q.w (none : Option ℕ)
    (q.startSnap.writes.map fun e => (e.addr, some e.val))
    (q.endSnap.writes.map RAMWriteEntry.addr)
    (by
      rw [List.map_map]
      exact nodup_map_addr_of_strictlySorted _ hok.start_wf.writes_sorted)
    (fun _ hp => let ⟨e, he, h'⟩ := List.mem_map.mp hp; h' ▸ hok.start_wf.addr_fit e he) hend_lt
  refine ⟨by simp [hgbi_eq], by simp [hgbk_eq], ?_, ?_, ?_⟩
  · rw [hgbi_eq]
    refine listMax_le fun _ hv => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    refine (length_encNat_le_of_lt_two_pow ?_).trans hw_le
    cases a with
    | zero => exact hok.inputTotalLen_fits
    | succ j =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      cases hg0 : q.inputPrefix[j]? with
      | none => exact Nat.two_pow_pos q.w
      | some x => exact hok.inputPrefix_fits x (List.mem_of_getElem? hg0)
  · rw [hgbk_eq]
    refine listMax_le fun _ ho => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    cases hf0 :
        (q.startSnap.writes.map fun e => (e.addr, some e.val)).find? (fun p => p.1 == a) with
    | none => simp [encOption_none]
    | some p =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf0)
      have := (length_encNat_le_of_lt_two_pow (hok.start_wf.val_fit e he)).trans hok.w_le
      simp only [Option.elim_some, encOption_some, List.length_cons]
      nlinarith [Nat.succ_pos (QN q).size]
  · refine listMax_le fun _ ha => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (length_encNat_le_of_lt_two_pow (hok.end_wf.addr_fit e he)).trans hw_le

private theorem ramBlockInitTable_guarded_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else [])
      (encList encRAMWriteEntry) D := by
  obtain ⟨D0, hendAddrs, hbase, hstart⟩ := ramBlockInitTable_gathers_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Dz1, hD0z, hinitVals⟩ := qcomp_zipWith (K := K_w + 1)
    (fun p : ℕ × Option ℕ => p.2.getD p.1)
    ((MultiTapeTM.ComputableInPolyTime.optionGetD encNat).comp
      ((MultiTapeTM.ComputableInPolyTime.snd _ _).prod (MultiTapeTM.ComputableInPolyTime.fst _ _)))
    hbase hstart
    (fun q h => (ramBlockInitTable_gather_bounds q h).base_length ▸ q_endWrites_len_le q)
    (fun q h => (ramBlockInitTable_gather_bounds q h).start_length ▸ q_endWrites_len_le q)
    (fun q h => (ramBlockInitTable_gather_bounds q h).base_listMax)
    (fun q h => (ramBlockInitTable_gather_bounds q h).start_listMax)
  obtain ⟨D2, _, htbl⟩ := qcomp_zipWith (K := K_w + 1)
    (fun p : ℕ × ℕ => (⟨p.1, p.2⟩ : RAMWriteEntry))
    (encRAMWriteEntry_mk_polyTime (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.snd _ _))
    (qcomp_lift hD0z hendAddrs) hinitVals
    (fun q _ => by simpa using q_endWrites_len_le q)
    (fun q h => by
      have hgb := ramBlockInitTable_gather_bounds q h
      simpa [List.length_zipWith, hgb.base_length, hgb.start_length] using q_endWrites_len_le q)
    (fun q h => (ramBlockInitTable_gather_bounds q h).endAddrs_listMax)
    (fun q h => listMax_le fun _ hv => by
      have hgb := ramBlockInitTable_gather_bounds q h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hi' : i < q.endSnap.writes.length := by
        simpa [List.length_zipWith, hgb.base_length, hgb.start_length] using hi
      rw [List.getElem_zipWith]
      cases hsv : (gatherByKey q.w (none : Option ℕ)
          (q.startSnap.writes.map fun e => (e.addr, some e.val))
          (q.endSnap.writes.map RAMWriteEntry.addr))[i]'(hgb.start_length ▸ hi') with
      | none =>
        exact (le_listMax (f := fun v => (encNat v).length)
          (List.getElem_mem (hgb.base_length ▸ hi'))).trans hgb.base_listMax
      | some x =>
        have hmx := (le_listMax (f := fun o => (encOption encNat o).length)
          (List.getElem_mem (hgb.start_length ▸ hi'))).trans hgb.start_listMax
        exact Nat.le_of_succ_le (by simpa [hsv, encOption_some] using hmx))
  exact ⟨D2, htbl.of_enc_eq fun _ => rfl⟩

end InitTableComplexity

/-! ### 2. Trajectory bounds, counted iteration, and `ramBlockLang_compl_mem_RAMTISP` -/

section DeciderComplexity

private theorem ramBlockDecider_pc_lt_inO {r : ℕ} (p : Program .additive r) :
    ∃ d_pc : ℕ,
      QComp (fun q : RAMBlockQuery r => decide (q.startSnap.pc < p.length)) encBool d_pc :=
  qcomp_size_screen (K := p.length.size + 1) (qlin_startPC r)
    (fun q => (encRAMSparseSnapshot_pc_length_le r q.startSnap).trans
      (encRAMBlockQuery_startSnap_length_le r q))
    (MultiTapeTM.ComputableInPolyTime.binary_le' (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.const p.length.size))
    (MultiTapeTM.ComputableInPolyTime.binary_lt' (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.const p.length))
    (fun _ h => decide_eq_true (Nat.size_le_size (of_decide_eq_true h).le))
    (fun q h => (of_decide_eq_true h).trans (by nlinarith [Nat.succ_pos (QN q).size]))

private def ramBlockRunCond {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : Bool :=
  ramBlockStaticGuard A_pow B_pow K_w q && !(q.steps == 0) && decide (q.startSnap.pc < p.length)

private def ramBlockRunSteps {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : ℕ :=
  if ramBlockRunCond p A_pow B_pow K_w q then q.steps else 0

private def ramBlockInitSt {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : BlockSimState :=
  if ramBlockRunCond p A_pow B_pow K_w q then
    ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc, List.ofFn q.startSnap.regs,
      if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else []⟩
  else default

private def ramBlockSimWidthConst {r : ℕ} (p : Program .additive r) (K_w : ℕ) : ℕ :=
  (2 * r + 8) * K_w + maxProgPC (progToFlat p) + 2 * r + 32

private def ramBlockSimEncConst {r : ℕ} (p : Program .additive r) (K_w : ℕ) : ℕ :=
  32 * ramBlockSimWidthConst p K_w + 64

/-- Uniform width, encoding-length, and list-length bounds for a simulated `BlockSimState`. -/
private structure BlockTrajBounds {r : ℕ} (p : Program .additive r) (K_w : ℕ)
    (q : RAMBlockQuery r) (st : BlockSimState) : Prop where
  simWidth_le : simWidth st ≤ ramBlockSimWidthConst p K_w * QS q
  enc_length_le : (encBlockSimState st).length ≤ ramBlockSimEncConst p K_w * ((QN q + 1) * QS q)
  lists_length_le : st.inputPrefix.length + st.memTable.length ≤ 2 * QN q

private theorem ramBlockDecider_traj_bounds {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) (k : ℕ)
    (hk : k ≤ ramBlockRunSteps p A_pow B_pow K_w q) :
    BlockTrajBounds p K_w q
      ((blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)) := by
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  by_cases hrc : ramBlockRunCond p A_pow B_pow K_w q = true
  · have ⟨⟨hg_t, _⟩, hpc_lt⟩ : (ramBlockStaticGuard A_pow B_pow K_w q = true ∧
        ¬q.steps = 0) ∧ q.startSnap.pc < p.length := by simpa [ramBlockRunCond] using hrc
    have hok := (ramBlockStaticGuard_iff q).mp hg_t
    have hw_le : q.w ≤ K_w * QS q := hok.w_le
    have hinv₀ : BlockSimInv q (ramBlockInitSt p A_pow B_pow K_w q)
        (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix) := by
      simpa [ramBlockInitSt, hrc, hg_t] using ramBlockInitState_inv q hok.inputTotalLen_fits
        hok.inputPrefix_len_le hok.inputPrefix_fits hok.start_wf hok.end_wf hok.addrSet_subset
    have hbd := blockSimStep_iter_bounds (p := p) hok.end_wf (ramBlockInitSt p A_pow B_pow K_w q) _
      hinv₀ (by
        simp only [RAMSparseSnapshot.toStatePref, maxProgPC, progToFlat, List.length_map]
        omega) k
    set st := (blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)
    have hlen_p := q_inputPrefix_len_le q
    have hlen_e := q_endWrites_len_le q
    have hsw_le : simWidth st ≤ ramBlockSimWidthConst p K_w * QS q := by
      have := size_le_mul_of_le_mul hS1 hw_le
      have hregs_enc : (encList encNat st.regs).length ≤ r * (2 * (K_w * QS q) + 1) := by
        have hl := length_encList_le encNat st.regs (b := K_w * QS q) fun v hv =>
          (length_encNat_le_of_lt_two_pow (hbd.regs_fit v hv)).trans hw_le
        rwa [hbd.regs_length] at hl
      have := listMax_le (f := fun v => (encNat v).length) fun v hv =>
        (length_encNat_le_of_lt_two_pow (hok.inputPrefix_fits v hv)).trans hw_le
      have := listMax_encRAMWriteEntry_le hw_le hbd.memTable_addr_fit hbd.memTable_val_fit
      have : q.inputTotalLen.size ≤ K_w * QS q :=
        (Nat.size_le.mpr hok.inputTotalLen_fits).trans hw_le
      have : st.pc.size ≤ maxProgPC (progToFlat p) := (Nat.size_le_self _).trans hbd.pc_le
      have : q.inputPrefix.length.size ≤ QS q := (Nat.size_le_size hlen_p).trans (Nat.le_succ _)
      unfold simWidth ramBlockSimWidthConst
      rw [hbd.w_eq, hbd.inputTotalLen_eq, hbd.inputPrefix_eq]
      nlinarith
    have hbs_le : (encBlockSimState st).length ≤ ramBlockSimEncConst p K_w * ((QN q + 1) * QS q) :=
        by
      simp only [encBlockSimState_apply, encBlockSimStateFields, length_encProd, encNat_apply,
        Nat.size_eq_bits_len]
      have := encBool_length_le_two st.ok
      have hsw' := hsw_le
      unfold simWidth at hsw'
      have := (length_encList_le_of_listMax encNat st.inputPrefix
        (b := ramBlockSimWidthConst p K_w * QS q) (by omega)).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hbd.inputPrefix_eq ▸ hlen_p)))
      have := (length_encList_le_of_listMax encRAMWriteEntry st.memTable
        (b := ramBlockSimWidthConst p K_w * QS q) (by omega)).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hbd.memTable_length ▸ hlen_e)))
      unfold ramBlockSimEncConst
      nlinarith
    exact ⟨hsw_le, hbs_le,
      (Nat.add_le_add (hbd.inputPrefix_eq ▸ hlen_p) (hbd.memTable_length ▸ hlen_e)).trans_eq
        (two_mul _).symm⟩
  · simp only [Bool.not_eq_true] at hrc
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by simpa [ramBlockRunSteps, hrc] using hk)
    subst hk0
    simp only [Function.iterate_zero, id_eq, ramBlockInitSt, hrc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(by decide : simWidth default = 1) ▸
        Nat.mul_pos (Nat.le_trans (by decide : 1 ≤ 32) (Nat.le_add_left 32 _)) hS1,
      (by decide : (encBlockSimState default).length ≤ 64).trans ((Nat.le_add_left 64 _).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hS1))),
      by simp [default]⟩

private theorem ramBlockDecider_iter_inO {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D_it K_bs : ℕ, 0 < K_bs ∧
      TMCompO (fun q : RAMBlockQuery r =>
          (blockSimStep (progToFlat p))^[ramBlockRunSteps p A_pow B_pow K_w q]
            (ramBlockInitSt p A_pow B_pow K_w q))
        (encRAMBlockQuery r) encBlockSimState
        (fun q => QT D_it q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1)) (QT D_it) ∧
      (∀ q : RAMBlockQuery r,
        (encBlockSimState ((blockSimStep (progToFlat p))^[ramBlockRunSteps p A_pow B_pow K_w q]
          (ramBlockInitSt p A_pow B_pow K_w q))).length ≤ K_bs * ((QN q + 1) * QS q)) ∧
      QComp (ramBlockStaticGuard (r := r) A_pow B_pow K_w) encBool D_it ∧
      QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else [])
        (encList encRAMWriteEntry) D_it ∧
      QComp (fun q : RAMBlockQuery r => decide (q.startSnap.pc < p.length)) encBool D_it := by
  obtain ⟨Dg, hg⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Di, hinitTbl⟩ := ramBlockInitTable_guarded_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨d_pc, hpc_lt⟩ := ramBlockDecider_pc_lt_inO p
  obtain ⟨d_step, hstep⟩ := computableInO_blockSimStep (progToFlat p)
  have hNot :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool) Bool.not).inO_one
  let D_rc := max Dg d_pc
  have hrunCond : QComp (ramBlockRunCond p A_pow B_pow K_w) encBool D_rc :=
    (qcomp_and (qcomp_and (qcomp_lift (le_max_left _ _) hg)
      (qcomp_of_lin (hNot.comp_linear (qlin_stepsIsZero r))))
      (qcomp_lift (le_max_right _ _) hpc_lt)).of_enc_eq fun _ => rfl
  let rs := ramBlockRunSteps p A_pow B_pow K_w
  have hrunSteps : QComp rs encNat D_rc :=
    qcomp_ite hrunCond (qcomp_of_lin (encRAMBlockQuery_steps_inO r)) (qcomp_const 0 D_rc)
  let D_init := max D_rc Di
  have hinitSt : QComp (ramBlockInitSt p A_pow B_pow K_w) encBlockSimState D_init :=
    qcomp_ite (qcomp_lift (D := D_init) (le_max_left _ _) hrunCond)
      (weaken_same (T' := QT D_init) (encBlockSimState_mk_inO (qcomp_const true D_init)
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_w_inO r))
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_inputTotalLen_inO r))
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_inputPrefix_inO r))
        (qcomp_of_lin (D := D_init) (qlin_startPC r))
        (qcomp_of_lin (D := D_init) (qlin_startRegs r))
        (qcomp_lift (D := D_init) (le_max_right _ _) hinitTbl)) 8 fun _ => by omega)
      (qcomp_const default D_init)
  let K_sw : ℕ := ramBlockSimWidthConst p K_w
  let K_bs : ℕ := ramBlockSimEncConst p K_w
  let R_it (q : RAMBlockQuery r) : ℕ := (K_bs + 3 * K_sw ^ d_step) * QT (d_step + 1) q
  let B_it (q : RAMBlockQuery r) : ℕ := K_bs * ((QN q + 1) * QS q)
  have hstep_bd : ∀ q k, k ≤ rs q →
      let st := (blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)
      (encBlockSimState st).length + (st.inputPrefix.length + st.memTable.length + 1) *
        (simWidth st) ^ d_step ≤ R_it q := fun q k hk => by
    have htb := ramBlockDecider_traj_bounds p q k hk
    have hsw : simWidth _ ≤ K_sw * QS q := htb.simWidth_le
    have hlen := htb.lists_length_le
    exact (Nat.add_le_add
      (htb.enc_length_le.trans (Nat.mul_le_mul_left K_bs
        (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) (QS q)))))
      ((Nat.mul_le_mul (by omega : _ + _ + 1 ≤ 3 * (QN q + 1))
        (((Nat.pow_le_pow_left hsw d_step).trans_eq (mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.le_add_left 1 _) (Nat.le_add_right d_step 1))))).trans_eq
        (by ring : _ = 3 * K_sw ^ d_step * QT (d_step + 1) q))).trans_eq (add_mul _ _ _).symm
  have hiter :=
    MultiTapeTM.ComputableInOWithOutput.iterate (R := R_it) (Q := R_it) (B := B_it) hrunSteps
    hinitSt hstep hstep_bd hstep_bd fun q k hk =>
      (ramBlockDecider_traj_bounds p q k hk).enc_length_le
  let D_it := max D_init (d_step + 1) + 2
  let M_it := K_bs + 3 * K_sw ^ d_step + 2 * B_pow + 8
  let C_it := 32 * M_it ^ 2 + 32
  have hbd (q : RAMBlockQuery r) :
      (QT D_rc q + QT D_init q + (rs q + 1) * (R_it q + B_it q + ((encNat (rs q)).length + 1) ^ 2) ≤
        C_it * (QT D_it q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1) + 1)) ∧
      (QT D_rc q + QT D_init q + R_it q + B_it q + (encNat (rs q)).length ≤
        C_it * (QT D_it q + 1)) := by
    set F := Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1
    have hS1 : 1 ≤ QS q := Nat.succ_pos _
    have hrun_le : rs q + 1 ≤ F ∧ (encNat (rs q)).length + 1 ≤ M_it * QS q := by
      dsimp only [rs, ramBlockRunSteps, F]
      split_ifs with hrc
      · simp only [ramBlockRunCond, Bool.and_eq_true] at hrc
        have hpow := ((ramBlockStaticGuard_iff q).mp hrc.1.1).steps_le
        refine ⟨Nat.add_le_add_right ((Nat.le_nthRoot_iff hA.ne').2 hpow) 1, ?_⟩
        rw [encNat_apply, Nat.size_eq_bits_len]
        have := (size_le_of_pow_le_pow hA hpow).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left B_pow (size_qn_succ_le_qs q)) 2)
        simp only [M_it, add_mul, mul_assoc]
        omega
      · simp only [encNat_apply, Nat.zero_bits, List.length_nil]
        exact ⟨Nat.succ_pos _, Nat.mul_pos (Nat.le_add_left 8 _ |>.trans' (by decide)) hS1⟩
    have hR_le : R_it q ≤ M_it ^ 2 * QT D_it q := Nat.mul_le_mul
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_self_pow two_ne_zero _)))
      (qt_mono (le_trans (le_max_right _ _) (Nat.le_add_right _ 2)) q)
    have hB_le : B_it q ≤ R_it q := Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) (QS q)))
    have hcnt_sq : ((encNat (rs q)).length + 1) ^ 2 ≤ M_it ^ 2 * QT D_it q :=
      ((Nat.pow_le_pow_left hrun_le.2 2).trans_eq (mul_pow _ _ _)).trans
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hS1 (Nat.le_add_left 2 _)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    have hcnt_lin := (Nat.le_self_pow two_ne_zero _).trans hcnt_sq
    have hiter_tm : _ ≤ 3 * (M_it ^ 2 * (QT D_it q * F)) :=
      (Nat.mul_le_mul hrun_le.1 (Nat.add_le_add (Nat.add_le_add hR_le (hB_le.trans hR_le))
        hcnt_sq)).trans_eq (by ring)
    have hD_in : D_init ≤ D_it := le_trans (le_max_left _ _) (Nat.le_add_right _ 2)
    have := qt_mono ((le_max_left _ _).trans hD_in) q
    have := qt_mono hD_in q
    have hTF : QT D_it q ≤ QT D_it q * F := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    dsimp only [C_it]
    have hmul (x : ℕ) : (32 * M_it ^ 2 + 32) * (x + 1) =
        32 * (M_it ^ 2 * x) + 32 * x + 32 * M_it ^ 2 + 32 := by ring
    rw [hmul, hmul]
    exact ⟨by omega, by omega⟩
  exact ⟨D_it, K_bs, Nat.le_trans (by decide : 1 ≤ 64) (Nat.le_add_left 64 _),
    hiter.mono C_it (fun q => (hbd q).1) (fun q => (hbd q).2),
    fun q => (ramBlockDecider_traj_bounds p q _ le_rfl).enc_length_le,
    qcomp_lift (by omega) hg, qcomp_lift (by omega) hinitTbl, qcomp_lift (by omega) hpc_lt⟩

private theorem ramBlockInitTable_encLen_le {r : ℕ} {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) :
    (encList encRAMWriteEntry
      (if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else [])).length ≤
      (6 * K_w + 4) * ((QN q + 1) * QS q) := by
  split_ifs with h
  · have hok := (ramBlockStaticGuard_iff q).mp h
    have hinv := ramBlockInitState_inv q hok.inputTotalLen_fits hok.inputPrefix_len_le
      hok.inputPrefix_fits hok.start_wf hok.end_wf hok.addrSet_subset
    have hlen_m : (ramBlockInitTable q).length = q.endSnap.writes.length := by
      simpa using congrArg List.length hinv.memTable_addrs
    have hl := length_encList_le encRAMWriteEntry (ramBlockInitTable q) (b := 3 * (K_w * QS q) + 1)
      fun e he => by
        obtain ⟨e', he', hea⟩ :=
          List.mem_map.mp (hinv.memTable_addrs ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
        have := hok.w_le
        exact (length_encRAMWriteEntry_le q.w e (hea ▸ hok.end_wf.addr_fit e' he')
          (hinv.memTable_vals e he ▸ hinv.bounded.2 e.addr)).trans (by dsimp only [QS, QN]; omega)
    rw [hlen_m] at hl
    exact hl.trans ((Nat.mul_le_mul ((q_endWrites_len_le q).trans (Nat.le_add_right _ 1))
      (by nlinarith [Nat.succ_pos (QN q).size])).trans_eq
      (mul_left_comm (QN q + 1) (6 * K_w + 4) (QS q)))
  · simp

private theorem length_encSnapTriple_le {pc : ℕ} {regs : List ℕ} {ws : List RAMWriteEntry}
    {ca cb cc B K : ℕ} (hB : 1 ≤ B) (hK : 2 * ca + 2 * cb + cc + 4 ≤ K)
    (ha : (encNat pc).length ≤ ca * B) (hb : (encList encNat regs).length ≤ cb * B)
    (hc : (encList encRAMWriteEntry ws).length ≤ cc * B) :
    (encProd encNat (encProd (encList encNat) (encList encRAMWriteEntry))
      (pc, regs, ws)).length ≤ K * B := by
  simp only [length_encProd]
  have h1 : (2 * ca + 2 * cb + cc + 4) * B ≤ K * B := Nat.mul_le_mul_right B hK
  have h2 : (2 * ca + 2 * cb + cc + 4) * B = 2 * (ca * B) + 2 * (cb * B) + cc * B + 4 * B := by
    ring
  omega

private theorem ramBlockDecider_inO {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D : ℕ, TMCompO (ramBlockDecider p A_pow B_pow K_w) (encRAMBlockQuery r) encBool
      (fun q => QT D q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1)) (QT D) := by
  obtain ⟨D_it, K_bs, _, hiter, hfin_bd, hg, hinitTbl, hpc_lt⟩ :=
    ramBlockDecider_iter_inO p (A_pow := A_pow) (B_pow := B_pow) (K_w := K_w) hA
  let F (q : RAMBlockQuery r) : ℕ := Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1
  have hF1 : ∀ q, 1 ≤ F q := fun _ => Nat.succ_pos _
  let K_sz := max (5 * K_bs + 4) (6 * K_w + 12)
  have hK4 : 4 ≤ K_sz := by dsimp only [K_sz]; omega
  have h1F : ∀ {D β} {encB : β ↪ List Bool} {f : RAMBlockQuery r → β},
      QComp f encB D → TMCompO f (encRAMBlockQuery r) encB (fun q => QT D q * F q) (QT D) :=
    fun hf => hf.mono_le (fun q => Nat.le_mul_of_pos_right _ (hF1 q)) fun _ => le_rfl
  have hendTrip := qcomp_prod (D := D_it) (qcomp_of_lin (qlin_endPC r))
    (qcomp_prod (qcomp_of_lin (qlin_endRegs r)) (qcomp_of_lin (qlin_endWrites r)))
  have hstartTrip := qcomp_prod (qcomp_of_lin (qlin_startPC r))
    (qcomp_prod (qcomp_of_lin (qlin_startRegs r)) hinitTbl)
  have hfinTrip := ((encBlockSimState_pc_inO.comp_linear hiter).prod
    ((encBlockSimState_regs_inO.comp_linear hiter).prod
      (encBlockSimState_memTable_inO.comp_linear hiter))).mono
    (T' := fun q => QT D_it q * F q) (S' := QT D_it) 4
    (fun _ => by dsimp only [F]; omega) (fun _ => by omega)
  have hlhs := ((h1F (qcomp_of_lin (D := D_it) (qlin_stepsIsZero r))).ite
    (h1F hstartTrip) hfinTrip).mono (T' := fun q => QT D_it q * F q) (S' := QT D_it) 4
    (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  have h1B (q : RAMBlockQuery r) : 1 ≤ (QN q + 1) * QS q :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hQB (q : RAMBlockQuery r) : QN q ≤ 1 * ((QN q + 1) * QS q) := by
    simpa only [one_mul] using (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨D, hD_it, heq⟩ := qcomp_fastEq hF1 hK4 hlhs hendTrip
    (fun q => by
      dsimp only [Function.comp_apply]
      by_cases h0 : (q.steps == 0) = true
      · simp only [h0, ↓reduceIte]
        exact length_encSnapTriple_le (h1B q) (by dsimp only [K_sz]; omega)
          ((encRAMSparseSnapshot_pc_length_le r _).trans
            ((encRAMBlockQuery_startSnap_length_le r q).trans (hQB q)))
          ((encRAMSparseSnapshot_regs_length_le r _).trans
            ((encRAMBlockQuery_startSnap_length_le r q).trans (hQB q)))
          (ramBlockInitTable_encLen_le q)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact length_encSnapTriple_le (h1B q) (by dsimp only [K_sz]; omega)
          ((encBlockSimState_pc_length_le _).trans (hfin_bd q))
          ((encBlockSimState_regs_length_le _).trans (hfin_bd q))
          ((encBlockSimState_memTable_length_le _).trans (hfin_bd q)))
    (fun q => length_encSnapTriple_le (h1B q) (by dsimp only [K_sz]; omega)
      ((encRAMSparseSnapshot_pc_length_le r _).trans
        ((encRAMBlockQuery_endSnap_length_le r q).trans (hQB q)))
      ((encRAMSparseSnapshot_regs_length_le r _).trans
        ((encRAMBlockQuery_endSnap_length_le r q).trans (hQB q)))
      ((q_endWrites_enc_le q).trans (hQB q)))
  have hfinOk := (encBlockSimState_ok_inO.comp_linear hiter).mono_le
    (fun q => Nat.mul_le_mul_right _ (qt_mono hD_it q)) (qt_mono hD_it)
  have hdecFull := (h1F (qcomp_lift hD_it hg)).ite
    ((h1F (qcomp_of_lin (D := D) (qlin_stepsIsZero r))).ite heq
      ((h1F (qcomp_lift hD_it hpc_lt)).ite (hfinOk.and' heq)
        (h1F (qcomp_const false D)))) (h1F (qcomp_const false D))
  refine ⟨D, (hdecFull.of_enc_eq fun q => congrArg encBool (by
    dsimp only [Function.comp_apply, ramBlockDecider]
    by_cases h1 : ramBlockStaticGuard A_pow B_pow K_w q = true
    · cases hst0 : q.steps with
      | zero =>
        rw [Bool.eq_iff_iff]
        simp [h1, and_assoc]
      | succ m =>
        by_cases hpc : q.startSnap.pc < p.length
        · have hrc : ramBlockRunCond p A_pow B_pow K_w q = true := by
            simp [ramBlockRunCond, h1, hst0, hpc]
          simp only [h1, ↓reduceIte, ramBlockRunSteps, ramBlockInitSt, hrc, hst0,
            beq_eq_false_iff_ne.2 (Nat.succ_ne_zero m), Bool.false_eq_true, decide_eq_true hpc]
          generalize (blockSimStep (progToFlat p))^[m + 1] _ = fin
          rw [Bool.eq_iff_iff]
          simp [and_assoc]
        · simp [h1, hpc]
    · simp [h1])).mono 32
    (fun _ => by
      dsimp only [F]
      split_ifs <;> omega)
    (fun _ => by split_ifs <;> omega)⟩

end DeciderComplexity

/-- **Complexity of `(RAMBlockLang p A_pow B_pow K_w)ᶜ`:** on queries of encoded length `N`, the
complement of `RAMBlockLang` is decided in `RAMTISP .additive` in time
`O((N + 1) * (N.size + 1) ^ D * (⌊(N + 1) ^ (B_pow / A_pow)⌋ + 1))` and space
`O((N + 1) * (N.size + 1) ^ D)`. -/
theorem ramBlockLang_compl_mem_RAMTISP {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D : ℕ, (RAMBlockLang p A_pow B_pow K_w)ᶜ ∈
      RAMTISP .additive (encRAMBlockQuery r)
        (fun N => (N + 1) * (N.size + 1) ^ D * (Nat.nthRoot A_pow ((N + 1) ^ B_pow) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ D) := by
  obtain ⟨D, hdec⟩ := ramBlockDecider_inO p (A_pow := A_pow) (B_pow := B_pow) (K_w := K_w) hA
  have hTISP : RAMBlockLang p A_pow B_pow K_w ∈
      TISP (encRAMBlockQuery r)
        (fun N => (N + 1) * (N.size + 1) ^ D * (Nat.nthRoot A_pow ((N + 1) ^ B_pow) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ D) :=
    mem_TISP_iff_computableInO.mpr <| hdec.of_enc_eq fun q => congrArg encBool (by
      rw [Bool.eq_iff_iff]
      simp [indicator, ramBlockDecider_iff])
  have hpoly : Cslib.PolynomiallyBounded (fun N : ℕ => (N + 1) * (N.size + 1) ^ D) :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨1, D + 1, fun N => by
      have hsz : N.size + 1 ≤ N + 1 := Nat.add_le_add_right (Nat.size_le_self N) 1
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz D)).trans_eq
        (by rw [one_mul, pow_succ, Nat.mul_comm])⟩
  exact ⟨D, compl_mem_RAMTISP (TISP_subset_RAMTISP_additive hpoly hTISP)⟩

end Cslib.WordRAM
