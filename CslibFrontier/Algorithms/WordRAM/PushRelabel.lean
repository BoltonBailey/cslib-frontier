/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.PushRelabel.Core
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.PushRelabel.Discharge
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp

/-!
# Relabel-to-Front Maximum Flow in `O(|V|³)` Word-RAM Time

Lowers the executable Goldberg–Tarjan relabel-to-front maximum-flow algorithm
(`Cslib.Algorithms.Lean.MaxFlow.relabelToFrontDense`, [GoldbergTarjan1988], Sections 3–4;
[CLRS2009], Sections 26.4–26.5) to the standard-basis word RAM (`Cslib.WordRAM.Basis.standard`),
proving `O(n³)` instruction bounds for both scalar maximum-flow value (`Program.ComputesInTime`)
and joint value + minimum `s`–`t` gap cut + maximum-flow matrix output
(`Program.ComputesListInTime`).

## Input, workspace layout, and word bound

An instance (`Cslib.Algorithms.WordRAM.PushRelabel.Instance`) specifies `n : ℕ`, terminals
`s t : Fin n`, and an `n × n` integer capacity matrix `cap : Fin n → Fin n → ℕ`. Its word-list
encoding `Instance.encode` (`n :: s :: t :: flattenMatrix cap`, length `3 + n * n`) stores `n`, `s`,
`t` at addresses `1, 2, 3` and `cap u v` at `4 + u * n + v`.

For `s ≠ t`, the structured solver `solver` allocates contiguous arrays past the input:
* `baseF = 4 + n * n`: current preflow matrix `flow[u, v] ≤ maxCap` (`n * n` words);
* `baseE = 4 + 2 * n * n`: vertex excesses `(excess v).toNat ≤ n * maxCap` for `v ≠ s` (`n` words);
* `baseH = 4 + 2 * n * n + n`: vertex heights `height[v] ≤ 2 * n - 1` (`n` words);
* `baseC = 4 + 2 * n * n + 2 * n`: current-arc scan indices `cur[v] ≤ n` (`n` words);
* `baseO = 4 + 2 * n * n + 3 * n`: active-list vertex order `done ++ todo` (`n - 2` words);
* `outBase = 4 + 2 * n * n + 4 * n`: list output `[1 + n + n², value, cut[0..n), flow[0..n²)]`.

Every array address, counter, height, capacity, residual capacity (`≤ 2 * maxCap`), excess
(`≤ n * maxCap`), and flow value fits below `Instance.wordBound`, i.e. `O(log n + log maxCap)`
word width (`w = O(log n + log maxCap)`). Both inner `discharge` and outer move-to-front loops
execute via `ExecWithin.loop_potential` against the `PushRelabel` operation run and pure state
potentials `curPotential` and `rtfMeasure` of `RelabelToFront`, paying `O(1)` per push, vertex-list
step, and current-arc advance and `O(n)` per relabel scan/list-shift, yielding total time
`prTime n = 720 * n ^ 3 + 40` (`O(n³)`).

## Main definitions

* `Cslib.Algorithms.WordRAM.PushRelabel.Instance`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.toNetwork`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.maxCap`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.out`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.maxFlowValue`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.answerWords`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.encode`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.wordBound`.
* `Cslib.Algorithms.WordRAM.PushRelabel.prTime`,
  `Cslib.Algorithms.WordRAM.PushRelabel.outBase`,
  `Cslib.Algorithms.WordRAM.PushRelabel.acc`,
  `Cslib.Algorithms.WordRAM.PushRelabel.solver`,
  `Cslib.Algorithms.WordRAM.PushRelabel.program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.flowProgram`: `O(n³)` instruction budget, output
  registers (`14` and `31`), structured solver, list-output flat program (value, minimum gap
  cut, and flow), and scalar flow-value flat program over `Basis.standard`.

## Main results

* `Cslib.Algorithms.WordRAM.PushRelabel.Instance.isMaxFlow_out`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.isMinCut_out`: maximum-flow and minimum-cut
  correctness of `inst.out` when `inst.s ≠ inst.t`.
* `Cslib.Algorithms.WordRAM.PushRelabel.program_spec`,
  `Cslib.Algorithms.WordRAM.PushRelabel.computesListInTime_pushRelabel`: `O(n³)` list execution
  (`Program.ComputesListInTime`) outputting `inst.answerWords` at any width admitting
  `inst.wordBound`.
* `Cslib.Algorithms.WordRAM.PushRelabel.executes_maxFlowValue`,
  `Cslib.Algorithms.WordRAM.PushRelabel.computesInTime_maxFlowValue`: `O(n³)` scalar execution
  (`Program.ComputesInTime`) returning `inst.maxFlowValue`.
* `Cslib.Algorithms.WordRAM.PushRelabel.not_readsWidth_program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.isRandFree_program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.not_readsWidth_flowProgram`,
  `Cslib.Algorithms.WordRAM.PushRelabel.isRandFree_flowProgram`: width-independence and determinism.

## References

* [A. V. Goldberg and R. E. Tarjan,
  *A New Approach to the Maximum-Flow Problem*][GoldbergTarjan1988]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.PushRelabel

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network
open Cslib.Algorithms.Lean.MaxFlow.Network.Preflow
open Cslib.Algorithms.Lean.MaxFlow.Network.PushRelabel
open Cslib.Algorithms.Lean.MaxFlow.Network.RelabelToFront
open Cslib.Algorithms.WordRAM.PushRelabel.Internal

/-! ### Top-level Word-RAM solver and compiled programs -/

/-- Structured standard-basis Word-RAM relabel-to-front solver: writes
`[1 + n + n², maxFlowValue, cut..., flow...]` starting at `outBase` and leaves `maxFlowValue` in
register `acc` (`31`). -/
def solver : Code .standard 32 :=
  setupCode.seq (Code.branch (.eq rs rt) zeroOutCode
    (initNonTermCode.seq (outerCode.seq cutAndOutputCode)))

/-- Flat Word-RAM relabel-to-front program computing `inst.answerWords` (`[maxFlowValue,
cutIndicators..., flowMatrix...]`) via `ExecutesList`. -/
def program : Program .standard 32 :=
  solver.program outBase

/-- Flat Word-RAM relabel-to-front program computing scalar `inst.maxFlowValue` in register `acc`
via `Executes`. -/
def flowProgram : Program .standard 32 :=
  solver.program acc

/-! ### Local pure-to-machine helpers -/

section LocalHelpers

private theorem two_le_n_of_ne (inst : Instance) (hst : inst.s ≠ inst.t) : 2 ≤ inst.n := by
  simpa [Finset.card_pair hst] using Finset.card_le_univ ({inst.s, inst.t} : Finset (Fin inst.n))

private theorem initial_excess_eq (inst : Instance) (v : Fin inst.n) (hvs : v ≠ inst.s) :
    (Preflow.initial inst.toNetwork).excess v = inst.cap inst.s v := by
  unfold Preflow.excess Preflow.initial
  rw [Finset.sum_eq_single inst.toNetwork.s (fun _ _ hu => by simp [hu]) (by simp),
    Finset.sum_eq_zero fun _ _ => by simp [show v ≠ inst.toNetwork.s from hvs]]
  simp [Instance.toNetwork]

private theorem excess_sink_eq_value (inst : Instance) (f : inst.toNetwork.Preflow)
    (hst : inst.s ≠ inst.t) (hz : ∀ v, v ≠ inst.s → v ≠ inst.t → f.excess v = 0) :
    (f.toFlow hz).value = f.excess inst.t := by
  have hsum : ∑ v : Fin inst.n, f.excess v = 0 := by
    simp only [Preflow.excess, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]; omega
  rw [Fintype.sum_eq_add inst.s inst.t hst fun v hv => hz v hv.1 hv.2] at hsum
  simp only [Preflow.excess, Network.Flow.value, Network.Flow.netOut] at hsum ⊢
  change (∑ w : Fin inst.n, (f inst.s w : ℤ)) - ∑ u : Fin inst.n, (f u inst.s : ℤ) = _
  omega

private theorem rtfInv_length_eq {inst : Instance} {st : RTFState inst.toNetwork}
    (hinv : RTFInv (defaultAdj inst.n) st) (hst : inst.s ≠ inst.t) :
    (st.done ++ st.todo).length = inst.n - 2 := by
  rw [← List.toFinset_card_of_nodup hinv.nodup,
    show (st.done ++ st.todo).toFinset = (Finset.univ.erase inst.s).erase inst.t by
      ext v
      simpa [and_comm, Instance.toNetwork] using hinv.mem_iff v]
  finset_card

private theorem gapLevel_minimal {V : Type*} [Fintype V] {h : V → ℕ} {j : ℕ}
    (hj0 : 0 < j) (hj : ∀ v, h v ≠ j) :
    gapLevel h ≤ j := by
  unfold gapLevel
  cases hfind : (List.range (Fintype.card V)).find? (fun k => decide (0 < k ∧ ∀ v, h v ≠ k)) with
  | none => simp
  | some g =>
    obtain ⟨_, i, _, hig, hbef⟩ := List.find?_eq_some_iff_getElem.mp hfind
    by_contra hlt
    simpa [hj0, hj] using hbef j
      (by simp only [Option.getD_some, List.getElem_range] at hig hlt; omega)

private theorem outputList_eq_answerWords (inst : Instance) (mem : ℕ → ℕ)
    (hlen : mem (outAddr inst.n) = 1 + inst.n + inst.n * inst.n)
    (hval : mem (outAddr inst.n + 1) = inst.maxFlowValue)
    (hcut : ∀ v : Fin inst.n,
      mem (outAddr inst.n + 2 + v.val) = if v ∈ inst.out.cut then 1 else 0)
    (hflow : ∀ u v : Fin inst.n,
      mem (outAddr inst.n + 2 + inst.n + (u.val * inst.n + v.val)) = inst.out.flow u v) :
    outputList mem (outAddr inst.n) = inst.answerWords :=
  outputList_eq_iff.mpr ⟨hlen.trans inst.length_answerWords.symm, by
    rw [Instance.answerWords, Block.holdsList_cons_iff, Block.holdsList_append_iff]
    refine ⟨hval, fun ⟨i, hi⟩ => by
        simp only [List.length_map, List.length_finRange] at hi
        simpa [Block.read, Nat.add_assoc, hi] using hcut ⟨i, hi⟩,
      fun ⟨i, hi⟩ => ?_⟩
    have hi' : i < inst.n * inst.n := (List.length_flatMap_finRange _).symm ▸ hi
    let u : Fin inst.n := ⟨i / inst.n, Nat.div_lt_of_lt_mul hi'⟩
    let v : Fin inst.n := ⟨i % inst.n, Nat.mod_lt _ inst.s.pos⟩
    have hk : u.val * inst.n + v.val = i := by
      simpa [u, v, Nat.mul_comm] using Nat.div_add_mod i inst.n
    rw [Block.read, show outAddr inst.n + 1 + 1 +
          ((List.finRange inst.n).map (fun v => if v ∈ inst.out.cut then 1 else 0)).length + i =
          outAddr inst.n + 2 + inst.n + (u.val * inst.n + v.val) by
        simp only [List.length_map, List.length_finRange]; omega, hflow u v]
    exact (List.getElem_flatMap_finRange _ u v (hk ▸ hi)).symm.trans (getElem_congr_idx hk)⟩

private theorem WP.of_fillConst {w b k val : ℕ} {m : ℕ → ℕ}
    {base len vreg one idx addr : Fin 32} {x : Data 32} {Q : Data 32 → ℕ → Prop}
    (hm : x.mem = m) (hb : x.regs base = b) (hk : x.regs len = k)
    (hv : x.regs vreg = val) (h1 : x.regs one = 1)
    (hfit_end : Fits w (b + k)) (hfit_len : Fits w k)
    (hib : idx ≠ base := by decide) (hil : idx ≠ len := by decide)
    (hiv : idx ≠ vreg := by decide) (hio : idx ≠ one := by decide)
    (hab : addr ≠ base := by decide) (hal : addr ≠ len := by decide)
    (hav : addr ≠ vreg := by decide) (hao : addr ≠ one := by decide)
    (hai : addr ≠ idx := by decide)
    (hQ : ∀ r, Q (x.havoc (fillConst base len vreg one idx addr) r (fill m b k val))
      (5 * k + 3)) :
    WP w (fillConst base len vreg one idx addr) x Q := by
  obtain ⟨y, hy, -, -, hmem⟩ := fillConst_exec hib hil hiv hio hab hal hav hao hai h1
    (hb ▸ hk ▸ hfit_end) (hk ▸ hfit_len)
  have he := hy.within.eq_havoc
  rw [hmem, hm, hb, hk, hv] at he
  exact WP.of_execWithin (hk ▸ hy.within) (he ▸ hQ y.regs)

end LocalHelpers

/-! ### Initialization specifications -/

section Initialization

private theorem setupCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init inst.encode) y 20 ∧ CtxInv inst y := by
  have hfa := fits_addrBound hw
  wram_exec * [setupCode, Data.init_regs,
    show (Data.init inst.encode : Data 32).mem 1 = inst.n from rfl,
    show (Data.init inst.encode : Data 32).mem 2 = inst.s.val from rfl,
    show (Data.init inst.encode : Data 32).mem 3 = inst.t.val from rfl]
  all_goals
    constructor <;> try exact fun _ _ => rfl
    all_goals wram_simp [Fin.ext_iff, hc]
    all_goals wram_omega

private theorem zeroOutCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s = inst.t) {x : Data 32} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w zeroOutCode x y (5 * inst.n * inst.n + 5 * inst.n + 15) ∧
      CtxInv inst y ∧ y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hfa := fits_addrBound hw
  have hout_def : inst.out = ⟨[], Flow.zero inst.toNetwork, ∅⟩ := by
    simp [Instance.out, relabelToFrontDense, relabelToFront, relabelToFrontWith,
      show inst.toNetwork.s = inst.toNetwork.t from hst]
  have hval0 : inst.maxFlowValue = 0 := by
    simp [Instance.maxFlowValue, hout_def, Network.Flow.value, Network.Flow.netOut,
      Network.Flow.zero]
  set m₁ := Function.update (Function.update x.mem (outAddr inst.n)
      (inst.n + inst.n * inst.n + 1)) (outAddr inst.n + 1) 0
  wram_exec * [zeroOutCode, zeroOutPfx, writeOutHdr]
  refine WP.of_fillConst (m := m₁) (b := outAddr inst.n + 2) (k := inst.n + inst.n * inst.n)
    (val := 0) rfl (by wram_simp *) (by wram_simp *) (by wram_simp *) (by wram_simp *)
    (by wram_omega) (by wram_omega) (hQ := fun v => ?_)
  wram_exec *
  have hno {a : ℕ} (ha : a < outAddr inst.n + 2) :
      fill m₁ (outAddr inst.n + 2) (inst.n + inst.n * inst.n) 0 a = m₁ a :=
    fill_of_not_owns fun h => absurd h.1 (not_le.mpr ha)
  have hyes {k : ℕ} (hk : k < inst.n + inst.n * inst.n) :
      fill m₁ (outAddr inst.n + 2) (inst.n + inst.n * inst.n) 0 (outAddr inst.n + 2 + k) = 0 :=
    fill_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
  refine ⟨by nlinarith, by struct_frame hx, by wram_simp [hval0], ?_⟩
  wram_simp *
  exact outputList_eq_answerWords inst _
    ((hno (by omega)).trans (by update_simp; omega))
    ((hno (by omega)).trans (by update_simp using hval0.symm))
    (fun v => (hyes (lt_add_of_lt_of_nonneg v.isLt (Nat.zero_le _))).trans (by simp [hout_def]))
    fun u v => (Nat.add_assoc (outAddr inst.n + 2) .. ▸
      hyes (Nat.add_lt_add_left (List.mul_add_lt_sq u.isLt v.isLt) _)).trans (by rw [hout_def]; rfl)

private theorem initNonTermCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s ≠ inst.t) {x : Data 32} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w initNonTermCode x y (5 * inst.n * inst.n + 40 * inst.n + 18) ∧
      CtxInv inst y ∧ RTFMem inst (initRTF inst) y := by
  have hfa := fits_addrBound hw
  have h2mc := fits_two_maxCap hw
  have hsn_le : inst.s.val * inst.n ≤ inst.n * inst.n := Nat.mul_le_mul_right _ inst.s.isLt.le
  wram_exec * [initNonTermCode, initPrefix1]
  refine WP.of_fillConst (m := x.mem) (b := fBase inst.n) (k := inst.n * inst.n + 3 * inst.n)
    (val := 0) rfl (by wram_simp *) (by wram_simp *; omega) (by wram_simp *) (by wram_simp *)
    (by wram_omega) (by wram_omega) (hQ := fun v₁ => ?_)
  wram_exec * [initMid]
  set m₀ := Function.update
    (fill x.mem (fBase inst.n) (inst.n * inst.n + 3 * inst.n) 0) (hBase inst.n + inst.s.val) inst.n
  have hm₀_low {a : ℕ} (ha : a < fBase inst.n) : m₀ a = (Data.init inst.encode : Data 32).mem a :=
    by update_simp using (fill_of_not_owns fun h => not_le.mpr ha h.1).trans (hx.mem_input a ha)
  let P1 (k : ℕ) (z : Data 32) : Prop :=
    (∀ a, a < fBase inst.n ∨ hBase inst.n ≤ a → z.mem a = m₀ a) ∧
    (∀ u v : Fin inst.n, z.mem (fBase inst.n + (u.val * inst.n + v.val)) =
      if u = inst.s ∧ v.val < k then inst.cap u v else 0) ∧
    (∀ v : Fin inst.n, v ≠ inst.s → z.mem (eBase inst.n + v.val) =
      if v.val < k then inst.cap inst.s v else 0)
  wram_loop_count P1 limit inst.n cost 10
  · wram_simp [Data.write_mem]
    exact ⟨fun _ _ => rfl, fun u v => by
        have := List.mul_add_lt_sq u.isLt v.isLt
        simp only [and_false, ↓reduceIte]
        update_simp using fill_of_owns ⟨by wram_omega, by wram_omega⟩,
      fun v _ => fill_of_owns ⟨by wram_omega, by wram_omega [v.isLt]⟩⟩
  · intro k hk v₂ m₂ hidx ⟨hframe, hfl, hex⟩
    let vk : Fin inst.n := ⟨k, hk⟩
    have hsnk := List.mul_add_lt_sq inst.s.isLt vk.isLt
    have hcap_le := inst.cap_le_maxCap inst.s vk
    have hcap_mem : m₂ (4 + (inst.s.val * inst.n + k)) = inst.cap inst.s vk :=
      (hframe _ (.inl (by wram_omega))).trans
        ((hm₀_low (by wram_omega)).trans (init_mem_cap inst inst.s vk))
    have hflow_step (u v : Fin inst.n) :
        Function.update m₂ (fBase inst.n + (inst.s.val * inst.n + vk.val)) (inst.cap inst.s vk)
          (fBase inst.n + (u.val * inst.n + v.val)) =
          if u = inst.s ∧ v.val < k + 1 then inst.cap u v else 0 := by
      simp only [Function.update_apply, Nat.add_right_inj, List.fin_mul_add_inj, hfl u v]
      grind
    wram_exec * [saturateBody, hidx, hcap_mem]
    all_goals
      wram_simp [P1, Data.set_mem, Data.write_mem]
      exact ⟨fun a ha => by update_simp using hframe a ha,
        fun u v => by update_simp using hflow_step u v,
        fun v hvs => by
          rcases eq_or_ne v vk with rfl | hvk
          · first | exact absurd (Fin.ext hc) hvs | update_simp
          · have hne : v.val ≠ k := Fin.val_ne_of_ne hvk
            update_simp
            simpa [le_iff_lt_or_eq, hne] using hex v hvs⟩
  · intro v₂ m₂ _ ⟨hframe, hfl, hex⟩
    have hca : CAMem inst (CAState.init inst.toNetwork (defaultAdj inst.n)) m₂ :=
      ⟨fun u v => by by_cases hus : u = inst.s <;>
          simp [hfl, CAState.init, PushRelabel.init, Preflow.initial, Instance.toNetwork,
            v.isLt, hus],
        fun v hv => by simpa [CAState.init, PushRelabel.init, v.isLt,
          initial_excess_eq inst v hv] using hex v hv,
        fun v => by
          simp only [hframe (hBase inst.n + v.val) (.inr (by omega)), CAState.init,
            PushRelabel.init, Preflow.initialHeight, Instance.toNetwork, m₀, Function.update_apply,
            Nat.add_left_cancel_iff, ← Fin.ext_iff, Fintype.card_fin]
          split_ifs <;> first | rfl | exact fill_of_owns ⟨by wram_omega, by wram_omega [v.isLt]⟩,
        fun v => ⟨0, Nat.zero_le _, (hframe _ (.inr (by wram_omega))).trans
          (by update_simp [m₀] using fill_of_owns ⟨by wram_omega, by wram_omega [v.isLt]⟩),
          by simp [CAState.init, defaultAdj]⟩⟩
    wram_exec *
    let pfx (k : ℕ) := ((List.finRange inst.n).take k).filter (fun v => v ≠ inst.s ∧ v ≠ inst.t)
    let P2 (k : ℕ) (z : Data 32) : Prop :=
      (∀ a < oBase inst.n, z.mem a = m₂ a) ∧ z.regs rPos = (pfx k).length ∧
      ∀ (i : ℕ) (hi : i < (pfx k).length), z.mem (oBase inst.n + i) = ((pfx k)[i]'hi).val
    wram_loop_count P2 limit inst.n cost 8
    · simp [pfx]
    · intro k hk v₃ m₃ hidx ⟨hmlow, hpos, hmem_p⟩
      let vk : Fin inst.n := ⟨k, hk⟩
      have hpfx_le : (pfx k).length ≤ k := (List.length_filter_le _ _).trans (by simp)
      have htake : pfx (k + 1) = if vk ≠ inst.s ∧ vk ≠ inst.t then pfx k ++ [vk] else pfx k := by
        by_cases hnt : vk ≠ inst.s ∧ vk ≠ inst.t <;>
          simp [pfx, List.take_succ_finRange hk, List.filter_append, vk, hnt]
      wram_exec * [buildOrderBody, hidx, hpos]
      · wram_simp [P2, Data.set_mem, hpos, htake.trans (ite_eq_right fun h => h.1 (Fin.ext hc))]
        exact ⟨hmlow, hmem_p⟩
      · wram_simp [P2, Data.set_mem, hpos, htake.trans (ite_eq_right fun h => h.2 (Fin.ext hc))]
        exact ⟨hmlow, hmem_p⟩
      · rename_i hks
        wram_simp [P2, htake.trans (ite_eq_left ⟨Fin.ne_of_val_ne hks, Fin.ne_of_val_ne hc⟩)]
        refine ⟨fun a ha => by update_simp using hmlow a ha, by simp, fun i hi => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hil | rfl
        · rw [List.getElem_append_left hil]
          update_simp using hmem_p i hil
        · simp [vk]
    · intro v₃ m₃ _ ⟨hmlow, _, hmem_p⟩
      wram_exec *
      have hinit_inv : RTFInv (defaultAdj inst.n) (initRTF inst) :=
        rtfInv_init hst (nodup_nonTermFin _) (mem_nonTermFin _)
      rw [show pfx inst.n = nonTermFin inst.toNetwork from
        congrArg (List.filter _) (List.take_of_length_le (by simp))] at hmem_p
      exact ⟨by nlinarith, by struct_frame hx,
        ⟨hinit_inv, hca.of_mem_eq fun a _ ha2 => by wram_simp [Data.set_mem, hmlow a ha2],
          ⟨by wram_simp [RTFState.init, List.length_nil], rtfInv_length_eq hinit_inv hst,
            fun i hi => (by wram_simp [Data.set_mem] : _ = m₃ _).trans (hmem_p i hi)⟩⟩⟩

end Initialization

/-! ### Output extraction and main Word-RAM correctness / complexity theorems -/

section OutputAndMain

private theorem cutAndOutputCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s ≠ inst.t) {x : Data 32} (hx : CtxInv inst x)
    (hcaInv : CAInv (defaultAdj inst.n) (runRTF inst).2.ca)
    (hnot_act : ∀ v : Fin inst.n, ¬ (runRTF inst).2.ca.pr.flow.IsActive v)
    (hxca : CAMem inst (runRTF inst).2.ca x.mem) :
    ∃ y, ExecWithin w cutAndOutputCode x y (19 * inst.n * inst.n + 24 * inst.n + 20) ∧
      y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hfa := fits_addrBound hw
  have h2n := two_le_n_of_ne inst hst
  have hout_of := out_eq_ofState inst hst
  set st_end := (runRTF inst).2
  have hz : ∀ v, v ≠ inst.toNetwork.s → v ≠ inst.toNetwork.t → st_end.ca.pr.flow.excess v = 0 :=
    excess_eq_zero_of_forall_not_isActive _ hnot_act
  have hout_flow : inst.out.flow = st_end.ca.pr.flow.toFlow hz := hout_of ▸ dite_eq_left hz
  have hflow_val : inst.maxFlowValue = (st_end.ca.pr.flow.excess inst.t).toNat := by
    have := inst.natCast_maxFlowValue
    have := hout_flow ▸ excess_sink_eq_value inst st_end.ca.pr.flow hst hz
    omega
  let h := st_end.ca.pr.height
  let EmptyLevel (j : ℕ) : Prop := 0 < j ∧ j < inst.n ∧ ∀ v : Fin inst.n, h v ≠ j
  let GInv (y : Data 32) : Prop :=
    y.mem = x.mem ∧ y.regs rCur < inst.n ∧ y.regs rCur < y.regs rMinH ∧ y.regs rMinH ≤ inst.n ∧
    (y.regs rMinH < inst.n → EmptyLevel (y.regs rMinH)) ∧
    (∀ j, y.regs rCur < j → j < y.regs rMinH → ¬ EmptyLevel j)
  wram_exec * [cutAndOutputCode, cutPfx, hxca.hexcess inst.t hst.symm, ← hflow_val]
  wram_loop_invariant GInv measure (fun y => y.regs rCur) cost (8 * inst.n + 8) [hx.hzero]
  · exact ⟨by omega, by omega, le_rfl, fun _ _ _ => by omega⟩
  · intro v₁ m₁ ⟨hymem, hycur_lt, hycur_min, hymin_le, hym_emp, hym_none⟩ hc
    subst hymem
    set k := v₁ rCur
    let SInv (idx : ℕ) (s : Data 32) : Prop :=
      s.mem = x.mem ∧ (s.regs rRel = 0 ↔ ∀ v : Fin inst.n, v.val < idx → h v ≠ k)
    wram_exec * [gapOuterBody]
    wram_loop_count SInv limit inst.n cost 6
    · intro idx hidx_lt v₂ m₂ hidx ⟨hsmem, hsrel⟩
      subst hsmem
      let v : Fin inst.n := ⟨idx, hidx_lt⟩
      have hhv : x.mem (hBase inst.n + idx) = h v := hxca.hheight v
      wram_exec * [scanGapInner, hidx, hhv]
      · wram_simp [SInv, Data.set_mem]; exact ⟨False.elim, fun hall => hall v (by simp [v]) hc⟩
      · wram_simp [SInv, Data.set_mem, hsrel]; grind [Fin.ext_iff]
    · intro v₂ m₂ _ ⟨hsmem, hsrel⟩
      subst hsmem
      wram_exec * [gapTail]
      all_goals wram_simp [GInv, Data.set_mem]
      · exact ⟨⟨by omega, by omega, by omega,
          fun _ => ⟨by omega, hycur_lt, fun v => hsrel.mp hc v v.isLt⟩, fun _ _ _ => by omega⟩,
          by omega⟩
      · exact ⟨⟨by omega, by omega, hymin_le, hym_emp, fun j hj₁ hj₂ =>
          (lt_or_eq_of_le (Nat.le_of_pred_lt hj₁)).elim (hym_none j · hj₂)
            fun heq ⟨_, _, hne⟩ => hc (hsrel.mpr fun v _ => (show k = j from heq) ▸ hne v)⟩,
          by omega⟩
  · intro v₁ m₁ ⟨hmem, _, _, hmin_le, hmemp, hnone⟩ hgap_stop
    subst hmem
    have hgap_eq : v₁ rMinH = gapLevel h := by
      obtain ⟨hg_0, hg_lt, hg_ne⟩ := hcaInv.prInv.valid.gapLevel_spec
      have hle2 : v₁ rMinH ≤ gapLevel h := by_contra fun hlt =>
        hnone (gapLevel h) (by simpa [show v₁ rCur = 0 by omega] using hg_0) (by omega)
          ⟨hg_0, by simpa using hg_lt, hg_ne⟩
      have hm_emp := hmemp (lt_of_le_of_lt hle2 (by simpa using hg_lt))
      exact le_antisymm hle2 (gapLevel_minimal hm_emp.1 hm_emp.2.2)
    wram_exec * [cutHdr, writeOutHdr]
    set m₃ := Function.update (Function.update x.mem (outAddr inst.n)
        (inst.n + inst.n * inst.n + 1)) (outAddr inst.n + 1) inst.maxFlowValue
    have hm₃_low {a : ℕ} (ha : a < outAddr inst.n) : m₃ a = x.mem a := by update_simp
    have hv_in (v : Fin inst.n) : v ∈ inst.out.cut ↔ gapLevel h < h v := by
      rw [show inst.out.cut = gapCut h from congrArg RelabelToFrontOutput.cut hout_of, mem_gapCut]
    let PCut (k : ℕ) (s : Data 32) : Prop :=
      (∀ a < outAddr inst.n + 2, s.mem a = m₃ a) ∧
      (∀ v : Fin inst.n, v.val < k →
        s.mem (outAddr inst.n + 2 + v.val) = if v ∈ inst.out.cut then 1 else 0)
    wram_loop_count PCut limit inst.n cost 8
    · wram_simp [Data.write_mem]; exact fun _ _ => rfl
    · intro k hk v₂ m₂ hidx ⟨hslow, hscut⟩
      have hhv : m₂ (hBase inst.n + k) = h ⟨k, hk⟩ :=
        (hslow _ (by wram_omega)).trans ((hm₃_low (by wram_omega)).trans (hxca.hheight ⟨k, hk⟩))
      wram_exec * [writeCutBody, hidx, hhv, hgap_eq]
      all_goals exact ⟨by wram_simp, fun a ha => by update_simp using hslow a ha, fun w hw_lt =>
        (eq_or_ne w ⟨k, hk⟩).elim (fun hw => by simp [hw, hv_in, hc]) fun hne => by
          have : w.val ≠ k := Fin.val_ne_of_ne hne
          update_simp using hscut w (by omega)⟩
    · intro v₂ m₂ _ ⟨hx₄_low, hx₄_cut⟩
      wram_exec *
      let PFlow (k : ℕ) (s : Data 32) : Prop :=
        (∀ a < outAddr inst.n + 2 + inst.n, s.mem a = m₂ a) ∧
        (∀ j < k, s.mem (outAddr inst.n + 2 + inst.n + j) = m₂ (fBase inst.n + j))
      wram_loop_count PFlow limit (inst.n * inst.n) cost 7
      · intro k hk v₃ m₃' hidx ⟨hslow, hsfl⟩
        wram_exec * [copyFlowBody, hidx, hslow (fBase inst.n + k) (by wram_omega)]
        exact ⟨by wram_simp, fun a ha => by update_simp using hslow a ha, fun j hj =>
          (eq_or_ne j k).elim (fun h => h ▸ by update_simp) fun h => by
            update_simp using hsfl j (by omega)⟩
      · intro v₃ m₃' _ ⟨hy_low, hy_fl⟩
        wram_simp *
        exact ⟨by nlinarith [Nat.mul_le_mul_right (8 * inst.n + 8 + 2) (Nat.sub_le inst.n 1)],
          outputList_eq_answerWords inst m₃'
            (((hy_low _ (by omega)).trans (hx₄_low _ (by omega))).trans (by update_simp; omega))
            (((hy_low _ (by omega)).trans (hx₄_low _ (by omega))).trans (by update_simp))
            (fun v => (hy_low _ (by wram_omega [v.isLt])).trans (hx₄_cut v v.isLt))
            fun u v => by
              have hlt := List.mul_add_lt_sq u.isLt v.isLt
              simpa [hout_flow] using ((hy_fl _ hlt).trans (hx₄_low _ (by wram_omega))).trans
                ((hm₃_low (by wram_omega)).trans (hxca.hflow u v))⟩

/-- Structured execution of `solver` completes within `prTime inst.n - 1` instructions at any
word width admitting `inst.wordBound`, writing `inst.answerWords` at `outBase` and
`inst.maxFlowValue` in register `acc`. -/
private theorem solver_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w solver (Data.init inst.encode) y (prTime inst.n - 1) ∧
      y.regs outBase = outAddr inst.n ∧
      y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hn := inst.s.pos
  have hsub : prTime inst.n - 1 = 720 * inst.n ^ 3 + 39 := by dsimp only [prTime]; omega
  refine WP.exists_execWithin ?_
  unfold solver
  wram_call (setupCode_spec inst hw) with y₁ hy₁_ctx
  wram_exec *
  · wram_call (zeroOutCode_spec inst hw (Fin.ext hc) hy₁_ctx) with y₂ ⟨hy₂_ctx, hy₂_acc, hy₂_out⟩
    have := Nat.le_self_pow (by decide : 3 ≠ 0) inst.n
    exact ⟨by nlinarith [show inst.n * inst.n ≤ inst.n ^ 3 by nlinarith],
      hy₂_ctx.houtBase, hy₂_acc, hy₂_out⟩
  · have hst : inst.s ≠ inst.t := fun h => hc (congrArg Fin.val h)
    have := two_le_n_of_ne inst hst
    wram_call (initNonTermCode_spec inst hw hst hy₁_ctx) with y₂ ⟨hy₂_ctx, hy₂_rtf⟩
    wram_call (outerCode_spec inst hw hst hy₂_ctx hy₂_rtf) framed with v₃ m₃
      ⟨hcaInv, hnot_act, hy₃_ca, hy₃_low⟩
    wram_call (cutAndOutputCode_spec inst hw hst ..) framed with v₄ m₄ ⟨hy₄_acc, hy₄_out⟩
    · exact ⟨by nlinarith, by wram_simp [hy₂_ctx.houtBase], hy₄_acc, hy₄_out⟩
    · struct_frame hy₂_ctx

/-- **`O(|V|³)` Word-RAM relabel-to-front maximum flow & minimum gap cut (`ExecutesList`).**
For any instance `inst` and word width `w` satisfying `Fits w inst.wordBound`, `program` halts
within `prTime inst.n = 720 * n ^ 3 + 40` instructions (final `halt` included) and outputs
`inst.answerWords = [maxFlowValue, cutIndicators..., flowMatrix...]`. -/
theorem program_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ steps ≤ prTime inst.n,
      ExecutesList w program (.init inst.encode) inst.answerWords steps := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hyout, _, hylist⟩ := solver_spec inst hw
  have hfit_out : Fits w (y.regs outBase + (outputList y.mem (y.regs outBase)).length) := by
    have := fits_addrBound hw
    rw [hylist, hyout, inst.length_answerWords]; wram_omega
  exact ⟨steps + 1, by dsimp only [prTime] at hsteps ⊢; omega,
    hylist ▸ hexec.executesList outBase hfit_out⟩

/-- Fixed-program `Program.ComputesListInTime` certificate for `O(n³)` Word-RAM relabel-to-front
returning `inst.answerWords` (`maxFlowValue`, minimum gap cut, and maximum flow matrix). -/
theorem computesListInTime_pushRelabel :
    program.ComputesListInTime (fun _ inst => inst.encode)
      (fun inst _ => prTime inst.n) (fun inst w => Fits w inst.wordBound)
      Instance.answerWords := fun inst _ hw _ =>
  let ⟨steps, hle, hex⟩ := program_spec inst hw
  ⟨steps, hex, hle⟩

/-- **`O(|V|³)` Word-RAM scalar maximum-flow value (`Executes`).** -/
theorem executes_maxFlowValue (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ steps, Executes w flowProgram (.init inst.encode) inst.maxFlowValue steps ∧
      steps ≤ prTime inst.n := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, _, hyacc, _⟩ := solver_spec inst hw
  exact ⟨steps + 1, hyacc ▸ hexec.executes acc, by dsimp only [prTime] at hsteps ⊢; omega⟩

/-- Fixed-program `Program.ComputesInTime` certificate for `O(n³)` Word-RAM relabel-to-front
returning `inst.maxFlowValue`. -/
theorem computesInTime_maxFlowValue :
    flowProgram.ComputesInTime (fun _ inst => inst.encode)
      (fun inst _ => prTime inst.n) (fun inst w => Fits w inst.wordBound)
      Instance.maxFlowValue :=
  fun inst _ hw _ => executes_maxFlowValue inst hw

/-- `program` does not inspect the word width (`width%`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth :=
  Code.not_readsWidth_program (by decide +kernel) outBase

/-- `program` is deterministic (`rand`-free). -/
theorem isRandFree_program : program.IsRandFree :=
  Code.isRandFree_program.mpr (by decide +kernel)

/-- `flowProgram` does not inspect the word width (`width%`). -/
theorem not_readsWidth_flowProgram : ¬ flowProgram.ReadsWidth :=
  Code.not_readsWidth_program (by decide +kernel) acc

/-- `flowProgram` is deterministic (`rand`-free). -/
theorem isRandFree_flowProgram : flowProgram.IsRandFree :=
  Code.isRandFree_program.mpr (by decide +kernel)

end OutputAndMain

end Cslib.Algorithms.WordRAM.PushRelabel
