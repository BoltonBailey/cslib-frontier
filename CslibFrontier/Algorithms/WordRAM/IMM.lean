/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ReverseInfluenceSampling
public import CslibFrontier.GameTheory.Network.IMM
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Foundations.Data.Nat.FloorMul
import CslibFrontier.GameTheory.Network.IMM.Online
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# Online IMM on the word RAM under the triggering model

Algorithms 2 and 3 of [TangShiXiao2015], pp. 1544–1545. The machine draws only
the missing records. It reuses the buffer across probes and the greedy pass
computes the number of hits as it selects seeds. A smaller final target leaves
the entire last prefix in place.

The input supplies four rational coefficients and the graph in incoming CSR order.
The program computes every threshold, including equality cases, with integer arithmetic.
Each uniform root draw and each indexed Bernoulli trial costs one instruction.
The latter uses an exact real bias from a preprocessed table of conditional probabilities.
The clock excludes graph and table preparation, conversion of real parameters to ratios,
simulation of the random instructions from fair bits and external output decoding.

## Main result

* `immRun_spec` proves the joint output law, approximation guarantee and
  expected instruction bound for `immCode`, including initialization and the halt.
-/

namespace Cslib.Algorithms.WordRAM

open Cslib.WordRAM DFS DFS.Reg Cslib.GameTheory.Network Cslib.OracleComp Finset
open IMM (Schedule rounds scans)

namespace Adaptive

-- The DFS and greedy kernels share the 28-register interface. Across both kernels,
-- revEdgeB points to the next triple, revOffB is the requested size, outReg the count.
private abbrev lastReg : Fin 28 := 2
private abbrev probeReg : Fin 28 := 4

private noncomputable def cut (P : Schedule) (i : ℕ) :=
  ⌈(1 + P.d) * P.probe i / 2 ^ i⌉₊

private noncomputable def scale (P : Schedule) (i : ℕ) :=
  ⌊P.target * ((1 + P.d) * P.probe i)⌋₊

private noncomputable def den (x : ℝ) (B : ℕ) :=
  (ForMathlib.Nat.exists_den_floor_mul x B).choose
private noncomputable def num (x : ℝ) (B : ℕ) := ⌊x * den x B⌋₊

private theorem den_pos (x : ℝ) (B : ℕ) : 1 ≤ den x B :=
  (mem_Icc.mp (ForMathlib.Nat.exists_den_floor_mul x B).choose_spec.1).1

private theorem ratio_eq (x : ℝ) {B t : ℕ} (ht : t ≤ B) :
    num x B * t / den x B = ⌊x * t⌋₊ :=
  (ForMathlib.Nat.exists_den_floor_mul x B).choose_spec.2 t ht

private theorem cut_eq (d : ℝ) (hd : d ≤ 2) (t b : ℕ) (hb : 0 < b) :
    (3 * t - ⌊(2 - d) * t⌋₊ + b - 1) / b = ⌈(1 + d) * t / (b : ℝ)⌉₊ := by
  have hx : 0 ≤ (2 - d) * (t : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [← Nat.ceilDiv_eq_add_pred_div]
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceilDiv_le_iff hb, Nat.sub_le_iff_le_add, add_comm (k * b),
    ← Nat.sub_le_iff_le_add, Nat.le_floor_iff hx, Nat.ceil_le, div_le_iff₀ (by positivity)]
  rcases le_total (k * b) (3 * t) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    constructor <;> intro he <;> linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, iff_of_true hx]
    cast_linarith only [h, hx]

variable {n w k i j m t : ℕ} {G : Digraph (Fin n)} {x y : Data 28}
  {incoming : Fin n → List (Fin n)} {P : Schedule}

private def pos (incoming : Fin n → List (Fin n)) (i : ℕ) :=
  3 + n + 1 + csrOffset (rrRow incoming) n + 9 + 3 * i

private def vis (incoming : Fin n → List (Fin n)) := pos incoming (rounds n) + 1

private def base (incoming : Fin n → List (Fin n)) := vis incoming + n + n + 2 * n

attribute [local wram_arith] pos vis base

private abbrev Tape (n : ℕ) (P : Schedule) := Fin (P.horizon n) → Finset (Fin n)

private structure Space (incoming : Fin n → List (Fin n)) (P : Schedule) (w : ℕ) : Prop where
  addr : Fits w (base incoming + 4 * ((n + 1) * P.horizon n) + 2 * n +
    rrCost incoming univ + 8)
  history : ∀ u, Fits w (vis incoming * 2 ^ (rrRow incoming u).length)
  mul : ∀ x ∈ [P.pilot, 2 - P.d, P.target * (1 + P.d), P.target], ∀ t ≤ n + P.horizon n,
    Fits w (num x (n + P.horizon n) * t + 1)

private theorem scale_eq (P : Schedule) (i : ℕ) :
    scale P i = ⌊P.target * (1 + P.d) * (P.probe i : ℝ)⌋₊ := by
  rw [scale, mul_assoc]

private theorem probe_bound (P : Schedule) {i : ℕ} (hi : i ≤ rounds n) :
    P.probe i ≤ P.horizon n :=
  (P.probe_mono hi).trans (le_max_left _ _)

private theorem Space.ratio (hw : Space incoming P w) (j : ℕ) (hj : j < rounds n) :
    Fits w (scale P (j + 1) + 1) := by
  have ht : P.probe (j + 1) ≤ n + P.horizon n := (probe_bound P hj).trans (Nat.le_add_left _ _)
  rw [scale_eq, ← ratio_eq _ ht]
  exact (hw.mul (P.target * (1 + P.d)) (by simp) _ ht).of_le
    (Nat.add_le_add_right (Nat.div_le_self ..) _)

private def RowAt (incoming : Fin n → List (Fin n)) (P : Schedule) (i : ℕ) (a : ℕ → ℕ) :=
  a (pos incoming i) = P.probe (i + 1) ∧ a (pos incoming i + 1) = cut P (i + 1) ∧
    a (pos incoming i + 2) = scale P (i + 1)

private structure Input (incoming : Fin n → List (Fin n)) (P : Schedule) (a : ℕ → ℕ) : Prop where
  csr : CSRAt (rrRow incoming) 3 (3 + n + 1) a
  table : ∀ j, j < rounds n → RowAt incoming P j a
  fallback : a (pos incoming (rounds n)) = ⌊P.target / (1 / (n : ℝ))⌋₊ + 1

private theorem Input.frame {a b : ℕ → ℕ} (h : Input incoming P a)
    (hf : ∀ j, j < vis incoming → b j = a j) : Input incoming P b := by
  refine ⟨h.csr.of_eqOn (fun _ _ => hf _ (by wram_omega)) (fun _ _ => hf _ (by wram_omega)),
    fun j hj => ?_, (hf _ (by wram_omega)).trans h.fallback⟩
  unfold RowAt
  rw [hf _ (by wram_omega), hf (_ + 1) (by wram_omega), hf (_ + 2) (by wram_omega)]
  exact h.table j hj

private structure Buffer (incoming : Fin n → List (Fin n)) (P : Schedule) (ω : Tape n P)
    (m e : ℕ) (a : ℕ → ℕ) : Prop where
  valid : m ≤ P.horizon n
  lo : base incoming ≤ e
  hi : e ≤ base incoming + (n + 1) * m
  volume : ((e - base incoming : ℕ) : ℝ) ≤ 2 * scans (rrCost incoming) ω m
  rows : ∃ ls : List (List (Fin n)), Packed a (base incoming) e ls ∧
    ls.map List.toFinset = List.ofFn (Fin.take m valid ω)

variable {ω : Tape n P}

private theorem Buffer.frame {a b : ℕ → ℕ} {e : ℕ} (h : Buffer incoming P ω m e a)
    (hf : ∀ j, j < e → b j = a j) : Buffer incoming P ω m e b := by
  obtain ⟨ls, hp, hr⟩ := h.rows
  refine { h with rows := ⟨ls, ?_, hr⟩ }
  simpa using hp.append_of_eqOn (fun j _ hj => hf j hj) (.nil _)

private theorem scans_step (cost : Finset (Fin n) → ℕ) (ω : Tape n P) (hm : m < P.horizon n)
    (Z : Finset (Fin n)) :
    scans cost (Function.update ω ⟨m, hm⟩ Z) (m + 1) = scans cost ω m + cost Z := by
  rw [scans, scans, Finset.filter_fin_lt_succ hm, sum_insert (by simp), Function.update_self,
    add_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (by
    rintro rfl
    simpa using (mem_filter.mp hj).2)]

private theorem Buffer.push {a b : ℕ → ℕ} {e : ℕ} (h : Buffer incoming P ω m e a)
    (hm : m < P.horizon n) (hf : ∀ j, base incoming ≤ j → j < e → b j = a j)
    {L : List (Fin n)} (hL : L.Nodup) {Z : Finset (Fin n)} (hne : Z.Nonempty)
    (heq : L.toFinset = Z) (hlen : b e = L.length)
    (hdata : ∀ j (hj : j < L.length), b (e + 1 + j) = L[j].val) :
    Buffer incoming P (Function.update ω ⟨m, hm⟩ Z) (m + 1) (e + 1 + L.length) b := by
  have hlo := h.lo
  have hhi := h.hi
  have hl : L.length = Z.card := by rw [← heq, List.toFinset_card_of_nodup hL]
  have hn : L.length ≤ n := by simpa using hL.length_le_card
  refine ⟨hm, by omega, by rw [Nat.mul_succ]; omega, ?_, ?_⟩
  · have hc : 1 + L.length ≤ 2 * rrCost incoming Z := by
      have := card_pos.mpr hne
      have := card_le_rrCost incoming Z
      omega
    rw [scans_step, show e + 1 + L.length - base incoming =
      (e - base incoming) + (1 + L.length) by omega, Nat.cast_add, mul_add]
    exact add_le_add h.volume (by exact_mod_cast hc)
  · obtain ⟨ls, hp, hr⟩ := h.rows
    refine ⟨ls ++ [L], hp.append_of_eqOn hf (.cons hL hlen hdata (.nil _)), ?_⟩
    rw [List.map_append, hr, List.ofFn_succ', List.concat_eq_append]
    congr 1
    · congr 1
      funext j
      exact (Function.update_of_ne (show Fin.castLE h.valid j ≠ ⟨m, hm⟩ from
        fun h => j.isLt.ne (congrArg Fin.val h)) Z ω).symm
    · simp [Fin.take, heq, Function.update_apply, Fin.ext_iff]

private structure Core (incoming : Fin n → List (Fin n)) (P : Schedule) (k : ℕ)
    (ω : Tape n P) (m i j : ℕ) (x : Data 28) : Prop where
  input : Input incoming P x.mem
  flags : VisAt (∅ : Finset (Fin n)) (vis incoming) x.mem
  buf : Buffer incoming P ω m (x.regs curB) x.mem
  zero : x.regs cZero = 0
  one : x.regs cOne = 1
  three : x.regs cThree = 3
  verts : x.regs nVerts = n
  seeds : x.regs compIdxReg = k
  start : x.regs ordB = base incoming
  count : x.regs outReg = m
  stop : x.regs lastReg = pos incoming (rounds n)
  ptr : x.regs revEdgeB = pos incoming i
  probes : x.regs probeReg = j

private structure Ready (incoming : Fin n → List (Fin n)) (P : Schedule) (k : ℕ)
    (ω : Tape n P) (m i j : ℕ) (x : Data 28) : Prop extends Core incoming P k ω m i j x where
  dfs : let a := vis incoming
    DfsRegs 3 (3 + n + 1) a (a + n) (a + n + n) x
  stack : x.regs pReg = vis incoming + n + n
  upper : x.regs oldFinReg + 1 = n
  empty : x.regs finCnt = 0
  cost : x.regs iReg = 0

private noncomputable def selected (k : ℕ) (ω : Tape n P) (m : ℕ) (hm : m ≤ P.horizon n) :=
  Cslib.Algorithms.Lean.Submodular.submodularGreedy (rrCoverage (Fin.take m hm ω))
    (List.finRange n) k

private def selectCode := (ram[ offB ← ordB ]).seq buildSeedSetCode

private theorem select_spec (hw : Space incoming P w) (hk : 0 < k) (hkn : k ≤ n)
    (h : Core incoming P k ω m i j x) :
    ∃ y t, ExecWithin w selectCode x y t ∧
      (t : ℝ) ≤ 84 * (scans (rrCost incoming) ω m + n * (k : ℝ)) ∧
      Core incoming P k ω m i j y ∧
      risSeeds n (y.regs compB) y = selected k ω m h.buf.valid ∧
      (y.regs oldFinReg : ℝ) = rrCoverage (Fin.take m h.buf.valid ω)
        (selected k ω m h.buf.valid) := by
  obtain ⟨ls, buf, rep⟩ := h.buf.rows
  let z := x.set offB (base incoming)
  have init : ExecWithin (B := .standard) w (ram[ offB ← ordB ]) x z 1 := by
    wram_exec * [z, h.start]
  have hlo := h.buf.lo
  have hhi := h.buf.hi.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (n + 1) h.buf.valid) _)
  have hf := hw.addr
  obtain ⟨y, hy, hs, hm, hout, hc⟩ := buildSeedSetCode_spec (w := w) (x := z) hkn buf
    (by fits) h.zero h.one h.verts rfl rfl h.seeds
  have keeps (r : Fin 28) (hr : r.val < 8 ∨ 13 ≤ r.val ∧ r.val ≤ 16 ∨ r = compIdxReg) :
      y.regs r = x.regs r := by
    rw [hy.regs_eq (buildSeedSetCode_preserves r (hr.imp_left Nat.le_of_lt))]
    have hne : r ≠ offB := by rintro rfl; revert hr; decide
    simp [z, Data.set_regs, hne]
  have frame (j) (hj : j < x.regs curB) : y.mem j = x.mem j := hm j (.inl hj)
  have core : Core incoming P k ω m i j y := by
    refine ⟨h.input.frame (fun j hj => frame j (by wram_omega)), fun u => ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (frame _ (by have := u.isLt; wram_omega)).trans (h.flags u)
    · rw [keeps curB (by decide)]
      exact h.buf.frame frame
    all_goals
      rw [keeps _ (by decide)]
      obtain ⟨⟩ := h
      assumption
  refine ⟨y, _, init.seq hy, ?_, core, ?_⟩
  · have hn : n ≤ n * k := Nat.le_mul_of_pos_right _ hk
    have hpos : (1 : ℕ) ≤ n * k := by omega
    cast_linarith only [h.buf.volume, hn, hkn, hpos]
  · have hlen : ls.length = m := by simpa using congrArg List.length rep
    have H := h.buf.valid
    subst m
    have heq : (fun j => (ls.get j).toFinset) = Fin.take ls.length H ω := by
      apply List.ofFn_injective
      rw [← rep]
      simp
    rw [heq] at hs hc
    refine ⟨?_, hc⟩
    ext v
    simp [risSeeds, hout, hs v, selected]

private def advance : Code .standard 28 := ram[
  probeReg ← probeReg + cOne;
  addr ← revEdgeB + cOne; vReg ← *addr;
  if oldFinReg < vReg then [
    revEdgeB ← revEdgeB + cThree; revOffB ← *revEdgeB
  ] else [
    addr ← addr + cOne; revOffB ← *addr; revOffB ← revOffB / oldFinReg;
    revOffB ← revOffB + cOne; revEdgeB ← lastReg ] ]

private def restore : Code .standard 28 := ram[
  offB ← #3; edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  visB ← lastReg + cOne; finB ← visB + nVerts; stkB ← finB + nVerts;
  pReg ← stkB; oldFinReg ← nVerts - cOne; finCnt ← cZero; iReg ← cZero ]

private theorem restore_spec (hw : Space incoming P w) (hn : 0 < n)
    (h : Core incoming P k ω m i j x) :
    ∃ y, ExecWithin w restore x y 10 ∧ Ready incoming P k ω m i j y ∧
      y.regs revOffB = x.regs revOffB ∧ y.mem = x.mem := by
  have hf := hw.addr
  wram_exec * [restore, h.verts, h.one, h.zero, h.stop]
  refine ⟨⟨⟨h.input, h.flags, h.buf, h.zero, h.one, h.three, h.verts, h.seeds, h.start, h.count,
    h.stop, h.ptr, h.probes⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨h.zero, h.one, h.three, rfl, rfl, rfl, rfl, rfl⟩
  all_goals wram_simp [vis]
  omega

-- The last word is the fallback request. The loop guard takes the maximum
-- with the count already present, without implementing max in the program.
private theorem advance_spec (hw : Space incoming P w) (hd : 0 ≤ P.d) (hi : i < rounds n)
    (h : Core incoming P k ω (P.probe (i + 1)) i i x)
    (hc : (x.regs oldFinReg : ℝ) = rrCoverage (Fin.take _ h.buf.valid ω)
      (selected k ω _ h.buf.valid)) :
    let value := P.estimate (List.finRange n) k ω (i + 1)
    ∃ y, ExecWithin w advance x y 10 ∧
      (if 1 / (2 : ℝ) ^ (i + 1) ≤ value then
        Core incoming P k ω (P.probe (i + 1)) (rounds n) (i + 1) y ∧
          y.regs revOffB = ⌊P.target / value⌋₊ + 1
      else Core incoming P k ω (P.probe (i + 1)) (i + 1) (i + 1) y ∧
          y.regs revOffB = y.mem (pos incoming (i + 1))) := by
  intro value
  have hpos := P.probe_pos (Nat.succ_pos i)
  have hden : 0 < (1 + P.d) * (P.probe (i + 1) : ℝ) := by positivity
  have heq : value = x.regs oldFinReg / ((1 + P.d) * (P.probe (i + 1) : ℝ)) := by
    rw [hc]
    exact dite_eq_left h.buf.valid
  have hpass : 1 / (2 : ℝ) ^ (i + 1) ≤ value ↔ cut P (i + 1) ≤ x.regs oldFinReg := by
    rw [heq, le_div_iff₀ hden, one_div, inv_mul_eq_div, cut, Nat.ceil_le]
  have hsize : ⌊P.target / value⌋₊ = scale P (i + 1) / x.regs oldFinReg := by
    rw [heq, div_div_eq_mul_div, Nat.floor_div_natCast, scale]
  have hf := hw.addr
  have hfit := hw.ratio i hi
  have hle : i + 1 ≤ n := Nat.le_trans hi (Nat.le_trans (Nat.sub_le _ _) (Nat.log_le_self _ _))
  have hdiv := Nat.div_le_self (scale P (i + 1)) (x.regs oldFinReg)
  obtain ⟨-, hcut, hscale⟩ := h.input.table i hi
  have hnext : pos incoming i + 3 = pos incoming (i + 1) := by wram_omega
  simp only [hpass, hsize]
  wram_exec * [advance, h.probes, h.ptr, h.one, h.three, h.stop, hcut, hscale, hnext, Nat.add_assoc]
  · rw [ite_eq_right (not_le.mpr hc)]
    exact ⟨⟨h.input, h.flags, h.buf, h.zero, h.one, h.three, h.verts, h.seeds, h.start, h.count,
      h.stop, by wram_simp [hnext], by wram_simp⟩, by wram_simp [hnext]⟩
  · rw [ite_eq_left (le_of_not_gt hc)]
    exact ⟨⟨h.input, h.flags, h.buf, h.zero, h.one, h.three, h.verts, h.seeds, h.start, h.count,
      h.stop, by wram_simp [h.stop], by wram_simp⟩, by wram_simp [hscale]⟩

-- Each scale uses two words. The first three fractions determine the triples,
-- the last one the fallback size.
private def loadParams : Code .standard 28 := ram[
  cOne ← #1; cThree ← #3; nVerts ← *cOne; addr ← #2; vReg ← *addr; addr ← #4;
  lastReg ← nVerts / addr; lastReg ← lastReg + cOne;
  addr ← addr + nVerts; addr ← addr + vReg; compIdxReg ← *addr; addr ← addr + cOne;
  offB ← *addr; addr ← addr + cOne; edgeB ← *addr; addr ← addr + cOne;
  visB ← *addr; addr ← addr + cOne; finB ← *addr; addr ← addr + cOne;
  stkB ← *addr; addr ← addr + cOne; compB ← *addr; addr ← addr + cOne;
  revOffB ← *addr; addr ← addr + cOne; finCnt ← *addr; revEdgeB ← addr + cOne;
  pReg ← revEdgeB; jReg ← cOne ]

private def makeRow : Code .standard 28 := ram[
  jReg ← jReg + jReg;
  iReg ← offB * jReg; iReg ← iReg / edgeB; iReg ← iReg + cOne;
  *pReg ← iReg; pReg ← pReg + cOne;
  uReg ← visB * iReg; uReg ← uReg / finB; vReg ← cThree * iReg;
  uReg ← vReg - uReg; uReg ← uReg + jReg; uReg ← uReg - cOne; uReg ← uReg / jReg;
  *pReg ← uReg; pReg ← pReg + cOne;
  uReg ← stkB * iReg; uReg ← uReg / compB;
  *pReg ← uReg; pReg ← pReg + cOne ]

private def fallback : Code .standard 28 := ram[
  addr ← revOffB * nVerts; addr ← addr / finCnt; addr ← addr + cOne; *pReg ← addr;
  revOffB ← *revEdgeB; lastReg ← pReg;
  ordB ← lastReg + cOne; ordB ← ordB + nVerts; ordB ← ordB + nVerts;
  ordB ← ordB + nVerts; ordB ← ordB + nVerts; curB ← ordB ]

private def setup := loadParams.seq ((Code.loop (.lt jReg lastReg) makeRow).seq fallback)

private def inc : Code .standard 28 := ram[ outReg ← outReg + cOne; iReg ← cZero ]

private def startCode := setup.seq restore
private def save := Sampling.record.seq inc
private def next := advance.seq restore
private def drawPC := startCode.size + 2
private def savePC := drawPC + 39
private def selectPC := savePC + save.size + 1
private def checkPC := selectPC + selectCode.size
private def nextPC := checkPC + 2

-- This is the only random segment. The root uses a uniform instruction, followed
-- by a tagged trial conditional on the current row prefix.
private def program : Program .standard 28 :=
  startCode.assemble 0 ++
  (.branch (.lt outReg revOffB) drawPC :: .jump selectPC ::
  (rrSearch drawPC true ++ (save.assemble savePC ++
  (.jump startCode.size :: (selectCode.assemble selectPC ++
  (.branch (.lt revEdgeB lastReg) nextPC :: .halt compB ::
  (next.assemble nextPC ++ [.jump startCode.size])))))))

end Adaptive

open Adaptive

/-- A fixed word-RAM program for IMM under the triggering model. The halted value
points to the score array decoded by `risSeeds`. -/
public def immCode : Bernoulli.Code .standard 28 where
  program := program
  tagged := {drawPC + 25}

namespace Adaptive

open Bernoulli (Simulates)

attribute [local wram_arith] pos vis base

private structure Segments : Prop where
  init : immCode.program.Contains 0 (startCode.assemble 0)
  more : immCode.program[startCode.size]? = some (.branch (.lt outReg revOffB) drawPC)
  exit : immCode.program[startCode.size + 1]? = some (.jump selectPC)
  draw : immCode.program.Contains drawPC (rrSearch drawPC true)
  record : immCode.program.Contains savePC (save.assemble savePC)
  back : immCode.program[savePC + save.size]? = some (.jump startCode.size)
  select : immCode.program.Contains selectPC (selectCode.assemble selectPC)
  test : immCode.program[checkPC]? = some (.branch (.lt revEdgeB lastReg) nextPC)
  halt : immCode.program[checkPC + 1]? = some (.halt compB)
  update : immCode.program.Contains nextPC (next.assemble nextPC)
  loop : immCode.program[nextPC + next.size]? = some (.jump startCode.size)

private theorem parts : Segments := by
  have a := Program.Contains.self immCode.program
  unfold immCode program at a
  have b := a.append_right
  rw [Code.length_assemble, Nat.zero_add] at b
  have c := b.cons_tail.cons_tail
  have d := c.append_right
  rw [length_rrSearch drawPC true] at d
  have e := d.append_right
  rw [Code.length_assemble] at e
  have f := e.cons_tail.append_right
  rw [Code.length_assemble] at f
  have g := f.cons_tail.cons_tail
  have h := g.append_right
  rw [Code.length_assemble] at h
  exact ⟨a.append_left, b.head, b.cons_tail.head, c.append_left, d.append_left, e.head,
    e.cons_tail.append_left, f.head, f.cons_tail.head, g.append_left, h.head⟩

variable {n w k i j m t : ℕ} {G : Digraph (Fin n)} {x : Data 28}
  {incoming : Fin n → List (Fin n)} {P : Schedule} {ω : Tape n P}

private theorem save_spec {y : Data 28} (h : Ready incoming P k ω m i j x)
    (hw : Space incoming P w) (hm : m < P.horizon n)
    {Z : Finset (Fin n)} (hne : Z.Nonempty) (hv : VisAt Z (vis incoming) y.mem)
    (hc : y.regs finCnt = Z.card) (hp : y.regs pReg = vis incoming + n + n)
    (hr : ∀ r : Fin 28, r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg → y.regs r = x.regs r)
    (hf : ∀ a, a < vis incoming ∨ base incoming ≤ a → y.mem a = x.mem a)
    (L : List (Fin n)) (hL : L.Nodup) (heq : L.toFinset = Z)
    (ha : ∀ j (hj : j < L.length), y.mem (vis incoming + n + j) = L[j].val) :
    ∃ z, ExecWithin w save y z (9 * rrCost incoming Z + 9) ∧
      Ready incoming P k (Function.update ω ⟨m, hm⟩ Z) (m + 1) i j z ∧
      z.regs revOffB = x.regs revOffB := by
  have hl : L.length = Z.card := by rw [← heq, List.toFinset_card_of_nodup hL]
  have hn : L.length ≤ n := by simpa using hL.length_le_card
  have hle := card_le_rrCost incoming Z
  have hfit := hw.addr
  have hmax := h.buf.hi.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (n + 1) hm.le) _)
  have hm' : m + 1 ≤ (n + 1) * P.horizon n :=
    Nat.le_trans hm (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  obtain ⟨a, run, flags, arr, cur, zero, len, mem, keep⟩ :=
    Sampling.record_exec (w := w) L hL (dfsRegs_of_frame h.dfs (fun r h => hr r (.inl h)))
      (hr curB (.inl (by decide))) h.buf.lo (by fits) (heq.symm ▸ hv) (hc.trans hl.symm) ha
  have reg (r : Fin 28) (hne : r ≠ curB) (hlt : r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg) :
      a.regs r = x.regs r := by
    refine (keep r ?_).trans (hr r hlt)
    rcases hlt with h | rfl | rfl <;> exact ⟨hne, by reg_ne, by first | decide | omega⟩
  let z := (a.set outReg (m + 1)).set iReg 0
  have hincr : ExecWithin w inc a z 2 := by
    wram_exec * [inc, z, reg outReg (by decide) (by decide), h.count,
      reg cZero (by decide) (by decide), reg cOne (by decide) (by decide), h.zero, h.one]
  have fixed (r : Fin 28) (h₁ : r ≠ curB) (h₂ : r ≠ outReg)
      (hr : r.val < 18 ∨ r = compIdxReg ∨ r = oldFinReg) : z.regs r = x.regs r := by
    have h₃ : r ≠ iReg := by rintro rfl; revert hr; decide
    simp [z, Data.set_regs, h₂, h₃, reg r h₁ hr]
  refine ⟨z, (run.seq hincr).mono (by omega), ⟨⟨h.input.frame (fun j hj =>
    (mem j (.inl hj)).trans (hf j (.inl hj))), flags, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩, fixed _ (by decide) (by decide) (by decide)⟩
  · have hc' : z.regs curB = _ := (hincr.regs_eq (by decide : inc.Preserves curB)).trans cur
    rw [hc']
    exact h.buf.push hm (fun j hj hj' => (mem j (.inr ⟨hj, hj'⟩)).trans (hf j (.inr hj)))
      hL hne heq len arr
  all_goals
    try
      rw [fixed _ (by decide) (by decide) (by decide)]
      have core := h.toCore
      obtain ⟨⟩ := core
      assumption
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [fixed _ (by decide) (by decide) (by decide)]
      have hd := h.dfs
      obtain ⟨⟩ := hd
      assumption
  · exact (hincr.regs_eq (by decide : inc.Preserves pReg)).trans ((keep _ (by decide)).trans hp)
  · rw [fixed _ (by decide) (by decide) (by decide)]
    exact h.upper
  · exact (hincr.regs_eq (by decide : inc.Preserves finCnt)).trans zero
  · rfl

variable [Nonempty (Fin n)] [DecidableRel G.Adj] (M : TriggeringModel G)
  (hrows : incoming = fun v => (G.inNeighbors v).toList)

include hrows

private theorem fill_spec (hw : Space incoming P w) (ht : t ≤ P.horizon n)
    (h : Ready incoming P k ω m i j x) (hgoal : max m (x.regs revOffB) = t) :
    Simulates (Triggering.rowBias M incoming (vis incoming)) w immCode ⟨startCode.size, x⟩
      (evalWith M.rrHandler (Schedule.online.fill (TriggeringModel.rrDraw G)
        (P.horizon n) (t - m) m ω))
      fun τ o ticks => o.pc = selectPC ∧ Ready incoming P k τ t i j o.data ∧
        (ticks : ℝ) + 96 * scans (rrCost incoming) ω m ≤
          96 * scans (rrCost incoming) τ t + 2 := by
  generalize hd : t - m = d
  induction d generalizing m x ω with
  | zero =>
    have he : t = m := by omega
    rw [he, Schedule.online.fill, evalWith_pure]
    apply Simulates.branch parts.more
    rw [ite_eq_right (by rw [Cond.holds_lt, h.count]; omega)]
    apply Simulates.jump parts.exit
    exact .done ⟨rfl, h, by cast_linarith⟩
  | succ d ih =>
    have hm : m < P.horizon n := by omega
    rw [Schedule.online.fill, dite_eq_left hm, evalWith_bind]
    apply Simulates.branch parts.more
    rw [ite_eq_left (by rw [Cond.holds_lt, h.count]; omega)]
    let a := vis incoming
    have hf := hw.addr
    have hfit : Fits w (a + n + n + 2 * n + x.regs iReg + rrCost incoming univ + 2) := by
      rw [h.cost]
      unfold base at hf
      fits
    refine (Triggering.search M hrows parts.draw (by simp [immCode]) (by simp [immCode])
      3 (3 + n + 1) a (a + n) (a + n + n) (by wram_omega)
      (by wram_omega) hw.history le_rfl le_rfl hfit h.dfs h.input.csr
      h.flags h.upper h.empty h.stack).bind ?_
    rintro Z ⟨pc, y⟩ time ⟨hpc, hne, -, up, hv, hc, hp, -, hr, hf, L, hL, heq, ha⟩
    change pc = savePC at hpc
    subst pc
    obtain ⟨z, run, ready, goal⟩ := save_spec h hw hm hne hv hc hp hr hf L hL heq ha
    refine Simulates.block parts.record run fun q hq => ?_
    apply Simulates.jump parts.back
    refine (ih ready (by rw [goal]; omega) (by omega)).mono ?_
    rintro τ o r ⟨hpc, hr, ht'⟩
    refine ⟨hpc, hr, ?_⟩
    rw [scans_step] at ht'
    have hstep : time + q + 2 ≤ 96 * rrCost incoming Z := by
      have := (card_pos.mpr hne).trans_le (card_le_rrCost incoming Z)
      omega
    cast_linarith only [ht', hstep]

private theorem pick_spec (hw : Space incoming P w) (hk : 0 < k) (hkn : k ≤ n)
    (ht : t ≤ P.horizon n) (h : Ready incoming P k ω m i j x)
    (hgoal : max m (x.regs revOffB) = t) :
    Simulates (Triggering.rowBias M incoming (vis incoming)) w immCode ⟨startCode.size, x⟩
      (evalWith M.rrHandler (Schedule.online.fill (TriggeringModel.rrDraw G)
        (P.horizon n) (t - m) m ω))
      fun τ o ticks => o.pc = checkPC ∧ Core incoming P k τ t i j o.data ∧
        (ticks : ℝ) ≤ 180 * (scans (rrCost incoming) τ t + n * (k : ℝ)) ∧
        risSeeds n (o.data.regs compB) o.data = selected k τ t ht ∧
        (o.data.regs oldFinReg : ℝ) = rrCoverage (Fin.take t ht τ) (selected k τ t ht) := by
  rw [← PMF.bind_pure (evalWith _ _)]
  refine (fill_spec M hrows hw ht h hgoal).bind ?_
  rintro τ ⟨pc, a⟩ time ⟨hpc, ha, htime⟩
  change pc = selectPC at hpc
  subst pc
  obtain ⟨y, q, run, bound, core, seeds, count⟩ := select_spec hw hk hkn ha.toCore
  refine Simulates.block parts.select run fun r hr => .done ⟨rfl, core, ?_, seeds, count⟩
  have hnon : 0 ≤ scans (rrCost incoming) ω m := sum_nonneg fun _ _ => Nat.cast_nonneg _
  cast_linarith only [Nat.mul_pos (hk.trans_le hkn) hk, hnon, hr, htime, bound]

private def Done (n w : ℕ) (spent : ℝ) (out : IMM.Result (Fin n)) (o : State 28)
    (ticks : ℕ) : Prop :=
  WordRAM.step w immCode.program o = .halt (o.data.regs compB) ∧
    risSeeds n (o.data.regs compB) o.data = out.seeds ∧
    o.data.regs outReg = out.samples ∧ o.data.regs probeReg = out.probes ∧
    (ticks : ℝ) + (54 + 21 * n) + 256 * spent ≤ 256 * out.cost

private theorem finish_spec (hw : Space incoming P w) (hk : 0 < k) (hkn : k ≤ n)
    (spent l : ℝ) (ht : P.required i l ≤ P.horizon n)
    (h : Ready incoming P k ω (P.probe i) (rounds n) i x)
    (hgoal : x.regs revOffB = ⌊P.target / l⌋₊ + 1) :
    Simulates (Triggering.rowBias M incoming (vis incoming)) w immCode ⟨startCode.size, x⟩
      (evalWith M.rrHandler (Schedule.online.finish P (rrCost incoming) (List.finRange n)
        k (TriggeringModel.rrDraw G) (P.horizon n) i l spent ω)) (Done n w spent) := by
  rw [Schedule.online.finish, evalWith_bind]
  refine (pick_spec M hrows hw hk hkn ht h (by rw [hgoal]; rfl)).bind ?_
  rintro τ ⟨pc, y⟩ time ⟨hpc, core, bound, seeds, -⟩
  change pc = checkPC at hpc
  subst pc
  apply Simulates.branch parts.test
  rw [ite_eq_right (by rw [Cond.holds_lt, core.ptr, core.stop]; exact lt_irrefl _),
    evalWith_pure]
  refine .done ⟨step_halt parts.halt, ?_, core.count.trans (min_eq_left ht).symm, core.probes, ?_⟩
  · have H (a : ℕ) (ha : a ≤ P.horizon n) (he : a = P.required i l) :
        risSeeds n (y.regs compB) y = selected k τ a ha := by
      subst a
      exact seeds
    exact H _ (min_le_right _ _) (min_eq_left ht)
  · simp only [Schedule.run.finish, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    have hnon : 0 ≤ scans (rrCost incoming) τ (P.required i l) :=
      sum_nonneg fun _ _ => Nat.cast_nonneg _
    cast_linarith only [bound, Nat.mul_pos (hk.trans_le hkn) hk, hnon,
      Nat.le_mul_of_pos_right n hk]

private theorem loop_spec (hw : Space incoming P w) (hk : 0 < k) (hkn : k ≤ n)
    (hd : 0 ≤ P.d) (left : ℕ) (spent : ℝ) (hi : i + left = rounds n)
    (h : Ready incoming P k ω (P.probe i) i i x) (hgoal : x.regs revOffB = x.mem (pos incoming i)) :
    Simulates (Triggering.rowBias M incoming (vis incoming)) w immCode ⟨startCode.size, x⟩
      (evalWith M.rrHandler (Schedule.online.loop P (rrCost incoming) (List.finRange n)
        k (TriggeringModel.rrDraw G) (P.horizon n) left i spent ω)) (Done n w spent) := by
  induction left generalizing i spent ω x with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    rw [Schedule.online.loop, Fintype.card_fin]
    exact finish_spec M hrows hw hk hkn spent _ le_rfl h (hgoal.trans h.input.fallback)
  | succ left ih =>
    have hi' : i < rounds n := by omega
    have ht : P.probe (i + 1) ≤ P.horizon n := probe_bound P hi'
    have hrequest : max (P.probe i) (x.regs revOffB) = P.probe (i + 1) := by
      rw [hgoal, (h.input.table i hi').1, max_eq_right (P.probe_mono (Nat.le_succ i))]
    rw [Schedule.online.loop, evalWith_bind]
    refine (pick_spec M hrows hw hk hkn ht h hrequest).bind ?_
    rintro τ ⟨pc, a⟩ time ⟨hpc, core, bound, -, hits⟩
    change pc = checkPC at hpc
    subst pc
    apply Simulates.branch parts.test
    rw [ite_eq_left (by rw [Cond.holds_lt, core.ptr, core.stop]; wram_omega)]
    obtain ⟨b, hb, branch⟩ := advance_spec hw hd hi' core hits
    let value := P.estimate (List.finRange n) k τ (i + 1)
    let bill := spent + scans (rrCost incoming) τ (P.probe (i + 1)) + n * (k : ℝ)
    have resume (j : ℕ) (hb' : Core incoming P k τ (P.probe (i + 1)) j (i + 1) b)
        (law : PMF (IMM.Result (Fin n)))
        (rest : ∀ y, Ready incoming P k τ (P.probe (i + 1)) j (i + 1) y →
          y.regs revOffB = b.regs revOffB →
          Simulates (Triggering.rowBias M incoming (vis incoming)) w immCode ⟨startCode.size, y⟩ law
            (Done n w bill)) :
        Simulates (Triggering.rowBias M incoming (vis incoming)) w immCode ⟨nextPC, a⟩ law
          (fun z o r => Done n w spent z o (time + (1 + r))) := by
      obtain ⟨y, hy, ready, goal, -⟩ := restore_spec hw (hk.trans_le hkn) hb'
      refine Simulates.block parts.update (hb.seq hy) fun q hq => ?_
      apply Simulates.jump parts.loop
      refine (rest y ready goal).mono ?_
      rintro z o r ⟨halt, seeds, samples, probes, cost⟩
      refine ⟨halt, seeds, samples, probes, ?_⟩
      have hnon : 0 ≤ scans (rrCost incoming) τ (P.probe (i + 1)) :=
        sum_nonneg fun _ _ => Nat.cast_nonneg _
      unfold bill at cost
      cast_linarith only [cost, bound, Nat.mul_pos (hk.trans_le hkn) hk, hnon, hq]
    simp only [Schedule.afterProbe, Fintype.card_fin]
    split
    · rename_i pass
      rw [ite_eq_left pass] at branch
      have hge : 1 / (n : ℝ) ≤ value := by
        refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) pass
        have hn := hk.trans_le hkn
        exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
          (Nat.le_trans hi' (Nat.sub_le _ _))).trans (Nat.pow_log_le_self 2 hn.ne')
      have hn := hk.trans_le hkn
      exact resume _ branch.1 _ fun _ ready goal =>
        finish_spec M hrows hw hk hkn bill value (P.required_le hi' (by positivity) hge)
          ready (goal.trans branch.2)
    · rename_i fail
      rw [ite_eq_right fail] at branch
      refine resume _ branch.1 _ fun y ready goal => ih bill (by omega) ready ?_
      rw [goal, branch.2]
      by_cases hlt : i + 1 < rounds n
      · rw [(branch.1.input.table _ hlt).1, (ready.input.table _ hlt).1]
      · rw [show i + 1 = rounds n by omega, branch.1.input.fallback, ready.input.fallback]

omit hrows

private noncomputable def params (n : ℕ) (P : Schedule) : List ℕ :=
  let B := n + P.horizon n
  [num P.pilot B, den P.pilot B, num (2 - P.d) B, den (2 - P.d) B,
    num (P.target * (1 + P.d)) B, den (P.target * (1 + P.d)) B, num P.target B, den P.target B]

end Adaptive

variable {n w k : ℕ} {G : Digraph (Fin n)} {incoming : Fin n → List (Fin n)} {P : Schedule}

/-- Padded incoming CSR, seed count and four rational
coefficients for the pilot, complementary slack, adjusted target and target.
Each coefficient preserves the floors of all relevant integer multiples. -/
public noncomputable def immInput (incoming : Fin n → List (Fin n)) (k : ℕ) (P : Schedule) :=
  (Graph.mk n (rrRow incoming)).encodeCSR ++ (k :: params n P)

/-- A sufficient bound on addresses, integer dividends and row prefixes.
The last term accounts for the exponential size of a conditional bias table.
The worst case reserves a header and all vertices for each possible sample.
Unused capacity is never traversed. -/
public noncomputable def immWordBound (incoming : Fin n → List (Fin n)) (k : ℕ) (P : Schedule) :=
  base incoming + 4 * ((n + 1) * P.horizon n) + 2 * n + rrCost incoming univ + 8 +
    (immInput incoming k P).toFinset.sup id * (n + P.horizon n + 1) +
    univ.sup (fun u => vis incoming * 2 ^ (rrRow incoming u).length)

/-- A sufficient word capacity computed from the padded slot count, maximum padded
in-degree and schedule, independently of the chosen denominators. The four ratios
have denominators at most `b` and numerators at most `⌊c * b⌋₊`. The last term reserves
one index per slot and row history, even for independent edge trials. -/
@[expose] public noncomputable def immWordLimit (rows : Fin n → List (Fin n)) (k : ℕ)
    (P : Schedule) : ℕ :=
  let m := rrCost rows univ
  let Δ := univ.sup fun u => (rrRow rows u).length
  let stride := 3 + n + 1 + m + 9 + 3 * rounds n + 1
  let b := n + P.horizon n + 1
  let c := max (max P.pilot (2 - P.d)) (max (P.target * (1 + P.d)) P.target)
  let word := max (max n m) (max k (max b ⌊c * b⌋₊))
  stride + n + n + 2 * n + 4 * ((n + 1) * P.horizon n) + 2 * n + m + 8 +
    word * b + stride * 2 ^ Δ

/-- A client can use the bit length of `immWordLimit` as the width in `immRun_spec`. -/
public theorem immWordBound_le (rows : Fin n → List (Fin n)) (k : ℕ) (P : Schedule) :
    immWordBound rows k P ≤ immWordLimit rows k P := by
  let B := n + P.horizon n
  let c := max (max P.pilot (2 - P.d)) (max (P.target * (1 + P.d)) P.target)
  let R := max (B + 1) ⌊c * (B + 1 : ℕ)⌋₊
  have denom (x : ℝ) : den x B ≤ B + 1 :=
    (mem_Icc.mp (ForMathlib.Nat.exists_den_floor_mul x B).choose_spec.1).2
  have numer (x : ℝ) (hx : x ≤ c) : num x B ≤ R := by
    rcases le_total x 0 with h | h
    · rw [num, Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (by positivity))]
      exact Nat.zero_le _
    refine le_max_of_le_right (Nat.floor_mono ?_)
    exact mul_le_mul hx (Nat.cast_le.mpr (denom x)) (by positivity) (h.trans hx)
  have params_le : ∀ v ∈ params n P, v ≤ R := by
    simp only [params, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    have d (x : ℝ) : den x B ≤ R := le_max_of_le_left (denom x)
    exact ⟨numer _ (le_max_of_le_left (le_max_left ..)), d _,
      numer _ (le_max_of_le_left (le_max_right ..)), d _,
      numer _ (le_max_of_le_right (le_max_left ..)), d _,
      numer _ (le_max_of_le_right (le_max_right ..)), d _⟩
  have input : (immInput rows k P).toFinset.sup id ≤
      max (max n (rrCost rows univ)) (max k R) := by
    refine Finset.sup_le fun v hv => ?_
    rcases List.mem_append.mp (List.mem_toFinset.mp hv) with h | h
    · have hm := (Graph.mk n (rrRow rows)).le_of_mem_encodeCSR h
      simp only [Graph.m, Sampling.csrOffset_rrRow] at hm
      exact le_max_of_le_left hm
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_of_le_right (le_max_left ..)
    exact le_max_of_le_right (le_max_of_le_right (params_le v h))
  unfold immWordBound immWordLimit base vis pos
  rw [Sampling.csrOffset_rrRow]
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ input) _) ?_
  refine Finset.sup_le fun u _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)
  exact le_sup (f := fun v => (rrRow rows v).length) (mem_univ u)

/-- Exact conditional edge probabilities. The low digit of each address indexes
a CSR slot. The high digit records the earlier outcomes in that row. -/
public noncomputable def immBias (M : TriggeringModel G) (rows : Fin n → List (Fin n)) :=
  Triggering.rowBias M rows (vis rows)

namespace Adaptive

open Bernoulli (Simulates)

attribute [local wram_arith] pos vis base

private structure Loaded (n : ℕ) (P : Schedule) (x : Data 28) : Prop where
  one : x.regs cOne = 1
  three : x.regs cThree = 3
  bound : x.regs lastReg = n / 4 + 1
  pnum : x.regs offB = num P.pilot (n + P.horizon n)
  pden : x.regs edgeB = den P.pilot (n + P.horizon n)
  dnum : x.regs visB = num (2 - P.d) (n + P.horizon n)
  dden : x.regs finB = den (2 - P.d) (n + P.horizon n)
  snum : x.regs stkB = num (P.target * (1 + P.d)) (n + P.horizon n)
  sden : x.regs compB = den (P.target * (1 + P.d)) (n + P.horizon n)

private theorem row_spec {i : ℕ} {x : Data 28} (hw : Space incoming P w)
    (hd : P.d ≤ 2) (hi : i < rounds n) (h : Loaded n P x)
    (hp : x.regs pReg = pos incoming i) (hb : x.regs jReg = 2 ^ i) :
    ∃ y, ExecWithin w makeRow x y 19 ∧ y.regs pReg = pos incoming (i + 1) ∧
      y.regs jReg = 2 ^ (i + 1) ∧ RowAt incoming P i y.mem ∧
      ∀ a, a < pos incoming i ∨ pos incoming (i + 1) ≤ a → y.mem a = x.mem a := by
  have hn : 0 < n := (Nat.lt_of_le_of_lt (Nat.zero_le i) hi).trans_le
    (Nat.le_trans (Nat.sub_le _ _) (Nat.log_le_self _ _))
  have hpow : 2 ^ (i + 1) ≤ n := (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
    (Nat.le_trans hi (Nat.sub_le _ _))).trans (Nat.pow_log_le_self 2 hn.ne')
  have hpow' := hpow.trans (Nat.le_add_right n (P.horizon n))
  have ht := probe_bound P hi
  have ht' := ht.trans (Nat.le_add_left (P.horizon n) n)
  have hb' : 0 < (2 : ℕ) ^ (i + 1) := by positivity
  have hf := hw.addr
  have hs : P.horizon n ≤ (n + 1) * P.horizon n := Nat.le_mul_of_pos_left _ (by omega)
  have hf₁ := hw.mul P.pilot (by simp) _ hpow'
  have hf₂ := hw.mul (2 - P.d) (by simp) _ ht'
  have hf₃ := hw.mul (P.target * (1 + P.d)) (by simp) _ ht'
  have power : 2 ^ i + 2 ^ i = (2 : ℕ) ^ (i + 1) := by rw [pow_succ, Nat.mul_two]
  have pilot : num P.pilot (n + P.horizon n) * 2 ^ (i + 1) / den P.pilot (n + P.horizon n) + 1 =
      P.probe (i + 1) := by
    rw [ratio_eq P.pilot hpow', Schedule.probe, ite_eq_right (Nat.succ_ne_zero _)]
    push_cast
    rfl
  have next : pos incoming i + 1 + 1 + 1 = pos incoming (i + 1) := by wram_omega
  have hcut := cut_eq P.d hd (P.probe (i + 1)) _ hb'
  push_cast at hcut
  have hd₁ := den_pos P.pilot (n + P.horizon n)
  have hd₂ := den_pos (2 - P.d) (n + P.horizon n)
  have hd₃ := den_pos (P.target * (1 + P.d)) (n + P.horizon n)
  wram_exec * [makeRow, hp, hb, h.one, h.three, h.pnum, h.pden, h.dnum, h.dden, h.snum,
    h.sden, power, pilot, ratio_eq (2 - P.d) ht', ratio_eq (P.target * (1 + P.d)) ht']
  · wram_simp [RowAt, next, cut, scale_eq, hcut]
    intro a ha
    wram_simp
  all_goals
    rw [← ratio_eq _ ht']
    first | exact hf₂.of_le ((Nat.div_le_self ..).trans (Nat.le_succ _))
          | exact hf₃.of_le ((Nat.div_le_self ..).trans (Nat.le_succ _))

private def makeTable := Code.loop (.lt jReg lastReg) makeRow

-- The power already needed for the probe arithmetic also controls the loop.
private theorem table_spec {x : Data 28} (hw : Space incoming P w) (hn : 0 < n) (hd : P.d ≤ 2)
    (h : Loaded n P x) (hp : x.regs pReg = pos incoming 0) (hb : x.regs jReg = 1) :
    ∃ y, ExecWithin w makeTable x y (rounds n * 21 + 2) ∧
      y.regs pReg = pos incoming (rounds n) ∧
      (∀ j, j < rounds n → RowAt incoming P j y.mem) ∧
      ∀ a, a < pos incoming 0 ∨ pos incoming (rounds n) ≤ a → y.mem a = x.mem a := by
  have guard (j : ℕ) : 2 ^ j < n / 4 + 1 ↔ j < rounds n := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by decide), show (4 : ℕ) = 2 ^ 2 by decide,
      ← pow_add, ← Nat.le_log_iff_pow_le (by decide) hn.ne', rounds]
    omega
  let I (j : ℕ) (y : Data 28) := j ≤ rounds n ∧ Loaded n P y ∧
    y.regs pReg = pos incoming j ∧ y.regs jReg = 2 ^ j ∧
    (∀ i, i < j → RowAt incoming P i y.mem) ∧
    ∀ a, a < pos incoming 0 ∨ pos incoming (rounds n) ≤ a → y.mem a = x.mem a
  have init : I 0 x := ⟨Nat.zero_le _, h, hp, by simpa using hb, by simp, fun _ _ => rfl⟩
  have body : ∀ j a, I j a → (Cond.lt jReg lastReg).Holds a →
      ∃ l y, ExecWithin w makeRow a y 19 ∧ I l y ∧ rounds n - l < rounds n - j := by
    rintro j a ⟨-, ha, posj, power, pre, fr⟩ hj
    rw [Cond.holds_lt, power, ha.bound, guard] at hj
    obtain ⟨y, hy, out, pow, row, frame⟩ := row_spec hw hd hj ha posj power
    refine ⟨j + 1, y, hy, ⟨hj, ?_, out, pow, ?_, fun u hu =>
      (frame u (by wram_omega)).trans (fr _ hu)⟩, by omega⟩
    · obtain ⟨⟩ := ha
      constructor <;> rw [hy.regs_eq (by decide)] <;> assumption
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · unfold RowAt
        rw [frame _ (by wram_omega), frame _ (by wram_omega), frame _ (by wram_omega)]
        exact pre i hi
      · exact row
  obtain ⟨i, y, hy, ⟨hi, h, hp, pow, rows, frame⟩, stop⟩ :=
    ExecWithin.loop_invariant_state I (fun j => rounds n - j) body init
  rw [Cond.holds_lt, pow, h.bound, guard] at stop
  have he : i = rounds n := by omega
  subst i
  exact ⟨y, hy, hp, rows, frame⟩

private theorem load_spec (hw : Fits w (immWordBound incoming k P)) :
    let a : Data 28 := Data.init (immInput incoming k P)
    InputFits w (immInput incoming k P) ∧ Space incoming P w ∧
    CSRAt (rrRow incoming) 3 (3 + n + 1) a.mem ∧
    VisAt (∅ : Finset (Fin n)) (vis incoming) a.mem ∧
    ∃ x, ExecWithin w loadParams a x 30 ∧ Loaded n P x ∧ x.mem = a.mem ∧
      x.regs pReg = pos incoming 0 ∧ x.regs jReg = 1 ∧ x.regs revEdgeB = pos incoming 0 ∧
      x.regs nVerts = n ∧ x.regs compIdxReg = k ∧
      x.regs revOffB = num P.target (n + P.horizon n) ∧
      x.regs finCnt = den P.target (n + P.horizon n) := by
  intro a
  let pre := (Graph.mk n (rrRow incoming)).encodeCSR
  let B := n + P.horizon n
  let M := (immInput incoming k P).toFinset.sup id
  have hlen : pre.length + 1 = 4 + n + csrOffset (rrRow incoming) n := by
    simp only [pre, Graph.length_encodeCSR, Graph.m]
    omega
  have size : (immInput incoming k P).length + 1 = pos incoming 0 := by
    change (pre ++ (k :: params n P)).length + 1 = _
    rw [List.length_append, List.length_cons, show (params n P).length = 8 by rfl]
    wram_omega
  have value (j : ℕ) :
      a.mem (4 + n + csrOffset (rrRow incoming) n + j) = (k :: params n P).getD j 0 := by
    rw [← hlen]
    exact Data.init_mem_append _ _ _
  have mem (u : ℕ) (hu : u ∈ immInput incoming k P) : u ≤ M :=
    le_sup (f := id) (List.mem_toFinset.mpr hu)
  have hmax := Nat.le_mul_of_pos_right M (Nat.succ_pos B)
  unfold immWordBound at hw
  have space : Space incoming P w := by
    refine ⟨by fits, fun u => ?_, fun z hz t ht => ?_⟩
    · exact hw.of_le ((le_sup (f := fun v => vis incoming * 2 ^ (rrRow incoming v).length)
        (mem_univ u)).trans (Nat.le_add_left _ _))
    have hnum : num z B ≤ M := by
      apply mem
      apply List.mem_append_right
      apply List.mem_cons_of_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [params, B]
    have hprod := Nat.mul_le_mul hnum ht
    rw [Nat.mul_succ] at hw
    unfold B M at hprod
    fits
  have hbase : pos incoming 0 ≤ base incoming := by wram_omega
  refine ⟨⟨by fits, fun u hu => by have := mem u hu; fits⟩,
    space, ?_, ?_, ?_⟩
  · have hf (u : ℕ) (hu : 0 < u) (hu' : u < pre.length + 1) :
        a.mem u = (Data.init pre : Data 28).mem u := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
      exact List.getD_append pre _ 0 u (by omega)
    have csr : CSRAt (rrRow incoming) 3 (3 + n + 1) (Data.init pre : Data 28).mem :=
      (Graph.mk n (rrRow incoming)).csrAt_init
    exact csr.of_eqOn (fun _ _ => hf _ (by omega) (by omega))
      (fun _ _ => hf _ (by omega) (by omega))
  · intro u
    simp only [notMem_empty, decide_false, Bool.toNat_false]
    exact Data.init_mem_of_length_lt (by wram_omega)
  · have hv : a.mem 1 = n := rfl
    have he : a.mem 2 = csrOffset (rrRow incoming) n := rfl
    have addrEq : 4 + n + csrOffset (rrRow incoming) n + 9 = pos incoming 0 := by wram_omega
    have hv0 := value 0
    rw [Nat.add_zero] at hv0
    have hdiv := Nat.div_le_self n 4
    wram_exec * [loadParams, hv, he, hv0, value 1, value 2, value 3, value 4,
      value 5, value 6, value 7, value 8, addrEq]
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> rfl
    all_goals rfl

private theorem initial_spec (hw : Fits w (immWordBound incoming k P)) (hn : 0 < n)
    (hd : P.d ≤ 2) :
    InputFits w (immInput incoming k P) ∧ Space incoming P w ∧
    ∃ x, ExecWithin w startCode (Data.init (immInput incoming k P)) x (53 + 21 * n) ∧
      Ready incoming P k (fun _ => ∅) 0 0 0 x ∧ x.regs revOffB = x.mem (pos incoming 0) := by
  obtain ⟨fit, space, csr, flags, a, load, h, hm, hp, hb, start, verts, seeds, mul, div⟩ :=
    load_spec hw
  obtain ⟨b, gen, ptr, rows, frame⟩ := table_spec space hn hd h hp hb
  have same (r : Fin 28) (hr : makeTable.Preserves r) : b.regs r = a.regs r :=
    gen.regs_eq hr
  have hz (r : Fin 28) (hr : (loadParams.seq makeTable).Preserves r) : b.regs r = 0 :=
    (load.seq gen).regs_eq hr
  have hf := space.addr
  have hn' := Nat.le_add_right n (P.horizon n)
  have hf' := space.mul P.target (by simp) n hn'
  have hdiv := den_pos P.target (n + P.horizon n)
  have target : num P.target (n + P.horizon n) * n / den P.target (n + P.horizon n) + 1 =
      ⌊P.target / (1 / (n : ℝ))⌋₊ + 1 := by
    rw [ratio_eq _ hn', one_div, div_inv_eq_mul]
  have ht : Fits w (⌊P.target / (1 / (n : ℝ))⌋₊ + 1) := by
    rw [← target]
    fits [Nat.div_le_self (num P.target (n + P.horizon n) * n) (den P.target (n + P.horizon n))]
  have hb' : pos incoming (rounds n) + 1 + n + n + n + n = base incoming := by wram_omega
  have last : ∃ x, ExecWithin w fallback b x 12 ∧ Core incoming P k (fun _ => ∅) 0 0 0 x ∧
      x.regs revOffB = x.mem (pos incoming 0) := by
    have t : b.regs revOffB = _ := (same _ (by decide)).trans mul
    have d : b.regs finCnt = _ := (same _ (by decide)).trans div
    have v : b.regs nVerts = _ := (same _ (by decide)).trans verts
    have r : b.regs revEdgeB = _ := (same _ (by decide)).trans start
    have o : b.regs cOne = 1 := (same _ (by decide)).trans h.one
    wram_exec * [fallback, t, d, v, r, o, ptr, target, hb']
    refine ⟨⟨?_, ?_, ?_, hz _ (by decide), o, (same _ (by decide)).trans h.three, v,
      (same _ (by decide)).trans seeds, ?_, hz _ (by decide), rfl, r, hz _ (by decide)⟩, ?_⟩
    · wram_simp [Data.write_mem]
      refine ⟨?_, ?_, by simp⟩
      · apply csr.of_eqOn <;> intro u hu <;>
          rw [Function.update_of_ne (by wram_omega), frame _ (by wram_omega), hm]
      · intro j hj
        update_simp [RowAt, pos] using rows j hj
    · intro u
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by wram_omega), frame _ (by wram_omega), hm]
      exact flags u
    · wram_simp
      exact ⟨Nat.zero_le _, le_rfl, by simp, by simp [scans], [], .nil _, by simp⟩
    all_goals rfl
  obtain ⟨x, hx, core, reg⟩ := last
  obtain ⟨y, hy, ready, goal, mem⟩ := restore_spec space hn core
  have hr : rounds n < n := by
    have := Nat.log_le_self 2 n
    unfold rounds
    omega
  refine ⟨fit, space, y, ((load.seq (gen.seq hx)).seq hy).mono (by omega), ready, ?_⟩
  rw [goal, reg, mem]

variable [Nonempty (Fin n)] [DecidableRel G.Adj] (M : TriggeringModel G)

private theorem simulates {ε ℓ : ℝ} (hk : 0 < k) (hkn : k ≤ n) (he : 0 < ε) (he' : ε ≤ 1)
    (hw : Fits w (immWordBound (fun v => (G.inNeighbors v).toList) k (IMM.schedule n k ε ℓ))) :
    let rows := fun v => (G.inNeighbors v).toList
    let P := IMM.schedule n k ε ℓ
    InputFits w (immInput rows k P) ∧
    Simulates (immBias M rows) w immCode (State.init (immInput rows k P))
      (M.imm (List.finRange n) k ε ℓ) fun out o ticks =>
        WordRAM.step w immCode.program o = .halt (o.data.regs compB) ∧
        risSeeds n (o.data.regs compB) o.data = out.seeds ∧
        o.data.regs outReg = out.samples ∧ o.data.regs probeReg = out.probes ∧
        (ticks : ℝ) + 1 ≤ 256 * out.cost := by
  intro rows P
  obtain ⟨fit, space, x, run, h, goal⟩ :=
    initial_spec hw (hk.trans_le hkn) (IMM.schedule_slack n k ℓ he he').2
  refine ⟨fit, ?_⟩
  refine Simulates.block parts.init run fun q hq => ?_
  rw [Nat.zero_add]
  have heq : M.imm (List.finRange n) k ε ℓ =
      evalWith M.rrHandler (P.online (rrCost rows) (List.finRange n) k (TriggeringModel.rrDraw G)
        (P.horizon n)) := by
    rw [M.imm_eq_map_run, Schedule.evalWith_online, M.evalWith_rrDraw, Fintype.card_fin]
  rw [heq, Schedule.online, Fintype.card_fin]
  have hzero : P.probe 0 = 0 := by simp [Schedule.probe]
  refine (loop_spec M rfl space hk hkn (IMM.schedule_slack n k ℓ he he').1.le
    (rounds n) 0 (zero_add _) ?_ ?_).mono ?_
  · rw [hzero]; exact h
  · exact goal
  · rintro out o t ⟨halt, seeds, samples, probes, time⟩
    refine ⟨halt, seeds, samples, probes, ?_⟩
    cast_linarith only [hq, time]

end Adaptive

variable [Nonempty (Fin n)] [DecidableRel G.Adj] (M : TriggeringModel G)

/-- Test a halted IMM result. The returned address locates the seed vector.
Registers 7 and 4 hold the number of retained records and completed probes. -/
@[expose] public def immEvent (n : ℕ) (test : Finset (Fin n) → ℕ → ℕ → Prop) :
    Set (RandCfg 28) :=
  {c | ∃ e y, c = .halted e y ∧ test (risSeeds n e y) (y.regs outReg) (y.regs 4)}

/-- An observation time covering every execution, even if every sample visits the
whole graph. There are at most `rounds n` probes, one final selection and one
generation charge for the retained prefix. -/
@[expose] public noncomputable def immClock (rows : Fin n → List (Fin n)) (k : ℕ) (P : Schedule) :=
  256 * ((rounds n + 3) * (P.horizon n * rrCost rows univ) + (rounds n + 1) * n * k)

omit [Nonempty (Fin n)] in
private theorem run_bounds (rows : Fin n → List (Fin n)) (k : ℕ) (P : Schedule) (ω : Tape n P) :
    let o := P.run (rrCost rows) (List.finRange n) k ω
    0 ≤ o.cost ∧ ⌊256 * o.cost⌋₊ ≤ immClock rows k P := by
  rw [Schedule.run_eq]
  let V := (P.horizon n : ℝ) * rrCost rows univ
  let j := P.stop (List.finRange n) k ω
  have hscan (t) : 0 ≤ scans (rrCost rows) ω t ∧ scans (rrCost rows) ω t ≤ V := by
    refine ⟨sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
    unfold scans
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ univ)
      (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
    refine (sum_le_sum (fun i _ => Nat.cast_le.mpr (rrCost_le_univ rows (ω i)))).trans ?_
    simp [V]
  have hj : (j : ℝ) ≤ rounds n :=
    Nat.cast_le.mpr (by simpa using P.stop_le (List.finRange n) k ω)
  have hprobes : ∑ a ∈ range (j + 1), scans (rrCost rows) ω (P.probe a) ≤
      ((rounds n : ℝ) + 1) * V := by
    refine (sum_le_sum (fun i _ => (hscan (P.probe i)).2)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left hj 1) (by unfold V; positivity)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add_left hj 1) (Nat.cast_nonneg n)) (Nat.cast_nonneg k)
  simp only [Schedule.charges, Schedule.volume, Schedule.work, Fintype.card_fin]
  refine ⟨add_nonneg (add_nonneg (hscan _).1 (add_nonneg (hscan _).1
    (sum_nonneg fun _ _ => (hscan _).1))) (by positivity), Nat.floor_le_of_le ?_⟩
  unfold immClock
  push_cast
  let m := P.length (List.finRange n) k ω
  change 256 * (scans _ ω m + (scans _ ω m + _) + ((j : ℝ) + 1) * n * k) ≤ _
  unfold V at hprobes
  have hv := (hscan m).2
  unfold V at hv
  linarith only [hv, hprobes, hc]

/-- Algorithms 2–3 and the bounds of Theorem 4 of [TangShiXiao2015], pp. 1544–1545,
on the indexed Bernoulli word RAM. Each uniform root draw and each trial at an exact
conditional bias costs one instruction. Following §2.2, the graph is preprocessed.
`immWordBound` covers the bias addresses, potentially exponential in the maximum in-degree.
`immInput` encodes the parameters by four floor-preserving ratios. The program builds its
threshold table. Graph and bias preparation, conversion of the real parameters, simulation
from fair bits and external decoding are outside the clock.

The expectation counts instructions through the first halt, including executions that
miss the approximation target. At every clock at least `immClock`, all runs have halted
and the seeds, sample count and probe count have the online algorithm's joint law. -/
public theorem immRun_spec {ε ℓ : ℝ} (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 ≤ ℓ) :
    let rows := fun v => (G.inNeighbors v).toList
    let P := IMM.schedule n k ε ℓ
    let input := immInput rows k P
    let bias := immBias M rows
    ∀ w, Fits w (immWordBound rows k P) →
      InputFits w input ∧
      Bernoulli.expectedTime bias w immCode (State.init input) ≤
        ENNReal.ofReal (256 * (66050 * ((n : ℝ) + ∑ v, (G.inDegree v : ℝ)) *
          (((k : ℝ) + ℓ) * Real.log n / ε ^ 2))) ∧
      ∀ T ≥ immClock rows k P,
        let run := Bernoulli.eval bias w immCode T (State.init input)
        (∀ test, run.toOuterMeasure (immEvent n test) =
          (M.imm (List.finRange n) k ε ℓ).toOuterMeasure
            {o | test o.seeds o.samples o.probes}) ∧
        (∀ c ∈ run.support, ∃ e y, c = .halted e y ∧ (risSeeds n e y).card = k) ∧
        1 - 1 / (n : ℝ) ^ ℓ ≤ (run.toOuterMeasure (immEvent n fun seeds _ _ =>
          ∀ S : Finset (Fin n), S.card ≤ k →
            (1 - Real.exp (-1) - ε) * M.influence S ≤ M.influence seeds)).toReal := by
  classical
  intro rows P input bias w hw
  obtain ⟨fit, sim⟩ := simulates M hk hkn he he' hw
  let law := M.imm (List.finRange n) k ε ℓ
  have finite : law.support.Finite := by
    unfold law
    rw [TriggeringModel.imm_eq_map_run, PMF.support_map]
    exact (Set.toFinite _).image _
  have bounds (o : IMM.Result (Fin n)) (ho : o ∈ law.support) :
      0 ≤ o.cost ∧ ⌊256 * o.cost⌋₊ ≤ immClock rows k P := by
    unfold law at ho
    rw [TriggeringModel.imm_eq_map_run, Fintype.card_fin, PMF.support_map] at ho
    obtain ⟨ω, -, rfl⟩ := ho
    exact run_bounds rows k P ω
  have guarantee := M.imm_approx_and_expected_work
    (List.toFinset_finRange n) (by simpa using hn) hk (by simpa using hkn) he he' hl
  simp only [Fintype.card_fin] at guarantee
  obtain ⟨card, approx, work⟩ := guarantee
  let clock (o : IMM.Result (Fin n)) := ⌊256 * o.cost⌋₊
  have ticks (o : IMM.Result (Fin n)) (q : ℕ) (hq : (q : ℝ) + 1 ≤ 256 * o.cost) :
      q < clock o := Nat.le_floor (by simpa using hq)
  refine ⟨fit, ?_, ?_⟩
  · refine (sim.expectedTime_le clock ?_).trans ?_
    · rintro o s q ⟨halt, -, -, -, time⟩
      exact ⟨ticks o q time, _, halt⟩
    have zero (o) (ho : o ∉ finite.toFinset) : law o = 0 :=
      (law.apply_eq_zero_iff o).mpr (by simpa using ho)
    change (∑' o, law o * clock o) ≤ _
    change (∑' o, (law o).toReal * o.cost) ≤ _ at work
    rw [tsum_eq_sum (s := finite.toFinset) (fun o ho => by rw [zero o ho, zero_mul])]
    rw [tsum_eq_sum (s := finite.toFinset) (fun o ho => by simp [zero o ho])] at work
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left work
      (by norm_num : (0 : ℝ) ≤ 256)))
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine sum_le_sum fun o ho => ?_
      have hc := (bounds o (finite.mem_toFinset.mp ho)).1
      rw [mul_left_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (law.apply_ne_top o)]
      exact mul_le_mul_right (by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))) _
    · intro o ho
      have := (bounds o (finite.mem_toFinset.mp ho)).1
      positivity
  · intro T hT run
    have joint (test : Finset (Fin n) → ℕ → ℕ → Prop) :
        run.toOuterMeasure (immEvent n test) =
          law.toOuterMeasure {o | test o.seeds o.samples o.probes} := by
      symm
      refine sim.event_eq T _ _ ?_
      rintro o s q ⟨halt, seeds, samples, probes, time⟩ hs
      have ht := (bounds o hs).2.trans hT
      refine ⟨(ticks o q time).trans_le ht, _, halt, ?_⟩
      simp [immEvent, seeds, samples, ← show probeReg = 4 from rfl, probes]
    refine ⟨joint, ?_, ?_⟩
    · have hall := joint fun seeds _ _ => seeds.card = k
      rw [(law.toOuterMeasure_apply_eq_one_iff _).mpr (fun o ho => (card o ho).1)] at hall
      exact (run.toOuterMeasure_apply_eq_one_iff _).mp hall
    · rw [joint]
      exact approx

end Cslib.Algorithms.WordRAM
