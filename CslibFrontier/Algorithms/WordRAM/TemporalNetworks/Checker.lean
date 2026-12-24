/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.BaseChange
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Instance
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Program
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.InstantaneousReaction
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Rounds
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Dynamic controllability in cubic time on the word RAM

Morris's algorithm decides whether a simple temporal network with uncertainty is dynamically
controllable. This file proves its cubic running time, for a fixed program on the word RAM. For `n`
time-points and integer bounds, the program halts within `200 (n + 1)³` instructions at every word
width that fits `Instance.wordBound`, which is linear in `n²` and in the largest absolute value of a
bound.

## Main results

* `decidesInTime_isDynamicallyControllable_real`: the program decides dynamic controllability with
  instantaneous reaction, for real times and durations, also when least durations are `0`.
* `decidesInTime_isDynamicallyControllable`: the same in integer time, for positive least durations.
* `decidesInTime_isCausallyControllable`: in integer time, for causal strategies, also when least
  durations are `0`.
* `inputAdmissible_encode`: every network has a word width at which the program runs on it.

## Differences from the source

* The bounds of the network are integers, one word each, and every instruction costs one, including
  multiplication and remainder. Morris has real bounds and no machine model.
* The nearest time-point is found by scanning all of them. Morris uses a Fibonacci heap. Both give
  `O(n²)` for a search in a dense network. His remarks on sparse networks are not covered.
* A search that reaches an unfinished time-point is dropped and later run again. Morris pauses it in
  a recursive call. This adds at most `n` searches.
* Links are not brought into normal form, where the least duration is `0`. The lower-case and
  upper-case edges have the lengths `x` and `-y` for the bounds `x` and `y`.
* A time-point has one search for each upper-case edge into it and one for its negative ordinary
  edges, while Morris first splits the nodes. Searches start from negative edges only, and every
  time-point is searched from.
  `CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.BackPropagation` explains why
  the figure must not be read literally here.
* The graph has no ordinary edges for the bounds of a contingent link, unlike that of Morris.
* Morris requires the least duration to be less than the greatest. Here they may be equal, but not
  both `0`.

## References

* [P. H. Morris, *Dynamic Controllability and Dispatchability Relationships*][Morris2014],
  Section 4 with Figure 1
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encode_ne_one encodeDist_top encodeDist_coe)

variable {w : ℕ} (I : Instance)

/-- Every link is a start of one time-point only, so the starts cost at most `A (m + n)`. -/
private theorem startCost_sum_le (A C : ℕ) :
    ∑ v, ∑ q ∈ Finset.range (I.m + 1), startCost I A C v q ≤
      C * (I.n * (I.m + 1)) + A * (I.m + I.n) := by
  classical
  let P : Fin I.n → ℕ → Prop := fun v q => ∃ s, startWord s = q ∧ ∀ k, s = some k → I.net.act k = v
  have h₁ : ∀ v q, startCost I A C v q ≤ C + if P v q then A else 0 := fun v q => by
    unfold startCost
    by_cases h : P v q
    · rw [ite_eq_left h, ite_eq_left h]; omega
    · rw [ite_eq_right h, ite_eq_right h]; omega
  have h₂ : ∀ q ∈ Finset.range I.m, ∑ v, (if P v q then A else 0) ≤ A := fun q hq => by
    rw [Finset.mem_range] at hq
    calc ∑ v, (if P v q then A else 0) ≤ ∑ v, if v = I.net.act ⟨q, hq⟩ then A else 0 := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases h : P v q
          · obtain ⟨s, hs, hv⟩ := h
            have : I.net.act ⟨q, hq⟩ = v := hv _ (startWord_eq (k := ⟨q, hq⟩).mp hs)
            rw [ite_eq_left this.symm]
            split_ifs <;> omega
          · rw [ite_eq_right h]; exact Nat.zero_le _
      _ = A := by simp
  have h₃ : ∑ v : Fin I.n, (if P v I.m then A else 0) ≤ A * I.n := by
    refine (Finset.sum_le_card_nsmul _ _ A fun v _ => ?_).trans ?_
    · split_ifs <;> omega
    · simp [Nat.mul_comm]
  calc _ ≤ ∑ v : Fin I.n, ∑ q ∈ Finset.range (I.m + 1), (C + if P v q then A else 0) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun q _ => h₁ v q
    _ = C * (I.n * (I.m + 1)) + ∑ q ∈ Finset.range (I.m + 1), ∑ v, if P v q then A else 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_comm]
        ring
    _ ≤ _ := by
        rw [Finset.sum_range_succ, Nat.mul_add]
        have := Finset.sum_le_card_nsmul _ _ A h₂
        simp only [Finset.card_range, smul_eq_mul] at this
        rw [Nat.mul_comm] at this
        rw [Nat.mul_add A]
        omega

private theorem pot_le (A C : ℕ) (st nxt : Fin I.n → ℕ) (r : ℕ) :
    pot I A C st nxt r ≤ A * (3 * I.n) + C * (I.n * (I.n + 3)) := by
  have hmn := I.m_le_n
  have h₁ := (Finset.card_filter_le Finset.univ fun v => st v = 0).trans (Finset.card_fin I.n).le
  have h₂ := (Finset.card_filter_le Finset.univ fun v => st v ≠ 2).trans (Finset.card_fin I.n).le
  have h₃ : ∑ v, ∑ q ∈ Finset.Ico (nxt v) (I.m + 1), startCost I A C v q ≤
      ∑ v, ∑ q ∈ Finset.range (I.m + 1), startCost I A C v q :=
    Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset fun q hq => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hq ⊢; omega
  have h₄ := startCost_sum_le I A C
  have h₅ := Nat.mul_le_mul_left A h₁
  have h₆ := Nat.mul_le_mul_left C h₂
  have h₇ := Nat.mul_le_mul_left C (Nat.sub_le I.n r)
  have h₈ : C * (I.n * (I.m + 1)) ≤ C * (I.n * (I.n + 1)) := by gcongr
  have h₉ : A * (I.m + I.n) ≤ A * (I.n + I.n) := by gcongr
  unfold pot
  calc _ ≤ A * I.n + (C * (I.n * (I.n + 1)) + A * (I.n + I.n)) + C * I.n + C * I.n := by omega
    _ = _ := by ring

private theorem exec_setupCode (hw : Fits w I.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init I.encode) y 24 ∧ Regs I.n I.m y ∧
      y.mem = (Data.init I.encode : Data (27 + 9)).mem ∧ y.regs Reg.ans = 1 ∧
      y.regs Reg.root = 0 ∧ y.regs Reg.top = 0 := by
  have hmn := I.m_le_n
  have big : ∀ a, a ≤ I.wordBound → Fits w a := fun a h => hw.of_le h
  have h₁ := I.init_one (r := 27 + 9)
  have h₂ := I.init_two (r := 27 + 9)
  have b₀ : Fits w 3 := big _ (by unfold Instance.wordBound; omega)
  have b₁ : Fits w (aLink I.n I.m) := big _ (by
    simp only [aLink, aStack, aNext, aStat, aSeen, aDist, Instance.wordBound]; omega)
  have b₂ : Fits w (I.n * I.n) := big _ (by unfold Instance.wordBound; omega)
  wram_exec * [setupCode, h₁, h₂]
  exact ⟨by constructor <;> wram_simp, by wram_simp⟩

private theorem exec_linkCode (hw : Fits w I.wordBound) (z : Data (27 + 9)) (hz : Regs I.n I.m z)
    (hm : z.mem = (Data.init I.encode : Data (27 + 9)).mem) :
    ∃ y, ExecWithin w linkCode z y (8 * I.m + 4) ∧ NetAt I y.mem ∧
      ∀ a, a < aLink I.n I.m → y.mem a = z.mem a := by
  have hmn := I.m_le_n
  have big : ∀ a, a ≤ I.wordBound → Fits w a := fun a h => hw.of_le h
  wram_exec * [linkCode]
  wram_loop_count (fun k y => (∀ a, a < aLink I.n I.m → y.mem a = z.mem a) ∧
      (∀ j : Fin I.m, j.val < k → y.mem (aLink I.n I.m + I.net.tgt j) = j + 1) ∧
      ∀ v : Fin I.n, (∀ j : Fin I.m, j.val < k → I.net.tgt j ≠ v) →
        y.mem (aLink I.n I.m + v) = 0) limit I.m cost 6
  · intro v _
    rw [hm]
    exact I.init_of_le (by simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega)
  · intro k hk v m' hi ⟨h₁, h₂, h₃⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin I.m, j.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hjm := j.isLt
    have htn := (I.net.tgt j).isLt
    have r₁ : m' (I.n * I.n + 3 + I.m + j) = I.net.tgt j := by
      rw [h₁ _ (by simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega), hm]
      exact I.init_tgt j
    have b₁ : Fits w (aLink I.n I.m + I.net.tgt j) := big _ (by
      simp only [aLink, aStack, aNext, aStat, aSeen, aDist, Instance.wordBound]; omega)
    have b₂ : Fits w (I.n * I.n + 3 + I.m + j) := big _ (by unfold Instance.wordBound; omega)
    have b₃ : Fits w (j.val + 1) := big _ (by unfold Instance.wordBound; omega)
    wram_exec * [hz.h_tgt, hz.h_link, hz.h_one, hi, r₁]
    refine ⟨by wram_simp, fun a ha => ?_, fun i hik => ?_, fun u hu => ?_⟩
    · have : a ≠ aLink I.n I.m + I.net.tgt j := by omega
      wram_simp [this, h₁ a ha]
    · by_cases hij : i = j
      · subst hij; wram_simp
      · have hne : aLink I.n I.m + (I.net.tgt i).val ≠ aLink I.n I.m + (I.net.tgt j).val := fun e =>
          hij (I.wellFormed.tgt_injective (Fin.ext (by omega)))
        have := Fin.val_ne_of_ne hij
        wram_simp [hne, h₂ i (by omega)]
    · have := Fin.val_ne_of_ne (hu j (by omega))
      have hne : aLink I.n I.m + u.val ≠ aLink I.n I.m + (I.net.tgt j).val := by omega
      wram_simp [hne, h₃ u fun i hi => hu i (by omega)]
  · intro v m' hi ⟨h₁, h₂, h₃⟩
    have low : ∀ a, a < aLink I.n I.m → m' a = (Data.init I.encode : Data (27 + 9)).mem a :=
      fun a ha => by rw [h₁ a ha, hm]
    have hl : I.n * I.n + 3 + I.m + I.m + I.m + I.m ≤ aLink I.n I.m := by
      simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega
    refine ⟨by omega, ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => h₂ k k.isLt,
      fun v hv => h₃ v fun j _ => hv j⟩, h₁⟩
    · rw [low _ (by omega)]; exact I.init_act k
    · rw [low _ (by omega)]; exact I.init_tgt k
    · rw [low _ (by omega)]; exact I.init_lower k
    · rw [low _ (by omega)]; exact I.init_upper k

private theorem roundInv_init {y : Data (27 + 9)} (hN : NetAt I y.mem)
    (hy : ∀ a, a < aLink I.n I.m → y.mem a = (Data.init I.encode : Data (27 + 9)).mem a)
    (ha : y.regs Reg.ans = 1)
    (hr : y.regs Reg.root = 0) (ht : y.regs Reg.top = 0) :
    RoundInv I (2 * I.maxAbs + 1) y := by
  have hP := STNU.SearchProgress.init I.net
  rcases Nat.eq_zero_or_pos I.n with h0 | hpos
  · refine .inr (.inr ⟨ha, by rw [hr, h0], hP.not_hasSRNLoop I.wellFormed.lower_nonneg fun x => ?_⟩)
    have := x.isLt; omega
  · refine .inl ⟨ha, I.net.req, fun _ => 0, fun _ => 0, fun _ => ⟨0, hpos⟩, ?_⟩
    rw [hr, ht]
    have big : I.n * I.n + 4 * I.m + 3 = aDist I.n I.m := by simp only [aDist]; omega
    constructor
    · exact hN
    · intro i j
      have := List.mul_add_lt_sq i.isLt j.isLt
      rw [hy _ (by simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega)]
      exact I.init_req i j
    · exact I.encodeDist_req_le
    · intro v
      have := v.isLt
      rw [hy _ (by simp only [aLink, aStack, aNext]; omega)]
      exact I.init_of_le (by simp only [aStat, aSeen]; omega)
    · intro v
      have := v.isLt
      rw [hy _ (by simp only [aLink, aStack]; omega)]
      exact I.init_of_le (by simp only [aNext, aStat, aSeen]; omega)
    · exact fun i hi => absurd hi (Nat.not_lt_zero _)
    · exact fun i j hi => absurd hi (Nat.not_lt_zero _)
    · intro v; simp
    · exact fun _ => Nat.zero_le _
    · exact fun _ => Nat.zero_le _
    · exact fun i hi => absurd hi (Nat.not_lt_zero _)
    · exact Nat.zero_le _
    · exact fun v hv => absurd hv (Nat.not_lt_zero _)
    · refine ⟨fun _ _ => False, fun _ _ _ => ⊤, 0, ?_, fun x s h _ => absurd h (Nat.not_lt_zero _)⟩
      simpa using hP

private theorem exec_solver (hw : Fits w I.wordBound) :
    ∃ y, ExecWithin w solver (Data.init I.encode) y (200 * (I.n + 1) ^ 3 - 1) ∧
      ((y.regs Reg.ans = 1 ∧ ¬ I.net.HasSRNLoop .instantaneous) ∨
        (y.regs Reg.ans = 0 ∧ I.net.HasSRNLoop .instantaneous)) := by
  have hmn := I.m_le_n
  have big : ∀ a, a ≤ I.wordBound → Fits w a := fun a h => hw.of_le h
  have hA : Fits w (aLink I.n I.m + I.n) := big _ (by
    simp only [aLink, aStack, aNext, aStat, aSeen, aDist, Instance.wordBound]
    omega)
  have b₁ : Fits w 2 := big _ (by
    unfold Instance.wordBound
    omega)
  have b₂ : Fits w (2 * I.maxAbs + 1 + 1) := big _ (by
    unfold Instance.wordBound
    omega)
  refine WP.exists_execWithin ?_
  unfold solver
  wram_call (exec_setupCode I hw) with y₁ ⟨hz₁, hm₁, ha₁, hr₁, ht₁⟩
  wram_call (exec_linkCode I hw y₁ hz₁ hm₁) framed with v₂ m₂ ⟨hN, hy⟩
  have hinit : RoundInv I (2 * I.maxAbs + 1) (Data.havoc linkCode y₁ v₂ m₂) :=
    roundInv_init I (by simpa only [Data.havoc_mem] using hN)
      (fun a ha => by wram_simp [hy a ha, hm₁]) (by wram_simp [ha₁])
      (by wram_simp [hr₁]) (by wram_simp [ht₁])
  wram_loop_potential (RoundInv I (2 * I.maxAbs + 1)) potential (roundPot I)
  · intro v m' hI hlt
    rw [hz₁.h_n] at hlt
    exact wp_roundCode hA b₁ (by omega) b₂ I.encode_lower_le
      (fun k => Nat.succ_le_succ (I.encode_upper_le k)) _ (by struct_frame hz₁) hI
      (by wram_simp [hlt])
  · intro v m' hI hlt
    refine ⟨?_, ?_⟩
    · have hφ : roundPot I (Data.havoc linkCode y₁ v₂ m₂) ≤
          fullCost I.n * (3 * I.n) + 30 * (I.n * (I.n + 3)) := by
        unfold roundPot
        split_ifs
        · exact Nat.zero_le _
        · exact pot_le I _ _ _ _ _
      have e₁ : fullCost I.n * (3 * I.n) + 30 * (I.n * (I.n + 3)) =
          156 * I.n ^ 3 + 546 * I.n ^ 2 + 468 * I.n := by
        unfold fullCost
        ring
      have e₂ : 200 * (I.n + 1) ^ 3 = 200 * I.n ^ 3 + 600 * I.n ^ 2 + 600 * I.n + 200 := by ring
      omega
    · have hlt' : ¬ v Reg.root < I.n := by rwa [hz₁.h_n] at hlt
      rcases hI with ⟨ha, O, st, nxt, stk, h⟩ | ⟨ha, -, h⟩ | ⟨ha, -, h⟩ <;> wram_simp at ha
      · obtain ⟨fin, D, rank, hP, -⟩ := h.prog
        refine .inl ⟨ha, hP.not_hasSRNLoop I.wellFormed.lower_nonneg fun x => h.root x ?_⟩
        wram_simp
        omega
      · exact .inr ⟨ha, h⟩
      · exact .inl ⟨ha, h⟩

/-- At every word width that fits `wordBound`, the program halts within `200 (n + 1)³` instructions
and answers whether the network is causally controllable. -/
theorem program_answers {w : ℕ} (hw : Fits w I.wordBound) :
    program.Answers w I.encode I.net.IsCausallyControllable (200 * (I.n + 1) ^ 3) := by
  obtain ⟨y, he, hy⟩ := exec_solver I hw
  obtain ⟨T, hT, -, hex, -⟩ := ExecWithin.to_program_init he (I.inputFits_encode hw) Reg.ans
  have hpos : 0 < 200 * (I.n + 1) ^ 3 := by positivity
  refine ⟨_, _, hex, by omega, by omega, ?_⟩
  rw [STNU.isCausallyControllable_iff_not_hasSRNLoop I.wellFormed]
  rcases hy with ⟨h, hl⟩ | ⟨h, hl⟩ <;> simp [h, hl]

/-- The program answers whether the network is dynamically controllable with instantaneous reaction
in real time, where the times of execution and the durations are real numbers. -/
theorem program_answers_real {w : ℕ} (hw : Fits w I.wordBound) :
    program.Answers w I.encode
      ((I.net.map (Int.castAddHom ℝ)).IsDynamicallyControllable .instantaneous)
      (200 * (I.n + 1) ^ 3) :=
  (program_answers I hw).congr
    (STNU.isDynamicallyControllable_instantaneous_map_iff_isCausallyControllable
      Int.cast_strictMono I.wellFormed).symm

/-- In integer time and for positive least durations, the program answers whether the network is
dynamically controllable with instantaneous reaction. -/
theorem program_answers_of_wellFormed {w : ℕ} (hN : I.net.WellFormed) (hw : Fits w I.wordBound) :
    program.Answers w I.encode (I.net.IsDynamicallyControllable .instantaneous)
      (200 * (I.n + 1) ^ 3) :=
  (program_answers I hw).congr (STNU.isCausallyControllable_iff_isDynamicallyControllable hN)

/-- Every network fits some word width. -/
theorem inputAdmissible_encode :
    InputAdmissible (fun _ (I : Instance) => I.encode) fun I w => Fits w I.wordBound :=
  .of_width Instance.wordBound (fun _ => Nat.lt_two_pow_self)
    fun I => I.inputFits_encode Nat.lt_two_pow_self

/-- **Dynamic controllability is decided in cubic time** ([Morris2014][Morris2014], Section 4), for
networks with integer bounds. Reaction is instantaneous, times and durations are real numbers, and
least durations may be `0`. Greatest durations are positive, as in every `Instance`. -/
theorem decidesInTime_isDynamicallyControllable_real :
    program.DecidesInTime (fun _ (I : Instance) => I.encode)
      {I | (I.net.map (Int.castAddHom ℝ)).IsDynamicallyControllable .instantaneous}
      (fun I _ => 200 * (I.n + 1) ^ 3) fun I w => Fits w I.wordBound :=
  fun I _ hw _ => program_answers_real I hw

/-- Causal controllability in integer time is decided in cubic time, for least durations from
`0` on. -/
theorem decidesInTime_isCausallyControllable :
    program.DecidesInTime (fun _ (I : Instance) => I.encode) {I | I.net.IsCausallyControllable}
      (fun I _ => 200 * (I.n + 1) ^ 3) fun I w => Fits w I.wordBound :=
  fun I _ hw _ => program_answers I hw

/-- Dynamic controllability with instantaneous reaction in integer time is decided in cubic time,
for positive least durations. -/
theorem decidesInTime_isDynamicallyControllable :
    program.DecidesInTime (fun _ (I : {I : Instance // I.net.WellFormed}) => I.val.encode)
      {I | I.val.net.IsDynamicallyControllable .instantaneous}
      (fun I _ => 200 * (I.val.n + 1) ^ 3) fun I w => Fits w I.val.wordBound :=
  fun I _ hw _ => program_answers_of_wellFormed I.val I.property hw

/-- The program does not read the word width. -/
theorem not_readsWidth_program : ¬ program.ReadsWidth :=
  Code.not_readsWidth_program (by decide +kernel) Reg.ans

/-- The program is deterministic. -/
theorem isRandFree_program : program.IsRandFree :=
  show (solver.program Reg.ans).IsRandFree from Code.isRandFree_program.2 (by decide +kernel)

end Cslib.Algorithms.WordRAM.TemporalNetworks
