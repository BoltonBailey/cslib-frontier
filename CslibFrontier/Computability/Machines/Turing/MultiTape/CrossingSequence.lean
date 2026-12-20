/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Space
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Size
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crossing sequences and cut-and-paste for multi-tape Turing machines

Develops the crossing-sequence method for canonical deterministic multi-tape Turing machines
(`Turing.MultiTapeTM`) with a read-only input tape, `k` work tapes, and a write-only output tape.

For a cut `p ∈ {1, …, w.length - 1}` partitioning input positions `{0, …, w.length + 1}` into
`{0, …, p}` and `{p + 1, …, w.length + 1}`, a transition `t → t + 1` is a `p`-crossing when the
input head changes halves. The crossing sequence records the input-independent work-and-output
snapshot (`state`, `output`, `workTapePos`, `workTapes`) immediately after each `p`-crossing.

## Main definitions

* `Turing.MultiTapeTM.WorkOutputSnap`: input-independent work-and-output snapshot.
* `Turing.MultiTapeTM.isCrossingTrans`, `Turing.MultiTapeTM.crossingTimes`,
  `Turing.MultiTapeTM.crossingSeq`, `Turing.MultiTapeTM.crossingCount`: `p`-crossings up to `t₀`.
* `Turing.MultiTapeTM.isMoveTrans`, `Turing.MultiTapeTM.moveStepCount`: input-head move steps.
* `Turing.MultiTapeTM.ValidTapeBounds`, `Turing.MultiTapeTM.CanonicalSnapshot`,
  `Turing.MultiTapeTM.snapshotBitBudget`: finite space-`S` snapshot space and bit budget `B_M(S)`.
* `Turing.MultiTapeTM.SnapshotFits`, `Turing.MultiTapeTM.encodeSnap`: history-independent
  canonical snapshot encoding.

## Main results

* `Turing.MultiTapeTM.cutAndPaste_computes`: universal cut-and-paste for halting runs of any
  deterministic multi-tape Turing machine.
* `Turing.MultiTapeTM.sum_crossingCount_le_moveStepCount`: `∑ p ∈ P, crossingCount ≤ moveStepCount`.
* `Turing.MultiTapeTM.two_le_card_canonicalSnapshot`,
  `Turing.MultiTapeTM.card_canonicalSnapshot_lt_two_pow`: `2 ≤ |CanonicalSnapshot k State S| <
  2 ^ snapshotBitBudget k State S` whenever `k ≤ S` (including `k = S = 0`).
* `Turing.MultiTapeTM.runsInSpace_effective`: effective space `min S (k * (T + 1)) ≥ k`.
* `Turing.MultiTapeTM.snapshotFits_runFrom`, `Turing.MultiTapeTM.encodeSnap_injective`: canonical
  injective embedding of all reachable snapshots of a 1-bit-output run.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*}

/-! ### Work-and-output snapshots and crossing sequences -/

/-- The input-independent portion of a configuration: control state, output tape, work-tape head
positions, and work-tape contents. -/
@[ext]
structure WorkOutputSnap (k : ℕ) (Symbol State : Type*) where
  /-- Control state (`none` when halted). -/
  state : Option State
  /-- Contents of the write-only output tape. -/
  output : List Symbol
  /-- Positions of the `k` work-tape heads. -/
  workTapePos : Fin k → ℤ
  /-- Contents of the `k` work tapes. -/
  workTapes : Fin k → ℤ → Option Symbol

/-- Extract the input-independent work-and-output snapshot from a configuration. -/
@[expose] def _root_.Turing.Cfg.workOutputSnap {input : List Symbol}
    (cfg : Cfg k Symbol State input) : WorkOutputSnap k Symbol State where
  state := cfg.state
  output := cfg.output
  workTapePos := cfg.workTapePos
  workTapes := cfg.workTapes

lemma _root_.Turing.Cfg.workOutputSnap_init (q₀ : State) (input : List Symbol) :
    (Cfg.init (k := k) q₀ input).workOutputSnap =
      ⟨some q₀, [], fun _ => 0, fun _ _ => none⟩ := rfl

/-- Whether transition `t → t + 1` in `tm`'s run on `w` crosses boundary `p`. -/
@[expose] noncomputable def isCrossingTrans (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (p t : ℕ) : Bool :=
  decide ((tm.runFrom (tm.initCfg w) t).inputPos.val ≤ p) !=
    decide ((tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val ≤ p)

/-- Strictly increasing list of transition indices `t < t₀` at which the input head crosses `p`. -/
@[expose] noncomputable def crossingTimes (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) : List ℕ :=
  (List.range t₀).filter (isCrossingTrans tm w p)

/-- The crossing sequence at boundary `p` over the first `t₀` steps. -/
@[expose] noncomputable def crossingSeq (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) : List (WorkOutputSnap k Symbol State) :=
  (crossingTimes tm w t₀ p).map fun t => (tm.runFrom (tm.initCfg w) (t + 1)).workOutputSnap

/-- The number of crossings of boundary `p` during the first `t₀` steps. -/
@[expose] noncomputable def crossingCount (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) : ℕ :=
  (crossingTimes tm w t₀ p).length

/-- Whether the input head changes position at step `t → t + 1`. -/
@[expose] noncomputable def isMoveTrans (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t : ℕ) : Bool :=
  decide ((tm.runFrom (tm.initCfg w) t).inputPos.val ≠
    (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val)

/-- The number of steps `t < t₀` at which the input head changes position. -/
@[expose] noncomputable def moveStepCount (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ : ℕ) : ℕ :=
  ((List.range t₀).filter (isMoveTrans tm w)).length

lemma length_crossingSeq (tm : MultiTapeTM k Symbol State) (w : List Symbol) (t₀ p : ℕ) :
    (crossingSeq tm w t₀ p).length = crossingCount tm w t₀ p := by
  simp only [crossingSeq, crossingCount, List.length_map]

lemma moveStepCount_le (tm : MultiTapeTM k Symbol State) (w : List Symbol) (t₀ : ℕ) :
    moveStepCount tm w t₀ ≤ t₀ := by
  simpa only [moveStepCount, List.length_range] using
    List.length_filter_le (isMoveTrans tm w) (List.range t₀)

/-! ### Input-head movement and crossing count identity -/

private lemma inputPos_runFrom_adj (tm : MultiTapeTM k Symbol State) (w : List Symbol) (t : ℕ) :
    (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val - 1 ≤
        (tm.runFrom (tm.initCfg w) t).inputPos.val ∧
      (tm.runFrom (tm.initCfg w) t).inputPos.val ≤
        (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val + 1 := by
  rw [runFrom_succ]
  rcases hq : (tm.runFrom (tm.initCfg w) t).state with _ | q
  · rw [step_of_halt hq]; omega
  · rw [step_inputPos_of_state hq, val_moveInputPos_eq_moveInputPosNat]
    exact le_add_one_of_moveInputPosNat_eq (tm.runFrom (tm.initCfg w) t).inputPos.isLt rfl

private lemma isCrossingTrans_iff (tm : MultiTapeTM k Symbol State) (w : List Symbol) (p t : ℕ) :
    isCrossingTrans tm w p t = true ↔
      ((tm.runFrom (tm.initCfg w) t).inputPos.val = p ∧
          (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val = p + 1) ∨
        ((tm.runFrom (tm.initCfg w) t).inputPos.val = p + 1 ∧
          (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val = p) := by
  have hadj := inputPos_runFrom_adj tm w t
  simp only [isCrossingTrans]
  grind

private lemma length_filter_range_eq_sum (t₀ : ℕ) (f : ℕ → Bool) :
    ((List.range t₀).filter f).length = ∑ t ∈ Finset.range t₀, if f t = true then 1 else 0 := by
  induction t₀ with
  | zero => simp
  | succ t₀ ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases hf : f t₀ <;> simp [hf]

/-- Across any finite set of boundary cuts `P`, the sum of crossing counts is at most
`moveStepCount`. -/
theorem sum_crossingCount_le_moveStepCount (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ : ℕ) (P : Finset ℕ) :
    ∑ p ∈ P, crossingCount tm w t₀ p ≤ moveStepCount tm w t₀ := by
  simp_rw [crossingCount, crossingTimes, length_filter_range_eq_sum]
  rw [Finset.sum_comm, moveStepCount, length_filter_range_eq_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases hm : isMoveTrans tm w t = true
  · simp only [hm, ↓reduceIte, ← Finset.card_filter]
    set m := min (tm.runFrom (tm.initCfg w) t).inputPos.val
      (tm.runFrom (tm.initCfg w) (t + 1)).inputPos.val
    refine (Finset.card_le_card (t := ({m} : Finset ℕ)) fun p hp => ?_).trans_eq
      (Finset.card_singleton m)
    have := (isCrossingTrans_iff tm w p t).mp (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_singleton]
    omega
  · simp only [isMoveTrans, decide_eq_true_eq, not_not] at hm
    simp only [isCrossingTrans, hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Finset.sum_const_zero, Nat.zero_le]

/-! ### Universal cut-and-paste for deterministic multi-tape Turing machines -/

private lemma inputAt_splice_left {w₁ w₂ : List Symbol} {p j : ℕ}
    (hp : p ≤ w₁.length) (hj : j ≤ p) :
    inputAt (w₁.take p ++ w₂.drop p) j = inputAt w₁ j := by
  unfold inputAt
  split_ifs
  · rfl
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]

private lemma inputAt_splice_right {w₁ w₂ : List Symbol} {p j : ℕ}
    (hp : p ≤ w₁.length) (hj : p < j) :
    inputAt (w₁.take p ++ w₂.drop p) j = inputAt w₂ j := by
  unfold inputAt
  split_ifs
  · omega
  · rw [List.getElem?_append_right (by simp; omega), List.length_take_of_le hp, List.getElem?_drop,
      show p + (j - 1 - p) = j - 1 by omega]

private lemma step_match_of_inputAt_eq (tm : MultiTapeTM k Symbol State)
    {w w' : List Symbol} (hlen : w.length = w'.length)
    {cfg : Cfg k Symbol State w} {cfg' : Cfg k Symbol State w'}
    (hsnap : cfg.workOutputSnap = cfg'.workOutputSnap)
    (hpos : cfg.inputPos.val = cfg'.inputPos.val)
    (hinp : inputAt w cfg.inputPos.val = inputAt w' cfg'.inputPos.val) :
    (tm.step cfg).workOutputSnap = (tm.step cfg').workOutputSnap ∧
      (tm.step cfg).inputPos.val = (tm.step cfg').inputPos.val := by
  obtain ⟨hst, hout, hwpos, hwt⟩ := WorkOutputSnap.mk.inj hsnap
  rcases hq : cfg.state with _ | q
  · rw [step_of_halt hq, step_of_halt (hst.symm.trans hq)]
    exact ⟨hsnap, hpos⟩
  · have hsym : cfg.inputSymbol = cfg'.inputSymbol := by
      rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hinp]
    have hwsym : cfg.workTapeSymbols = cfg'.workTapeSymbols :=
      funext fun i => by simp only [Cfg.workTapeSymbols, hwt, hwpos]
    rw [step_of_state hq, step_of_state (hst.symm.trans hq), hsym, hwsym]
    refine ⟨?_,
      by simp only [Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat, hlen, hpos]⟩
    ext <;> simp [Cfg.workOutputSnap, Action.apply, hout, hwpos, hwt]

private lemma runFrom_match_of_inputAt (tm : MultiTapeTM k Symbol State)
    {w w' : List Symbol} (hlen : w.length = w'.length)
    {cfg : Cfg k Symbol State w} {cfg' : Cfg k Symbol State w'}
    (hsnap : cfg.workOutputSnap = cfg'.workOutputSnap)
    (hpos : cfg.inputPos.val = cfg'.inputPos.val)
    {d : ℕ}
    (hinp : ∀ r < d, inputAt w (tm.runFrom cfg r).inputPos.val =
      inputAt w' (tm.runFrom cfg r).inputPos.val) :
    (tm.runFrom cfg d).workOutputSnap = (tm.runFrom cfg' d).workOutputSnap ∧
      (tm.runFrom cfg d).inputPos.val = (tm.runFrom cfg' d).inputPos.val := by
  induction d with
  | zero => exact ⟨hsnap, hpos⟩
  | succ d ih =>
    obtain ⟨hs, hp'⟩ := ih fun r hr => hinp r (Nat.lt_succ_of_lt hr)
    rw [runFrom_succ, runFrom_succ]
    exact step_match_of_inputAt_eq tm hlen hs hp' (hp' ▸ hinp d (Nat.lt_succ_self d))

private lemma side_const_of_no_crossing (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (p a b : ℕ) (hab : a ≤ b)
    (hno : ∀ t, a ≤ t → t < b → isCrossingTrans tm w p t = false) :
    ((tm.runFrom (tm.initCfg w) b).inputPos.val ≤ p) ↔
      ((tm.runFrom (tm.initCfg w) a).inputPos.val ≤ p) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hstep := hno b hab (Nat.lt_succ_self b)
    simp only [isCrossingTrans, bne_eq_false_iff_eq, decide_eq_decide] at hstep
    exact hstep.symm.trans (ih fun t ht1 ht2 => hno t ht1 (by omega))

private lemma crossingTimes_pairwise_lt (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) :
    (crossingTimes tm w t₀ p).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private lemma mem_crossingTimes_iff (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p t : ℕ) :
    t ∈ crossingTimes tm w t₀ p ↔ t < t₀ ∧ isCrossingTrans tm w p t = true := by
  simp only [crossingTimes, List.mem_filter, List.mem_range]

private noncomputable def entryStep (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p i : ℕ) : ℕ :=
  if h : 0 < i ∧ i - 1 < (crossingTimes tm w t₀ p).length then
    (crossingTimes tm w t₀ p)[i - 1]'h.2 + 1
  else 0

private lemma entryStep_zero (tm : MultiTapeTM k Symbol State) (w : List Symbol) (t₀ p : ℕ) :
    entryStep tm w t₀ p 0 = 0 := by simp [entryStep]

private lemma entryStep_succ (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ p i : ℕ) (hi : i < (crossingTimes tm w t₀ p).length) :
    entryStep tm w t₀ p (i + 1) = (crossingTimes tm w t₀ p)[i]'hi + 1 := by
  simp [entryStep, hi]

private lemma entryStep_le_next (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ p i : ℕ) (hi : i < (crossingTimes tm w t₀ p).length) :
    entryStep tm w t₀ p i ≤ (crossingTimes tm w t₀ p)[i]'hi := by
  unfold entryStep
  split_ifs with h
  · exact List.pairwise_iff_getElem.mp (crossingTimes_pairwise_lt tm w t₀ p)
      (i - 1) i h.2 hi (by omega)
  · exact Nat.zero_le _

private lemma entryStep_le_t₀ (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ p i : ℕ) : entryStep tm w t₀ p i ≤ t₀ := by
  unfold entryStep
  split_ifs with h
  · exact ((mem_crossingTimes_iff tm w t₀ p _).mp (List.getElem_mem h.2)).1
  · exact Nat.zero_le _

private lemma no_crossing_from_entryStep (tm : MultiTapeTM k Symbol State) (w : List Symbol)
    (t₀ p i hiBound : ℕ) (hi : i ≤ (crossingTimes tm w t₀ p).length)
    (hhi : if h : i < (crossingTimes tm w t₀ p).length
      then hiBound ≤ (crossingTimes tm w t₀ p)[i]'h else hiBound ≤ t₀) :
    ∀ t, entryStep tm w t₀ p i ≤ t → t < hiBound → isCrossingTrans tm w p t = false := by
  intro t ht1 ht2
  by_contra hne
  have hmono : ∀ a b (ha : a < (crossingTimes tm w t₀ p).length)
      (hb : b < (crossingTimes tm w t₀ p).length), a ≤ b →
      (crossingTimes tm w t₀ p)[a]'ha ≤ (crossingTimes tm w t₀ p)[b]'hb := fun a b ha hb h =>
    h.eq_or_lt.elim (fun h => h ▸ le_rfl)
      (fun h => (List.pairwise_iff_getElem.mp (crossingTimes_pairwise_lt tm w t₀ p) a b ha hb h).le)
  have ht_lt : t < t₀ := by
    split_ifs at hhi with h
    · have := ((mem_crossingTimes_iff tm w t₀ p _).mp (List.getElem_mem h)).1; omega
    · omega
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem
    ((mem_crossingTimes_iff tm w t₀ p t).mpr ⟨ht_lt, Bool.eq_true_of_not_eq_false hne⟩)
  rcases lt_or_ge j i with hji | hij
  · have hcond : 0 < i ∧ i - 1 < (crossingTimes tm w t₀ p).length := ⟨by omega, by omega⟩
    have := hmono j (i - 1) hj hcond.2 (by omega)
    rw [entryStep, dite_eq_left hcond] at ht1; omega
  · split_ifs at hhi with h
    · have := hmono i j h hj hij; omega
    · omega

private lemma entryStep_side_and_pos (tm : MultiTapeTM k Symbol State)
    (w : List Symbol) (t₀ p : ℕ) (hp : 1 ≤ p) :
    ∀ i ≤ (crossingTimes tm w t₀ p).length,
      ((tm.runFrom (tm.initCfg w) (entryStep tm w t₀ p i)).inputPos.val ≤ p ↔ i % 2 = 0) ∧
      (0 < i → (tm.runFrom (tm.initCfg w) (entryStep tm w t₀ p i)).inputPos.val =
        if i % 2 = 0 then p else p + 1) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [entryStep_zero]
    simp [runFrom, MultiTapeNTM.initCfg, Cfg.init, hp]
  | succ i ih =>
    intro hi
    set c := (crossingTimes tm w t₀ p)[i]'hi
    have hsame := (side_const_of_no_crossing tm w p (entryStep tm w t₀ p i) c
      (entryStep_le_next tm w t₀ p i hi)
      (no_crossing_from_entryStep tm w t₀ p i c (Nat.le_of_succ_le hi)
        (by split_ifs <;> omega))).trans
      (ih (Nat.le_of_succ_le hi)).1
    have hc := (isCrossingTrans_iff tm w p c).mp
      ((mem_crossingTimes_iff tm w t₀ p c).mp (List.getElem_mem hi)).2
    rw [show entryStep tm w t₀ p (i + 1) = c + 1 from entryStep_succ tm w t₀ p i hi]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2] at hsame ⊢ <;>
      exact ⟨by omega, fun _ => by split_ifs <;> omega⟩

private lemma runFrom_segment_match (tm : MultiTapeTM k Symbol State)
    {w w' : List Symbol} {t₀ p : ℕ} (hlen : w.length = w'.length) (hp1 : 1 ≤ p)
    (i : ℕ) (hi : i ≤ (crossingTimes tm w t₀ p).length) {hiBound u : ℕ}
    (hhi : if h : i < (crossingTimes tm w t₀ p).length
      then hiBound ≤ (crossingTimes tm w t₀ p)[i]'h + 1 else hiBound ≤ t₀)
    (he : entryStep tm w t₀ p i ≤ hiBound)
    (hside : ∀ j, (j ≤ p ↔ i % 2 = 0) → inputAt w j = inputAt w' j)
    (hs : (tm.runFrom (tm.initCfg w) (entryStep tm w t₀ p i)).workOutputSnap =
      (tm.runFrom (tm.initCfg w') u).workOutputSnap)
    (hp' : (tm.runFrom (tm.initCfg w) (entryStep tm w t₀ p i)).inputPos.val =
      (tm.runFrom (tm.initCfg w') u).inputPos.val) :
    (tm.runFrom (tm.initCfg w) hiBound).workOutputSnap =
      (tm.runFrom (tm.initCfg w') (u + (hiBound - entryStep tm w t₀ p i))).workOutputSnap ∧
    (tm.runFrom (tm.initCfg w) hiBound).inputPos.val =
      (tm.runFrom (tm.initCfg w') (u + (hiBound - entryStep tm w t₀ p i))).inputPos.val := by
  have hno := no_crossing_from_entryStep tm w t₀ p i (hiBound - 1) hi (by
    split_ifs at hhi ⊢ <;> omega)
  have hle0 := (entryStep_side_and_pos tm w t₀ p hp1 i hi).1
  have hres := runFrom_match_of_inputAt tm hlen hs hp'
    (d := hiBound - entryStep tm w t₀ p i) fun r hr => by
      rw [← runFrom_add]
      exact hside _ ((side_const_of_no_crossing tm w p _ _ (Nat.le_add_right _ _)
        (fun t ht1 ht2 => hno t ht1 (by omega))).trans hle0)
  rwa [← runFrom_add, ← runFrom_add, Nat.add_sub_cancel' he] at hres

/-- **Universal cut-and-paste for deterministic multi-tape Turing machines.**
If `tm` halts within `t₁` steps on `w₁` and within `t₂` steps on `w₂` with equal lengths, equal
final output `out`, and identical crossing sequences at cut `p` (`1 ≤ p < w₁.length`), then `tm`
halts with the same final output `out` on `w₁.take p ++ w₂.drop p`. -/
theorem cutAndPaste_computes (tm : MultiTapeTM k Symbol State)
    {w₁ w₂ out : List Symbol} {t₁ t₂ p : ℕ}
    (hlen : w₁.length = w₂.length) (hp1 : 1 ≤ p) (hp2 : p < w₁.length)
    (hh₁ : (tm.runFrom (tm.initCfg w₁) t₁).Halted)
    (ho₁ : (tm.runFrom (tm.initCfg w₁) t₁).output = out)
    (hh₂ : (tm.runFrom (tm.initCfg w₂) t₂).Halted)
    (ho₂ : (tm.runFrom (tm.initCfg w₂) t₂).output = out)
    (hcs : crossingSeq tm w₁ t₁ p = crossingSeq tm w₂ t₂ p) :
    tm.Computes (w₁.take p ++ w₂.drop p) out := by
  set w₁₂ := w₁.take p ++ w₂.drop p
  let W : Bool → List Symbol := fun b => cond b w₁ w₂
  let T : Bool → ℕ := fun b => cond b t₁ t₂
  let ev (i : ℕ) : Bool := decide (i % 2 = 0)
  set L := (crossingTimes tm w₁ t₁ p).length
  have hlen_cs : L = (crossingTimes tm w₂ t₂ p).length := by
    simpa only [L, crossingSeq, List.length_map] using congrArg List.length hcs
  have hlen_W (b : Bool) : (W b).length = w₁₂.length := by
    cases b <;> simp [W, w₁₂, hlen] <;> omega
  have hlen_T (b : Bool) : (crossingTimes tm (W b) (T b) p).length = L := by
    cases b <;> simp [W, T, L, hlen_cs]
  have hside (i j : ℕ) (hj : j ≤ p ↔ i % 2 = 0) : inputAt (W (ev i)) j = inputAt w₁₂ j := by
    rcases he : ev i
    · exact (inputAt_splice_right hp2.le
        (Nat.lt_of_not_ge (mt hj.mp (by simpa [ev] using he)))).symm
    · exact (inputAt_splice_left hp2.le (hj.mpr (by simpa [ev] using he))).symm
  have hsnap_cs (i : ℕ) (hi : i < L) :
      (tm.runFrom (tm.initCfg (W (ev i)))
        (entryStep tm (W (ev i)) (T (ev i)) p (i + 1))).workOutputSnap =
        (tm.runFrom (tm.initCfg (W (ev (i + 1))))
          (entryStep tm (W (ev (i + 1))) (T (ev (i + 1))) p (i + 1))).workOutputSnap := by
    have h12 : (tm.runFrom (tm.initCfg w₁) (entryStep tm w₁ t₁ p (i + 1))).workOutputSnap =
        (tm.runFrom (tm.initCfg w₂) (entryStep tm w₂ t₂ p (i + 1))).workOutputSnap := by
      have hi₂ : i < (crossingTimes tm w₂ t₂ p).length := hlen_cs ▸ hi
      rw [entryStep_succ tm w₁ t₁ p i hi, entryStep_succ tm w₂ t₂ p i hi₂]
      have hget := congrArg (fun l => l[i]?) hcs
      simp only [crossingSeq, List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hi₂] at hget
      exact Option.some.inj hget
    rw [show ev (i + 1) = !(ev i) by grind]
    exact (ev i).casesOn h12.symm h12
  have hpaste : ∀ i ≤ L, ∃ u : ℕ,
      (tm.runFrom (tm.initCfg (W (ev i))) (entryStep tm (W (ev i)) (T (ev i)) p i)).workOutputSnap =
        (tm.runFrom (tm.initCfg w₁₂) u).workOutputSnap ∧
      (tm.runFrom (tm.initCfg (W (ev i))) (entryStep tm (W (ev i)) (T (ev i)) p i)).inputPos.val =
        (tm.runFrom (tm.initCfg w₁₂) u).inputPos.val := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [entryStep_zero]
      exact ⟨0, rfl, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, hs, hp'⟩ := ih (Nat.le_of_succ_le hi)
      have hi_lt : i < (crossingTimes tm (W (ev i)) (T (ev i)) p).length := hlen_T (ev i) ▸ hi
      obtain ⟨hs_end, hp_end⟩ := runFrom_segment_match tm (hlen_W (ev i)) hp1 i hi_lt.le (u := u)
        (hiBound := entryStep tm (W (ev i)) (T (ev i)) p (i + 1))
        (by simp [hi_lt, entryStep_succ])
        ((entryStep_succ _ _ _ _ _ hi_lt).symm ▸
          (entryStep_le_next _ _ _ _ _ hi_lt).trans (Nat.le_succ _))
        (hside i) hs hp'
      exact ⟨_, (hsnap_cs i hi).symm.trans hs_end,
        (((entryStep_side_and_pos tm (W (ev (i + 1))) (T (ev (i + 1))) p hp1 (i + 1)
          (hlen_T (ev (i + 1)) ▸ hi)).2 (Nat.succ_pos i)).trans
          ((entryStep_side_and_pos tm (W (ev i)) (T (ev i)) p hp1 (i + 1)
            (hlen_T (ev i) ▸ hi)).2 (Nat.succ_pos i)).symm).trans hp_end⟩
  obtain ⟨u, hs, hp'⟩ := hpaste L le_rfl
  obtain ⟨hs_end, _⟩ := runFrom_segment_match tm (hlen_W (ev L)) hp1 L (hlen_T (ev L)).ge (u := u)
    (hiBound := T (ev L)) (by simp [hlen_T]) (entryStep_le_t₀ ..) (hside L) hs hp'
  exact ⟨_, (congrArg WorkOutputSnap.state hs_end).symm.trans ((ev L).casesOn hh₂ hh₁),
    (congrArg WorkOutputSnap.output hs_end).symm.trans ((ev L).casesOn ho₂ ho₁)⟩

/-! ### Canonical finite snapshot representation and bit budget -/

/-- Valid left/right tape extent pairs `(a_i, b_i)` for `k` work tapes with
`∑ i, (a_i + b_i + 1) ≤ S`. -/
abbrev ValidTapeBounds (k S : ℕ) : Type :=
  {ab : Fin k → Fin (S + 1) × Fin (S + 1) //
    ∑ i : Fin k, ((ab i).1.val + (ab i).2.val + 1) ≤ S}

/-- Canonical finite ambient space of work-and-output snapshots for a `k`-tape binary machine with
control states `State`, output in `{[], [false], [true]}`, and total active tape span `≤ S`. -/
abbrev CanonicalSnapshot (k : ℕ) (State : Type*) (S : ℕ) : Type _ :=
  Option State × Fin 3 × (Fin k → Fin (S + 1)) ×
    (ab : ValidTapeBounds k S) ×
    ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)

/-- Explicit pure-`ℕ` bit budget `B_M(S)` strictly bounding `log₂ |CanonicalSnapshot k State S|`. -/
@[expose] noncomputable def snapshotBitBudget (k : ℕ) (State : Type*) (S : ℕ) : ℕ :=
  Nat.size (3 * (Nat.card State + 1)) + 3 * k * Nat.size (S + 1) + 2 * S

lemma snapshotBitBudget_le (k : ℕ) (State : Type*) (S : ℕ) :
    snapshotBitBudget k State S ≤
      Nat.size (3 * (Nat.card State + 1)) + (3 * k + 2) * (S + 1) := by
  have := Nat.mul_le_mul_left (3 * k) (Nat.size_le.mpr (Nat.lt_two_pow_self (n := S + 1)))
  unfold snapshotBitBudget
  nlinarith

lemma snapshotBitBudget_mono (k : ℕ) (State : Type*) {S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    snapshotBitBudget k State S₁ ≤ snapshotBitBudget k State S₂ := by
  have := Nat.mul_le_mul_left (3 * k) (Nat.size_le_size (Nat.add_le_add_right h 1))
  unfold snapshotBitBudget
  omega

/-- Whenever `k ≤ S` (including `k = S = 0`), `CanonicalSnapshot k State S` has at least `2`
elements. -/
theorem two_le_card_canonicalSnapshot {k S : ℕ} {State : Type*} [Fintype State] (hkS : k ≤ S) :
    2 ≤ Fintype.card (CanonicalSnapshot k State S) := by
  let ab₀ : ValidTapeBounds k S := ⟨fun _ => (0, 0), by simpa using hkS⟩
  let f : Option State × Fin 3 → CanonicalSnapshot k State S :=
    fun p => (p.1, p.2, fun _ => 0, ⟨ab₀, fun _ _ => none⟩)
  calc 2 ≤ Fintype.card (Option State × Fin 3) := by
        simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; omega
    _ ≤ Fintype.card (CanonicalSnapshot k State S) :=
        Fintype.card_le_of_injective f fun _ _ h =>
          Prod.ext (congrArg (fun x : CanonicalSnapshot k State S => x.1) h)
            (congrArg (fun x : CanonicalSnapshot k State S => x.2.1) h)

/-- Strict power-of-two upper bound `|CanonicalSnapshot k State S| < 2 ^ snapshotBitBudget`,
valid for all `k, S : ℕ` (including `k = S = 0`). -/
theorem card_canonicalSnapshot_lt_two_pow (k S : ℕ) (State : Type*) [Fintype State] :
    Fintype.card (CanonicalSnapshot k State S) < 2 ^ snapshotBitBudget k State S := by
  set Q := Fintype.card State
  have hcard_sigma :
      Fintype.card ((ab : ValidTapeBounds k S) ×
          ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)) ≤
        (S + 1) ^ (2 * k) * 3 ^ S := by
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (3 ^ S) fun ab _ => ?_).trans ?_
    · rw [Fintype.card_pi]
      simpa [Fintype.card_option, Fintype.card_bool, Finset.prod_pow_eq_pow_sum] using
        Nat.pow_le_pow_right (by omega : 1 ≤ 3) ab.property
    · exact Nat.mul_le_mul_right _
        ((Fintype.card_subtype_le _).trans_eq (by simp [← sq, ← pow_mul]))
  have h2 : (S + 1) ^ (3 * k) ≤ 2 ^ (3 * k * Nat.size (S + 1)) :=
    (Nat.pow_le_pow_left (Nat.lt_size_self _).le _).trans_eq (by rw [← pow_mul, Nat.mul_comm])
  have h3 : 3 ^ S ≤ 2 ^ (2 * S) :=
    (Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) S).trans_eq (by rw [← pow_mul])
  calc Fintype.card (CanonicalSnapshot k State S)
      = 3 * (Q + 1) * ((S + 1) ^ k * Fintype.card _) := by
        simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun]
        ring
    _ ≤ 3 * (Q + 1) * ((S + 1) ^ k * ((S + 1) ^ (2 * k) * 3 ^ S)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_sigma)
    _ = 3 * (Q + 1) * ((S + 1) ^ (3 * k) * 3 ^ S) := by
        rw [← mul_assoc ((S + 1) ^ k), ← pow_add, show k + 2 * k = 3 * k by omega]
    _ ≤ 3 * (Q + 1) * (2 ^ (3 * k * Nat.size (S + 1)) * 2 ^ (2 * S)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
    _ < 2 ^ Nat.size (3 * (Q + 1)) * (2 ^ (3 * k * Nat.size (S + 1)) * 2 ^ (2 * S)) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    _ = 2 ^ snapshotBitBudget k State S := by
        simp only [snapshotBitBudget, Nat.card_eq_fintype_card, Q, pow_add, mul_assoc]

/-! ### Effective space capping and history-independent snapshot encoding -/

/-- A snapshot fits inside space bound `S` with a one-bit output prefix when its output lies in
`{[], [false], [true]}` and some tape intervals `[-A_i, B_i]` of total length `≤ S` contain `0`,
every work head, and every non-blank work cell. -/
@[expose] def SnapshotFits (S : ℕ) (snap : WorkOutputSnap k Bool State) : Prop :=
  (snap.output = [] ∨ snap.output = [false] ∨ snap.output = [true]) ∧
    ∃ A B : Fin k → ℕ,
      (∑ i : Fin k, (A i + B i + 1) ≤ S) ∧
      (∀ i, -(A i : ℤ) ≤ snap.workTapePos i ∧ snap.workTapePos i ≤ B i) ∧
      (∀ i z, z < -(A i : ℤ) ∨ (B i : ℤ) < z → snap.workTapes i z = none)

/-- Canonical set of active cells on tape `i` inside `[-S, S]`, depending only on `S` and `snap`. -/
@[expose] def activeCells (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) : Finset ℤ :=
  (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter fun z =>
    z = 0 ∨ z = snap.workTapePos i ∨ snap.workTapes i z ≠ none

lemma zero_mem_activeCells (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) :
    (0 : ℤ) ∈ activeCells S snap i := by
  simp [activeCells]

lemma activeCells_nonempty (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) :
    (activeCells S snap i).Nonempty := ⟨0, zero_mem_activeCells S snap i⟩

/-- Canonical left extent `a_i` of `activeCells S snap i`. -/
@[expose] def canonicalLeft (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) : ℕ :=
  (-((activeCells S snap i).min' (activeCells_nonempty S snap i))).toNat

/-- Canonical right extent `b_i` of `activeCells S snap i`. -/
@[expose] def canonicalRight (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) : ℕ :=
  ((activeCells S snap i).max' (activeCells_nonempty S snap i)).toNat

lemma neg_canonicalLeft_eq (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) :
    -(canonicalLeft S snap i : ℤ) =
      (activeCells S snap i).min' (activeCells_nonempty S snap i) := by
  have := Finset.min'_le _ 0 (zero_mem_activeCells S snap i)
  unfold canonicalLeft; omega

lemma canonicalRight_eq (S : ℕ) (snap : WorkOutputSnap k Bool State) (i : Fin k) :
    (canonicalRight S snap i : ℤ) =
      (activeCells S snap i).max' (activeCells_nonempty S snap i) := by
  have := Finset.le_max' _ 0 (zero_mem_activeCells S snap i)
  unfold canonicalRight; omega

/-- Encode a one-bit-prefix output list into `Fin 3`. -/
@[expose] def encodeSmallOutput : List Bool → Fin 3
  | [] => 0
  | [false] => 1
  | _ => 2

lemma canonical_sum_le_of_fits {S : ℕ} {snap : WorkOutputSnap k Bool State}
    (hfits : SnapshotFits S snap) :
    ∑ i : Fin k, (canonicalLeft S snap i + canonicalRight S snap i + 1) ≤ S := by
  rcases hfits.2 with ⟨A, B, hAB, hpos, hblank⟩
  refine (Finset.sum_le_sum fun i _ => ?_).trans hAB
  have hmem : ∀ z ∈ activeCells S snap i, -(A i : ℤ) ≤ z ∧ z ≤ B i := fun z hz => by
    rcases (Finset.mem_filter.mp hz).2 with rfl | rfl | hne
    · omega
    · exact hpos i
    · by_contra hnot; exact hne (hblank i z (by omega))
  have hmin := (hmem _ (Finset.min'_mem _ (activeCells_nonempty S snap i))).1
  have hmax := (hmem _ (Finset.max'_mem _ (activeCells_nonempty S snap i))).2
  rw [← neg_canonicalLeft_eq] at hmin; rw [← canonicalRight_eq] at hmax; omega

lemma canonical_head_bounds_of_fits {S : ℕ} {snap : WorkOutputSnap k Bool State}
    (hfits : SnapshotFits S snap) (i : Fin k) :
    -(canonicalLeft S snap i : ℤ) ≤ snap.workTapePos i ∧
      snap.workTapePos i ≤ canonicalRight S snap i := by
  rcases hfits.2 with ⟨A, B, hAB, hpos, _⟩
  have hABi := (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hAB
  have hmem : snap.workTapePos i ∈ activeCells S snap i := by
    have := hpos i
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr (Or.inl rfl)⟩
  rw [neg_canonicalLeft_eq, canonicalRight_eq]
  exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩

/-- History-independent canonical encoding of any `SnapshotFits S` snapshot into
`CanonicalSnapshot k State S`. -/
@[expose] def encodeSnap (S : ℕ) (x : {snap : WorkOutputSnap k Bool State // SnapshotFits S snap}) :
    CanonicalSnapshot k State S :=
  let hsum := canonical_sum_le_of_fits x.property
  let hle_tape : ∀ i : Fin k, canonicalLeft S x.val i + canonicalRight S x.val i + 1 ≤ S :=
    fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
  let ab : ValidTapeBounds k S :=
    ⟨fun i => (⟨canonicalLeft S x.val i, by have := hle_tape i; omega⟩,
      ⟨canonicalRight S x.val i, by have := hle_tape i; omega⟩), hsum⟩
  let head : Fin k → Fin (S + 1) :=
    fun i => ⟨(x.val.workTapePos i + (canonicalLeft S x.val i : ℤ)).toNat, by
      have hh := canonical_head_bounds_of_fits x.property i
      have ht := hle_tape i; omega⟩
  let contents : (i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool :=
    fun i r => x.val.workTapes i ((r.val : ℤ) - (canonicalLeft S x.val i : ℤ))
  (x.val.state, encodeSmallOutput x.val.output, head, ⟨ab, contents⟩)

private lemma sigma_snd_apply_eq {k S : ℕ}
    {ab₁ ab₂ : ValidTapeBounds k S}
    {w₁ : (i : Fin k) → Fin ((ab₁.val i).1.val + (ab₁.val i).2.val + 1) → Option Bool}
    {w₂ : (i : Fin k) → Fin ((ab₂.val i).1.val + (ab₂.val i).2.val + 1) → Option Bool}
    (heq : (⟨ab₁, w₁⟩ : (ab : ValidTapeBounds k S) ×
        ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)) =
      ⟨ab₂, w₂⟩)
    (i : Fin k) (r : ℕ)
    (hr₁ : r < (ab₁.val i).1.val + (ab₁.val i).2.val + 1)
    (hr₂ : r < (ab₂.val i).1.val + (ab₂.val i).2.val + 1) :
    w₁ i ⟨r, hr₁⟩ = w₂ i ⟨r, hr₂⟩ := by
  cases heq; rfl

/-- `encodeSnap` is injective on `SnapshotFits S`. -/
theorem encodeSnap_injective (S : ℕ) :
    Function.Injective (encodeSnap (k := k) (State := State) S) := by
  rintro ⟨s₁, hf₁⟩ ⟨s₂, hf₂⟩ heq
  apply Subtype.ext
  simp only [encodeSnap, Prod.mk.injEq] at heq
  obtain ⟨hst, hout_code, hhead_eq, hsigma⟩ := heq
  have hout : s₁.output = s₂.output := by
    rcases hf₁.1 with h1 | h1 | h1 <;> rcases hf₂.1 with h2 | h2 | h2 <;>
      simp [h1, h2, encodeSmallOutput] at hout_code ⊢
  have hL (i : Fin k) : canonicalLeft S s₁ i = canonicalLeft S s₂ i :=
    congrArg (fun x => (x.fst.val i).1.val) hsigma
  have hR (i : Fin k) : canonicalRight S s₁ i = canonicalRight S s₂ i :=
    congrArg (fun x => (x.fst.val i).2.val) hsigma
  have hwpos : s₁.workTapePos = s₂.workTapePos := funext fun i => by
    have hi := congrArg (fun f => (f i).val) hhead_eq
    have := canonical_head_bounds_of_fits hf₁ i
    have := canonical_head_bounds_of_fits hf₂ i
    have := hL i; dsimp only at hi; omega
  have hblank_outside (s : WorkOutputSnap k Bool State) (hf : SnapshotFits S s)
      (i : Fin k) (z : ℤ) (hz : z < -(canonicalLeft S s i : ℤ) ∨ (canonicalRight S s i : ℤ) < z) :
      s.workTapes i z = none := by
    rcases hf.2 with ⟨A, B, hAB, _, hblank⟩
    have := (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hAB
    by_cases hS : -(S : ℤ) ≤ z ∧ z ≤ S
    · by_contra hne
      have hmem : z ∈ activeCells S s i :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hS, Or.inr (Or.inr hne)⟩
      have := neg_canonicalLeft_eq S s i ▸ Finset.min'_le _ _ hmem
      have := canonicalRight_eq S s i ▸ Finset.le_max' _ _ hmem
      omega
    · exact hblank i z (by omega)
  have hwt : s₁.workTapes = s₂.workTapes := funext fun i => funext fun z => by
    have hLi := hL i; have hRi := hR i
    by_cases hin : -(canonicalLeft S s₁ i : ℤ) ≤ z ∧ z ≤ canonicalRight S s₁ i
    · set rVal := (z + (canonicalLeft S s₁ i : ℤ)).toNat
      simpa only [show ((rVal : ℤ) - (canonicalLeft S s₁ i : ℤ)) = z by omega,
        show ((rVal : ℤ) - (canonicalLeft S s₂ i : ℤ)) = z by omega] using
        sigma_snd_apply_eq hsigma i rVal (by dsimp only; omega) (by dsimp only; omega)
    · rw [hblank_outside s₁ hf₁ i z (by omega), hblank_outside s₂ hf₂ i z (by omega)]
  exact WorkOutputSnap.ext hst hout hwpos hwt

/-- Effective space capping: if `tm` computes `out` on `w` within time `T` and space `S`, then `tm`
runs in effective space `min S (k * (T + 1))`, which satisfies `k ≤ min S (k * (T + 1))`. -/
theorem runsInSpace_effective (tm : MultiTapeTM k Bool State) {w out : List Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace w out T S) :
    tm.RunsInSpace w (min S (k * (T + 1))) ∧ k ≤ min S (k * (T + 1)) := by
  have hrun_eff : tm.RunsInSpace w (min S (k * (T + 1))) := fun p =>
    le_min (h.2.2 p) (tm.runsInSpace_of_halted (h.runFrom_of_le le_rfl).1
      (MultiTapeNTM.RunPath.space_le_mul_time_add_one _) p)
  exact ⟨hrun_eff, hrun_eff.le⟩

private lemma output_prefix_runFrom_le (tm : MultiTapeTM k Symbol State) {w : List Symbol}
    (cfg : Cfg k Symbol State w) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (tm.runFrom cfg t₁).output <+: (tm.runFrom cfg t₂).output := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    rw [← Nat.add_assoc, runFrom_succ]
    refine ih.trans ?_
    rcases hq : (tm.runFrom cfg (t₁ + d)).state with _ | q
    · rw [step_of_halt hq]
    · rw [step_of_state hq]; exact ⟨_, rfl⟩

/-- Every reachable configuration of a machine computing a 1-bit output `[b]` within time `T` and
space `S` has its work-and-output snapshot satisfying `SnapshotFits (min S (k * (T + 1)))`. -/
theorem snapshotFits_runFrom (tm : MultiTapeTM k Bool State) {w : List Bool} {b : Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace w [b] T S) (t : ℕ) :
    SnapshotFits (min S (k * (T + 1))) (tm.runFrom (tm.initCfg w) t).workOutputSnap := by
  have hT := h.runFrom_of_le le_rfl
  constructor
  · dsimp only [Cfg.workOutputSnap]
    have hpref : (tm.runFrom (tm.initCfg w) t).output <+: [b] :=
      (le_total t T).elim (fun hle => hT.2 ▸ output_prefix_runFrom_le tm _ hle)
        (fun hle => by rw [runFrom_eq_of_halt tm _ hle hT.1, hT.2])
    rcases hpref with ⟨r, hr⟩
    rcases ho : (tm.runFrom (tm.initCfg w) t).output with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact Or.inl rfl
    · cases x <;> simp
    · rw [ho] at hr; simp at hr
  · choose L R hLR using fun i : Fin k => exists_visitedByTapeHead_eq_Icc (tm.initCfg w) t i
    have hLR_zero (i : Fin k) : L i ≤ 0 ∧ 0 ≤ R i :=
      Finset.mem_Icc.mp (hLR i ▸
        MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨0, Nat.zero_le t, rfl⟩)
    refine ⟨fun i => (-L i).toNat, fun i => (R i).toNat, ?_, fun i => ?_, fun i z hz => ?_⟩
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans_le
        (space_le_of_runsInSpace (runsInSpace_effective tm h).1 t)
      rw [MultiTapeNTM.RunPath.spaceUsedByTape, hLR i, Int.card_Icc]
      have := hLR_zero i; dsimp only; omega
    · have h1 := Finset.mem_Icc.mp (hLR i ▸
        MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨t, le_rfl, rfl⟩)
      have := hLR_zero i; dsimp only [Cfg.workOutputSnap]; omega
    · have := hLR_zero i
      exact workTapes_runFrom_eq_of_notMem_visitedByTapeHead (by
        rw [hLR i, Finset.mem_Icc]; dsimp only [Cfg.workOutputSnap] at hz; omega)

end Turing.MultiTapeTM
