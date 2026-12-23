/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Builder
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalLow

/-!
# Upper-layer evaluation (`evalL_8`–`evalL_21`) and `maxTC_hval_gate`

Proves correctness of layers `8`–`21` and combines all 22 layers into `maxTC_hval_gate`.
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private theorem evalGate_bound_some {l : ℕ} (L : Option ℕ → GateLayer l) {N a b c d : ℕ}
    (x : BitString N) (q : MaxTCQuery) (hl : getLayer q l = ⟨l, L q.bound?⟩)
    (hnone_eval : q.bound? = none → evalL q l N x a b c d = false)
    (hnone_op : (L none).opCode N a b c d = opOr 0)
    (hsome : ∀ B, q.bound? = some B →
      evalL q l N x a b c d = Unbounded.extInterpretation majority ((getLayer q l).2.op N a b c d)
        (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val))) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  cases hq : q.bound? with
  | none =>
    rw [hl, hq]
    exact evalGate_false (L none) x q (hnone_eval hq) hnone_op
  | some B => exact hsome B hq

private theorem evalL_8_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 0 b c d j.val)) :=
  evalGate_ite (layer8 q.bound?) x q (getLayer_8 q) (b < N) (pBadAtS x b) (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer8, decide_eq_true_eq, ↓reduceIte]) fun hbN hop => by
      rw [← evalGate_or_exists (layer8 q.bound?) x q N hop (fun p => pBadFrame x b p)
          fun p hp => by
            dsimp only [layer8]
            rw [ite_eq_left (by decide),
              maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
            simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte,
              Bool.ite_false_right_eq_true, and_iff_right_iff_imp]
            intro h
            simp only [pBadFrame] at h
            split_ifs at h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h <;> omega]
      simp only [pBadAtS, hbN, decide_true, Bool.true_and]

private theorem evalL_8_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 1 b c d j.val)) :=
  evalGate_ite (layer8 q.bound?) x q (getLayer_8 q) (b ≤ N) (!pLenGe x b) opNot
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer8, Nat.reduceEqDiff, decide_eq_true_eq, Nat.lt_succ_iff, ↓reduceIte])
    fun hb hop => by
      rw [← evalGate_not (layer8 q.bound?) x q hop]
      simp only [layer8, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, hb, ↓reduceIte]

private theorem evalL_8_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 2 b c d j.val)) :=
  evalGate_ite (layer8 q.bound?) x q (getLayer_8 q) (1 ≤ b ∧ b < c ∧ c < N)
    (pAllSameLenBeats x b c) (opAnd N)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer8, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
    fun ⟨hb0, hbc, hcN⟩ hop => by
      rw [← evalGate_and_forall (layer8 q.bound?) x q N hop (fun s' => pBeatsOrNotFrame x s' b c)
          fun s' hs' => by
            simp only [layer8, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp only [evalL, Nat.reduceEqDiff, false_and, hs', hb0, hbc, hcN, and_self,
              ↓reduceIte]]
      simp only [pAllSameLenBeats, hb0, hbc, hcN, and_self, decide_true, Bool.true_and]

private theorem evalL_8_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 8 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N 3 b c d j.val)) :=
  evalGate_bound_some layer8 x q (getLayer_8 q)
    (fun hq => by simp only [evalL, hq, Nat.reduceEqDiff, false_and, ite_self, ↓reduceIte])
    (by simp [layer8]) fun B hq =>
      evalGate_ite (layer8 (some B)) x q (by rw [getLayer_8, hq])
        (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1)) (pEqB B x b c) (opAnd B.size)
        (by
          rw [Bool.eq_iff_iff]
          simp only [evalL, hq, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pEqB,
            Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          tauto)
        (by simp only [layer8, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
          Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
        fun ⟨hb0, hbc, hcN, hlen⟩ hop => by
          rw [← evalGate_and_forall (layer8 (some B)) x q B.size hop
              (fun j => decide (xBit x (b + 3 + 2 * j) = B.testBit j)) fun j hj => by
                have hlt : b + 3 + 2 * j < N := by omega
                simp only [layer8, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
                cases hbit : B.testBit j
                · simp [maxVal_negInput q x hlt]
                · simp [maxVal_lt hlt]]
          simp only [pEqB, hb0, hbc, hcN, hlen, and_self, decide_true, Bool.true_and,
            decide_eq_true_eq]

private theorem evalL_8 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 8 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N a b c d j.val)) :=
  evalL_cases4 (layer8 q.bound?) q x (getLayer_8 q) (evalL_8_a0 q x) (evalL_8_a1 q x)
    (evalL_8_a2 q x) (evalL_8_a3 q x)
    (fun h0 h1 h2 h3 => by simp only [evalL, h0, h1, h2, h3, false_and, ↓reduceIte])
    (fun h0 h1 h2 h3 => by simp [layer8, h0, h1, h2, h3])

private theorem pLtBAt_iff_forall (B : ℕ) {N b c d : ℕ} (x : BitString N)
    (hb0 : 1 ≤ b) (hbc : b < c) (hcN : c < N) (hlen : c - b = 2 * (B.size + 1))
    (hd : d < B.size) (hbit : B.testBit d = true) :
    pLtBAt B x b c d = decide (∀ j < B.size - d,
      (if j = 0 then !xBit x (b + 3 + 2 * d)
       else decide (xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j))) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [pLtBAt, hb0, hbc, hcN, hlen, hd, hbit, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hx, hall⟩ j hj => ?_, fun h => ⟨by simpa using h 0 (by omega),
      fun j hj1 hj2 => by simpa [show j ≠ 0 by omega] using h j hj1⟩⟩
  by_cases h0 : j = 0
  · simpa [h0] using hx
  · simpa [h0] using hall j hj (by omega)

private theorem evalL_9_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 2 b c d j.val)) :=
  evalGate_bound_some layer9 x q (getLayer_9 q)
    (fun hq => by simp only [evalL, hq, Nat.reduceEqDiff, false_and, ite_self, ↓reduceIte])
    (by simp [layer9]) fun B hq =>
      evalGate_ite (layer9 (some B)) x q (by rw [getLayer_9, hq])
        (1 ≤ b ∧ b < c ∧ c < N ∧ c - b = 2 * (B.size + 1) ∧ d < B.size ∧ B.testBit d = true)
        (pLtBAt B x b c d) (opAnd (B.size - d))
        (by
          rw [Bool.eq_iff_iff]
          simp only [evalL, hq, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pLtBAt,
            Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          tauto)
        (by simp only [layer9, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
          Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
        fun ⟨hb0, hbc, hcN, hlen, hd, hbit⟩ hop => by
          rw [← evalGate_and_forall (layer9 (some B)) x q (B.size - d) hop
              (fun j => if j = 0 then !xBit x (b + 3 + 2 * d)
                else decide (xBit x (b + 3 + 2 * (d + j)) = B.testBit (d + j)))
              fun j hj => by
                simp only [layer9, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
                by_cases hj0 : j = 0
                · simp only [hj0, ↓reduceIte]
                  exact maxVal_negInput q x (by omega)
                · have hlt : b + 3 + 2 * (d + j) < N := by omega
                  simp only [hj0, ↓reduceIte]
                  cases hbit' : B.testBit (d + j)
                  · simp [maxVal_negInput q x hlt]
                  · simp [maxVal_lt hlt]]
          exact pLtBAt_iff_forall B x hb0 hbc hcN hlen hd hbit

private theorem evalL_9_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 0 b c d j.val)) := by
  rw [getLayer_9, ← evalGate_or_exists (layer9 q.bound?) x q N (by simp [layer9])
      (fun s => pBadAtS x s) fun s hs => by
        dsimp only [layer9]
        rw [ite_eq_left (by decide), maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, true_and, hs, ↓reduceIte]]
  simp only [evalL, ↓reduceIte, pAnyBad]

private theorem evalL_9_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 9 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N 1 b c d j.val)) :=
  evalGate_ite (layer9 q.bound?) x q (getLayer_9 q) (1 ≤ b ∧ b < c ∧ c < N) (pStrictMax x b c)
    (opAnd 3)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer9, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
    fun ⟨hb0, hbc, hcN⟩ hop => by
      rw [← evalGate_and3 (layer9 q.bound?) x q hop]
      simp only [layer9, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, Nat.reduceEqDiff, false_and, hb0, hbc, hcN, show c - b + 1 ≤ N by omega,
        and_self, ↓reduceIte, pStrictMax, decide_true, Bool.true_and]

private theorem evalL_9 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 9 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N a b c d j.val)) :=
  evalL_cases3 (layer9 q.bound?) q x (getLayer_9 q) (evalL_9_a0 q x) (evalL_9_a1 q x)
    (evalL_9_a2 q x)
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer9, h0, h1, h2])

private theorem evalL_10_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 0 b c d j.val)) := by
  rw [getLayer_10, ← evalGate_not (layer10 q.bound?) x q (by simp [layer10])]
  dsimp only [layer10]
  rw [ite_eq_left (by decide), maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  simp only [evalL, ↓reduceIte]

private theorem evalL_10_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 1 b c d j.val)) :=
  evalGate_ite (layer10 q.bound?) x q (getLayer_10 q) (1 ≤ b ∧ b < N) (pStrictMaxAtS x b) (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer10, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, ↓reduceIte])
    fun ⟨hb0, hbN⟩ hop => by
      rw [← evalGate_or_exists (layer10 q.bound?) x q N hop (fun p => pStrictMax x b p)
          fun p hp => by
            simp only [layer10, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
            simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pStrictMax,
              Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            tauto]
      simp only [pStrictMaxAtS, hb0, hbN, and_self, decide_true, Bool.true_and]

private theorem evalL_10_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 2 b c d j.val)) :=
  evalGate_ite (layer10 q.bound?) x q (getLayer_10 q) (b < N) (pMaxTerm x b) (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer10, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]) fun hbN hop => by
      rw [← evalGate_or_exists (layer10 q.bound?) x q N hop (fun s => pStrictMax x s b)
          fun s hs => by
            simp only [layer10, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
            simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pStrictMax,
              Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            tauto]
      simp only [pMaxTerm, hbN, decide_true, Bool.true_and]

private theorem evalL_10_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 10 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N 3 b c d j.val)) :=
  evalGate_bound_some layer10 x q (getLayer_10 q)
    (fun hq => by simp only [evalL, hq, Nat.reduceEqDiff, false_and, ite_self, ↓reduceIte])
    (by simp [layer10]) fun B hq =>
      evalGate_ite (layer10 (some B)) x q (by rw [getLayer_10, hq]) (1 ≤ b ∧ b < c ∧ c < N)
        (pLeB B x b c)
        (if c - b < 2 * (B.size + 1) then opAnd 0
          else if c - b = 2 * (B.size + 1) then opOr (B.size + 1) else opOr 0)
        (by simp only [evalL, hq, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
        (by simp only [layer10, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
          Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
        fun ⟨hb0, hbc, hcN⟩ hop => by
          by_cases hlt : c - b < 2 * (B.size + 1)
          · rw [← evalGate_and0 (layer10 (some B)) x q (by simpa [hlt] using hop)]
            simp only [pLeB, hb0, hbc, hcN, hlt, and_self, decide_true, Bool.true_and, Bool.true_or]
          by_cases heq : c - b = 2 * (B.size + 1)
          · rw [← evalGate_or_exists (layer10 (some B)) x q (B.size + 1)
                (by simpa [hlt, heq] using hop)
                (fun j => if j = B.size then pEqB B x b c else pLtBAt B x b c j) fun j hj => by
                  simp only [layer10, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
                  by_cases hjB : j = B.size <;>
                    (simp only [hjB, ↓reduceIte]
                     rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
                     simp only [evalL, hq, Nat.reduceEqDiff, false_and, hb0, hbc, hcN, and_self,
                       ↓reduceIte]),
              Bool.eq_iff_iff]
            simp only [pLeB, hb0, hbc, hcN, heq, lt_irrefl, and_self, decide_true, Bool.true_and,
              Bool.or_eq_true, decide_eq_true_eq, false_or]
            refine ⟨fun h => ?_, fun ⟨j, hj, hj'⟩ => ?_⟩
            · rcases h with h | ⟨i, hi, hi'⟩
              · exact ⟨B.size, by omega, by simpa using h⟩
              · exact ⟨i, by omega, by simpa [show i ≠ B.size by omega] using hi'⟩
            · by_cases h : j = B.size
              · exact Or.inl (by simpa [h] using hj')
              · exact Or.inr ⟨j, by omega, by simpa [h] using hj'⟩
          · rw [← evalGate_or0 (layer10 (some B)) x q (by simpa [hlt, heq] using hop)]
            simp only [pLeB, hlt, heq, decide_false, Bool.false_or, Bool.false_and, Bool.and_false]

private theorem evalL_10 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 10 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N a b c d j.val)) :=
  evalL_cases4 (layer10 q.bound?) q x (getLayer_10 q) (evalL_10_a0 q x) (evalL_10_a1 q x)
    (evalL_10_a2 q x) (evalL_10_a3 q x)
    (fun h0 h1 h2 h3 => by simp only [evalL, h0, h1, h2, h3, false_and, ↓reduceIte])
    (fun h0 h1 h2 h3 => by simp [layer10, h0, h1, h2, h3])

private theorem evalL_11_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 11 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 0 b c d j.val)) := by
  rw [getLayer_11, ← evalGate_or_exists layer11 x q N (by simp [layer11])
      (fun s => pStrictMaxAtS x s) fun s hs => by
        dsimp only [layer11]
        rw [ite_eq_left (by decide), maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          Bool.eq_iff_iff]
        simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pStrictMaxAtS,
          Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_self_left]]
  simp only [evalL, ↓reduceIte, pUniqueMax]

private theorem evalL_11_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 11 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer11 x q (getLayer_11 q) (1 ≤ b ∧ b < c ∧ c < N)
    (match q.bound? with | some B => !pLeB B x b c | none => true) opNot
    (by
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte]
      rfl)
    (by simp only [layer11, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
    fun ⟨hb0, hbc, hcN⟩ hop => by
      rw [← evalGate_not layer11 x q hop]
      simp only [layer11, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      cases hq : q.bound? <;>
        simp only [evalL, hq, Nat.reduceEqDiff, false_and, hb0, hbc, hcN, and_self, ↓reduceIte,
          Bool.not_false]

private theorem evalL_11_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 11 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N 2 b c d j.val)) :=
  evalGate_ite layer11 x q (getLayer_11 q) (b < N ∧ c < N) (pMaxTermCountEq x b c) (opAnd 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer11, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte])
    fun ⟨hbN, hcN⟩ hop => by
      rw [← evalGate_and2 layer11 x q hop]
      simp only [layer11, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, Nat.reduceEqDiff, false_and, hbN, hbN.le, hcN, and_self, ↓reduceIte,
        pMaxTermCountEq, decide_true, Bool.true_and]

private theorem evalL_11 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 11 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N a b c d j.val)) :=
  evalL_cases3 layer11 q x (getLayer_11 q) (evalL_11_a0 q x) (evalL_11_a1 q x) (evalL_11_a2 q x)
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer11, h0, h1, h2])

private theorem evalL_12_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 0 b c d j.val)) := by
  rw [getLayer_12, ← evalGate_and5 layer12 x q (by simp [layer12])]
  simp only [layer12, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  by_cases h0N : 0 < N
  · simp only [h0N, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
    simp only [evalL, Nat.reduceEqDiff, false_and, true_and, show N - 1 < N by omega, ↓reduceIte,
      pValidCore, h0N, decide_true, Bool.true_and]
  · simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte, pValidCore, h0N, decide_false,
      Bool.false_and, Bool.and_false, maxVal_constFalse]

private theorem evalL_12_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer12 x q (getLayer_12 q) (1 ≤ b ∧ b < c ∧ c < N)
    (match q.bound? with | some B => pBadFrameB B x b c | none => pIsFrame x b c) (opAnd 2)
    (by
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte]
      rfl)
    (by simp only [layer12, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
    fun ⟨hb0, hbc, hcN⟩ hop => by
      rw [← evalGate_and2 layer12 x q hop]
      simp only [layer12, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      cases hq : q.bound?
      · simp only [evalL, hq, Nat.reduceEqDiff, hb0, hbc, hcN, and_self, ↓reduceIte,
          Bool.and_true]
      · simp only [evalL, hq, Nat.reduceEqDiff, hb0, hbc, hcN, and_self, ↓reduceIte,
          pBadFrameB, decide_true, Bool.true_and]

private theorem evalL_12_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 12 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N 2 b c d j.val)) :=
  evalGate_ite layer12 x q (getLayer_12 q) (b < N) (pIndicatorMaxHit x b) (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer12, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]) fun hbN hop => by
      rw [← evalGate_or_exists layer12 x q N hop (fun p => pMaxTermCountEq x p b) fun p hp => by
            simp only [layer12, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp only [evalL, Nat.reduceEqDiff, false_and, hp, hbN, and_self, ↓reduceIte]]
      simp only [pIndicatorMaxHit, hbN, decide_true, Bool.true_and]

private theorem evalL_12 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 12 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N a b c d j.val)) :=
  evalL_cases3 layer12 q x (getLayer_12 q) (evalL_12_a0 q x) (evalL_12_a1 q x) (evalL_12_a2 q x)
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer12, h0, h1, h2])

private theorem evalL_13_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 13 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer13 x q (getLayer_13 q) (b < N)
    (match q.bound? with
      | some B => pBadBAtS B x b | none => decide (∃ p < N, pIsFrame x b p = true))
    (opOr N)
    (by
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte]
      rfl)
    (by simp only [layer13, decide_eq_true_eq, ↓reduceIte]) fun hbN hop => by
      rw [← evalGate_or_exists layer13 x q N hop
          (fun p => match q.bound? with | some B => pBadFrameB B x b p | none => pIsFrame x b p)
          fun p hp => by
            dsimp only [layer13]
            rw [ite_eq_left (by decide),
              maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
            cases hq : q.bound? <;>
              (simp only [evalL, hq, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pIsFrame,
                pBadFrameB, Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
               tauto)]
      cases hq : q.bound?
      · rfl
      · simp only [pBadBAtS, hbN, decide_true, Bool.true_and]

private theorem evalL_13_a12 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 1 ∨ a = 2) :
    evalL q 13 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N a b c d j.val)) :=
  evalGate_ite layer13 x q (getLayer_13 q) (2 * b + 1 < N)
    (if a = 1 then pShapeQ x b else pIndicatorLenQ x b) (opAnd 2)
    (by rcases ha with rfl | rfl <;>
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by rcases ha with rfl | rfl <;>
      simp only [layer13, Nat.reduceEqDiff, Bool.or_eq_true, decide_eq_true_eq, true_or,
        or_true, ↓reduceIte])
    fun hb2 hop => by
      rw [← evalGate_and2 layer13 x q hop]
      rcases ha with rfl | rfl <;>
        (simp only [layer13, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
         rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
           maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
         simp only [evalL, Nat.reduceEqDiff, false_and, hb2, show 2 * b < N by omega, le_rfl,
           show b + 1 ≤ N by omega, show b / 17 + 1 ≤ N by omega, and_self, ↓reduceIte,
           pShapeQ, pIndicatorLenQ, decide_true, Bool.true_and])

private theorem evalL_13_a3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 13 N x 3 b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N 3 b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N 3 b c d j.val)) :=
  evalGate_ite layer13 x q (getLayer_13 q) (2 * b + 1 < N) (pIndicatorBitQ x b) (opAnd 3)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer13, Nat.reduceEqDiff, Bool.or_eq_true, decide_eq_true_eq, or_self,
      ↓reduceIte])
    fun hb2 hop => by
      rw [← evalGate_and3 layer13 x q hop]
      simp only [layer13, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, Nat.reduceEqDiff, false_and, show 2 * b < N by omega, le_rfl,
        show b / 17 + 1 ≤ N by omega, and_self, ↓reduceIte, pIndicatorBitQ, hb2, decide_true,
        Bool.true_and]
      by_cases h17 : b % 17 = 7
      · simp only [h17, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, true_and, show b / 17 < N by omega,
          ↓reduceIte]
      · by_cases hdel : delimit2BitNat (b % 17) = 1 <;>
          simp only [h17, hdel, ↓reduceIte, decide_true, decide_false, maxVal_constTrue,
            maxVal_constFalse]

private theorem evalL_13 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 13 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N a b c d j.val)) :=
  evalL_cases4 layer13 q x (getLayer_13 q) (evalL_13_a0 q x) (evalL_13_a12 q x (Or.inl rfl))
    (evalL_13_a12 q x (Or.inr rfl)) (evalL_13_a3 q x)
    (fun h0 h1 h2 h3 => by simp only [evalL, h0, h1, h2, h3, false_and, ↓reduceIte])
    (fun h0 h1 h2 h3 => by simp [layer13, h0, h1, h2, h3])

private theorem evalL_14_wire2 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (hbc : b < c) (hcN : c < N) :
    maxVal q N x (layer14.wire N a b c d 2) =
      let off := a - (2 * (b - (2 * a + 1)) + 3 * d)
      if off < 2 * (c - b + 1) then (if off % 2 = 1 then xBit x (b + off / 2) else true)
      else if off < 2 * (c - b + 1) + 2 then true else false := by
  simp only [layer14, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
  set off := a - (2 * (b - (2 * a + 1)) + 3 * d)
  by_cases h1 : off < 2 * (c - b + 1)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : off % 2 = 1
    · simp only [h2, ↓reduceIte]
      exact maxVal_lt (by omega)
    · simp only [h2, ↓reduceIte, maxVal_constTrue]
  · by_cases h3 : off < 2 * (c - b + 1) + 2
    · simp only [h1, h3, ↓reduceIte, maxVal_constTrue]
    · simp only [h1, h3, ↓reduceIte, maxVal_constFalse]

private theorem evalL_14 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 14 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 14).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 14).2.wire N a b c d j.val)) :=
  evalGate_ite layer14 x q (getLayer_14 q)
    (2 * a + 1 ≤ b ∧ b < c ∧ c < N ∧ d < N ∧ 2 * (b - (2 * a + 1)) + 3 * d ≤ a ∧
      a < 2 * (b - (2 * a + 1)) + 3 * d + 2 * (c - b + 1) + 3)
    (pBoundedBitCell x a b c d) (opAnd 3)
    (by
      rw [Bool.eq_iff_iff]
      simp only [evalL, pBoundedBitCell, Bool.ite_false_right_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      tauto)
    (by
      simp only [layer14, Bool.and_eq_true, decide_eq_true_eq]
      exact if_congr (by omega) rfl rfl)
    fun ⟨hab, hbc, hcN, hdN, hlo, hhi⟩ hop => by
      rw [← evalGate_and3 layer14 x q hop, evalL_14_wire2 q x hbc hcN]
      simp only [layer14, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, show 1 ≤ b by omega, hbc, hcN,
        (hbc.trans hcN).le, hdN, and_self, ↓reduceIte, pBoundedBitCell, hab, hlo, hhi, decide_true,
        Bool.true_and]

private theorem evalL_15_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 15 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 15).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 15).2.wire N 0 b c d j.val)) := by
  rw [getLayer_15, ← evalGate_or_exists layer15 x q N (by simp [layer15])
      (fun j => match q.bound? with
        | some B => pBadBAtS B x j | none => decide (∃ p < N, pIsFrame x j p = true))
      fun j hj => by
        dsimp only [layer15]
        rw [ite_eq_left (by decide), maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        cases hq : q.bound? <;> simp only [evalL, hq, true_and, hj, ↓reduceIte]]
  cases hq : q.bound?
  · simp only [evalL, hq, ↓reduceIte, decide_eq_true_eq]
  · simp only [evalL, hq, ↓reduceIte, pAnyBadB]

private theorem evalL_15 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 15 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 15).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 15).2.wire N a b c d j.val)) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact evalL_15_a0 q x
  exact evalGate_ite layer15 x q (getLayer_15 q) (a < 4)
    (decide (∃ k < N,
      (if a = 1 then pShapeQ x k else if a = 2 then pIndicatorLenQ x k else pIndicatorBitQ x k) =
        true))
    (opOr N)
    (by
      by_cases ha4 : a < 4
      · rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;>
          simp only [evalL, Nat.reduceEqDiff, ha4, ↓reduceIte]
      · simp only [evalL, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega, h0, ha4,
          ↓reduceIte])
    (by simp only [layer15, decide_eq_true_eq]) fun ha4 hop => by
      rw [← evalGate_or_exists layer15 x q N hop
          (fun k => if a = 1 then pShapeQ x k
            else if a = 2 then pIndicatorLenQ x k else pIndicatorBitQ x k)
          fun k hk => by
            rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;>
              (simp only [layer15, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
               rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
               simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pShapeQ,
                 pIndicatorLenQ, pIndicatorBitQ, Bool.ite_false_right_eq_true, Bool.and_eq_true,
                 decide_eq_true_eq]
               tauto)]

private theorem evalL_16_a2_rhs (q : MaxTCQuery) {N b : ℕ} (x : BitString N) :
    maxVal q N x (let pref := 2 * (N - (2 * b + 1))
      if b < pref then constTrueW N
      else if (b - pref) / 3 + 1 < N + 1 then wire4 N 3 3 N ((b - pref) / 3 + 1) 0
      else constFalseW N) =
      decide (b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat) := by
  have hS : ∑ j ∈ Finset.range N, (pIsTerm x j).toNat ≤ N :=
    (Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans (by simp)
  by_cases hbp : b < 2 * (N - (2 * b + 1))
  · simp [hbp, maxVal_constTrue,
      show b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat by omega]
  by_cases hle : (b - 2 * (N - (2 * b + 1))) / 3 + 1 ≤ N
  · simp only [hbp, Nat.lt_succ_of_le hle, ↓reduceIte]
    rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
    simp only [evalL, Nat.reduceEqDiff, false_and, le_rfl, hle, and_self, ↓reduceIte, pCountGe,
      decide_true, Bool.true_and, decide_eq_true_eq]
    omega
  · simp [hbp, show ¬ (b - 2 * (N - (2 * b + 1))) / 3 + 1 < N + 1 by omega, maxVal_constFalse,
      show ¬ b < 2 * (N - (2 * b + 1)) + 3 * ∑ j ∈ Finset.range N, (pIsTerm x j).toNat by omega]

private theorem evalL_16_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N 0 b c d j.val)) := by
  rw [getLayer_16, ← evalGate_not layer16 x q (by simp [layer16])]
  dsimp only [layer16]
  rw [ite_eq_left (by decide), maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  cases hq : q.bound? <;> simp only [evalL, hq, ↓reduceIte]

private theorem evalL_16_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer16 x q (getLayer_16 q) (b < N ∧ c < N ∧ d < N)
    (decide (∃ t < N, pBoundedBitCell x b c d t = true)) (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer16, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
      ↓reduceIte])
    fun ⟨hbN, hcN, hdN⟩ hop => by
      rw [← evalGate_or_exists layer16 x q N hop (fun t => pBoundedBitCell x b c d t)
          fun t ht => by
            simp only [layer16, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
            exact maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]

private theorem evalL_16_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 16 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N 2 b c d j.val)) :=
  evalGate_ite layer16 x q (getLayer_16 q) (2 * b + 1 < N) (pBoundedLenQ x b) (opAnd 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer16, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]) fun hb2 hop => by
      rw [← evalGate_and2 layer16 x q hop]
      simp only [layer16, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), evalL_16_a2_rhs q x]
      simp only [evalL, true_and, show 2 * b < N by omega, ↓reduceIte, pBoundedLenQ, hb2,
        decide_true, Bool.true_and]

private theorem evalL_16 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 16 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N a b c d j.val)) :=
  evalL_cases3 layer16 q x (getLayer_16 q) (evalL_16_a0 q x) (evalL_16_a1 q x) (evalL_16_a2 q x)
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer16, h0, h1, h2])

private theorem evalL_17_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N 0 b c d j.val)) := by
  rw [getLayer_17, ← evalGate_and2 layer17 x q (by simp [layer17])]
  simp only [layer17, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
  rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
    maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  cases hq : q.bound? <;> simp only [evalL, hq, ↓reduceIte]

private theorem evalL_17_a1 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 1 b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N 1 b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N 1 b c d j.val)) :=
  evalGate_ite layer17 x q (getLayer_17 q) (b < N ∧ c < N)
    (decide (∃ p < N, decide (∃ t < N, pBoundedBitCell x b c p t = true) = true)) (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, true_and, ↓reduceIte])
    (by simp only [layer17, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte])
    fun ⟨hbN, hcN⟩ hop => by
      rw [← evalGate_or_exists layer17 x q N hop
          (fun p => decide (∃ t < N, pBoundedBitCell x b c p t = true)) fun p hp => by
            simp only [layer17, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp only [evalL, Nat.reduceEqDiff, hbN, hcN, hp, and_self, ↓reduceIte]]

private theorem evalL_17_a2 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 17 N x 2 b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N 2 b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N 2 b c d j.val)) := by
  rw [getLayer_17, ← evalGate_or_exists layer17 x q N (by simp [layer17])
      (fun k => pBoundedLenQ x k)
      fun k hk => by
        dsimp only [layer17]
        by_cases hk2 : 2 * k + 1 < N
        · simp only [Nat.reduceEqDiff, decide_eq_true_eq, hk2, ↓reduceIte]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp only [evalL, Nat.reduceEqDiff, false_and, true_and, hk2, ↓reduceIte]
        · simp only [Nat.reduceEqDiff, hk2, decide_false, Bool.false_eq_true, ↓reduceIte,
            maxVal_constFalse, pBoundedLenQ, Bool.false_and]]
  simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte]

private theorem evalL_17 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 17 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N a b c d j.val)) :=
  evalL_cases3 layer17 q x (getLayer_17 q) (evalL_17_a0 q x) (evalL_17_a1 q x) (evalL_17_a2 q x)
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer17, h0, h1, h2])

private theorem evalL_18_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 18 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 18).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 18).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer18 x q (getLayer_18 q) (b < N)
    (decide (∃ s < N, decide (∃ p < N,
      decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true))
    (opOr N)
    (by simp only [evalL, Nat.reduceEqDiff, true_and, ↓reduceIte])
    (by simp only [layer18, decide_eq_true_eq, ↓reduceIte]) fun hbN hop => by
      rw [← evalGate_or_exists layer18 x q N hop
          (fun s => decide (∃ p < N, decide (∃ t < N, pBoundedBitCell x b s p t = true) = true))
          fun s hs => by
            dsimp only [layer18]
            rw [ite_eq_left (by decide),
              maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp only [evalL, Nat.reduceEqDiff, hbN, hs, and_self, ↓reduceIte]]

private theorem evalL_18_init (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 1 ∨ a = 2) :
    evalL q 18 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 18).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 18).2.wire N a b c d j.val)) :=
  evalGate_ite layer18 x q (getLayer_18 q)
    (2 * b + 1 < N ∧ 0 < c ∧ c < N ∧ b < c * (2 * c.size + 11) ∧
      (a = 1 → invRatBit c (b % (2 * c.size + 11)) = true))
    (if a = 1 then pInitBitCell x b c else pInitLenCell x b c) (opAnd 2)
    (by rcases ha with rfl | rfl <;>
      (simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte, pInitBitCell, pInitLenCell];
       split_ifs <;> simp_all))
    (by rcases ha with rfl | rfl <;>
      simp only [layer18, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
        and_assoc, true_implies, false_implies, and_true, ↓reduceIte])
    fun ⟨hb2, hc0, hcN, hlt, hinv⟩ hop => by
      rw [← evalGate_and2 layer18 x q hop]
      rcases ha with rfl | rfl <;> (
        simp only [layer18, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, le_refl, show 2 * b < N by omega,
          hcN, ↓reduceIte, pInitBitCell, pInitLenCell, hb2, hc0, hlt, hinv,
          and_self, decide_true, Bool.true_and])

private theorem evalL_18 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 18 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 18).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 18).2.wire N a b c d j.val)) :=
  evalL_cases3 layer18 q x (getLayer_18 q) (evalL_18_a0 q x)
    (evalL_18_init q x (.inl rfl)) (evalL_18_init q x (.inr rfl))
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer18, h0, h1, h2])

private theorem evalL_19_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 19 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 19).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 19).2.wire N 0 b c d j.val)) :=
  evalGate_ite layer19 x q (getLayer_19 q) (2 * b + 1 < N)
    (pFirstFalse x (2 * b) &&
      decide (∃ s < N, decide (∃ p < N,
        decide (∃ t < N, pBoundedBitCell x b s p t = true) = true) = true))
    (opAnd 2)
    (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by simp only [layer19, decide_eq_true_eq, ↓reduceIte]) fun hb2 hop => by
      rw [← evalGate_and2 layer19 x q hop]
      simp only [layer19, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, true_and, show 2 * b < N by omega, show b < N by omega, ↓reduceIte,
        decide_eq_true_eq]

private theorem evalL_19_init (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 1 ∨ a = 2) :
    evalL q 19 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 19).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 19).2.wire N a b c d j.val)) := by
  let cell : ℕ → Bool := if a = 1 then pInitBitCell x b else pInitLenCell x b
  refine evalGate_ite layer19 x q (getLayer_19 q) (b < N)
    (decide (∃ m < N, cell m = true)) (opOr N)
    (by rcases ha with rfl | rfl <;> simp only [evalL, cell, Nat.reduceEqDiff, false_and,
      true_and, ↓reduceIte])
    (by rcases ha with rfl | rfl <;> simp only [layer19, Nat.reduceEqDiff, Bool.or_eq_true,
      decide_eq_true_eq, true_or, or_true, ↓reduceIte])
    fun hbN hop => by
      rw [← evalGate_or_exists layer19 x q N hop cell fun m hm => by
        rcases ha with rfl | rfl <;> (
          simp only [layer19, cell, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte])]

private theorem evalL_19 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 19 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 19).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 19).2.wire N a b c d j.val)) :=
  evalL_cases3 layer19 q x (getLayer_19 q) (evalL_19_a0 q x)
    (evalL_19_init q x (.inl rfl)) (evalL_19_init q x (.inr rfl))
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, false_and, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer19, h0, h1, h2])

private theorem evalL_20_a0 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    evalL q 20 N x 0 b c d = Unbounded.extInterpretation majority ((getLayer q 20).2.op N 0 b c d)
      (fun j => maxVal q N x ((getLayer q 20).2.wire N 0 b c d j.val)) := by
  rw [getLayer_20, ← evalGate_or_exists layer20 x q N (by simp [layer20])
      (fun k => evalL q 19 N x 0 k 0 0) fun k hk => by
        dsimp only [layer20]
        by_cases hk2 : 2 * k + 1 < N
        · simp only [decide_eq_true_eq, hk2, ↓reduceIte]
          exact maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)
        · simp only [evalL, Nat.reduceEqDiff, false_and, true_and, decide_eq_true_eq, hk2,
            ↓reduceIte, maxVal_constFalse]]
  rw [show evalL q 20 N x 0 b c d = decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
      decide (∃ s < N, decide (∃ p < N,
        decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true) from rfl,
    Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  by_cases hk2 : 2 * k + 1 < N
  · simp [evalL, hk2, Bool.and_eq_true]
  · simp [evalL, hk2]

private theorem evalL_20_init (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 1 ∨ a = 2) :
    evalL q 20 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 20).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 20).2.wire N a b c d j.val)) := by
  let cell : ℕ → ℕ → Bool := if a = 1 then pInitBitCell x else pInitLenCell x
  rw [getLayer_20, ← evalGate_or_exists layer20 x q N
      (by rcases ha with rfl | rfl <;> simp [layer20])
      (fun k => decide (∃ m < N, cell k m = true)) fun k hk => by
        rcases ha with rfl | rfl <;> (
          simp only [layer20, cell, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
          rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
          simp only [evalL, Nat.reduceEqDiff, false_and, true_and, hk, ↓reduceIte])]
  rcases ha with rfl | rfl <;> simp only [evalL, cell, Nat.reduceEqDiff, ↓reduceIte]

private theorem evalL_20 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 20 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 20).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 20).2.wire N a b c d j.val)) :=
  evalL_cases3 layer20 q x (getLayer_20 q) (evalL_20_a0 q x)
    (evalL_20_init q x (.inl rfl)) (evalL_20_init q x (.inr rfl))
    (fun h0 h1 h2 => by simp only [evalL, h0, h1, h2, ↓reduceIte])
    (fun h0 h1 h2 => by simp [layer20, show ¬ a < 3 by omega])

private theorem evalL_21_pay (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N) :
    maxVal q N x ((layer21 q).wire N 0 b c d 1) = match q with
      | .shape | .shapeB _ => decide (∃ k < N, pShapeQ x k = true)
      | .indicatorLen => decide (∃ k < N, pIndicatorLenQ x k = true)
      | .indicatorBit => decide (∃ k < N, pIndicatorBitQ x k = true)
      | .boundedLen _ => decide (∃ k < N, pBoundedLenQ x k = true)
      | .boundedBit _ => decide (∃ k < N, 2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧
          decide (∃ s < N, decide (∃ p < N,
            decide (∃ t < N, pBoundedBitCell x k s p t = true) = true) = true) = true)
      | .initBit | .boundedInitBit _ =>
          decide (∃ k < N, decide (∃ m < N, pInitBitCell x k m = true) = true)
      | .initLen | .boundedInitLen _ =>
          decide (∃ k < N, decide (∃ m < N, pInitLenCell x k m = true) = true) := by
  cases q <;>
    (simp only [layer21, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
     rw [maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega)]
     simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte, decide_eq_true_eq])

private theorem evalL_21 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 21 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 21).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 21).2.wire N a b c d j.val)) :=
  evalGate_ite (layer21 q) x q (getLayer_21 q) (a = 0) (evalL q 21 N x 0 b c d) (opAnd 2)
    (by by_cases h : a = 0 <;> simp only [evalL, h, ↓reduceIte])
    (by simp only [layer21, decide_eq_true_eq]) fun ha0 hop => by
      subst ha0
      rw [← evalGate_and2 (layer21 q) x q hop, evalL_21_pay q x]
      cases q <;>
        (simp only [layer21, MaxTCQuery.bound?, decide_eq_true_eq, ↓reduceIte]
         rw [maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega)]
         simp only [evalL, MaxTCQuery.bound?, decide_eq_true_eq, ↓reduceIte])

/-- Every gate `g` in `maxTC q l` satisfies the semantic layer invariant `maxVal q N x`. -/
theorem maxTC_hval_gate (q : MaxTCQuery) (l N : ℕ) (x : BitString N)
    (g : Fin ((maxTC q l).numG N)) :
    maxVal q N x (N + g.val) =
      Unbounded.extInterpretation majority ((maxTC q l).op N g.val)
        (fun j => maxVal q N x ((maxTC q l).wireAt N g.val j.val)) := by
  have hl : layerIdx g.val N < 22 := (Nat.div_lt_iff_lt_mul (stride4_pos N)).mpr
    (by simpa [maxTC_numG, Nat.mul_comm] using g.isLt)
  have hval_lhs : maxVal q N x (N + g.val) = evalL q (layerIdx g.val N) N x
      (coordA g.val N) (coordB g.val N) (coordC g.val N) (coordD g.val N) := by simp [maxVal]
  rw [hval_lhs, maxTC_op]
  simp_rw [maxTC_wireAt]
  dsimp only [maxTCOp, maxTCWireAt]
  rcases hl_eq : layerIdx g.val N with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | l'
  · exact evalL_0 q x
  · exact evalL_1 q x
  · exact evalL_2 q x
  · exact evalL_3 q x
  · exact evalL_4 q x
  · exact evalL_5 q x
  · exact evalL_6 q x
  · exact evalL_7 q x
  · exact evalL_8 q x
  · exact evalL_9 q x
  · exact evalL_10 q x
  · exact evalL_11 q x
  · exact evalL_12 q x
  · exact evalL_13 q x
  · exact evalL_14 q x
  · exact evalL_15 q x
  · exact evalL_16 q x
  · exact evalL_17 q x
  · exact evalL_18 q x
  · exact evalL_19 q x
  · exact evalL_20 q x
  · exact evalL_21 q x
  · omega

end Cslib.Complexity.ContinuousTime
