/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Hashing
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Monotone
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PrimeSelection.Program
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Exec
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.StrideOmega

/-!
# Concrete native minimum-count prime selection execution

The selector calls the complete cyclic-Strassen counter on actual original signed arrays
for every eligible prime in `Cslib.ForMathlib.Nat.sqrtPrimeWindow D`. This module establishes the
prefix-minimum invariant `BestBefore`, concrete step/loop composition (`exec_of_count`), the
embedded counter
call (`exec_count`), the uniform pre-halt charge budget (`timeBound`), and the concrete
caller execution rule (`exec`).

## Main definitions

* `BestBefore`: prefix-minimum invariant over eligible primes below the current candidate.
* `countTimeBound`: uniform charge for one embedded modular counter call including argument copies.
* `timeBound`: complete concrete selector pre-halt charge including initialization and loop control.

## Main results

* `exec_count`: executes the embedded `CountPrime.program` inside the selector register bank.
* `exec_of_count`: composes the selector loop with any certified finite counting program.
* `exec`: concrete caller execution returning an attained minimum (`IsSelectedPrime`), preserving
  original arrays, outside-workspace memory, and saved selector/caller registers.
-/

public section

open Cslib.ForMathlib.Nat (mem_sqrtPrimeWindow_iff_sq sqrtPrimeWindow)

namespace Cslib.Algorithms.WordRAM.ExactTriangle.PrimeSelection

/-- Prefix-minimum invariant before candidate `k`: either no eligible prime below `k` has been
seen (`found = 0`, `best = 0`), or `found = 1` and `best < k` is an eligible prime attaining the
minimum `value = score best` over all eligible primes below `k`. -/
@[expose] def BestBefore (D : ℕ) (score : ℕ → ℕ) (k best value found : ℕ) : Prop :=
  (found = 0 ∧ best = 0 ∧ ∀ p ∈ sqrtPrimeWindow D, p < k → False) ∨
    (found = 1 ∧ best ∈ sqrtPrimeWindow D ∧ best < k ∧ value = score best ∧
      ∀ p ∈ sqrtPrimeWindow D, p < k → value ≤ score p)

/-- The uninitialized state satisfies `BestBefore` at candidate `2`. -/
theorem bestBefore_initial (D : ℕ) (score : ℕ → ℕ) :
    BestBefore D score 2 0 0 0 := by
  refine Or.inl ⟨rfl, rfl, fun _ hp _ => ?_⟩
  have := (mem_sqrtPrimeWindow_iff_sq.1 hp).1.two_le
  omega

/-- Skipping an ineligible candidate `k` preserves `BestBefore`. -/
theorem bestBefore_skip {D k best value found : ℕ} {score : ℕ → ℕ}
    (h : BestBefore D score k best value found) (hk : k ∉ sqrtPrimeWindow D) :
    BestBefore D score (k + 1) best value found := by
  obtain ⟨hf, hb, hnone⟩ | ⟨hf, hb, _, hv, hmin⟩ := h
  · exact Or.inl ⟨hf, hb, fun p hp hpk => hnone p hp
      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpk) fun he => hk (he ▸ hp))⟩
  · exact Or.inr ⟨hf, hb, by omega, hv, fun p hp hpk => hmin p hp
      (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpk) fun he => hk (he ▸ hp))⟩

/-- Incorporating an eligible prime `k` with strict-improvement tie-breaking preserves
`BestBefore`. -/
theorem bestBefore_take {D k best value found : ℕ} {score : ℕ → ℕ}
    (h : BestBefore D score k best value found) (hk : k ∈ sqrtPrimeWindow D) :
    BestBefore D score (k + 1)
      (if found = 0 ∨ score k < value then k else best)
      (if found = 0 ∨ score k < value then score k else value) 1 := by
  obtain ⟨hf, _, hnone⟩ | ⟨hf, hb, _, hv, hmin⟩ := h
  · simp only [hf, true_or, ↓reduceIte]
    exact Or.inr ⟨rfl, hk, by omega, rfl, fun p hp hpk =>
      if he : p = k then he ▸ le_rfl else (hnone p hp (by omega)).elim⟩
  · simp only [hf, one_ne_zero, false_or]
    by_cases himprove : score k < value
    · simp only [himprove, ↓reduceIte]
      exact Or.inr ⟨rfl, hk, by omega, rfl, fun p hp hpk =>
        if he : p = k then he ▸ le_rfl else himprove.le.trans (hmin p hp (by omega))⟩
    · simp only [himprove, ↓reduceIte]
      exact Or.inr ⟨rfl, hb, by omega, hv, fun p hp hpk =>
        if he : p = k then he ▸ Nat.le_of_not_gt himprove else hmin p hp (by omega)⟩

private theorem window_lt_of_exit {D k p : ℕ} (hp : p ∈ sqrtPrimeWindow D)
    (hstop : D ≤ k * k) : p < k :=
  not_le.mp fun hle => not_le.mpr
    (show p * p < D by simpa only [pow_two] using (mem_sqrtPrimeWindow_iff_sq.1 hp).2.2)
    (hstop.trans (Nat.mul_self_le_mul_self hle))

/-- Once `D ≤ k * k` on a nonempty window, `BestBefore` yields an attained global minimum. -/
theorem bestBefore_exit {D k best value found : ℕ} {score : ℕ → ℕ}
    (h : BestBefore D score k best value found) (hne : (sqrtPrimeWindow D).Nonempty)
    (hstop : D ≤ k * k) :
    found = 1 ∧ best ∈ sqrtPrimeWindow D ∧ value = score best ∧
      ∀ p ∈ sqrtPrimeWindow D, value ≤ score p := by
  obtain ⟨_, _, hnone⟩ | ⟨hf, hb, _, hv, hmin⟩ := h
  · obtain ⟨p, hp⟩ := hne
    exact False.elim (hnone p hp (window_lt_of_exit hp hstop))
  · exact ⟨hf, hb, hv, fun p hp => hmin p hp (window_lt_of_exit hp hstop)⟩

/-- Uniform charge for an actual counter call, including its six argument copies. -/
@[expose] def countTimeBound (n D : ℕ) : ℕ := CountPrime.cost n (Nat.sqrt D) + 6

/-- Complete concrete selector pre-halt charge, including initialization and loop control. -/
@[expose] def timeBound (n D : ℕ) : ℕ :=
  (Nat.sqrt D + 1) * (countTimeBound n D + 7 * Nat.sqrt D + 20) + 10

section CounterCall

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Execute the real counter, including argument delivery, from original signed arrays and
numerical admission. Sources may alias below scratch; the scratch region may be dirty.
Selector metadata is outside the low counter bank. -/
theorem exec_count {w n p scratch a b c A : ℕ} (x : Data 160) (u v z : ℕ → ℤ)
    (hp0 : 0 < p) (hn : x.regs Reg.side = n) (hp : x.regs Reg.cursor = p)
    (hAB : x.regs Reg.inputAB = a) (hBC : x.regs Reg.inputBC = b)
    (hAC : x.regs Reg.inputAC = c) (hs : x.regs Reg.scratch = scratch)
    (ha : a + n * n ≤ scratch) (hb : b + n * n ≤ scratch) (hc : c + n * n ≤ scratch)
    (hu : ∀ i < n * n, (u i).natAbs ≤ A)
    (hv : ∀ i < n * n, (v i).natAbs ≤ A)
    (hz : ∀ i < n * n, (z i).natAbs ≤ A)
    (hinU : ∀ i < n * n, x.mem (a + i) = encode (u i))
    (hinV : ∀ i < n * n, x.mem (b + i) = encode (v i))
    (hinZ : ∀ i < n * n, x.mem (c + i) = encode (z i))
    (hmag : GenericRAM.Signed.Fits w (CountPrime.magnitudeBudget p (Nat.clog 2 n) A : ℤ))
    (hw : Fits (w + 2) (CountPrime.addressBudget n p (Nat.clog 2 n) scratch a b c)) :
    ∃ y, ExecWithin (w + 2) (count CountPrime.program) x y (CountPrime.cost n p + 6) ∧
      y.regs Reg.countResult = Cslib.Algorithms.ExactTriangle.countZeroMod
        (fun α β : Fin n => u (α.val * n + β.val))
        (fun α β : Fin n => v (α.val * n + β.val))
        (fun α β : Fin n => z (α.val * n + β.val)) p ∧
      ∀ d, d < scratch ∨ CountPrime.memoryEnd n p (Nat.clog 2 n) scratch ≤ d →
        y.mem d = x.mem d := by
  have hinj : Function.Injective counterRegisters :=
    fun _ _ h => Fin.ext (congrArg (fun i : Fin 160 => i.val) h)
  wram_exec [count, hn, hp, hAB, hBC, hAC, hs]
  wram_call (CountPrime.exec (n := n) (p := p) (a := a) (b := b) (c := c) (scratch := scratch)
    _ u v z hp0 rfl rfl rfl rfl rfl rfl
    ha hb hc hu hv hz hinU hinV hinZ hmag hw)
    renamed hinj with y ⟨⟨_, hresult, frame⟩, -⟩
  exact ⟨by wram_simp; omega, hresult, frame⟩

end CounterCall

section StepAndLoop

open Cslib.WordRAM

/-- Advance to the next candidate and compute its actual square. All other registers and
all memory cells survive. Numerical admission is for the new square itself. -/
theorem exec_advance {w : ℕ} (x : Data 160) (ho : x.regs Reg.one = 1)
    (hfit : Fits w ((x.regs Reg.cursor + 1) * (x.regs Reg.cursor + 1))) :
    ∃ y, ExecWithin w advance x y 2 ∧ y.regs Reg.cursor = x.regs Reg.cursor + 1 ∧
      y.regs Reg.square = (x.regs Reg.cursor + 1) * (x.regs Reg.cursor + 1) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ Reg.cursor → i ≠ Reg.square → y.regs i = x.regs i := by
  have hinc : x.regs Reg.cursor + 1 ≤ (x.regs Reg.cursor + 1) * (x.regs Reg.cursor + 1) :=
    Nat.le_mul_self _
  wram_exec [advance, ho]
  exact ⟨by wram_simp, by wram_simp, rfl, fun i hc hs => by wram_simp [hc, hs]⟩

private theorem exec_keep_bestBefore {w D : ℕ} (score : ℕ → ℕ) (x : Data 160)
    (hz : x.regs Reg.zero = 0) (ho : x.regs Reg.one = 1)
    (hbest : BestBefore D score (x.regs Reg.cursor) (x.regs Reg.best)
      (x.regs Reg.bestCount) (x.regs Reg.found))
    (hk : x.regs Reg.cursor ∈ sqrtPrimeWindow D)
    (hscore : x.regs Reg.countResult = score (x.regs Reg.cursor)) :
    ∃ y, ExecWithin w keep x y 5 ∧
      BestBefore D score (x.regs Reg.cursor + 1) (y.regs Reg.best)
        (y.regs Reg.bestCount) (y.regs Reg.found) ∧ y.mem = x.mem ∧
      ∀ i, 131 ≤ i.val → y.regs i = x.regs i := by
  have hf : x.regs Reg.found = 0 ∨ x.regs Reg.found = 1 :=
    hbest.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  obtain ⟨y, he, hb, hv, hf, hm, hr⟩ := exec_keep x hz ho hf
  have hnext := bestBefore_take hbest hk
  rw [hscore] at hb hv
  refine ⟨y, he, by rw [hb, hv, hf]; exact hnext, hm, fun i hi => ?_⟩
  apply hr i
  all_goals intro h; subst i; simp [Reg.best, Reg.bestCount, Reg.found] at hi

/-- Execute one candidate step (range check, trial division, optional counting call, and
minimum update), advancing `BestBefore` from `cursor` to `cursor + 1`. -/
theorem exec_candidate_bestBefore {w D T : ℕ} (counter : Code .standard 128)
    (score : ℕ → ℕ) (Source : (ℕ → ℕ) → Prop) (x : Data 160)
    (hz : x.regs Reg.zero = 0) (ho : x.regs Reg.one = 1)
    (hD : x.regs Reg.window = D) (hp : 2 ≤ x.regs Reg.cursor)
    (hupper : x.regs Reg.cursor * x.regs Reg.cursor < D)
    (hfour : x.regs Reg.fourSquare = 4 * (x.regs Reg.cursor * x.regs Reg.cursor))
    (hfit : Fits w (x.regs Reg.cursor + 2)) (hSource : Source x.mem)
    (hbest : BestBefore D score (x.regs Reg.cursor) (x.regs Reg.best)
      (x.regs Reg.bestCount) (x.regs Reg.found))
    (hcount : ∀ z, Source z.mem → (∀ i, 128 ≤ i.val → z.regs i = x.regs i) →
      x.regs Reg.cursor ∈ sqrtPrimeWindow D →
      ∃ a, ExecWithin w (count counter) z a T ∧
        a.regs Reg.countResult = score (x.regs Reg.cursor) ∧ Source a.mem) :
    ∃ y, ExecWithin w (candidate counter) x y (T + 7 * x.regs Reg.cursor + 15) ∧
      BestBefore D score (x.regs Reg.cursor + 1) (y.regs Reg.best)
        (y.regs Reg.bestCount) (y.regs Reg.found) ∧ Source y.mem ∧
      ∀ i, 131 ≤ i.val → y.regs i = x.regs i := by
  by_cases hlo : 4 * (x.regs Reg.cursor * x.regs Reg.cursor) < D
  · have hnot : x.regs Reg.cursor ∉ sqrtPrimeWindow D := fun hw => by
      have hlow := (mem_sqrtPrimeWindow_iff_sq.1 hw).2.1; rw [pow_two] at hlow; omega
    refine ⟨x, ?_, bestBefore_skip hbest hnot, hSource, fun _ _ => rfl⟩
    exact (ExecWithin.branch_pos
      (by simpa only [Cond.holds_lt, hfour, hD] using hlo) (exec_nop x)).mono (by omega)
  · have hneg : ¬(Cond.lt Reg.fourSquare Reg.window).Holds x := by
      simpa only [Cond.holds_lt, hfour, hD] using hlo
    obtain ⟨z, ht, hflag, hm, hr⟩ := exec_trial x hp hfit
    have hzSource : Source z.mem := by simpa only [hm] using hSource
    have hzOne : z.regs Reg.one = 1 := by regs_frame
    have hmeta : ∀ i, 128 ≤ i.val → z.regs i = x.regs i := fun i hi => hr i (by omega)
    by_cases hprime : (x.regs Reg.cursor).Prime
    · have hwindow : x.regs Reg.cursor ∈ sqrtPrimeWindow D :=
        mem_sqrtPrimeWindow_iff_sq.2 ⟨hprime,
          by simpa only [pow_two] using Nat.le_of_not_gt hlo,
          by simpa only [pow_two] using hupper⟩
      have hbit : (Cond.eq Reg.trialFlag Reg.one).Holds z := by
        simp only [Cond.holds_eq, hflag, hprime, ↓reduceIte, hzOne]
      obtain ⟨a, hc, hscore, haSource⟩ := hcount z hzSource hmeta hwindow
      have hameta : ∀ i, 128 ≤ i.val → a.regs i = x.regs i := fun i hi =>
        (hc.regs_eq (count_preserves counter i hi)).trans (hmeta i hi)
      have haBest : BestBefore D score (a.regs Reg.cursor) (a.regs Reg.best)
          (a.regs Reg.bestCount) (a.regs Reg.found) := by
        simpa only [hameta Reg.cursor (by decide), hameta Reg.best (by decide),
          hameta Reg.bestCount (by decide), hameta Reg.found (by decide)] using hbest
      obtain ⟨y, hy, hybest, hym, hyr⟩ := exec_keep_bestBefore score a (by regs_frame)
        (by regs_frame) haBest (by simpa only [hameta Reg.cursor (by decide)] using hwindow)
        (by simpa only [hameta Reg.cursor (by decide)] using hscore)
      exact ⟨y, (ExecWithin.branch_neg hneg
          (ht.seq (ExecWithin.branch_pos hbit (hc.seq hy)))).mono (by omega),
        by simpa only [hameta Reg.cursor (by decide)] using hybest,
        by simpa only [hym] using haSource, fun i hi => (hyr i hi).trans (hameta i (by omega))⟩
    · have hbit : ¬(Cond.eq Reg.trialFlag Reg.one).Holds z := by
        simp only [Cond.holds_eq, hflag, hprime, ↓reduceIte, hzOne, zero_ne_one, not_false_eq_true]
      have hnot : x.regs Reg.cursor ∉ sqrtPrimeWindow D :=
        fun hw => hprime (mem_sqrtPrimeWindow_iff_sq.1 hw).1
      exact ⟨z, (ExecWithin.branch_neg hneg
          (ht.seq (ExecWithin.branch_neg hbit (exec_nop z)))).mono (by omega),
        by simpa only [hmeta Reg.best (by decide), hmeta Reg.bestCount (by decide),
          hmeta Reg.found (by decide)] using bestBefore_skip hbest hnot,
        hzSource, fun i hi => hr i (by omega)⟩

/-- Compose the real selector with an explicitly certified finite counting call. `T` bounds
that call including its six argument copies. There is no supplied prime list. The
concrete-counter instantiation is proved below in `exec`. -/
theorem exec_of_count {w D T : ℕ} (counter : Code .standard 128) (score : ℕ → ℕ)
    (Source : (ℕ → ℕ) → Prop) (x : Data 160) (hD : 4 ≤ D)
    (hne : (sqrtPrimeWindow D).Nonempty) (hxD : x.regs Reg.window = D)
    (hfit : Fits w (4 * (D + 2) * (D + 2) + 4)) (hx : Source x.mem)
    (hcount : ∀ z, Source z.mem →
      (∀ i, 131 ≤ i.val ∧ i.val ≤ 136 → z.regs i = x.regs i) →
      z.regs Reg.cursor ∈ sqrtPrimeWindow D →
      ∃ a, ExecWithin w (count counter) z a T ∧
        a.regs Reg.countResult = score (z.regs Reg.cursor) ∧ Source a.mem) :
    ∃ y, ExecWithin w (program counter) x y
        ((Nat.sqrt D + 1) * (T + 7 * Nat.sqrt D + 20) + 10) ∧
      y.regs Reg.found = 1 ∧
      y.regs Reg.best ∈ sqrtPrimeWindow D ∧
      y.regs Reg.bestCount = score (y.regs Reg.best) ∧
      (∀ p ∈ sqrtPrimeWindow D, score (y.regs Reg.best) ≤ score p) ∧ Source y.mem ∧
      ∀ i, (131 ≤ i.val ∧ i.val ≤ 136) ∨ 143 ≤ i.val → y.regs i = x.regs i := by
  let I (y : Data 160) : Prop :=
    (∀ i, 131 ≤ i.val ∧ i.val ≤ 136 → y.regs i = x.regs i) ∧
      y.regs Reg.one = 1 ∧ y.regs Reg.zero = 0 ∧ y.regs Reg.four = 4 ∧
      2 ≤ y.regs Reg.cursor ∧ y.regs Reg.cursor ≤ Nat.sqrt D + 1 ∧
      y.regs Reg.square = y.regs Reg.cursor * y.regs Reg.cursor ∧
      BestBefore D score (y.regs Reg.cursor) (y.regs Reg.best)
        (y.regs Reg.bestCount) (y.regs Reg.found) ∧ Source y.mem
  have hbody (y : Data 160) (hy : I y) (hc : (Cond.lt Reg.square Reg.window).Holds y) :
      ∃ z, ExecWithin w (body counter) y z (T + 7 * Nat.sqrt D + 18) ∧ I z ∧
        Nat.sqrt D + 1 - z.regs Reg.cursor < Nat.sqrt D + 1 - y.regs Reg.cursor := by
    obtain ⟨hstatic, ho, hz, hf, hk2, hkmax, hsq, hbest, hSource⟩ := hy
    have hyD : y.regs Reg.window = D := by regs_frame
    have hupper : y.regs Reg.cursor * y.regs Reg.cursor < D := by
      simpa only [Cond.holds_lt, hsq, hyD] using hc
    have hk : y.regs Reg.cursor ≤ Nat.sqrt D := Nat.le_sqrt.2 hupper.le
    have hkD : y.regs Reg.cursor ≤ D := hk.trans (Nat.sqrt_le_self D)
    have hnew : (y.regs Reg.cursor + 1) * (y.regs Reg.cursor + 1) ≤ (D + 2) * (D + 2) :=
      Nat.mul_self_le_mul_self (by omega)
    have hsquare : y.regs Reg.cursor * y.regs Reg.cursor ≤ (D + 2) * (D + 2) :=
      Nat.mul_self_le_mul_self (by omega)
    rw [Nat.mul_assoc] at hfit
    have hfourFit : Fits w (4 * (y.regs Reg.cursor * y.regs Reg.cursor)) := by fits
    have hnewFit : Fits w ((y.regs Reg.cursor + 1) * (y.regs Reg.cursor + 1)) := by fits
    have htrialFit : Fits w (y.regs Reg.cursor + 2) := by fits [Nat.le_mul_self (D + 2)]
    refine WP.exists_execWithin_preserves
      (P := fun i => 131 ≤ i.val ∧ i.val ≤ 136)
      (fun i hi => (preserves_input counter i (Or.inl hi)).2) ?_
    wram_exec [body, hf, hsq]
    have huStatic : ∀ i, 131 ≤ i.val ∧ i.val ≤ 136 →
        (y.set Reg.fourSquare (4 * (y.regs Reg.cursor * y.regs Reg.cursor))).regs i = x.regs i :=
      fun i hi => by
        rw [Data.set_regs_of_ne (by intro h; subst h; exact absurd hi (by decide)), hstatic i hi]
    wram_call (exec_candidate_bestBefore (D := D) counter score Source _
      (by wram_simp [hz]) (by wram_simp [ho]) (by wram_simp [hyD])
      (by wram_simp [hk2]) (by wram_simp [hupper]) (by wram_simp)
      (by wram_simp [htrialFit]) hSource (by wram_simp [hbest])
      (fun a ha hmeta hwindow => by
        obtain ⟨b, hb, hbscore, hbSource⟩ := hcount a ha
          (fun i hi => (hmeta i (by omega)).trans (huStatic i hi))
          (by simpa only [hmeta Reg.cursor (by decide)] using hwindow)
        exact ⟨b, hb, by simpa only [hmeta Reg.cursor (by decide)] using hbscore, hbSource⟩))
      with v ⟨hvbest, hvSource, hvr⟩
    have hvk : v.regs Reg.cursor = y.regs Reg.cursor := by regs_frame
    wram_call (exec_advance v (by regs_frame) (by simpa only [hvk] using hnewFit))
      with z ⟨hzk, hzsq, hzm, hzr⟩
    have hzk' : z.regs Reg.cursor = y.regs Reg.cursor + 1 := by simpa only [hvk] using hzk
    refine ⟨by wram_simp; omega, fun hpres => ⟨⟨fun i hi => (hpres i hi).trans (hstatic i hi),
      by regs_frame, by regs_frame, by regs_frame, by omega, by omega,
      by simpa only [hvk, hzk'] using hzsq, ?_, by simpa only [hzm] using hvSource⟩, by omega⟩⟩
    rw [hzk']
    simpa only [Data.set_regs_of_ne (by decide : Reg.cursor ≠ Reg.fourSquare),
      hzr Reg.best (by decide) (by decide), hzr Reg.bestCount (by decide) (by decide),
      hzr Reg.found (by decide) (by decide)] using hvbest
  refine WP.exists_execWithin_preserves
    (P := fun i => (131 ≤ i.val ∧ i.val ≤ 136) ∨ 143 ≤ i.val)
    (fun i hi => preserves_input counter i hi) ?_
  unfold program setup
  have hroot : 2 ≤ Nat.sqrt D := Nat.le_sqrt.2 (by simpa using hD)
  wram_exec
  wram_call (ExecWithin.loop_invariant I (fun y => Nat.sqrt D + 1 - y.regs Reg.cursor) hbody
    ⟨fun i hi => by
      repeat rw [Data.set_regs_of_ne (by intro h; subst h; exact absurd hi (by decide))],
     by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp; omega,
     by wram_simp, by wram_simp; exact bestBefore_initial D score, hx⟩)
    with y ⟨⟨hstatic, _, _, _, _, _, hsq, hbest, hSource⟩, hstop⟩
  have hDy : y.regs Reg.window = D := by regs_frame
  have hstop' : D ≤ y.regs Reg.cursor * y.regs Reg.cursor := by
    simpa only [Cond.holds_lt, hsq, hDy, not_lt] using hstop
  obtain ⟨hfound, hwindow, hvalue, hminimum⟩ := bestBefore_exit hbest hne hstop'
  refine ⟨?_, fun hpres => ⟨hfound, hwindow, hvalue,
    by simpa only [hvalue] using hminimum, hSource, fun i hi => hpres i hi⟩⟩
  wram_simp
  rw [show T + 7 * Nat.sqrt D + 18 + 2 = T + 7 * Nat.sqrt D + 20 by omega]
  stride_omega

end StepAndLoop

section ConcreteExec

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Execute the actual trial-division/minimum controller with the real modular counter.
Every original-array read, argument copy and counter instruction is charged. The common
admission and memory envelope use the largest possible prime; no intermediate state or
execution certificate is supplied. The final halt is excluded from this caller rule. -/
theorem exec {w W n D scratch a b c A : ℕ} (x : Data 160) (u v z : ℕ → ℤ)
    (hD : 16 ≤ D) (hn : x.regs Reg.side = n) (hwindow : x.regs Reg.window = D)
    (hAB : x.regs Reg.inputAB = a) (hBC : x.regs Reg.inputBC = b)
    (hAC : x.regs Reg.inputAC = c) (hs : x.regs Reg.scratch = scratch)
    (ha : a + n * n ≤ scratch) (hb : b + n * n ≤ scratch) (hc : c + n * n ≤ scratch)
    (hu : ∀ i < n * n, (u i).natAbs ≤ A)
    (hv : ∀ i < n * n, (v i).natAbs ≤ A)
    (hz : ∀ i < n * n, (z i).natAbs ≤ A)
    (hinU : ∀ i < n * n, x.mem (a + i) = encode (u i))
    (hinV : ∀ i < n * n, x.mem (b + i) = encode (v i))
    (hinZ : ∀ i < n * n, x.mem (c + i) = encode (z i))
    (hmag : GenericRAM.Signed.Fits w
      (CountPrime.magnitudeBudget (Nat.sqrt D) (Nat.clog 2 n) A : ℤ))
    (hw : Fits (w + 2)
      (CountPrime.addressBudget n (Nat.sqrt D) (Nat.clog 2 n) scratch a b c))
    (hwidth : w + 2 ≤ W)
    (hctrl : Fits W (4 * (D + 2) * (D + 2) + 4)) :
    ∃ y, ExecWithin W (program CountPrime.program) x y (timeBound n D) ∧
      y.regs Reg.found = 1 ∧
      Cslib.Algorithms.ExactTriangle.IsSelectedPrime
        (fun α β : Fin n => u (α.val * n + β.val))
        (fun α β : Fin n => v (α.val * n + β.val))
        (fun α β : Fin n => z (α.val * n + β.val)) D (y.regs Reg.best) ∧
      y.regs Reg.bestCount = Cslib.Algorithms.ExactTriangle.countZeroMod
        (fun α β : Fin n => u (α.val * n + β.val))
        (fun α β : Fin n => v (α.val * n + β.val))
        (fun α β : Fin n => z (α.val * n + β.val)) (y.regs Reg.best) ∧
      (∀ d, d < scratch ∨ CountPrime.memoryEnd n (Nat.sqrt D) (Nat.clog 2 n) scratch ≤ d →
        y.mem d = x.mem d) ∧
      ∀ i, (131 ≤ i.val ∧ i.val ≤ 136) ∨ 143 ≤ i.val → y.regs i = x.regs i := by
  let cap := Nat.sqrt D
  let k := Nat.clog 2 n
  let score := Cslib.Algorithms.ExactTriangle.countZeroMod
    (fun α β : Fin n => u (α.val * n + β.val))
    (fun α β : Fin n => v (α.val * n + β.val))
    (fun α β : Fin n => z (α.val * n + β.val))
  let Source (mem : ℕ → ℕ) : Prop :=
    (∀ i < n * n, mem (a + i) = encode (u i)) ∧
      (∀ i < n * n, mem (b + i) = encode (v i)) ∧
      (∀ i < n * n, mem (c + i) = encode (z i)) ∧
      ∀ d, d < scratch ∨ CountPrime.memoryEnd n cap k scratch ≤ d → mem d = x.mem d
  have hSource : Source x.mem := ⟨hinU, hinV, hinZ, fun _ _ => rfl⟩
  have hcount (q : Data 160) (hqSource : Source q.mem)
      (hstatic : ∀ i, 131 ≤ i.val ∧ i.val ≤ 136 → q.regs i = x.regs i)
      (hpwin : q.regs Reg.cursor ∈ sqrtPrimeWindow D) :
      ∃ r, ExecWithin W (count CountPrime.program) q r (countTimeBound n D) ∧
        r.regs Reg.countResult = score (q.regs Reg.cursor) ∧ Source r.mem := by
    obtain ⟨qU, qV, qZ, qFrame⟩ := hqSource
    have hp0 : 0 < q.regs Reg.cursor := (mem_sqrtPrimeWindow_iff_sq.1 hpwin).1.pos
    have hpc : q.regs Reg.cursor ≤ cap := Nat.le_sqrt.2 (by
      simpa only [pow_two] using (mem_sqrtPrimeWindow_iff_sq.1 hpwin).2.2.le)
    obtain ⟨r, he, hr, frame⟩ := exec_count q u v z hp0 (by regs_frame) rfl (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) ha hb hc hu hv hz qU qV qZ
      (hmag.of_natAbs_le (by simpa using CountPrime.magnitudeBudget_monotone_modulus k A hpc))
      (hw.of_le (CountPrime.addressBudget_monotone_modulus n k scratch a b c hpc))
    refine ⟨r, (he.mono_width (by decide +kernel) hwidth).mono
      (Nat.add_le_add_right (CountPrime.cost_monotone_modulus n hpc) 6), hr,
      fun i hi => (frame (a + i) (Or.inl (by omega))).trans (qU i hi),
      fun i hi => (frame (b + i) (Or.inl (by omega))).trans (qV i hi),
      fun i hi => (frame (c + i) (Or.inl (by omega))).trans (qZ i hi),
      fun d hd => (frame d (hd.imp_right
        (CountPrime.memoryEnd_monotone_modulus n k scratch hpc).trans)).trans (qFrame d hd)⟩
  obtain ⟨p, hp⟩ := Cslib.Algorithms.ExactTriangle.exists_isSelectedPrime
    (fun α β : Fin n => u (α.val * n + β.val))
    (fun α β : Fin n => v (α.val * n + β.val))
    (fun α β : Fin n => z (α.val * n + β.val)) D hD
  obtain ⟨y, he, hfound, hprime, hvalue, hmin, hSourceY, hregs⟩ :=
    exec_of_count CountPrime.program score Source x (by omega) ⟨p, hp.1⟩ hwindow
      hctrl hSource hcount
  obtain ⟨_, _, _, frame⟩ := hSourceY
  exact ⟨y, he, hfound, ⟨hprime, hmin⟩, hvalue, frame, hregs⟩

end ConcreteExec

end Cslib.Algorithms.WordRAM.ExactTriangle.PrimeSelection
