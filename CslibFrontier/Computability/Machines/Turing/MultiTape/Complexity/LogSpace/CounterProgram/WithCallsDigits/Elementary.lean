/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Elementary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Constants, negation, delay and average as digit procedures

Digit procedures (`Turing.CounterProgram.WithCalls.Digits.DigitProc`) for rational constants and
three elementary operations on signed-digit streams, each given as a body that takes the place
register and the numbers of the operand procedures:

* the constant `p / q` for `p ≤ q`, whose digits are those of the long division, with no call;
* the negation `-x`, by one call at the same place;
* the delay by `s` places, the stream `2 ^ (-s) x`, by one call at the place `t - s`;
* the average `(x + y) / 2`, whose digits are the difference digits of
  `Cslib.SignedDigitStream.pairAvgApprox`. The residue modulo `16` of `pairAvgApprox x y t`
  depends only on the digits of `x` and `y` at the places `t - 4, …, t + 4`, and that at `t - 1` on
  those at `t - 5, …, t + 3` (`Cslib.SignedDigitStream.intPrefix_emod_eq_windowPrefix_emod`). So
  one scan over the places `t - 5, …, t + 4` keeps the window sums modulo `1024` at the last two
  places and decodes the digit from them (`Turing.CounterProgram.WithCalls.Digits.code_diffDigit`).

Each procedure keeps a constant number of registers of constant size while it calls its operands,
apart from the count of the remaining places of a scan. Their budgets are `D * t + b'` when the
operands have the budgets `D * t + b`: the average asks its operands at the lookahead `4` and
raises the constant by `5 D + 55`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.constBody`,
  `Turing.CounterProgram.WithCalls.Digits.negBody`,
  `Turing.CounterProgram.WithCalls.Digits.delayBody`,
  `Turing.CounterProgram.WithCalls.Digits.avgBody`: the bodies.
* `Turing.CounterProgram.WithCalls.Digits.delayDigit`: the digits of a delayed stream.
* `Turing.CounterProgram.WithCalls.Digits.divLoop`: the loop of the long division, with the
  denominator given by an expression.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.constBody_digitProc`,
  `Turing.CounterProgram.WithCalls.Digits.negBody_digitProc`,
  `Turing.CounterProgram.WithCalls.Digits.delayBody_digitProc`,
  `Turing.CounterProgram.WithCalls.Digits.avgBody_digitProc`: they answer the digits of a
  constant, the negation, the delay and the average.
* `Turing.CounterProgram.WithCalls.Digits.streamVal_delayDigit`: the value of a delayed stream.
* `Turing.CounterProgram.WithCalls.Digits.divLoop_runs`: the long-division loop runs `k` steps.
* `Turing.CounterProgram.WithCalls.Digits.divStep_iterate`: the remainder after `k` steps.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### Rational constants -/

theorem ratApprox_natCast_div (p q t : ℕ) :
    ratApprox ((p : ℚ) / q) t = ((2 ^ t * p / q : ℕ) : ℤ) := by
  have h : (2 : ℚ) ^ t * (p / q) = ((2 ^ t * p : ℕ) : ℚ) / (q : ℚ) := by push_cast; ring
  rw [ratApprox, h, Rat.floor_natCast_div_natCast]
  norm_cast

/-- The digits of the constant `p / q`: the binary digits of the long division. -/
theorem ratStream_natCast_div (p q t : ℕ) :
    ratStream ((p : ℚ) / q) t = if t = 0 then Nat.cast (R := ℤ) (p / q)
      else Nat.cast (R := ℤ) (2 * (2 ^ (t - 1) * p % q) / q) := by
  rcases t with _ | t
  · simp [ratStream, diffDigit, ratApprox_natCast_div]
  · simp only [ratStream, diffDigit, ratApprox_natCast_div, Nat.add_sub_cancel,
      Nat.add_one_ne_zero, ↓reduceIte]
    have h := Nat.div_add_mod (2 ^ t * p) q
    have h₂ : 2 ^ (t + 1) * p = 2 * (2 ^ t * p) := by ring
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    rw [h₂]
    have : 2 * (2 ^ t * p) / q = 2 * (2 ^ t * p / q) + 2 * (2 ^ t * p % q) / q := by
      conv_lhs => rw [← h]
      rw [mul_add, ← mul_assoc, mul_comm 2 q, mul_assoc, Nat.mul_add_div hq]
    rw [this]
    push_cast
    ring

/-- One step of the long division: double the remainder modulo `q`. -/
def divStep (q m : ℕ) : ℕ := 2 * m % q

/-- The long division keeps the remainder of `2 ^ k * p` after `k` steps. -/
theorem divStep_iterate (p q k : ℕ) : (divStep q)^[k] (p % q) = 2 ^ k * p % q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, divStep, pow_succ, Nat.mul_mod, Nat.mod_mod,
      ← Nat.mul_mod]
    ring_nf

/-- The loop of the long division: with the count `k` in register `0` and the remainder `m` in
register `1`, double the remainder modulo the value of `qE` for `k` times. -/
@[expose] def divLoop (qE : Expr) : Stmt :=
  .loop (.const 0) (.reg 0) (.seq (.assign 1 (.mod (.mul (.const 2) (.reg 1)) qE))
    (.assign 0 (.sub (.reg 0) (.const 1))))

/-- The loop of the long division by `q` runs `k` steps on the frame `k :: m :: sfx` if the
frames with a count up to `J` and a remainder below `q` fit, and `qE` evaluates to `q` on those
with a positive count, where the loop doubles the remainder. -/
theorem divLoop_runs {qE : Expr} {q J n : ℕ} {g sfx : List ℕ}
    (hqE : ∀ k, 0 < k → k ≤ J → ∀ m < q, qE.eval (k :: m :: sfx) = q)
    (hF : ∀ k ≤ J, ∀ m < q, Fits W G (g, k :: m :: sfx)) :
    ∀ k ≤ J, ∀ m < q, P.Runs w W G (divLoop qE) (g, k :: m :: sfx) n
      (g, 0 :: (divStep q)^[k] m :: sfx) := by
  intro k
  induction k with
  | zero => intro _ m hm; exact .loop_ge (hF 0 (Nat.zero_le _) m hm) (by simp [Expr.eval])
  | succ k ih =>
    intro hk m hm
    rw [Function.iterate_succ_apply]
    have hq' := hqE (k + 1) k.succ_pos hk m hm
    have hq : 0 < q := by omega
    refine .loop_lt (by simp [Expr.eval]) (.seq (.assign (hF _ hk _ hm) ?_) (.assign ?_ ?_))
      (runs_of_start_eq (ih (by omega) _ (Nat.mod_lt _ hq)) ?_)
    all_goals simp only [write, List.headD, List.tail_cons, Expr.eval, List.getD_cons_zero,
      List.getD_cons_succ, hq', divStep, Nat.add_sub_cancel]
    all_goals first
      | exact hF _ hk _ (Nat.mod_lt _ hq)
      | exact hF _ (by omega) _ (Nat.mod_lt _ hq)

/-- The constant `p / q`: at the place `t ≥ 1`, double the remainder `p % q` modulo `q` for
`t - 1` times and answer the next binary digit. It calls no procedure. -/
@[expose] def constBody (pl p q : ℕ) : Stmt :=
  .seq (.load 0 pl) <| .seq (.assign 1 (.const (p % q))) <|
  .ite (.reg 0) (.const 1) (.assign 0 (.const (p / q + 6))) <|
  .seq (.assign 0 (.sub (.reg 0) (.const 1))) <|
  .seq (divLoop (.const q))
  (.assign 0 (.add (.div (.mul (.const 2) (.reg 1)) (.const q)) (.const 6)))

/-- **The constant** `p / q`, for `p ≤ q`, answers the digits of
`Cslib.SignedDigitStream.ratStream (p / q)` within any budget. -/
theorem constBody_digitProc {c pl p q J D b M : ℕ} {Ok : List ℕ → Prop}
    (hc : P.body c = constBody pl p q) (hq : 0 < q) (hpq : p ≤ q) (hqJ : q ≤ J + 1023)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G) (hM : J + 1024 ≤ 2 ^ M)
    (hW : 12 * (2 * M + 1) ≤ W) :
    DigitProc P w W G pl c Ok (fun _ => ratStream ((p : ℚ) / q)) J D b := by
  intro g hg t ht _ rfl
  rw [hc]
  have hR : Room W G pl J g := room_of_le hW hM (hG g hg)
  have h₂ : ∀ a ≤ J + 1023, ∀ m ≤ J + 1023, Fits W G (write g pl t, [a, m]) :=
    fun a ha m hm => hR t ht _ (by simp) (by bound_entries)
  have hpq' : p / q ≤ 1 := (Nat.div_le_div_right hpq).trans (Nat.div_self hq).le
  have hmq : ∀ m, m % q ≤ J + 1023 := fun m => (Nat.mod_lt m hq).le.trans (by omega)
  have hd2 : ∀ m, 2 * (m % q) / q ≤ 1 := fun m =>
    Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hq).2 (by have := Nat.mod_lt m hq; omega))
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · refine ⟨_, .seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.ite_lt ?_ (.assign ?_ ?_))), rfl, ?_⟩
    all_goals try simp only [write, List.headD, List.tail_nil, List.tail_cons, getD_write_self,
      Expr.eval, List.getD_cons_zero]
    all_goals first
      | omega
      | exact hR 0 ht [] (by simp) (by simp)
      | exact hR 0 ht [0] (by simp) (by simp)
      | exact h₂ _ (by omega) _ (hmq _)
      | (rw [ratStream_natCast_div]
         simp only [code, ↓reduceIte]
         have : (Nat.cast (R := ℤ) (p / q)) ≤ 1 := by exact_mod_cast hpq'
         have := Int.natCast_nonneg (p / q)
         omega)
  · have hl := divLoop_runs (P := P) (w := w) (qE := .const q) (sfx := []) (n := D * t + b)
      (fun _ _ _ _ _ => rfl) (fun k hk m hm => h₂ k (by omega) m (by omega)) (t - 1) (by omega)
      (p % q) (Nat.mod_lt _ hq)
    rw [divStep_iterate] at hl
    refine ⟨_, .seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.ite_ge ?_ (.seq (.assign ?_ ?_)
      (.seq (runs_of_start_eq hl ?_) (.assign ?_ ?_))))), rfl, ?_⟩
    all_goals try simp only [write, List.headD, List.tail_nil, List.tail_cons, getD_write_self,
      Expr.eval, List.getD_cons_zero, List.getD_cons_succ]
    all_goals first
      | omega
      | exact hR t ht [] (by simp) (by simp)
      | exact hR t ht [t] (by simp) (by simp; omega)
      | exact h₂ _ (by omega) _ (hmq _)
      | exact h₂ _ (by have := hd2 (2 ^ (t - 1) * p); omega) _ (hmq _)
      | (rw [ratStream_natCast_div]
         simp only [code, Nat.pos_iff_ne_zero.1 ht0, ↓reduceIte]
         have : (Nat.cast (R := ℤ) (2 * (2 ^ (t - 1) * p % q) / q)) ≤ 1 := by
           exact_mod_cast hd2 _
         have := Int.natCast_nonneg (2 * (2 ^ (t - 1) * p % q) / q)
         omega)

/-! ### Negation -/

/-- The negation: ask the digit of `d` at the same place and negate its code. -/
@[expose] def negBody (d : ℕ) : Stmt :=
  .seq (.call 0 d []) (.assign 0 (.sub (.const 12) (.reg 0)))

/-- **The negation** answers the digits `-x`, with one more unit of budget. -/
theorem negBody_digitProc {p pl d J D b : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (hp : P.body p = negBody d) (hd : DigitProc P w W G pl d Ok x J D b)
    (hx : ∀ g, Ok g → IsSignedStream (x g)) (hW : 9 ≤ W) :
    DigitProc P w W G pl p Ok (fun g j => -x g j) J D (b + 1) := by
  intro g hg t ht _ rfl
  rw [hp]
  have hG := hd.width_write_le hg ht
  have hc := code_le (hx g hg t)
  have hw : width [code (x g t)] ≤ W := by
    have := length_encNat_le_of_lt_two_pow (p := 4) (a := code (x g t)) (by omega)
    simp only [width_cons, width_nil]
    omega
  have hcall := hd.runs_call (i := 0) (r := []) (n := D * t + (b + 1)) hg ht
    (by simp) (by simpa [write] using hw) (by simp; omega)
  simp only [write, List.tail_nil] at hcall
  refine ⟨_, .seq hcall (.assign ⟨hG, hw⟩ ?_), rfl, ?_⟩
  · refine ⟨hG, (Small.width_le (c := 1) (s := 4) ⟨by simp [write], ?_⟩).trans
      (by omega)⟩
    simp only [write, Expr.eval, List.tail_cons, List.getD_cons_zero]
    bound_entries
  · have h₁ := code_cast (hx g hg t)
    have h₂ := code_cast (hx g hg t).neg
    change 12 - code (x g t) = code (-x g t)
    omega

/-! ### Delay -/

/-- The digits of the stream `x` delayed by `s` places: `0` at the places below `s`. -/
@[expose] def delayDigit (s : ℕ) (x : ℕ → ℤ) (t : ℕ) : ℤ := if t < s then 0 else x (t - s)

theorem delayDigit_isSignedStream {s : ℕ} {x : ℕ → ℤ} (hx : IsSignedStream x) :
    IsSignedStream (delayDigit s x) := fun t => by
  unfold delayDigit
  split_ifs
  · exact isSignedDigit_zero
  · exact hx _

/-- Delaying a stream by `s` places divides its value by `2 ^ s`. -/
theorem streamVal_delayDigit (s : ℕ) {x : ℕ → ℤ} (hx : IsSignedStream x) :
    streamVal (delayDigit s x) = streamVal x / 2 ^ s := by
  have hs := (delayDigit_isSignedStream (s := s) hx).summable.sum_add_tsum_nat_add s
  have hzero : ∑ j ∈ Finset.range s, (delayDigit s x j : ℝ) / (2 : ℝ) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [delayDigit, Finset.mem_range.1 hj]
  unfold streamVal
  rw [← hs, hzero, zero_add, ← tsum_div_const]
  refine tsum_congr fun j => ?_
  simp only [delayDigit, show ¬ j + s < s by omega, ↓reduceIte, Nat.add_sub_cancel, pow_add]
  rw [div_div]

/-- The delay by `s` places: answer `0` below the place `s`; otherwise move the place register down
by `s`, ask the digit of `d` and move it back. -/
@[expose] def delayBody (pl d s : ℕ) : Stmt :=
  .seq (.load 0 pl) <| .ite (.reg 0) (.const s) (.assign 0 (.const 6)) <|
    .seq (.store pl (.sub (.reg 0) (.const s))) <| .seq (.assign 0 (.const 0)) <|
    .seq (.call 0 d []) <| .seq (.load 1 pl) <|
    .seq (.store pl (.add (.reg 1) (.const s))) (.assign 1 (.const 0))

/-- **The delay** answers the digits of `x` delayed by `s` places, with two more units of
budget. -/
theorem delayBody_digitProc {p pl d s J D b M : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (hp : P.body p = delayBody pl d s) (hd : DigitProc P w W G pl d Ok x J D b)
    (hx : ∀ g, Ok g → IsSignedStream (x g)) (hM : J + 1024 ≤ 2 ^ M) (hW : 12 * (2 * M + 1) ≤ W) :
    DigitProc P w W G pl p Ok (fun g => delayDigit s (x g)) J D (b + 2) := by
  intro g hg t ht _ rfl
  rw [hp]
  have hR : Room W G pl J g := room_of_le hW hM fun j hj => hd.width_write_le hg hj
  have h₀ : ∀ j ≤ J, Fits W G (write g pl j, []) := fun j hj => hR j hj _ (by simp) (by simp)
  have h₁ : ∀ j ≤ J, ∀ a ≤ J + 1023, Fits W G (write g pl j, [a]) := fun j hj a ha =>
    hR j hj _ (by simp) (by bound_entries)
  have h₂ : ∀ j ≤ J, ∀ a ≤ J + 1023, ∀ c ≤ J + 1023, Fits W G (write g pl j, [a, c]) :=
    fun j hj a ha c hc => hR j hj _ (by simp) (by bound_entries)
  by_cases hts : t < s
  · refine ⟨_, .seq (.load ?_ ?_) (.ite_lt ?_ (.assign ?_ ?_)), rfl, ?_⟩
    all_goals try simp only [write, List.tail_nil, getD_write_self, Expr.eval,
      List.getD_cons_zero, delayDigit, hts, ↓reduceIte]
    all_goals first
      | rfl
      | exact h₀ _ ht
      | exact h₁ _ ht _ (by omega)
  · have hc := code_le (hx g hg (t - s))
    have hcall := hd.runs_call (i := 0) (r := [0]) hg (j := t - s) (n := D * t + (b + 2))
      (by omega) (h₁ _ (by omega) _ (by omega)).2 (h₁ _ (by omega) _ (by omega)).2
      (by
        have : D * (t - s) ≤ D * t := Nat.mul_le_mul_left _ (by omega)
        simp; omega)
    refine ⟨_, .seq (.load ?_ ?_) (.ite_ge ?_ (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_)
      (.seq (runs_of_start_eq hcall ?_) (.seq (.load ?_ ?_) (.seq (.store ?_ ?_)
        (.assign ?_ ?_))))))), ?_, ?_⟩
    all_goals try simp only [write, List.headD, List.tail_nil, List.tail_cons, getD_write_self,
      Expr.eval, List.getD_cons_zero, List.getD_cons_succ, write_write, delayDigit, hts,
      ↓reduceIte, Nat.sub_add_cancel (not_lt.1 hts)]
    all_goals first
      | omega
      | exact h₀ _ (by omega)
      | exact h₁ _ (by omega) _ (by omega)
      | exact h₂ _ (by omega) _ (by omega) _ (by omega)

/-! ### Average -/

/-- The step of the average: keep the last window sum in local register `5` and update the window
sum modulo `1024` in local register `4` by the two digits. -/
@[expose] def avgStep : Stmt :=
  .seq (.assign 5 (.reg 4)) (.assign 4 (.mod (.add (.add (.add (.mul (.const 2) (.reg 4))
    (.reg 1)) (.reg 2)) (.const 1012)) (.const 1024)))

/-- The state update of `avgStep`. -/
private def avgF (_ c₁ c₂ : ℕ) (st : List ℕ) : List ℕ :=
  [(2 * st.getD 0 0 + c₁ + c₂ + 1012) % 1024, st.getD 0 0]

/-- The output of the average: decode the digit from the window sums. -/
@[expose] def avgOut : Stmt :=
  .seq (.assign 1 (.div (.mod (.reg 4) (.const 512)) (.const 32))) <|
  .seq (.assign 2 (.div (.mod (.reg 5) (.const 512)) (.const 32))) (.assign 0 decodeExpr)

/-- The average: scan the places `t - 5, …, t + 4` and decode the digit from the window sums at
`t + 4` and `t + 3`. -/
@[expose] def avgBody (pl d₁ d₂ : ℕ) : Stmt :=
  .seq (scanInit pl 1 5 5) <| .seq (scanLoop pl d₁ d₂ avgStep) <| .seq (scanExit pl 5) avgOut

/-- The window sum of two streams modulo `1024`. -/
private def avgAcc (x y : ℕ → ℤ) (lo n : ℕ) : ℕ :=
  ((windowVal x lo n + windowVal y lo n) % 1024).toNat

private theorem avgAcc_lt (x y : ℕ → ℤ) (lo n : ℕ) : avgAcc x y lo n < 1024 := by
  unfold avgAcc
  omega

private theorem scanFold_avgF {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (lo : ℕ) :
    ∀ n, scanFold avgF (fun i => code (x i)) (fun i => code (y i)) lo n [0, 0] =
      [avgAcc x y lo n, avgAcc x y lo (n - 1)]
  | 0 => by simp [scanFold, avgAcc, windowVal]
  | n + 1 => by
    rw [scanFold_succ', scanFold_avgF hx hy lo n, Nat.add_sub_cancel]
    simp only [avgF, List.getD_cons_zero, List.cons.injEq, and_true]
    have h₁ := code_cast (hx (lo + n))
    have h₂ := code_cast (hy (lo + n))
    unfold avgAcc
    rw [windowVal, windowVal]
    omega

/-- The residue modulo `16` of the average approximation from a window sum. -/
private theorem pairAvgApprox_emod {x y : ℕ → ℤ} {K lo n : ℕ} (hK : lo + n = K + 5)
    (hn : lo = 0 ∨ 9 ≤ n) : (pairAvgApprox x y K % 16).toNat = avgAcc x y lo n % 512 / 32 := by
  have hx := intPrefix_emod_eq_windowVal_emod x (m := 9) (K := K + 4) (by omega) hn
  have hy := intPrefix_emod_eq_windowVal_emod y (m := 9) (K := K + 4) (by omega) hn
  simp only [pairAvgApprox, avgAcc]
  norm_num at hx hy
  omega

/-- **The average** answers the digits of `(x + y) / 2`, the difference digits of
`Cslib.SignedDigitStream.pairAvgApprox`, at the places up to `J' ≤ J - 5`, if the operands answer
normalized streams at the places up to `J`. It asks the operands at the lookahead `4` and keeps
a state of constant width, so its budget is `D * t + (b + 5 D + 55)`. -/
theorem avgBody_digitProc {p pl d₁ d₂ J J' D b M : ℕ} {Ok : List ℕ → Prop} {x y : List ℕ → ℕ → ℤ}
    (hp : P.body p = avgBody pl d₁ d₂) (hd₁ : DigitProc P w W G pl d₁ Ok x J D b)
    (hd₂ : DigitProc P w W G pl d₂ Ok y J D b) (hx : ∀ g, Ok g → IsSignedStream (x g))
    (hy : ∀ g, Ok g → IsSignedStream (y g)) (hvx : ∀ g, Ok g → |streamVal (x g)| ≤ 1)
    (hvy : ∀ g, Ok g → |streamVal (y g)| ≤ 1) (hD : 2 ≤ D) (hM : J + 1024 ≤ 2 ^ M)
    (hW : 12 * (2 * M + 1) ≤ W) (hJ : J' + 5 ≤ J) :
    DigitProc P w W G pl p Ok (fun g => diffDigit (pairAvgApprox (x g) (y g))) J' D
      (b + 5 * D + 55) := by
  intro g hg t ht _ rfl
  rw [hp]
  have hR : Room W G pl J g := room_of_le hW hM fun j hj => hd₁.width_write_le hg hj
  have hscan := scanLoop_runs (Inv := fun st => ∃ a c, st = [a, c] ∧ a < 1024 ∧ c < 1024)
    (Ws := 42) (f := avgF) (step := avgStep) hd₁ hd₂ hD hg (hx g hg) (hy g hg)
    (fun a c₁ c₂ r st hst ha hc₁ hc₂ hr => by
      obtain ⟨a', c', rfl, ha', hc'⟩ := hst
      exact (hR 0 (by omega) _ (by simp) (by simp; omega)).2)
    (fun st hst => by
      obtain ⟨a', c', rfl, ha', hc'⟩ := hst
      exact (Small.width_le (c := 2) (s := 10) ⟨by simp, by simp; omega⟩).trans (by omega))
    (fun _ c₁ c₂ st _ _ hst => by
      obtain ⟨a', c', rfl, ha', hc'⟩ := hst
      exact ⟨_, _, rfl, Nat.mod_lt _ (by omega), ha'⟩)
    (fun i c₁ c₂ r st N hi hst hc₁ hc₂ hr => by
      obtain ⟨a', c', rfl, ha', hc'⟩ := hst
      have hf : ∀ v ≤ 1023, Fits W G (write g pl i, 0 :: c₁ :: c₂ :: r :: v :: [c']) :=
        fun v hv => hR i hi.le _ (by simp) (by bound_entries)
      have hf' : ∀ v ≤ 1023, Fits W G (write g pl i, 0 :: c₁ :: c₂ :: r :: v :: [a']) :=
        fun v hv => hR i hi.le _ (by simp) (by bound_entries)
      exact runs_of_end_eq (.seq (.assign (hf a' (by omega)) (hf' a' (by omega)))
        (.assign (hf' a' (by omega)) (hf' ((2 * a' + c₁ + c₂ + 1012) % 1024) (by omega))))
        rfl)
    (n := t + 5 - (t - 5)) (N := D * t + (b + 5 * D + 55)) (j := t - 5) (st := [0, 0])
    (by omega) ⟨0, 0, rfl, by omega, by omega⟩ (by
      have : D * (t - 5 + (t + 5 - (t - 5))) = D * t + 5 * D := by
        rw [show t - 5 + (t + 5 - (t - 5)) = t + 5 by omega]; ring
      omega)
  rw [scanFold_avgF (hx g hg) (hy g hg),
    show t - 5 + (t + 5 - (t - 5)) = t + 5 by omega] at hscan
  have hA := avgAcc_lt (x g) (y g) (t - 5) (t + 5 - (t - 5))
  have hA' := avgAcc_lt (x g) (y g) (t - 5) (t + 5 - (t - 5) - 1)
  have hexit := scanExit_runs (P := P) (w := w) (n := D * t + (b + 5 * D + 55)) hR
    (t := t) (ahead := 5) (by omega)
    (st := [avgAcc (x g) (y g) (t - 5) (t + 5 - (t - 5)),
      avgAcc (x g) (y g) (t - 5) (t + 5 - (t - 5) - 1)]) (by simp)
    (by bound_entries)
  have hdec := decodeCode_lt (avgAcc (x g) (y g) (t - 5) (t + 5 - (t - 5)) % 512 / 32)
    (avgAcc (x g) (y g) (t - 5) (t + 5 - (t - 5) - 1) % 512 / 32) t
  refine ⟨_, .seq (scanInit_runs hR (by omega) (by omega)) (.seq hscan (.seq hexit
    (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.assign ?_ ?_))))), rfl, ?_⟩
  all_goals try simp only [write, List.headD, List.tail_cons, Expr.eval, List.getD_cons_zero,
    List.getD_cons_succ, eval_decodeExpr]
  all_goals try exact hR t (by omega) _ (by simp) (by bound_entries)
  have hz : |(streamVal (x g) + streamVal (y g)) / 2| ≤ 1 := by
    rw [abs_div, abs_two]
    linarith [abs_add_le (streamVal (x g)) (streamVal (y g)), hvx g hg, hvy g hg]
  have happ := pairAvgApprox_isScaledApprox (hx g hg) (hy g hg)
  rw [code_diffDigit (diffDigit_isSignedStream hz happ t)]
  refine decodeCode_congr (pairAvgApprox_emod (K := t) (lo := t - 5) (n := t + 5 - (t - 5))
    (by omega) (by omega)).symm fun ht0 => ?_
  exact (pairAvgApprox_emod (K := t - 1) (lo := t - 5) (n := t + 5 - (t - 5) - 1) (by omega)
    (by omega)).symm

/-- A program with the average of the constants `1 / 2` and `1 / 4`, to check that the
hypotheses of `avgBody_digitProc` can be met. -/
private def demo : WithCalls where
  procs := [constBody 0 1 2, constBody 0 1 4, avgBody 0 0 1]

private example (w : List Bool) :
    DigitProc demo w 276 100 0 2 (· = []) (fun _ => diffDigit (pairAvgApprox
      (ratStream ((1 : ℕ) / (2 : ℕ))) (ratStream ((1 : ℕ) / (4 : ℕ))))) 15 3 70 := by
  have hG : ∀ g : List ℕ, g = [] → ∀ j ≤ 20, width (write g 0 j) ≤ 100 := by
    rintro _ rfl j hj
    have := length_encNat_le_of_lt_two_pow (p := 5) (a := j) (by omega)
    simp only [encNat_apply] at this
    simp [write]
    omega
  have hval : ∀ (p q : ℕ), p ≤ q → 0 < q → |streamVal (ratStream ((p : ℚ) / q))| ≤ 1 :=
    fun _ _ hpq _ => abs_streamVal_ratStream_le (abs_natCast_div_le_one hpq)
  have hs : ∀ (p q : ℕ), p ≤ q → 0 < q → IsSignedStream (ratStream ((p : ℚ) / q)) :=
    fun _ _ hpq _ => ratStream_isSignedStream (abs_natCast_div_le_one hpq)
  exact avgBody_digitProc (M := 11) (J := 20) (b := 0) rfl
    (constBody_digitProc (c := 0) (M := 11) rfl (by norm_num) (by norm_num) (by norm_num) hG
      (by norm_num) (by norm_num))
    (constBody_digitProc (c := 1) (M := 11) rfl (by norm_num) (by norm_num) (by norm_num) hG
      (by norm_num) (by norm_num))
    (fun _ _ => hs 1 2 (by norm_num) (by norm_num)) (fun _ _ => hs 1 4 (by norm_num) (by norm_num))
    (fun _ _ => hval 1 2 (by norm_num) (by norm_num))
    (fun _ _ => hval 1 4 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Turing.CounterProgram.WithCalls.Digits
