/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.ProductBand
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Reciprocal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

/-!
# The early word of the reciprocal as digit procedures

The reciprocal `Cslib.SignedDigitStream.recip64Approx` at the clock `t` truncates its operand `x`
after the early word, the places up to `K = Cslib.SignedDigitStream.recipCutoff t = t / 2 + 7`,
and combines three streams that depend on `t`: the rational constants
`ratStream (recipAlpha x t)` and `ratStream (recipBeta x t)`, whose values are
`1 / (64 x₀)` and `-1 / (64 x₀ ^ 2)` for the early prefix `x₀ = intPrefix x K / 2 ^ K`, and the
suffix `suffixStream x K`. Here they are digit procedures of counter programs with calls
(`Turing.CounterProgram.WithCalls.Digits.DigitProc`) that read the clock `t` from a global
register `ck`, so that a caller fixes the clock by a store before it asks their digits.

* The suffix (`Turing.CounterProgram.WithCalls.Digits.sufBody`) answers `0` at the places up to
  `K` and asks the operand at the same place after them.
* The early coefficients (`Turing.CounterProgram.WithCalls.Digits.earlyBody`) scan the places
  `0, …, K` of the operand for the Horner value of the codes `d + 6` of its digits `d`, from which
  the early prefix `I = intPrefix x K` follows by subtracting `6 (2 ^ (K + 1) - 1)`.
  The digit at the place `j` is decoded from the residues modulo `16` of the quotients
  `⌊2 ^ (j + K - 6) / I⌋` and `⌊-2 ^ (j + 2 K - 6) / I ^ 2⌋` at the places `j` and `j - 1`
  (`Turing.CounterProgram.WithCalls.Digits.ratApprox_earlyCoeff_emod`).

The early coefficients cost the same at every place: their frames keep the early prefix, of about
`K` bits, while they ask the operand at the places up to `K`. Their budget at the place `j` is
`D * j + (b + (D + 4) K + D + 64)`, where `D * j + b` is the budget of the operand. A caller at
the clock `t` pays the term `(D + 4) K` out of its own place: this is the early-word payment
`Cslib.SignedDigitStream.recipCutoff_clock_payment` of the source.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.earlyCoeff`: `recipAlpha` or `recipBeta`.
* `Turing.CounterProgram.WithCalls.Digits.sufBody`,
  `Turing.CounterProgram.WithCalls.Digits.earlyBody`: the bodies.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.sufBody_digitProc`: the suffix after the early word.
* `Turing.CounterProgram.WithCalls.Digits.earlyBody_digitProc`: the early coefficients.
* `Turing.CounterProgram.WithCalls.Digits.ratApprox_earlyCoeff_emod`: the early coefficients as
  quotients.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### The early prefix from the codes of its digits -/

/-- The Horner value `∑_{i < n} code (x i) * 2 ^ (n - 1 - i)` of the codes of the first `n`
digits. -/
private def codeHorner (x : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * codeHorner x n + code (x n)

private theorem codeHorner_cast {x : ℕ → ℤ} (hx : IsSignedStream x) (n : ℕ) :
    (codeHorner x n : ℤ) = windowVal x 0 n + 6 * (2 ^ n - 1) := by
  induction n with
  | zero => simp [codeHorner, windowVal]
  | succ n ih =>
    rw [codeHorner, windowVal, Nat.cast_add, Nat.cast_mul, ih, code_cast (hx n), pow_succ]
    simp only [Nat.cast_ofNat, zero_add]
    ring

private theorem codeHorner_add_le {x : ℕ → ℤ} (hx : IsSignedStream x) (n : ℕ) :
    codeHorner x n + 12 ≤ 12 * 2 ^ n := by
  induction n with
  | zero => simp [codeHorner]
  | succ n ih =>
    have := code_le (hx n)
    rw [codeHorner, pow_succ]
    omega

/-- The early prefix `intPrefix x K` from the Horner value of the codes. -/
private theorem intPrefix_eq_codeHorner {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    intPrefix x K = (codeHorner x (K + 1) : ℤ) + 6 - 6 * 2 ^ (K + 1) := by
  rw [codeHorner_cast hx, intPrefix_eq_windowVal]
  ring

/-! ### The early coefficients as quotients -/

/-- The two early coefficients of the reciprocal: `recipBeta` if `sq`, `recipAlpha` if not. -/
@[expose] def earlyCoeff (sq : Bool) (x : ℕ → ℤ) (t : ℕ) : ℚ :=
  if sq then recipBeta x t else recipAlpha x t

/-- The residue modulo `16` of `⌊a / q⌋` (if not `sq`) or `⌊-a / q⌋` (if `sq`). -/
@[expose] def coeffRes (sq : Bool) (q a : ℕ) : ℕ :=
  if sq then (16 - (a + q - 1) / q % 16) % 16 else a / q % 16

/-- The expression of `coeffRes` on the numerator `a` and the divisor `q`. -/
@[expose] def coeffExpr (sq : Bool) (a q : Expr) : Expr :=
  if sq then .mod (.sub (.const 16) (.mod (.div (.sub (.add a q) (.const 1)) q) (.const 16)))
    (.const 16)
  else .mod (.div a q) (.const 16)

@[simp] theorem eval_coeffExpr (sq : Bool) (a q : Expr) (r : List ℕ) :
    (coeffExpr sq a q).eval r = coeffRes sq (q.eval r) (a.eval r) := by
  cases sq <;> rfl

private theorem coeffRes_lt (sq : Bool) (q a : ℕ) : coeffRes sq q a < 16 := by
  unfold coeffRes
  split <;> omega

/-- The power of the early coefficient: `1` for `recipAlpha`, `2` for `recipBeta`. -/
@[expose] def coeffPow (sq : Bool) : ℕ := if sq then 2 else 1

private theorem floor_neg_natCast_div {a q : ℕ} (hq : 0 < q) :
    ⌊-((a : ℚ) / q)⌋ = -(((a + q - 1) / q : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have h₁ := Nat.div_add_mod (a + q - 1) q
  have h₂ := Nat.mod_lt (a + q - 1) hq
  set c := (a + q - 1) / q
  have hc₁ : a ≤ q * c := by omega
  have hc₂ : q * c < a + q := by omega
  have hc₁' : (a : ℚ) ≤ q * c := by exact_mod_cast hc₁
  have hc₂' : (q : ℚ) * c < a + q := by exact_mod_cast hc₂
  push_cast
  constructor
  · rw [neg_le_neg_iff, div_le_iff₀ hq']
    linarith
  · have : (c : ℚ) - 1 < a / q := by rw [lt_div_iff₀ hq']; linarith
    linarith

/-- **The early coefficients as quotients**: with the early prefix `I = intPrefix x K` positive,
`K = recipCutoff t`, the scaled approximation of the early coefficient at the place `j` is
`⌊± 2 ^ (j + p K - 6) / I ^ p⌋`, with `p = coeffPow sq`, and its residue modulo `16` is
`coeffRes`. -/
theorem ratApprox_earlyCoeff_emod (sq : Bool) (x : ℕ → ℤ) (t j : ℕ)
    (hI : 0 < intPrefix x (recipCutoff t)) :
    (ratApprox (earlyCoeff sq x t) j % 16).toNat =
      coeffRes sq ((intPrefix x (recipCutoff t)).toNat ^ coeffPow sq)
        (2 ^ (j + coeffPow sq * recipCutoff t - 6)) := by
  set K := recipCutoff t with hK
  have hK7 : 7 ≤ K := by rw [hK, recipCutoff]; omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, intPrefix x K = n := ⟨_, (Int.toNat_of_nonneg hI.le).symm⟩
  rw [hn] at hI ⊢
  rw [Int.toNat_natCast]
  have hn0 : (0 : ℚ) < n := by exact_mod_cast hI
  have hx₀ : recipPrefixRat x t = (n : ℚ) / 2 ^ K := by
    rw [recipPrefixRat, ← hK, hn]; push_cast; rfl
  have h64 : (2 : ℚ) ^ K = 64 * 2 ^ (K - 6) := by
    rw [show (64 : ℚ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  cases sq with
  | false =>
    have he : (2 : ℚ) ^ j * recipAlpha x t = ((2 ^ (j + K - 6) : ℕ) : ℚ) / (n : ℚ) := by
      rw [recipAlpha, hx₀, h64, show j + K - 6 = j + (K - 6) by omega]
      push_cast
      field_simp
      ring
    simp only [earlyCoeff, coeffPow, coeffRes, Bool.false_eq_true, ↓reduceIte, one_mul, pow_one]
    rw [ratApprox, he, Rat.floor_natCast_div_natCast]
    omega
  | true =>
    have he : (2 : ℚ) ^ j * recipBeta x t =
        -(((2 ^ (j + 2 * K - 6) : ℕ) : ℚ) / ((n ^ 2 : ℕ) : ℚ)) := by
      rw [recipBeta, hx₀, show j + 2 * K - 6 = j + (K - 6) + (K - 6) + 6 by omega]
      push_cast
      rw [h64, pow_add, pow_add, pow_add]
      field_simp
      ring
    simp only [earlyCoeff, coeffPow, coeffRes, ↓reduceIte]
    rw [ratApprox, he, floor_neg_natCast_div (pow_pos (by exact_mod_cast hI) 2)]
    omega

private theorem intPrefix_recipCutoff_pos {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hxv : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) : 0 < intPrefix x (recipCutoff t) := by
  have h := (recipPrefixRat_mem_Icc hx hxv t).1
  rw [recipPrefixRat_cast, streamPrefix_eq_intPrefix_div] at h
  have h' : (0 : ℝ) < intPrefix x (recipCutoff t) := by
    have hp : (0 : ℝ) < 2 ^ recipCutoff t := by positivity
    by_contra hc
    have : (intPrefix x (recipCutoff t) : ℝ) / 2 ^ recipCutoff t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hp.le
    linarith
  exact_mod_cast h'

private theorem abs_earlyCoeff_le_one (sq : Bool) {x : ℕ → ℤ} (hx : IsSignedStream x)
    (hxv : streamVal x ∈ Set.Icc (1 / 4 : ℝ) 1) (t : ℕ) : |earlyCoeff sq x t| ≤ 1 := by
  cases sq
  · exact abs_recipAlpha_le_one hx hxv t
  · exact abs_recipBeta_le_one hx hxv t

/-! ### The suffix -/

/-- The digits of `suffixStream x (recipCutoff t)`, with the clock `t` in the global register
`ck`: `0` at the places up to `recipCutoff t`, the digit of `d` after them. -/
@[expose] def sufBody (pl ck d : ℕ) : Stmt :=
  .seq (.load 0 pl) <| .seq (.load 1 ck) <|
  .ite (.add (.div (.reg 1) (.const 2)) (.const 7)) (.reg 0)
    (.seq (.assign 0 (.const 0)) (.seq (.assign 1 (.const 0)) (.call 0 d [])))
    (.seq (.assign 1 (.const 0)) (.assign 0 (.const 6)))

/-- **The suffix** after the early word: with the clock `t` in the global register `ck`, the
body `sufBody` answers the digits of `suffixStream x (recipCutoff t)`. -/
theorem sufBody_digitProc {p pl ck d J D b B t : ℕ} {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (hp : P.body p = sufBody pl ck d) (hd : DigitProc P w W G pl d Ok x J D b)
    (hx : ∀ g, Ok g → IsSignedStream (x g)) (hpc : pl ≠ ck) (hW : 16 * (2 * B + 1) ≤ W)
    (hJB : J < 2 ^ B) (h4 : 4 ≤ B) (ht : t ≤ J) :
    DigitProc P w W G pl p (fun g => Ok g ∧ g.getD ck 0 = t)
      (fun g => suffixStream (x g) (recipCutoff t)) J D (b + 3) := by
  rintro g ⟨hg, hgt⟩ j hj _ rfl
  rw [hp]
  have hR : RoomB W G pl J B g := roomB_of_le hW fun j hj => hd.width_write_le hg hj
  have hck : (write g pl j).getD ck 0 = t := by
    rw [getD_write, ite_eq_right_iff.2 fun h => absurd h (Ne.symm hpc), hgt]
  have h₂ : ∀ a c, a < 2 ^ B → c < 2 ^ B → Fits W G (write g pl j, [a, c]) :=
    fun a c ha hc => hR j hj _ (by simp) (by simp [ha, hc])
  have h₁ : ∀ a, a < 2 ^ B → Fits W G (write g pl j, [a]) :=
    fun a ha => hR j hj _ (by simp) (by simp [ha])
  have hB : 16 ≤ 2 ^ B := (Nat.pow_le_pow_right (by norm_num) h4 : 2 ^ 4 ≤ 2 ^ B)
  by_cases hK : recipCutoff t < j
  · have hc := code_le (hx g hg j)
    have hcall := hd.runs_call (i := 0) (r := [0, 0]) (n := D * j + (b + 3)) hg hj
      (h₂ 0 0 (by omega) (by omega)).2 (by simpa [write] using (h₂ _ 0 (by omega) (by omega)).2)
      (by simp; omega)
    simp only [write, List.tail_cons] at hcall
    refine ⟨_, .seq (.load ?_ ?_) (.seq (.load ?_ ?_) (.ite_lt ?_ (.seq (.assign ?_ ?_)
      (.seq (.assign ?_ ?_) hcall)))), rfl, ?_⟩
    all_goals try simp only [write, List.headD, List.tail_nil, List.tail_cons, getD_write_self,
      hck, Expr.eval, List.getD_cons_zero, List.getD_cons_succ]
    all_goals first
      | exact hR j hj [] (by simp) (by simp)
      | exact h₁ _ (by omega)
      | exact h₂ _ _ (by omega) (by omega)
      | (unfold recipCutoff at hK; omega)
      | simp [suffixStream, not_le.2 hK]
  · refine ⟨_, .seq (.load ?_ ?_) (.seq (.load ?_ ?_) (.ite_ge ?_ (.seq (.assign ?_ ?_)
      (.assign ?_ ?_)))), rfl, ?_⟩
    all_goals try simp only [write, List.headD, List.tail_nil, List.tail_cons, getD_write_self,
      hck, Expr.eval, List.getD_cons_zero, List.getD_cons_succ]
    all_goals first
      | exact hR j hj [] (by simp) (by simp)
      | exact h₁ _ (by omega)
      | exact h₂ _ _ (by omega) (by omega)
      | (unfold recipCutoff at hK; omega)
      | simp [suffixStream, not_lt.1 hK, code]

/-! ### The early coefficients -/

/-- The step of the early scan: the Horner step of the codes in local register `4`, modulo local
register `7`. -/
@[expose] def hornerStep : Stmt :=
  .assign 4 (.mod (.add (.mul (.const 2) (.reg 4)) (.reg 1)) (.reg 7))

/-- The state update of `hornerStep`. -/
private def hornerF (_ c₁ _ : ℕ) (st : List ℕ) : List ℕ :=
  write st 0 ((2 * st.getD 0 0 + c₁) % st.getD 3 0)

/-- The state of the early scan: the Horner value `q`, the modulus `M` and the saved place `j`. -/
private def hornerSt (q M j : ℕ) : List ℕ := [q, 0, 0, M, 0, 0, 0, 0, 0, j]

private theorem scanFold_hornerF (x : ℕ → ℤ) (e₂ : ℕ → ℕ) {M : ℕ} (hM : 0 < M) (j : ℕ) :
    ∀ n, scanFold hornerF (fun i => code (x i)) e₂ 0 n (hornerSt 0 M j) =
      hornerSt (codeHorner x n % M) M j
  | 0 => by simp [scanFold, codeHorner]
  | n + 1 => by
    rw [scanFold_succ', scanFold_hornerF x e₂ hM j n, Nat.zero_add]
    simp only [hornerF, hornerSt, write, List.getD_cons_zero, List.getD_cons_succ, List.tail_cons,
      codeHorner, List.cons.injEq, and_true]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- The value `I ^ coeffPow sq` from `I` in local register `6`. -/
@[expose] def divisorExpr (sq : Bool) : Expr := if sq then .mul (.reg 6) (.reg 6) else .reg 6

@[simp] theorem eval_divisorExpr (sq : Bool) (r : List ℕ) :
    (divisorExpr sq).eval r = r.getD 6 0 ^ coeffPow sq := by
  cases sq <;> simp [divisorExpr, coeffPow, Expr.eval, sq]

/-- Set up the early scan for a request at the place `j` with the clock `t` in the global
register `ck`: the modulus `M = 2 ^ (recipCutoff t + 5)` in local register `7`, the place `j` in
local register `13`, the count `recipCutoff t + 1` in local register `3`, and the place register
at `0`. -/
@[expose] def earlySetup (pl ck : ℕ) : Stmt :=
  .seq (.assign 13 (.const 0)) <| .seq (.load 0 ck) <|
  .seq (.assign 5 (.add (.div (.reg 0) (.const 2)) (.const 8))) <|
  .seq (.assign 7 (.const 1)) <| .seq (dblLoop 7) <|
  .seq (.assign 7 (.mul (.const 16) (.reg 7))) <| .seq (.load 13 pl) <|
  .seq (.assign 3 (.add (.div (.reg 0) (.const 2)) (.const 8))) <|
  .seq (.store pl (.const 0)) (.assign 0 (.const 0))

/-- Finish the early coefficient: move the place register back to `j`, form the early prefix
`I` (local register `6`) and the divisor `I ^ coeffPow sq` (local register `8`), the power
`2 ^ (j - 1 + coeffPow sq * recipCutoff t - 6)` (local register `4`), and decode the digit from
the residues of the quotients at the places `j` and `j - 1`. -/
@[expose] def earlyFinish (pl ck : ℕ) (sq : Bool) : Stmt :=
  .seq (.store pl (.reg 13)) <|
  .seq (.assign 6 (.sub (.add (.reg 4) (.const 6)) (.mul (.const 6) (.div (.reg 7) (.const 16)))))
  <| .seq (.assign 8 (divisorExpr sq)) <| .seq (.load 0 ck) <|
  .seq (.assign 5 (.sub (.add (.sub (.reg 13) (.const 1))
    (.mul (.const (coeffPow sq)) (.add (.div (.reg 0) (.const 2)) (.const 7)))) (.const 6))) <|
  .seq (.assign 4 (.const 1)) <| .seq (dblLoop 4) <|
  .seq (.assign 1 (coeffExpr sq
    (.mul (.reg 4) (.add (.const 1) (.sub (.const 1) (.sub (.const 1) (.reg 13))))) (.reg 8))) <|
  .seq (.assign 2 (coeffExpr sq (.reg 4) (.reg 8))) <| .seq (.assign 0 (.reg 13))
    (.assign 0 decodeExpr)

/-- The early coefficient `recipAlpha` (if not `sq`) or `recipBeta` (if `sq`) at the clock in the
global register `ck`: scan the places `0, …, recipCutoff t` of the operand `d` for the early
prefix, then divide. -/
@[expose] def earlyBody (pl ck d : ℕ) (sq : Bool) : Stmt :=
  .seq (earlySetup pl ck) <| .seq (scanLoop pl d d hornerStep) (earlyFinish pl ck sq)

/-- **The early coefficients** `recipAlpha` and `recipBeta` of the reciprocal as digit
procedures: with the clock `t` in the global register `ck`, the body `earlyBody` answers the
digits of `ratStream (earlyCoeff sq x t)`. It asks the operand at the places up to
`recipCutoff t` while the early prefix of about `recipCutoff t` bits waits, so its budget is
`D * j + (b + (D + 4) * recipCutoff t + D + 64)` at the place `j`. -/
theorem earlyBody_digitProc {p pl ck d J D b B t : ℕ} (sq : Bool) {Ok : List ℕ → Prop}
    {x : List ℕ → ℕ → ℤ} (hp : P.body p = earlyBody pl ck d sq)
    (hd : DigitProc P w W G pl d Ok x J D b) (hx : ∀ g, Ok g → IsSignedStream (x g))
    (hxv : ∀ g, Ok g → streamVal (x g) ∈ Set.Icc (1 / 4 : ℝ) 1) (hpc : pl ≠ ck) (hD : 2 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : 2 * J + 24 ≤ B) (ht : t + 16 ≤ J) :
    DigitProc P w W G pl p (fun g => Ok g ∧ g.getD ck 0 = t)
      (fun g => ratStream (earlyCoeff sq (x g) t)) J D
      (b + (D + 4) * recipCutoff t + D + 64) := by
  rintro g ⟨hg, hgt⟩ j hj _ rfl
  rw [hp]
  have hR : RoomB W G pl J B g := roomB_of_le hW fun j hj => hd.width_write_le hg hj
  have hck : ∀ i, (write g pl i).getD ck 0 = t := fun i => by
    rw [getD_write, ite_eq_right_iff.2 fun h => absurd h (Ne.symm hpc), hgt]
  have hJB : 2 * J + 23 < 2 ^ B :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hxs := hx g hg
  have hpos := intPrefix_recipCutoff_pos hxs (hxv g hg) t
  set K := recipCutoff t with hK
  have hK7 : t / 2 + 7 = K := rfl
  have hK8 : t / 2 + 8 = K + 1 := rfl
  have hM1 : 2 ^ (K + 1) < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h0 : 0 < 2 ^ (K + 1) := Nat.two_pow_pos _
  set M0 := 16 * 2 ^ (K + 1) with hM0
  have hM0' : M0 = 2 ^ (K + 5) := hM0.trans (by ring)
  have hM5 : M0 < 2 ^ B := hM0' ▸ Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hscan := scanLoop_runs (P := P) (w := w) (Inv := fun st => ∃ q < M0, st = hornerSt q M0 j)
    (Ws := 4 * K + 2 * j + 40) (f := hornerF) (step := hornerStep) hd hd hD hg hxs hxs
    (fun a c₁ c₂ r _ ⟨q, hq, h⟩ ha hc₁ hc₂ hr =>
      (hR 0 (by omega) _ (by simp [h, hornerSt]) (by simp [h, hornerSt]; omega)).2)
    (fun _ ⟨q, hq, h⟩ => by
      have := length_encNat_le_of_lt_two_pow (show q < 2 ^ (K + 5) by omega)
      have := length_encNat_le_of_lt_two_pow (show M0 < 2 ^ (K + 6) from
        hM0' ▸ Nat.pow_lt_pow_right (by norm_num) (by omega))
      have := MultiTapeTM.length_encNat_le_self j
      have h00 : (encNat 0).length = 0 := by simp [encNat_apply]
      simp only [h, hornerSt, width_cons, width_nil, h00]
      omega)
    (fun _ c₁ _ _ _ _ ⟨q, hq, h⟩ => ⟨(2 * q + c₁) % M0, Nat.mod_lt _ (by omega),
      by simp [h, hornerF, hornerSt, write]⟩)
    (fun i c₁ c₂ r _ n hi ⟨q, hq, h⟩ hc₁ hc₂ hr => by
      have := Nat.mod_lt (2 * q + c₁) (show 0 < M0 by omega)
      exact runs_assign_eq (hR i hi.le _ (by simp [h, hornerSt]) (by simp [h, hornerSt]; omega))
        (hR i hi.le _ (by simp [h, hornerF, hornerSt, write])
          (by simp [h, hornerF, hornerSt, write]; omega))
        (by simp [h, hornerF, hornerSt, write, Expr.eval]))
    (n := K + 1) (N := D * j + (b + (D + 4) * K + D + 64)) (j := 0) (st := hornerSt 0 M0 j)
    (by omega) ⟨0, by omega, rfl⟩ (by nlinarith [Nat.mul_le_mul_right j hD])
  rw [scanFold_hornerF (x g) _ (by omega), Nat.zero_add] at hscan
  have hQ := codeHorner_add_le hxs (K + 1)
  set Q := codeHorner (x g) (K + 1) with hQe
  rw [Nat.mod_eq_of_lt (by omega)] at hscan
  set I := Q + 6 - 6 * 2 ^ (K + 1) with hIe
  have hI4 : I < 2 ^ (K + 4) := by rw [show 2 ^ (K + 4) = 8 * 2 ^ (K + 1) by ring]; omega
  have hp1 : 1 ≤ coeffPow sq ∧ coeffPow sq ≤ 2 := by cases sq <;> simp [coeffPow]
  have hIp : I ^ coeffPow sq < 2 ^ B := by
    refine (Nat.pow_lt_pow_left hI4 (by omega)).trans_le ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by have := Nat.mul_le_mul_left (K + 4) hp1.2; omega)
  set e := j - 1 + coeffPow sq * K - 6 with he
  have hpK : coeffPow sq * K ≤ 2 * K := Nat.mul_le_mul_right _ hp1.2
  have hpK' : K ≤ coeffPow sq * K := Nat.le_mul_of_pos_left _ hp1.1
  have heB : 2 ^ e < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  set c₁ := coeffRes sq (I ^ coeffPow sq) (2 ^ e * (1 + (1 - (1 - j)))) with hc₁
  set c₂ := coeffRes sq (I ^ coeffPow sq) (2 ^ e) with hc₂
  have hc : c₁ < 16 ∧ c₂ < 16 := ⟨coeffRes_lt _ _ _, coeffRes_lt _ _ _⟩
  have hdec := decodeCode_lt c₁ c₂ j
  have hI : Q + 6 - 6 * (M0 / 16) = I := by omega
  clear_value K M0 Q I e c₁ c₂
  refine ⟨(write g pl j, { zeroFrame with
    r0 := decodeCode c₁ c₂ j, c1 := c₁, c2 := c₂, m := 2 ^ e, e := 0, A := I, M := M0,
    P := I ^ coeffPow sq, aux := j }.regs), ?_, rfl, ?_⟩
  · unfold earlyBody earlySetup earlyFinish
    refine runs_seq_seq (.seq (runs_assign_eq (hR j hj [] (by simp) (by simp))
      (hR.frame hj zeroFrame (by simp [zeroFrame, Frame.regs])) rfl) ?_)
    frame_steps [zeroFrame, hck, hK8]
    refine .seq (dblLoop_M_runs (hR.frame hj) (by frame_bound) (by dsimp only; omega)) ?_
    frame_steps [hck, hK8, one_mul, ← hM0]
    refine .seq (runs_of_end_eq (runs_of_start_eq hscan rfl)
      (y' := (write g pl (K + 1), { zeroFrame with m := Q, M := M0, aux := j }.regs)) rfl) ?_
    frame_steps [zeroFrame, hI, eval_divisorExpr, hck, hK7, ← he]
    refine .seq (dblLoop_m_runs (hR.frame hj) (by frame_bound) (by dsimp only; omega)) ?_
    frame_steps [eval_coeffExpr, one_mul, ← hc₁, ← hc₂]
  simp only [Frame.getD_regs_0]
  have hIeq : (intPrefix (x g) K).toNat = I := by
    have h := intPrefix_eq_codeHorner hxs K
    have h2 : ((2 ^ (K + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (K + 1) := by norm_cast
    rw [← hQe, ← h2] at h
    rw [h] at hpos ⊢
    omega
  have hdig : IsSignedDigit (diffDigit (ratApprox (earlyCoeff sq (x g) t)) j) :=
    ratStream_isSignedStream (abs_earlyCoeff_le_one sq hxs (hxv g hg) t) j
  rw [hK] at hpos
  rw [ratStream, code_diffDigit hdig, ratApprox_earlyCoeff_emod sq _ t j hpos,
    ratApprox_earlyCoeff_emod sq _ t (j - 1) hpos, ← hK, hIeq]
  refine decodeCode_congr ?_ fun hj0 => ?_
  · rw [hc₁]
    congr 1
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [he]
    · rw [he, show 1 - (1 - j) = 1 by omega,
        show j + coeffPow sq * K - 6 = (j - 1 + coeffPow sq * K - 6) + 1 by omega, pow_succ]
  · rw [hc₂, he]

end Turing.CounterProgram.WithCalls.Digits
