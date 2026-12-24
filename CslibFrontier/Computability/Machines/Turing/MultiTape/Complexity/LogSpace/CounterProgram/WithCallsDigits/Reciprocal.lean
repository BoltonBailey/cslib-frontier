/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compare
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Elementary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.EarlyWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Product
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# The reciprocal as a digit procedure

The early-word reciprocal `Cslib.SignedDigitStream.recip64Stream x` of the source, the
signed-digit stream of `1 / (64 x)` for `x ∈ [1 / 4, 1]`, as a digit procedure of counter
programs with calls (`Turing.CounterProgram.WithCalls.Digits.DigitProc`). Its approximation at
the clock `t` is `Cslib.SignedDigitStream.recip64Approx x t`, the shift and clip by `1` of the
half sum `recipHalfStream x t` of `ratStream (recipAlpha x t)` and the product of
`ratStream (recipBeta x t)` with the suffix of `x` after the early word, at the place `t + 3`,
divided by `8`. These streams depend on the clock, which the procedures read from a global
register `ck`, as in the module `WithCallsDigits.EarlyWord`.

* `Turing.CounterProgram.WithCalls.Digits.winBody`, with the clock fixed, scans the digits of the
  shift and clip at the places `t - 3, …, t + 3`, which give its approximation at `t + 3` modulo
  `128` and so `recip64Approx x t` modulo `16`.
* `Turing.CounterProgram.WithCalls.Digits.recipBody` sets the clock to `t` and to `t - 1`, asks
  `winBody` at both, sets the clock back to `0` and decodes the digit at the place `t`.

The headline `Turing.CounterProgram.WithCalls.Digits.recipBody_digitProc` wires these with the
procedures of the shift and clip (`clipBody`), the average (`avgBody`), the product
(`prodBody`), the early coefficients (`earlyBody`) and the suffix (`sufBody`). If the operand
has the budget `D * j + b` with `8 ≤ D`, the reciprocal has the budget `2 D * t + b + 40 D + 2400`:
the early coefficients cost `(D + 4) (t / 2 + 7)` at every place, paid out of the clock, which is
the early-word payment `Cslib.SignedDigitStream.recipCutoff_clock_payment` of the source.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.winBody`,
  `Turing.CounterProgram.WithCalls.Digits.recipBody`: the bodies.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.recipBody_digitProc_of_clip`: the reciprocal from the
  shift and clip of the half sums at every clock.
* `Turing.CounterProgram.WithCalls.Digits.recipBody_digitProc`: the reciprocal as a digit
  procedure.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 10.4, Lemma 10.5 (the algorithm, formalized in
  `CslibFrontier.Foundations.Analysis.SignedDigitStream.Reciprocal`).
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### The residue of the reciprocal at one clock -/

/-- The step of the window: the window value of the codes modulo `128` in local register `4`. -/
@[expose] def winStep : Stmt :=
  .assign 4 (.mod (.add (.add (.mul (.const 2) (.reg 4)) (.reg 1)) (.const 122)) (.const 128))

/-- The state update of `winStep`. -/
private def winF (_ c₁ _ : ℕ) (st : List ℕ) : List ℕ := [(2 * st.getD 0 0 + c₁ + 122) % 128]

private theorem scanFold_winF {x : ℕ → ℤ} (hx : IsSignedStream x) (e₂ : ℕ → ℕ) (lo : ℕ) :
    ∀ n, scanFold winF (fun i => code (x i)) e₂ lo n [0] = [(windowVal x lo n % 128).toNat]
  | 0 => by simp [scanFold, windowVal]
  | n + 1 => by
    rw [scanFold_succ', scanFold_winF hx e₂ lo n]
    simp only [winF, List.getD_cons_zero, List.cons.injEq, and_true]
    have := code_cast (hx (lo + n))
    rw [windowVal]
    omega

/-- The residue modulo `16` of `N (t + 3) / 8` from the digits of the stream `diffDigit N` of the
procedure `d` at the place `t` in the place register: scan the places `t - 3, …, t + 3` for the
window modulo `128`, which is `N (t + 3)` modulo `128`. -/
@[expose] def winBody (pl d : ℕ) : Stmt :=
  .seq (scanInit pl 0 3 4) <| .seq (scanLoop pl d d winStep) <| .seq (scanExit pl 4)
    (.assign 0 (.div (.reg 4) (.const 8)))

/-- The run of `winBody` at the place `t`, if the procedure `d` answers the digits of
`diffDigit (N g)`: it returns `(N g (t + 3) % 128) / 8`, within the budget of the operand at the
place `t + 4` plus `28`. -/
theorem winBody_runs {pl d J D b M t : ℕ} {Ok : List ℕ → Prop} {N : List ℕ → ℕ → ℤ}
    (hd : DigitProc P w W G pl d Ok (fun g => diffDigit (N g)) J D b) {g : List ℕ} (hg : Ok g)
    (hN : IsSignedStream (diffDigit (N g))) (hD : 2 ≤ D) (hM : J + 1024 ≤ 2 ^ M)
    (hW : 12 * (2 * M + 1) ≤ W) (ht : t + 4 ≤ J) :
    P.Runs w W G (winBody pl d) (write g pl t, []) (D * (t + 4) + b + 28)
      (write g pl t, [(N g (t + 3) % 128).toNat / 8, 0, 0, 0, (N g (t + 3) % 128).toNat]) := by
  have hR : Room W G pl J g := room_of_le hW hM fun j hj => hd.width_write_le hg hj
  have hscan := scanLoop_runs (Inv := fun st => ∃ a, st = [a] ∧ a < 128)
    (Ws := 15) (f := winF) (step := winStep) hd hd hD hg hN hN
    (fun a c₁ c₂ r st hst ha hc₁ hc₂ hr => by
      obtain ⟨a', rfl, ha'⟩ := hst
      exact (hR 0 (by omega) _ (by simp) (by simp; omega)).2)
    (fun st hst => by
      obtain ⟨a', rfl, ha'⟩ := hst
      exact (Small.width_le (c := 1) (s := 7) ⟨by simp, by simp; omega⟩).trans (by omega))
    (fun _ c₁ c₂ st _ _ hst => by
      obtain ⟨a', rfl, ha'⟩ := hst
      exact ⟨_, rfl, Nat.mod_lt _ (by omega)⟩)
    (fun i c₁ c₂ r st n hi hst hc₁ hc₂ hr => by
      obtain ⟨a', rfl, ha'⟩ := hst
      exact runs_assign_eq (hR i hi.le _ (by simp) (by bound_entries))
        (hR i hi.le _ (by simp [winF]) (by
          have := Nat.mod_lt (2 * a' + c₁ + 122) (show 128 > 0 by omega)
          simp only [winF, List.getD_cons_zero]
          bound_entries)) rfl)
    (n := t + 4 - (t - 3)) (N := D * (t + 4) + b + 28) (j := t - 3) (st := [0])
    (by omega) ⟨0, rfl, by omega⟩ (by rw [show t - 3 + (t + 4 - (t - 3)) = t + 4 by omega])
  rw [scanFold_winF hN, show t - 3 + (t + 4 - (t - 3)) = t + 4 by omega] at hscan
  have hwin : (windowVal (diffDigit (N g)) (t - 3) (t + 4 - (t - 3)) % 128).toNat =
      (N g (t + 3) % 128).toNat := by
    have h := intPrefix_emod_eq_windowVal_emod (diffDigit (N g)) (K := t + 3) (lo := t - 3)
      (n := t + 4 - (t - 3)) (m := 7) (by omega) (by omega)
    rw [intPrefix_diffDigit] at h
    norm_num at h
    rw [h]
  rw [hwin] at hscan
  have hA := Int.emod_nonneg (N g (t + 3)) (by norm_num : (128 : ℤ) ≠ 0)
  have hA' := Int.emod_lt_of_pos (N g (t + 3)) (by norm_num : (0 : ℤ) < 128)
  have hexit := scanExit_runs (P := P) (w := w) (n := D * (t + 4) + b + 28) hR
    (t := t) (ahead := 4) (by omega) (st := [(N g (t + 3) % 128).toNat]) (by simp)
    (by bound_entries)
  have hinit := scanInit_runs (P := P) (w := w) (n := D * (t + 4) + b + 28) (back := 3)
    (ahead := 4) (m := 0) hR (t := t) (by omega) (by omega)
  refine .seq hinit (.seq hscan (.seq hexit (runs_assign_eq ?_ ?_ rfl)))
  all_goals exact hR t (by omega) _ (by simp) (by
    have : (N g (t + 3) % 128).toNat / 8 ≤ 15 := by omega
    bound_entries)

/-! ### The reciprocal from the shift and clip at two clocks -/

private theorem recip64Approx_emod_toNat (x : ℕ → ℤ) (t : ℕ) :
    (recip64Approx x t % 16).toNat =
      (shiftClipApprox 1 (recipHalfStream x t) (t + 3) % 128).toNat / 8 := by
  have h := recip64Approx_emod_eq x t 4
  norm_num at h
  have := Int.emod_nonneg (shiftClipApprox 1 (recipHalfStream x t) (t + 3))
    (by norm_num : (128 : ℤ) ≠ 0)
  omega

/-- The reciprocal `1 / (64 x)` at the place `t`: with the clock `t` and then `t - 1` in the global
register `ck` and the place register at the clock, ask the procedure `h` (a `winBody`) for the
residues of `recip64Approx` modulo `16` at the two clocks, set the clock back to `0` and decode
the digit. -/
@[expose] def recipBody (pl ck h : ℕ) : Stmt :=
  .seq (.load 0 pl) <| .seq (.store ck (.reg 0)) <| .seq (.call 1 h []) <|
  .seq (.store pl (.sub (.reg 0) (.const 1))) <| .seq (.store ck (.sub (.reg 0) (.const 1))) <|
  .seq (.call 2 h []) <| .seq (.store pl (.reg 0)) <| .seq (.store ck (.const 0))
    (.assign 0 decodeExpr)

/-- **The reciprocal from the shift and clip.** If the procedure `d` answers, with the clock `s`
in the global register `ck`, the digits of the shift and clip by `1` of `recipHalfStream x s`,
within the budget `D * j + bC s` for a monotone `bC`, then `recipBody` answers the digits of
`recip64Stream x` within any budget `D' * t + b'` that pays for two calls of `winBody`. The clock
is `0` between requests; writing it changes neither the admissibility of the global registers
nor the operand. -/
theorem recipBody_digitProc_of_clip {r h pl ck d J JR D D' b' M : ℕ} {bC : ℕ → ℕ}
    {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (hr : P.body r = recipBody pl ck h) (hh : P.body h = winBody pl d)
    (hd : ∀ s ≤ JR, DigitProc P w W G pl d (fun g => Ok g ∧ g.getD ck 0 = s)
      (fun g => diffDigit (shiftClipApprox 1 (recipHalfStream (x g) s))) J D (bC s))
    (hbC : ∀ s t, s ≤ t → bC s ≤ bC t)
    (hx : ∀ g, Ok g → IsSignedStream (x g))
    (hxv : ∀ g, Ok g → streamVal (x g) ∈ Set.Icc (1 / 4 : ℝ) 1)
    (hck : ∀ g s, Ok g → s ≤ JR → Ok (write g ck s) ∧ x (write g ck s) = x g) (hpc : pl ≠ ck)
    (hD : 2 ≤ D) (hM : J + 1024 ≤ 2 ^ M) (hW : 12 * (2 * M + 1) ≤ W) (hJ : JR + 4 ≤ J)
    (hbud : ∀ t ≤ JR, 2 * t + 12 + (D * (t + 4) + bC t + 28) ≤ D' * t + b') :
    DigitProc P w W G pl r (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g => recip64Stream (x g)) JR D' b' := by
  rintro g ⟨hg, hg0, hgl⟩ t ht _ rfl
  rw [hr]
  obtain ⟨hg₁, hx₁⟩ := hck g t hg ht
  obtain ⟨hg₂, hx₂⟩ := hck g (t - 1) hg (by omega)
  have hR₀ : Room W G pl J g :=
    room_of_le hW hM fun j hj => (hd 0 (by omega)).width_write_le ⟨hg, hg0⟩ hj
  have hR₁ : Room W G pl J (write g ck t) :=
    room_of_le hW hM fun j hj => (hd t ht).width_write_le ⟨hg₁, getD_write_self _ _ _⟩ hj
  have hR₂ : Room W G pl J (write g ck (t - 1)) := room_of_le hW hM fun j hj =>
    (hd (t - 1) (by omega)).width_write_le ⟨hg₂, getD_write_self _ _ _⟩ hj
  have hN : ∀ s, ∀ g, (Ok g ∧ g.getD ck 0 = s) →
      IsSignedStream (diffDigit (shiftClipApprox 1 (recipHalfStream (x g) s))) :=
    fun s g hg => diffDigit_isSignedStream (abs_shiftClipVal_le_one 1 _)
      (shiftClipApprox_isScaledApprox 1 (recipHalfStream_isSignedStream (hx g hg.1)
        (hxv g hg.1) s))
  have hw₁ := winBody_runs (P := P) (w := w) (hd t ht) ⟨hg₁, getD_write_self _ _ _⟩
    (hN t _ ⟨hg₁, getD_write_self _ _ _⟩) hD hM hW (t := t) (by omega)
  have hw₂ := winBody_runs (P := P) (w := w) (hd (t - 1) (by omega)) ⟨hg₂, getD_write_self _ _ _⟩
    (hN (t - 1) _ ⟨hg₂, getD_write_self _ _ _⟩) hD hM hW (t := t - 1) (by omega)
  rw [hx₁] at hw₁
  rw [hx₂] at hw₂
  rw [← hh] at hw₁ hw₂
  obtain ⟨m₁, hm₁⟩ : ∃ m, m = (shiftClipApprox 1 (recipHalfStream (x g) t) (t + 3) % 128).toNat :=
    ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m, m = (shiftClipApprox 1 (recipHalfStream (x g) (t - 1)) (t - 1 + 3) %
      128).toNat := ⟨_, rfl⟩
  rw [← hm₁] at hw₁
  rw [← hm₀] at hw₂
  have hm₁' : m₁ < 128 := by rw [hm₁]; omega
  have hm₀' : m₀ < 128 := by rw [hm₀]; omega
  have hlt := MultiTapeTM.length_encNat_le_self t
  have hb₁ := hbud t ht
  have hb₂ : D * (t - 1 + 4) + bC (t - 1) + 28 ≤ D * (t + 4) + bC t + 28 := by
    have := Nat.mul_le_mul_left D (show t - 1 + 4 ≤ t + 4 by omega)
    have := hbC (t - 1) t (by omega)
    omega
  have hw1 : width [t] ≤ 2 * t + 1 := by simp only [width_cons, width_nil]; omega
  have hw2 : width [t, m₁ / 8] ≤ 2 * t + 10 := by
    have := length_encNat_le_of_lt_two_pow (p := 4) (a := m₁ / 8) (by omega)
    simp only [width_cons, width_nil]; omega
  have hcomm : ∀ s i, write (write g pl i) ck s = write (write g ck s) pl i :=
    fun s i => write_comm g hpc i s
  have hdec := decodeCode_lt (m₁ / 8) (m₀ / 8) t
  have ht' : t ≤ J := by omega
  refine ⟨_, .seq (.load ?_ ?_)
    (.seq (runs_store_eq (g' := write (write g ck t) pl t) ?_ ?_ ?_)
    (.seq (.call ?_ hw₁ ?_ ?_)
    (.seq (runs_store_eq (g' := write (write g ck t) pl (t - 1)) ?_ ?_ ?_)
    (.seq (runs_store_eq (g' := write (write g ck (t - 1)) pl (t - 1)) ?_ ?_ ?_)
    (.seq (.call ?_ hw₂ ?_ ?_)
    (.seq (runs_store_eq (g' := write (write g ck (t - 1)) pl t) ?_ ?_ ?_)
    (.seq (runs_store_eq (g' := write g pl t) ?_ ?_ ?_) (.assign ?_ ?_)))))))), ?_, ?_⟩
  all_goals try simp only [write, List.headD, List.tail_nil, List.tail_cons, getD_write_self,
    Expr.eval, List.getD_cons_zero, eval_decodeExpr]
  all_goals try first
    | exact hR₀ t ht' _ (by simp) (by bound_entries)
    | exact hR₁ _ (by omega) _ (by simp) (by bound_entries)
    | exact hR₂ _ (by omega) _ (by simp) (by bound_entries)
    | omega
    | exact hcomm t t
    | exact write_write _ _ _ _
  · rw [write_comm (write g ck t) hpc (t - 1) (t - 1), write_write]
  · have hg' := write_getD_self hgl
    rw [hg0] at hg'
    rw [write_comm (write g ck (t - 1)) hpc t 0, write_write, hg']
  · have hdig : IsSignedDigit (diffDigit (recip64Approx (x g)) t) :=
      recip64Stream_isSignedStream (hx g hg) (hxv g hg) t
    rw [recip64Stream, code_diffDigit hdig, recip64Approx_emod_toNat, recip64Approx_emod_toNat,
      ← hm₁, ← hm₀]


/-! ### The reciprocal -/

private theorem abs_streamVal_suffix_le {x : ℕ → ℤ} (hx : IsSignedStream x) (t : ℕ) :
    |streamVal (suffixStream x (recipCutoff t))| ≤ 3 / 64 := by
  rw [streamVal_suffixStream hx, ← recipPrefixRat_cast]
  exact abs_tail_recipCutoff_le hx t

private theorem abs_streamVal_ratStream_le {r : ℚ} (hr : |r| ≤ 1) :
    |streamVal (ratStream r)| ≤ 1 := by
  rw [streamVal_ratStream hr]
  exact_mod_cast hr

/-- The early coefficients cost `(D + 4) (t / 2 + 7)`, which `D t` pays for `8 ≤ D`. -/
private theorem recip_budget {D : ℕ} (hD : 8 ≤ D) (t b : ℕ) :
    2 * t + 12 + (D * (t + 4) + (b + (D + 4) * recipCutoff t + 28 * D + 2246) + 28) ≤
      2 * D * t + (b + 40 * D + 2400) := by
  have h₁ := Nat.mul_le_mul_left D (Nat.div_mul_le_self t 2)
  have h₂ := Nat.mul_le_mul_right t hD
  have e₁ : (D + 4) * recipCutoff t = D * (t / 2) + 4 * (t / 2) + 7 * D + 28 := by
    unfold recipCutoff; ring
  have e₂ : D * (t / 2 * 2) = 2 * (D * (t / 2)) := by ring
  have e₃ : 2 * D * t = D * t + D * t := by ring
  have e₄ : D * (t + 4) = D * t + 4 * D := by ring
  omega

/-- **The reciprocal as a digit procedure.** In a program whose bodies at the indices `r`, `h`,
`dC`, `dH`, `dP`, `dA`, `dB` and `dS` are the reciprocal, its residues, the shift and clip by `1`,
the average, the product, the two early coefficients and the suffix, wired as in
`Cslib.SignedDigitStream.recip64Approx`, the index `r` is a digit procedure of
`Cslib.SignedDigitStream.recip64Stream x`, the signed-digit stream of `1 / (64 x)`, if `dX` is one
of `x` with `x ∈ [1 / 4, 1]`.

The global register `ck` holds the clock of the streams that depend on it; it is `0` between
requests and must neither change the operand nor its admissibility. With the operand's budget
`D * j + b` and `8 ≤ D`, the budget of the reciprocal is `2 D * t + (b + 40 D + 2400)`: the
early coefficients cost `(D + 4) (t / 2 + 7)` at every place, which the clock pays. -/
theorem recipBody_digitProc {r h dC dH dP dA dB dS dX pl ck J JR D b B : ℕ}
    {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ}
    (hr : P.body r = recipBody pl ck h) (hh : P.body h = winBody pl dC)
    (hC : P.body dC = clipBody pl dH 1) (hH : P.body dH = avgBody pl dA dP)
    (hP : P.body dP = prodBody pl dB dS) (hA : P.body dA = earlyBody pl ck dX false)
    (hB : P.body dB = earlyBody pl ck dX true) (hS : P.body dS = sufBody pl ck dX)
    (hd : DigitProc P w W G pl dX Ok x J D b) (hx : ∀ g, Ok g → IsSignedStream (x g))
    (hxv : ∀ g, Ok g → streamVal (x g) ∈ Set.Icc (1 / 4 : ℝ) 1)
    (hck : ∀ g s, Ok g → s ≤ JR → Ok (write g ck s) ∧ x (write g ck s) = x g) (hpc : pl ≠ ck)
    (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W) (hJB : 2 * J + 24 ≤ B) (hJ : JR + 33 ≤ J) :
    DigitProc P w W G pl r (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g => recip64Stream (x g)) JR (2 * D) (b + 40 * D + 2400) := by
  have hM : J + 1024 ≤ 2 ^ B := by
    have hpow : 2 ^ (J + 11) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hJ2 : J + 1 ≤ 2 ^ J := Nat.lt_two_pow_self
    have hJ11 : 2 ^ (J + 11) = 2048 * 2 ^ J := by rw [pow_add]; ring
    omega
  have hJB' : J < 2 ^ B := by omega
  have hW' : 12 * (2 * B + 1) ≤ W := by omega
  refine recipBody_digitProc_of_clip (J := J - 29) (M := B) (D := D) (JR := JR)
    (bC := fun s => b + (D + 4) * recipCutoff s + 28 * D + 2246) hr hh (fun s hs => ?_)
    (fun s t hst => by
      have : recipCutoff s ≤ recipCutoff t := by unfold recipCutoff; omega
      have := Nat.mul_le_mul_left (D + 4) this
      omega)
    hx hxv hck hpc (by omega) (by omega) hW' (by omega) (fun t _ => recip_budget hD t b)
  -- the clip at the clock `s`
  have hle : b + (D + 4) * recipCutoff s + D + 64 + 16 * D + 2000 + 5 * D + 55 + (1 + 5) * D +
      127 ≤ b + (D + 4) * recipCutoff s + 28 * D + 2246 := by omega
  have hdS := (sufBody_digitProc (t := s) hS hd hx hpc hW hJB' (by omega) (by omega)).mono
    (b' := b + (D + 4) * recipCutoff s + D + 64) (by omega)
  have hdA := earlyBody_digitProc (t := s) false hA hd hx hxv hpc (by omega) hW (by omega)
    (by omega)
  have hdB := earlyBody_digitProc (t := s) true hB hd hx hxv hpc (by omega) hW (by omega)
    (by omega)
  simp only [earlyCoeff, Bool.false_eq_true, ↓reduceIte] at hdA hdB
  have hdP := prodBody_digitProc (J' := J - 18) hP hdB hdS
    (fun g hg => ratStream_isSignedStream (abs_recipBeta_le_one (hx g hg.1) (hxv g hg.1) s))
    (fun g hg => suffixStream_isSignedStream (hx g hg.1) _)
    (fun g hg => abs_streamVal_ratStream_le (abs_recipBeta_le_one (hx g hg.1) (hxv g hg.1) s))
    (fun g hg => (abs_streamVal_suffix_le (hx g hg.1) s).trans (by norm_num))
    hD hW (by omega) (by omega)
  have hdH := avgBody_digitProc (J' := J - 23) (M := B) hH
    ((hdA.le (J' := J - 18) (by omega)).mono (b' := b + (D + 4) * recipCutoff s + D + 64 +
      16 * D + 2000) (by omega)) hdP
    (fun g hg => ratStream_isSignedStream (abs_recipAlpha_le_one (hx g hg.1) (hxv g hg.1) s))
    (fun g hg => recipProdStream_isSignedStream (hx g hg.1) (hxv g hg.1) s)
    (fun g hg => abs_streamVal_ratStream_le (abs_recipAlpha_le_one (hx g hg.1) (hxv g hg.1) s))
    (fun g hg => by
      change |streamVal (recipProdStream (x g) s)| ≤ 1
      rw [streamVal_recipProdStream (hx g hg.1) (hxv g hg.1) s, recipPrefixRat_cast,
        ← streamVal_suffixStream (hx g hg.1), abs_mul]
      have h₁ : |(recipBeta (x g) s : ℝ)| ≤ 1 := by
        exact_mod_cast abs_recipBeta_le_one (hx g hg.1) (hxv g hg.1) s
      have h₂ := abs_streamVal_suffix_le (hx g hg.1) s
      nlinarith [abs_nonneg (recipBeta (x g) s : ℝ),
        abs_nonneg (streamVal (suffixStream (x g) (recipCutoff s)))])
    (by omega) (by omega) hW' (by omega)
  have hdC := clipBody_digitProc (J := J - 23) (J' := J - 29) (v := 1) (M := B) hC hdH
    (fun g hg => recipHalfStream_isSignedStream (hx g hg.1) (hxv g hg.1) s) (by omega)
    (by omega) hW' (by omega)
  simp only [Nat.cast_one] at hdC
  have hdC' : DigitProc P w W G pl dC (fun g => Ok g ∧ g.getD ck 0 = s)
      (fun g => diffDigit (shiftClipApprox 1 (recipHalfStream (x g) s))) (J - 29) D
      (b + (D + 4) * recipCutoff s + D + 64 + 16 * D + 2000 + 5 * D + 55 + (1 + 5) * D + 127) :=
    hdC
  exact hdC'.mono hle

/-- A program with the reciprocal of the constant `1 / 2`, to check that the hypotheses of
`recipBody_digitProc` can be met. -/
private def recipDemo : WithCalls where
  procs := [recipBody 0 1 1, winBody 0 2, clipBody 0 3 1, avgBody 0 5 4, prodBody 0 6 7,
    earlyBody 0 1 8 false, earlyBody 0 1 8 true, sufBody 0 1 8, constBody 0 1 2]

private example (w : List Bool) :
    DigitProc recipDemo w 2960 20 0 0
      (fun g => (g.length = 2 ∧ g.getD 1 0 ≤ 1) ∧ g.getD 1 0 = 0 ∧ 1 < g.length)
      (fun _ => recip64Stream (ratStream ((1 : ℕ) / (2 : ℕ)))) 1 (2 * 8) (0 + 40 * 8 + 2400) := by
  have hG : ∀ g : List ℕ, (g.length = 2 ∧ g.getD 1 0 ≤ 1) → ∀ j ≤ 34,
      width (write g 0 j) ≤ 20 := by
    rintro g ⟨hl, hs⟩ j hj
    match g, hl with
    | [a, s], _ =>
      have h₁ := length_encNat_le_of_lt_two_pow (p := 6) (a := j) (by omega)
      have h₂ := length_encNat_le_of_lt_two_pow (p := 1) (a := s) (by simp at hs; omega)
      simp only [write, List.tail_cons, width_cons, width_nil]
      omega
  have hr : |((1 : ℕ) / (2 : ℕ) : ℚ)| ≤ 1 := by norm_num
  refine recipBody_digitProc (D := 8) (b := 0) (J := 34) (B := 92) rfl rfl rfl rfl rfl rfl rfl
    rfl (constBody_digitProc (c := 8) (M := 11) rfl (by norm_num) (by norm_num) (by norm_num) hG
      (by norm_num) (by norm_num))
    (fun _ _ => ratStream_isSignedStream hr) (fun _ _ => ?_) (fun g s hg hs => ?_) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  · rw [streamVal_ratStream hr]
    norm_num
  · refine ⟨⟨?_, ?_⟩, rfl⟩
    · rw [length_write, hg.1]; rfl
    · rw [getD_write_self]; exact hs

end Turing.CounterProgram.WithCalls.Digits
