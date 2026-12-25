/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms

/-!
# Delays by a shift computed from the global registers

The delay `delayBody` shifts a digit procedure by a fixed number of places. Some streams are
delayed by a number of places that depends on the arguments of a call, such as a multiple of the
slack of a group. `delayVarBody` computes the shift from two global registers by a primitive,
answers zero below it, and otherwise asks the digit procedure at the place moved down by the
shift. Its frame holds the shift, the place and one more value, all below `2 ^ s`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.delayVarBody`: the delay by a computed shift.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.delayVarBody_digitProc`: the delay answers the delayed
  digits (`Cslib.SignedDigitStream.delayDigits`).
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_succ List.getD_cons_zero

/-- **The delay by a computed shift**: the shift is the value of primitive `sh` on the global
registers `ra` and `rb`. Below the shift answer `0`; otherwise move the place register down by the
shift, ask the digit of `d` and move it back. -/
@[expose] def delayVarBody (pl d sh ra rb : ℕ) : Stmt :=
  .seq (.load 2 pl) <| .seq (.load 0 ra) <| .seq (.load 1 rb) <|
  .seq (.prim 1 sh [.reg 0, .reg 1]) <|
  .ite (.reg 2) (.reg 1) (.assign 0 (.const 6)) <|
  .seq (.store pl (.sub (.reg 2) (.reg 1))) <| .seq (.call 0 d []) (.store pl (.reg 2))

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The delay by a computed shift** answers the digits of `x` delayed by `f a b` places, for the
values `a`, `b` of the global registers `ra`, `rb` and a function `f` that the primitive `sh`
computes on these two values at the admitted registers (`hsh`). The two values, the shift and the
places up to `J` are below `2 ^ s`; the global registers of the requests fit since `d` answers
them (`DigitProc.width_write_le`). -/
theorem delayVarBody_digitProc {p pl d sh ra rb J D b s : ℕ} {Ok : List ℕ → Prop}
    {x : List ℕ → ℕ → Dig} {f : ℕ → ℕ → ℕ} (hp : P.body p = delayVarBody pl d sh ra rb)
    (hd : DigitProc P w W G pl d Ok (fun g t => (x g t).val) J D b)
    (hsh : ∀ g, Ok g → (P.prim sh).f ([g.getD ra 0, g.getD rb 0], w) =
      f (g.getD ra 0) (g.getD rb 0))
    (hg : ∀ g, Ok g → g.getD ra 0 < 2 ^ s ∧ g.getD rb 0 < 2 ^ s ∧
      f (g.getD ra 0) (g.getD rb 0) < 2 ^ s)
    (hra : ra ≠ pl) (hrb : rb ≠ pl) (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s)
    (hW : 3 * (2 * s + 1) ≤ W) :
    DigitProc P w W G pl p Ok
      (fun g t => (delayDigits (f (g.getD ra 0) (g.getD rb 0)) (x g) t).val) J D
      (b + 3 * (2 * s + 1) + 1) := by
  intro g hOk t ht _ rfl
  rw [hp]
  obtain ⟨ha, hb', hk⟩ := hg g hOk
  set a := g.getD ra 0
  set k := f a (g.getD rb 0)
  have htJ : t < 2 ^ s := by omega
  have s0 : width (write g pl t) ≤ G := hd.width_write_le hOk ht
  have hF : ∀ g₁ r, width g₁ ≤ G → Small 3 s r → Fits W G (g₁, r) := fun _ _ => fits_of_small hW
  have hz : (P.prim sh).f ([Expr.reg 0, Expr.reg 1].map (·.eval [a, g.getD rb 0, t]), w) = k :=
    hsh g hOk
  have e : ∀ i, i ≠ pl → (write g pl t).getD i 0 = g.getD i 0 := fun _ h => getD_write_ne h
  have hpre : ∀ {rest : Stmt} {y : List ℕ × List ℕ},
      P.Runs w W G rest (write g pl t, [a, k, t]) (D * t + (b + 3 * (2 * s + 1) + 1)) y →
      P.Runs w W G (.seq (.load 2 pl) <| .seq (.load 0 ra) <| .seq (.load 1 rb) <|
        .seq (.prim 1 sh [.reg 0, .reg 1]) rest) (write g pl t, [])
        (D * t + (b + 3 * (2 * s + 1) + 1)) y := fun hrest => by
    refine .seq (runs_load_eq (r' := [0, 0, t]) (hF _ _ s0 ⟨by simp, by simp⟩)
      (hF _ _ s0 ⟨by simp, by simp [htJ]⟩) (by rw [getD_write_self]; rfl)) <|
      .seq (runs_load_eq (r' := [a, 0, t]) (hF _ _ s0 ⟨by simp, by simp [htJ]⟩)
        (hF _ _ s0 ⟨by simp, by simp [htJ, ha]⟩) (by rw [e ra hra]; rfl)) <|
      .seq (runs_load_eq (r' := [a, g.getD rb 0, t]) (hF _ _ s0 ⟨by simp, by simp [htJ, ha]⟩)
        (hF _ _ s0 ⟨by simp, by simp [htJ, ha, hb']⟩) (by rw [e rb hrb]; rfl)) (.seq ?_ hrest)
    have hq := Runs.prim (P := P) (w := w) (n := D * t + (b + 3 * (2 * s + 1) + 1)) (i := 1)
      (k := sh) (args := [.reg 0, .reg 1]) (g := write g pl t) (r := [a, g.getD rb 0, t])
      (hF _ _ s0 ⟨by simp, by simp [htJ, ha, hb']⟩) (by
        rw [hz]
        exact hF _ _ s0 (show Small 3 s [a, k, t] from ⟨by simp, by simp [htJ, ha, hk]⟩))
    rw [hz] at hq
    exact hq
  have hr3 : Small 3 s [a, k, t] := ⟨by simp, by simp [htJ, ha, hk]⟩
  by_cases htk : t < k
  · refine ⟨_, hpre (.ite_lt (by simpa using htk) (runs_assign_eq (r' := [6, k, t])
      (hF _ _ s0 hr3) (hF _ _ s0 ⟨by simp, by simp [htJ, hk]; omega⟩) rfl)), rfl, ?_⟩
    change _ = code (delayDigits k (x g) t).val
    simp only [delayDigits, not_le.mpr htk, ↓reduceIte]
    rfl
  · have hkt : k ≤ t := not_lt.mp htk
    have s1 : width (write g pl (t - k)) ≤ G := hd.width_write_le hOk (by omega)
    have hc := code_lt_two_pow (isSignedStream_val (x g) (t - k)) hs
    have r1 : Small 3 s (write [a, k, t] 0 (code (x g (t - k)).val)) := hr3.write (by omega) hc
    have hcall := hd.runs_call (i := 0) (r := [a, k, t]) hOk (j := t - k)
      (n := D * t + (b + 3 * (2 * s + 1) + 1)) (by omega) (hr3.width_le.trans hW)
      (r1.width_le.trans hW) (by
        have : D * (t - k) ≤ D * t := Nat.mul_le_mul_left _ (by omega)
        have := hr3.width_le
        omega)
    refine ⟨_, hpre (.ite_ge (by simpa using hkt) (.seq (runs_store_eq (hF _ _ s0 hr3)
      (hF _ _ s1 hr3) ?_) (.seq hcall (runs_store_eq (hF _ _ s1 r1) (hF _ _ s0 r1) ?_)))), rfl,
      ?_⟩
    · simp [write_write]
    · simp [write_write, write]
    · change _ = code (delayDigits k (x g) t).val
      simp only [delayDigits, hkt, ↓reduceIte]
      rfl

end Turing.CounterProgram.WithCalls.Digits
