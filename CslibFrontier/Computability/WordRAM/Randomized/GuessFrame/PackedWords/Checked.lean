/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-!
# Guessing a packed word array and checking it deterministically

`PackedWords.code` guesses an array of `n` words of width `w` and writes it into memory from
address `base` on. Here a deterministic verifier runs after it, with its own registers: the
verifier keeps its register indices, and the eight registers of the guess writer come after
them. If the verifier finishes in time `T` on every array, whether or not the array is a valid
certificate, and leaves the bit `accept bits` in its result register, then the combined program
completes on every guess, and the bit it outputs has the law of `accept` at a uniformly random
array.

## Main definitions

* `PackedWords.checked`: guess the array in the high registers, then run the verifier in the
  low registers.
* `PackedWords.checkedInput`: the verifier's state with the writer's initial registers above it.

## Main results

* `PackedWords.checkedInput_bounded`: the start state fits in the word when the verifier's
  state, the start address `base`, the word count `n` and the constant `1` do.
* `PackedWords.checked_exec`: the program finishes within `ticks w n + T` steps and draws
  exactly `w * n` fair bits. Its output bit has the law of `accept` at a uniform array.
-/

public section

namespace Cslib.WordRAM.GuessFrame.PackedWords

open Cslib.Probability RegisterTrace.BinaryChoice

/-- Guess the packed array in the eight high registers, then run `verify` in the low ones.
The guess comes first, so `Code.followedBy`, which runs its low bank first, does not apply. -/
@[expose] def checked {r : ℕ} (verify : Code .exact r) : Code .exact (r + 8) :=
  .seq (code.rename (Fin.natAdd r)) (verify.rename (Fin.castAdd 8))

/-- The verifier's state `x` in the low registers and the guess writer's initial registers, for
`n` words of `w` bits from address `base` on, in the high ones. -/
@[expose] def checkedInput {r : ℕ} (w base n : ℕ) (x : Data r) : Data (r + 8) :=
  x.banks (initial w base n x.mem).regs

/-- The start state fits in the word when the verifier's state, the start address, the word
count and the constant `1` do. -/
theorem checkedInput_bounded {r w base n : ℕ} (x : Data r) (hx : x.Bounded w)
    (hb : Fits w base) (hn : Fits w n) (h₁ : Fits w 1) :
    (checkedInput w base n x).Bounded w := by
  refine ⟨fun i => ?_, hx.2⟩
  refine Fin.addCases (motive := fun j => Fits w ((checkedInput w base n x).regs j)) ?_ ?_ i
  · intro j
    simpa only [checkedInput, Data.banks, Fin.addCases_left] using hx.1 j
  · intro j
    simp only [checkedInput, Data.banks, Fin.addCases_right]
    fin_cases j <;> first | exact hb | exact hn | exact fits_self w | exact fits_zero w | exact h₁

/-- If `verify` finishes within `T` steps on every guessed array `bits` and leaves
`(accept bits).toNat` in register `out`, then the checked program finishes on every guess
within `ticks w n + T` steps with a bit in register `Fin.castAdd 8 out`. That bit has the law
of `accept` at a uniform array, and the program draws exactly `w * n` fair bits. -/
theorem checked_exec {r : ℕ} (verify : Code .exact r) (out : Fin r) (w base n T : ℕ)
    (x : Data r) (accept : (Fin n → BitString w) → Bool) (hfit : Fits w (base + n))
    (hcheck : ∀ bits, ∃ y, ExecWithin w verify ⟨x.regs, install x.mem base bits⟩ y T ∧
      y.regs out = (accept bits).toNat) :
    ExecRandLaw w (checked verify) (checkedInput w base n x)
      (fun y => y.regs (Fin.castAdd 8 out) ≤ 1)
      (ticks w n + T) (w * n) (fun y => decide (y.regs (Fin.castAdd 8 out) = 1))
      ((PMF.uniformOfFintype (Fin n → BitString w)).map accept) ∧
    AtDepth (w * n) (codeComp w (checked verify) (checkedInput w base n x)) := by
  let recover := Function.invFun (install (w := w) (n := n) x.mem base)
  obtain ⟨hguess, hd⟩ := exec w w base n x.mem le_rfl hfit
  obtain ⟨hdraw, hGuessDepth⟩ :=
    hguess.rename_high_mem hd (install_injective x.mem base) x.regs
  have htail (y : Data (r + 8))
      (hy : y.comap (Fin.castAdd 8) = ⟨x.regs, install x.mem base (recover y.mem)⟩) :
      ExecRandLaw w (verify.rename (Fin.castAdd 8)) y (fun y => y.regs (Fin.castAdd 8 out) ≤ 1)
        T 0 (fun y => decide (y.regs (Fin.castAdd 8 out) = 1))
        (PMF.pure (accept (recover y.mem))) := by
    obtain ⟨a, ha, hout⟩ := hcheck (recover y.mem)
    rw [← hy] at ha
    have hz : (a.extend (Fin.castAdd 8) y).regs (Fin.castAdd 8 out) =
        (accept (recover y.mem)).toNat :=
      ((Fin.castAdd_injective r 8).extend_apply a.regs y.regs out).trans hout
    refine (ExecRandLaw.of_execWithin (ha.rename (Fin.castAdd_injective r 8))
      (hz ▸ Bool.toNat_le _)).congr_law (congrArg PMF.pure ?_)
    rw [hz]
    cases accept (recover y.mem) <;> rfl
  exact ⟨hdraw.seq (κ := fun bits => PMF.pure (accept bits)) htail,
    hdraw.execRandWithin.atDepth_seq hGuessDepth (fun y hy => (htail y hy).execRandWithin)
      (fun y hy => (htail y hy).execRandWithin.atDepth_zero)⟩

end Cslib.WordRAM.GuessFrame.PackedWords

end
