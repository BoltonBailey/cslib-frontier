/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Advice-paired deterministic time (`DTIMEWithAdvice`) and candidate evaluation

Defines input-first exact-length advice deterministic time `Cslib.Complexity.DTIMEWithAdvice` over
`Cslib.Complexity.encWithAdvice`, proves the unconditional advice-ignoring inclusion
`Cslib.Complexity.DTIME_subset_DTIMEWithAdvice` and the zero-advice equality
`Cslib.Complexity.DTIMEWithAdvice_zero_eq_DTIME` via `ComputableInOWithOutput.fstAfterFrame`, and
defines the padded-description decoder and universal single-candidate evaluator consumed by the
dyadic `Missing-String` diagonal (`Cslib.Complexity.AdviceTime.decodePaddedDesc`,
`Cslib.Complexity.AdviceTime.universalAccepts`, `Cslib.Complexity.AdviceTime.candEval`).

## Main definitions

* `Cslib.Complexity.encWithAdvice`: input encoding pairing `x` with `advice x.length`.
* `Cslib.Complexity.DTIMEWithAdvice`: deterministic time `t(n)` with `length(n)` bits of advice.
* `Cslib.Complexity.AdviceTime.decodePaddedDesc`: unpad a fixed-width machine description.
* `Cslib.Complexity.AdviceTime.universalAccepts`: acceptance predicate on a universal run result.
* `Cslib.Complexity.AdviceTime.candEval`: evaluate one `(advice_tail, desc_code)` candidate.

## Main results

* `Cslib.Complexity.DTIME_subset_DTIMEWithAdvice`: unconditional advice-ignoring inclusion.
* `Cslib.Complexity.DTIMEWithAdvice_zero_eq_DTIME`: zero-advice recovery of `DTIME encBits t`.
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### 1. Deterministic time with exact advice length (`DTIMEWithAdvice`) -/

/-- Input-first advice-paired binary encoding
`x ↦ encProd encBits encBits (x, advice x.length) = delimit x ++ advice x.length`.
Framing `x` first guarantees that a sequential `MultiTapeTM` clocked at `O(t |x|)` can read `x` in
`O(|x|)` steps without traversing arbitrarily long advice strings. -/
@[expose] def encWithAdvice (advice : ℕ → List Bool) : List Bool ↪ List Bool :=
  ⟨fun x => encProd encBits encBits (x, advice x.length),
    fun _ _ h => congrArg Prod.fst ((encProd encBits encBits).injective h)⟩

/-- Deterministic time `O(t n)` on bit languages with an arbitrary advice string of exact length
`length n` at input length `n`. The machine reads `encWithAdvice advice x` (framed `x` followed by
`advice x.length`) and decides `L` within input-length clock `c₁ * t x.length + c₂` and some
length-dependent workspace `s x.length`. -/
@[expose] def DTIMEWithAdvice (t : ℕ → ℕ) (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
    ∃ (c₁ c₂ : ℕ) (s : ℕ → ℕ),
      DecidableInTimeAndSpace L (encWithAdvice advice)
        (fun x => c₁ * t x.length + c₂) (fun x => s x.length)}

/-- **Unconditional advice-ignoring inclusion**: any deterministic time-`t` language
(`∀ n, n ≤ t n`) lies in `DTIMEWithAdvice t length` for **every** advice length function
`length : ℕ → ℕ` (including super-time advice such as `length n = n ^ 2` or `2 ^ n`), because
input-first framing lets the machine extract `x` in `O(|x|)` steps without scanning past
`delimit x`. -/
theorem DTIME_subset_DTIMEWithAdvice {t length : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    DTIME encBits t ⊆ DTIMEWithAdvice t length := by
  rintro L hL
  let adv : ℕ → List Bool := fun n => List.replicate (length n) false
  have hpre : ComputableInOWithOutput (fun x : List Bool => x) (encWithAdvice adv) encBits
      (fun x => x.length) (fun x => x.length) :=
    (ComputableInOWithOutput.fstAfterFrame encBits encBits).of_encIn_eq
      (fun x => (x, adv x.length)) fun _ => rfl
  obtain ⟨C, hC, -⟩ := (computableInO_indicator_of_mem_DTIME hL).comp hpre
  refine ⟨adv, fun _ => List.length_replicate, 2 * C, 2 * C, fun n => C * (n + t n + 1),
    decidableInTimeAndSpace_iff.mpr ⟨indicator L, hC.mono (fun x => ?_) fun _ => le_rfl,
      indicator_eq_iff.mp rfl⟩⟩
  have := ht x.length
  simp only [encBits_apply]
  nlinarith

/-- Zero advice recovers `DTIME encBits t` whenever `t` is at least linear (`∀ n, n ≤ t n`). -/
theorem DTIMEWithAdvice_zero_eq_DTIME {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    DTIMEWithAdvice t (fun _ => 0) = DTIME encBits t := by
  ext L
  constructor
  · rintro ⟨advice, hlen, c₁, c₂, s, hdec⟩
    obtain ⟨g, hg, hgL⟩ := decidableInTimeAndSpace_iff.mp hdec
    have hpre : ComputableInOWithOutput (fun x : List Bool => x) encBits (encWithAdvice advice)
        (fun x => x.length) (fun x => x.length) := by
      have hp : ComputableInOWithOutput (fun x : List Bool => (x, ([] : List Bool)))
          encBits (encProd encBits encBits) (fun x => x.length) (fun x => x.length) :=
        ((ComputableInOWithOutput.id' (encMid := encBits)).prod
          (ComputableInOWithOutput.const ([] : List Bool))).mono 2
          (fun _ => by enc_len)
          (fun _ => by enc_len)
      exact hp.of_enc_eq fun x => by
        have hempty : advice x.length = [] := List.length_eq_zero_iff.mp (hlen x.length)
        simp [encWithAdvice, hempty]
    have hgO : ComputableInOWithOutput g (encWithAdvice advice) encBool
        (fun x => t x.length) (fun x => s x.length) :=
      .of_bounds hg (c₁ + c₂ + 1) (fun x => by nlinarith)
        (fun x => (Nat.le_mul_of_pos_left _ (by omega)).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ _)))
        (fun x => by simp only [encBool_apply, List.length_singleton]; nlinarith)
    obtain ⟨C, hC, -⟩ := hgO.comp hpre
    refine mem_DTIME_iff_exists_space.mpr ⟨2 * C, 2 * C, fun n => C * (n + s n + 1),
      decidableInTimeAndSpace_iff.mpr ⟨g, hC.mono (fun x => ?_) fun _ => le_rfl, hgL⟩⟩
    have := ht x.length
    simp only [encBits_apply]
    nlinarith
  · exact fun hL => DTIME_subset_DTIMEWithAdvice ht hL

/-! ### 2. Padded-description decoding and single-candidate universal evaluation -/

namespace AdviceTime

/-- Decode a padded description by dropping all leading `false`s and the single delimiter `true`. -/
@[expose] def decodePaddedDesc (bs : List Bool) : List Bool :=
  (bs.dropWhile (! ·)).tail

/-- Acceptance test on a `universal` run result. -/
@[expose] def universalAccepts (r : List ℕ × Bool) : Bool :=
  r.2 && decide (r.1 = [eBit true])

/-- Evaluate candidate `u` on input `g ++ s` with `ra`-bit advice tail `u.take ra` (forming
advice `g ++ u.take ra` and input-first pair `(g ++ s, g ++ u.take ra)`), decoded machine
description `decodeDesc (decodePaddedDesc (u.drop ra))`, and clock `J`. -/
@[expose] def candEval (g s : List Bool) (ra J : ℕ) (u : List Bool) : Bool :=
  let adv := g ++ u.take ra
  let d := decodeDesc (decodePaddedDesc (u.drop ra))
  let pairBits := encProd encBits encBits (g ++ s, adv)
  universalAccepts (universal (d, pairBits.map eBit, J))

end AdviceTime

end Cslib.Complexity
