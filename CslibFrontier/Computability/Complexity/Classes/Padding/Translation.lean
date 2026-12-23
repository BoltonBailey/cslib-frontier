/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Translation of deterministic time collapses

If `DTIME f₁ ⊆ DTIME f₂`, then `DTIME (f₁ ∘ G) ⊆ DTIME (f₂ ∘ G)` for every padding function `G`
with `n < G n` computable in polynomial time in binary. A word `x` of length `m` is padded to
length exactly `G m` by prefixing `G m - m - 1` ones and a zero. The shared guarded unpadding
helper `Cslib.Complexity.Translation.guardedUnpad G` recovers `unpad y` when `G |unpad y| ≤ |y|`
and falls back to `[]` otherwise; the internal preimage along `guardedUnpad G` tests membership of
`[]` on guard failure (charging the constant `f₁ (G 0)` in the shared time budget) and round-trips
on every word produced by `pad (G |x|) x`. The guarded unpadding costs `O(|y|)` and the writer
`O(G m)`, so the transfer loses only constant factors across deterministic, probabilistic, and
promise probabilistic time. Since `G` runs in polynomial time on binary input, `G m` has
polylogarithmically many bits, so `G m ≤ 2 ^ polylog m`: padding is at most quasi-polynomial.
Exponential bounds are handled by taking `f₁`, `f₂` exponential and `G` slowly growing.

This is the translation (padding) argument of [Fortnow and Santhanam, §3.3,
Lemma 5][FortnowSanthanam2006] for a general padding function, with all native costs proved. The
only hypotheses on the bounds are that `f₁` is monotone and `n ≤ f₁ n`, `n ≤ f₂ n`.

## Main results

* `Cslib.Complexity.Translation.guardedUnpad`, `Cslib.Complexity.Translation.guardedUnpad_pad`,
  `Cslib.Complexity.Translation.preimage_pad_guardedUnpad`,
  `Cslib.Complexity.Translation.computableInO_guardedUnpad`,
  `Cslib.Complexity.Translation.length_add_comp_guardedUnpad_le`,
  `Cslib.Complexity.Translation.pad_add_comp_le`: guarded unpadding helper and time budgets shared
  between deterministic and probabilistic translation lemmas.
* `Cslib.Complexity.DTIME_comp_subset_of_subset`: a deterministic time collapse transfers along
  a polynomial-time padding function.

## References

* [L. Fortnow and R. Santhanam, §3.3, Lemma 5][FortnowSanthanam2006]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace Translation

/-- The word `x` padded to length `L`: `L - |x| - 1` ones, a zero, then `x`. -/
def pad (L : ℕ) (x : List Bool) : List Bool :=
  List.replicate (L - x.length - 1) true ++ false :: x

/-- Removes the leading ones and one zero. -/
def unpad (y : List Bool) : List Bool :=
  (y.dropWhile (· = true)).tail

theorem unpad_pad (L : ℕ) (x : List Bool) : unpad (pad L x) = x := by
  suffices ∀ k, unpad (List.replicate k true ++ false :: x) = x from this _
  intro k
  induction k with
  | zero => rfl
  | succ k _ => simp [unpad, List.replicate_succ]

theorem length_pad {L : ℕ} {x : List Bool} (h : x.length < L) :
    (pad L x).length = L := by
  simp only [pad, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem length_unpad_le (y : List Bool) : (unpad y).length ≤ y.length := by
  simp only [unpad, List.length_tail]
  have := (List.dropWhile_suffix (· = true) (l := y)).length_le
  omega

/-- The transducer removing the leading ones and one zero. Its state records whether the zero was
removed. -/
private def unpadT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (true, [b]) else (!b, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem run_unpadT_true (y : List Bool) : unpadT.run true y = y := by
  induction y with
  | nil => rfl
  | cons b y ih => exact congrArg (b :: ·) ih

private theorem run_unpadT (y : List Bool) : unpadT.run false y = unpad y := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    cases b
    · exact run_unpadT_true y
    · simpa [unpad, unpadT, Transducer.run_cons] using ih

theorem computableInO_unpad :
    ComputableInOWithOutput unpad encBits encBits (fun y => y.length) fun y => y.length := by
  refine ComputableInOWithOutput.of_bounds
    (unpadT.computableInTimeAndSpace fun y => (run_unpadT y).symm) 12
    (fun y => by simp only [encBits_apply]; omega) (fun _ => Nat.zero_le _) fun y => ?_
  have := length_unpad_le y
  simp only [encBits_apply]
  omega

variable {G : ℕ → ℕ}

/-- The padding writer, within time `O(G |x|)`. -/
theorem computableInO_pad (hG : ComputableInPolyTime G encNat encNat)
    (hlt : ∀ n, n < G n) :
    ComputableInOWithOutput (fun x => pad (G x.length) x) encBits encBits (fun x => G x.length)
      fun x => G x.length := by
  have hgap : ComputableInPolyTime (fun n => G n - n - 1) encNat encNat :=
    .binary_sub' (.binary_sub' hG .id') (.const 1)
  have hu :=
    ComputableInOWithOutput.natToUnary.comp (hgap.nat_inO.comp ComputableInOWithOutput.lengthNat)
  have hcons : ComputableInOWithOutput (fun x : List Bool => false :: x) encBits encBits
      (fun x => x.length + x.length) fun x => x.length + x.length :=
    (ComputableInOWithOutput.const (encMid := encBits) [false]).append
      (ComputableInOWithOutput.of_eq (f := fun x : List Bool => x) (encMid := encBits) fun _ => rfl)
      fun _ => rfl
  have h := hu.append hcons (g := fun x => pad (G x.length) x) (encOut := encBits) fun _ => rfl
  refine h.mono 4 (fun x => ?_) fun x => ?_
  all_goals
    have := hlt x.length
    simp only [Function.comp_apply]
    omega

/-- The linear-time guard checking `G |unpad y| ≤ |y|`. -/
theorem computableInO_guard (hG : ComputableInPolyTime G encNat encNat) :
    ComputableInOWithOutput (fun y : List Bool => decide (G (unpad y).length ≤ y.length))
      encBits encBool (fun y => y.length) fun y => y.length := by
  have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (G p.1 ≤ p.2))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.binary_le.comp
      ((hG.comp (.fst encNat encNat)).prod (.snd encNat encNat))
  have hlens :=
    (ComputableInOWithOutput.lengthNat.comp computableInO_unpad).prod
    ComputableInOWithOutput.lengthNat
  refine (hle.natPair_inO.comp hlens).mono 5 (fun y => ?_) fun y => ?_
  all_goals
    have := length_unpad_le y
    simp only [Function.comp_apply]
    omega

/-- Guarded unpadding: recover `unpad y` when `G |unpad y| ≤ |y|`, and return `[]` otherwise. -/
@[expose]
def guardedUnpad (G : ℕ → ℕ) (y : List Bool) : List Bool :=
  if decide (G (unpad y).length ≤ y.length) then unpad y else []

/-- Guarded unpadding recovers `x` from `pad (G |x|) x` whenever `∀ n, n < G n`. -/
@[simp, scoped grind =]
theorem guardedUnpad_pad (hlt : ∀ n, n < G n) (x : List Bool) :
    guardedUnpad G (pad (G x.length) x) = x := by
  simp only [guardedUnpad, unpad_pad, length_pad (hlt x.length), le_refl, decide_true, ↓reduceIte]

/-- Guarded unpadding runs in linear time and space. -/
theorem computableInO_guardedUnpad (hG : ComputableInPolyTime G encNat encNat) :
    ComputableInOWithOutput (guardedUnpad G) encBits encBits (fun y => y.length) fun y =>
      y.length := by
  have hite := (computableInO_guard hG).ite computableInO_unpad
    (ComputableInOWithOutput.const (encMid := encBits) [])
  refine hite.mono 4 (fun y => ?_) fun y => ?_
  all_goals
    simp only [encBits_apply]
    split_ifs <;> omega

/-- Time budget for pulling back a problem in time `f₁ ∘ G` along `guardedUnpad G`. -/
theorem length_add_comp_guardedUnpad_le {f₁ : ℕ → ℕ} (hf₁ : Monotone f₁) (hf₁n : ∀ n, n ≤ f₁ n)
    (y : List Bool) :
    y.length + (f₁ ∘ G) (guardedUnpad G y).length ≤
      (2 + f₁ (G 0)) * f₁ y.length + (2 + f₁ (G 0)) := by
  simp only [Function.comp_apply, guardedUnpad]
  have hy := hf₁n y.length
  split_ifs with hg
  · have hmono := hf₁ (of_decide_eq_true hg)
    nlinarith
  · simp only [List.length_nil]
    nlinarith

/-- Pullback round-trip for a set along `pad (G |·|)` and `guardedUnpad G`. -/
theorem preimage_pad_guardedUnpad (hlt : ∀ n, n < G n) (A : Set (List Bool)) :
    (fun x => pad (G x.length) x) ⁻¹' (guardedUnpad G ⁻¹' A) = A := by
  ext x
  simp only [Set.mem_preimage, guardedUnpad_pad hlt]

/-- Time budget for pulling back a problem in time `f₂` along `pad (G |·|)`. -/
theorem pad_add_comp_le {f₂ : ℕ → ℕ} (hf₂n : ∀ n, n ≤ f₂ n) (hlt : ∀ n, n < G n)
    (x : List Bool) :
    G x.length + f₂ (pad (G x.length) x).length ≤ 2 * (f₂ ∘ G) x.length + 2 := by
  have := hf₂n (G x.length)
  simp only [Function.comp_apply, length_pad (hlt x.length)]
  omega

end Translation

/-- **Translation of deterministic time collapses.** If `DTIME f₁ ⊆ DTIME f₂`, then the collapse
transfers along every padding function `G` computable in polynomial time in binary with
`n < G n`: `DTIME (f₁ ∘ G) ⊆ DTIME (f₂ ∘ G)`. Pad an input of length `m` to length `G m`. -/
theorem DTIME_comp_subset_of_subset {G f₁ f₂ : ℕ → ℕ} (hf₁ : Monotone f₁) (hf₁n : ∀ n, n ≤ f₁ n)
    (hf₂n : ∀ n, n ≤ f₂ n) (hG : ComputableInPolyTime G encNat encNat) (hlt : ∀ n, n < G n)
    (h : DTIME encBits f₁ ⊆ DTIME encBits f₂) :
    DTIME encBits (f₁ ∘ G) ⊆ DTIME encBits (f₂ ∘ G) := by
  intro A hA
  rw [← Translation.preimage_pad_guardedUnpad hlt A]
  exact preimage_mem_DTIME
    (h (preimage_mem_DTIME hA (Translation.computableInO_guardedUnpad hG)
      (Translation.length_add_comp_guardedUnpad_le hf₁ hf₁n)))
    (Translation.computableInO_pad hG hlt) (Translation.pad_add_comp_le hf₂n hlt)

end Cslib.Complexity
