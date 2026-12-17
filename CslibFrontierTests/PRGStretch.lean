/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.NonExplicitPRG
import CslibFrontier.Crypto.Computational.Stretch.Prefix
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Tactic.PPT

/-!
# PRG stretch, streaming prefixes, quantitative degree/workspace, and non-explicit PRG tests

Exercises `PRGStretch.stretch`, `forwardIterate`, bit-order differences vs prefix consistency,
captured-parameter `polytime`/`ppt` composition, zero-hop and two-hop advantage boundaries,
exact degree/workspace tightness guards, and Arora–Barak Exercise 16.2 non-explicit PRG
concrete witnesses (`ℓ = 60 → 64` bits and `ℓ = 1` failure).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PRGStretch

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

assert_not_exists Turing.MultiTapeTM.ComputableTidilyInPolyTime
assert_not_exists Turing.MultiTapeTM.ComputableInPolyTime.tidy
assert_not_exists Turing.MultiTapeTM.ComputableInPolyTime.of_tidy

private def expand (seed : List Bool) : List Bool := seed ++ [false]
private def shiftIn (seed : List Bool) : List Bool := [true] ++ seed

private theorem length_expand (s : List Bool) : (expand s).length = s.length + 1 := by simp [expand]
private theorem length_shiftIn (s : List Bool) : (shiftIn s).length = s.length + 1 := by
  simp [shiftIn]

-- Bit order, empty seed, zero rounds, and non-prefix-consistency of the complete output.
example :
    PRGStretch.stretch expand (fun _ => 3) [true, false] = [true, false, false, false, false] ∧
    PRGStretch.stretch expand (fun _ => 2) [] = [false, false] ∧
    PRGStretch.forwardIterate expand 3 [true, false] = [false, false, false, false, true] ∧
    PRGStretch.forwardIterate expand 2 [] = [false, false] ∧
    PRGStretch.forwardIterate shiftIn 3 [false, false, true] =
      [true, false, false, true, true, true] ∧
    PRGStretch.stretch shiftIn (fun _ => 3) [false, false, true] =
      [true, true, true, false, false, true] ∧
    PRGStretch.stretch shiftIn (fun _ => 3) [false, false, true] ≠
      [true, true, true, true, false, false] ∧
    (PRGStretch.forwardIterate expand 3 []).take 3 = [false, false, false] ∧
    (PRGStretch.forwardIterate shiftIn 3 [false, false, true]).take 3 = [true, false, false] ∧
    (PRGStretch.forwardIterate expand 2 [true]).take 2 ≠
      PRGStretch.forwardIterate expand 1 [true] ∧
    List.zipWith Bool.xor ((PRGStretch.forwardIterate shiftIn 3 [false, false, true]).take 3)
      [false, true, false] = [true, true, false] := by
  decide

example (seed : List Bool) :
    PRGStretch.stretch expand (fun _ => 0) seed = seed ∧
    PRGStretch.forwardIterate expand 0 [true, false] = [false, true] ∧
    (PRGStretch.forwardIterate expand 0 seed).take 0 = [] :=
  ⟨rfl, rfl, rfl⟩

-- Captured-parameter polynomial-time and PPT composition.
example : ComputableInPolyTime
    (fun p : (ℕ × Bool) × List Bool =>
      PRGStretch.iterate (fun seed => seed ++ [p.1.2]) p.1.1 (p.1.1 ^ 2 + 1) p.2)
    (encProd (encProd encUnary encBool) encBits) encBits := by polytime

example : IsPPTOn (encProd (encProd encUnary encBool) encBits) encBool
    (fun p : (ℕ × Bool) × List Bool =>
      PRGStretch.test (fun seed => seed ++ [p.1.2]) p.1.1 (p.1.1 ^ 2 + 1)
        (fun word => do
          let bit ← ProbComp.uniform Bool
          return bit && decide (word.length = p.1.1)) p.2) := by
  ppt

-- Zero-hop rejection and two-hop padded sampling range.
example (generator : List Bool → List Bool) (adversary : Distinguisher) (n : ℕ)
    (challenge : List Bool) :
    ProbComp.eval (PRGStretch.reduction generator (fun _ => 0) adversary n challenge) =
      PMF.pure false := by
  simp only [PRGStretch.reduction, PRGStretch.hop, Nat.not_lt_zero, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

example (generator : List Bool → List Bool) (adversary : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prgRealGame (PRGStretch.stretch generator (fun _ => 2)) adversary n))
        (ProbComp.eval (prgIdealGame (fun n => n + 2) adversary n)) =
      4 * Game.advantage
        (ProbComp.eval
          (prgRealGame generator (PRGStretch.reduction generator (fun _ => 2) adversary) n))
        (ProbComp.eval (prgIdealGame (fun n => n + 1)
          (PRGStretch.reduction generator (fun _ => 2) adversary) n)) := by
  simpa only [show 2 ^ (Nat.log 2 2 + 1) = 4 by decide, Nat.cast_ofNat] using
    PRGStretch.advantage_eq generator (fun _ => 2) adversary n

-- Bounded-growth captured iteration vs rejected exponential-growth iteration.
example : ComputableInPolyTime
    (fun word : List Bool => (fun state => state ++ word)^[word.length] []) encBits encBits := by
  apply ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := id) (step := fun word state => state ++ word) (growth := List.length)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by
      have h : ComputableInPolyTime id encBits encBits := by fun_prop
      simpa using h.polyBounded_length)
  intro word state
  simp

example : True := by
  fail_if_success
    have : ComputableInPolyTime
        (fun word : List Bool => (fun state => state ++ state)^[word.length] [true])
        encBits encBits := by polytime
  trivial

/-! ### Quantitative cumulative-time, workspace, and degree tightness -/

private theorem expand_degree : ComputableInDegree expand encBits encBits 1 1 := by
  unfold expand
  fun_prop (disch := first | apply le_refl | lia)

private theorem shiftIn_degree : ComputableInDegree shiftIn encBits encBits 1 1 := by
  unfold shiftIn
  fun_prop (disch := first | apply le_refl | lia)

-- Preserve the supplied counter costs. The cumulative sum and generator workspace vanish.
example {tCount sCount : ℕ → ℕ}
    (hcount : ComputableInTimeAndSpace (fun _ : ℕ => 0) encUnary encUnary tCount sCount) :
    ∃ c : ℕ, ComputableInTimeAndSpace (PRGStretch.stretch shiftIn (fun _ => 0)) encBits encBits
      (fun seed => c * (tCount seed.length + seed.length + 1))
      (fun seed => c * (sCount seed.length + seed.length + 1)) := by
  obtain ⟨⟨tGen, sGen, _, _, hgen⟩, -⟩ := shiftIn_degree
  obtain ⟨c, h⟩ := PRGStretch.computableInTimeAndSpace_stretch length_shiftIn hgen hcount
    (Q := fun _ => 0) (fun _ i hi => absurd hi (Nat.not_lt_zero i))
  exact ⟨c, h.mono (fun seed => by simp) (fun seed => by simp)⟩

-- Degree tightness guards for linear and quadratic round counts.
example : ComputableInDegree
    (PRGStretch.stretch expand (fun n => n + n + 1)) encBits encBits 2 1 := by
  have hcount : ComputableInDegree (fun n : ℕ => n + n + 1) encUnary encUnary 1 1 := by
    fun_prop (disch := first | apply le_refl | lia)
  have h := PRGStretch.computableInDegree_stretch length_expand expand_degree hcount
  fail_if_success
    have : ComputableInDegree
        (PRGStretch.stretch expand (fun n => n + n + 1)) encBits encBits 1 1 := h.mono
  exact h.mono

example (count : ℕ → ℕ) (hcount : ComputableInDegree count encUnary encUnary 2 2) :
    ComputableInDegree (PRGStretch.stretch expand count) encBits encBits 3 2 := by
  have h := PRGStretch.computableInDegree_stretch length_expand expand_degree hcount
  fail_if_success
    have : ComputableInDegree (PRGStretch.stretch expand count) encBits encBits 2 2 := h.mono
  fail_if_success
    have : ComputableInDegree (PRGStretch.stretch expand count) encBits encBits 3 1 := h.mono
  exact h.mono

-- Full-input native stream-cipher encryption.
example {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = s.length + 1) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => List.zipWith Bool.xor
        ((PRGStretch.forwardIterate generator p.2.length p.1).take p.2.length) p.2)
      (encProd encBits encBits) encBits := by
  have hinput : ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1, p.2.length))
      (encProd encBits encBits) (encProd encBits encUnary) := by fun_prop
  have hpad := (PRGStretch.polyTime_take_forwardIterate hgenerator hlen).comp hinput
  exact ComputableInPolyTime.bitsZipWithInput Bool.xor hpad (by fun_prop)

/-! ### Non-explicit pseudorandom generators (Arora–Barak Exercise 16.2) -/

section NonExplicitPRG

open Cslib.Crypto.PRG Cslib.Complexity

-- At seed length `60` the generator expands to `⌈2 ^ 6⌉ = 64` bits and fools every circuit
-- with at most `64 ^ 3` gates.
example : ∃ S : ℕ → ℕ, ∃ G : List Bool → List Bool, S 60 = 64 ∧
    (∀ z : List Bool, z.length = 60 → (G z).length = 64) ∧
    ∀ adversary, IsCircuitTest (S 60 ^ 3) adversary →
      (PRG.wordFamily G S 60).advantage adversary < 1 / 10 := by
  obtain ⟨S, G, hS, -, -, hlen, hG⟩ := exists_generator_advantage_lt
  have h60 : S 60 = 64 := by
    rw [hS 60 (by norm_num)]
    norm_num
  refine ⟨S, G, h60, fun z hz => ?_, hG 60⟩
  rw [hlen, hz, h60]

-- With the hint's `ε = 1 / 10` and the draft's rounding, no generator at all is pseudorandom at
-- seed length one.
example (G : List Bool → List Bool) :
    ∃ adversary, IsCircuitTest (⌈(2 : ℝ) ^ ((1 / 10 : ℝ) * ((1 : ℕ) : ℝ))⌉₊ ^ 3) adversary ∧
      1 / 10 ≤ (PRG.wordFamily G (fun ℓ => ⌈(2 : ℝ) ^ ((1 / 10 : ℝ) * ℓ)⌉₊) 1).advantage
        adversary :=
  exists_isCircuitTest_le_advantage_one (by norm_num) G

end NonExplicitPRG

end CslibFrontierTests.PRGStretch
