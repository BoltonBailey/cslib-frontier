/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.ManyListTransfer
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.SourceTransfer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Signed
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.UniformSignedReplay
import Mathlib.Tactic.Positivity

/-!
# Polynomial-size universal signed verifier and element-distinctness reductions

This module provides two conditional wiring steps for
[#8448](https://github.com/cslib-community/cslib-frontier/issues/8448):

1. **Polynomial-size universal signed verifier:** compiles the polynomial-time signed replay
   evaluator `Turing.MultiTapeTM.Universal.Signed.computableInPolyTime_signedWordVerdict` into a
   single polynomial-size two-output Boolean circuit family
   `ver ℓ : Circuit (fullSignature 2 Bool) (ℓ + ℓ ^ 100) 2` whose signed path count over any
   commutative ring `R` equals `(universalCount (List.ofFn x) : R)`. This eliminates the
   verifier-circuit existential from
   `SourceTransfer.exists_bounds_of_exact_compiler_of_hard_verifier`,
   yielding `exists_bounds_of_exact_compiler_of_hard_universalCount` directly on `universalCount`.
2. **Conditional element-distinctness reduction from `TaggedPermutationHard`:** combines
   `ManyListTransfer.exists_batchVolume_lower_of_taggedPermutation_lower`,
   `VolumeToSize.eventual_complexity_of_single_copy_volume`, and
   `VolumeToSize.eventually_gt_mul_of_log_power` over any commutative ring `R`, leaving
   `TaggedPermutationHard R` open in `#8448` / `#9127`.

## Main results

* `exists_universalSignedVerifier`: constructs the polynomial-size two-output Boolean circuit
  family whose `signedPathCount` computes `universalCount` over every commutative ring.
* `HasHardUniversalCountBatches` and `hasHardUniversalCountBatches_of_large_batch`: hardness
  interface directly on `universalCount`, independent of any verifier circuit choice.
* `exists_bounds_of_exact_compiler_of_hard_universalCount`: discharges the verifier-circuit
  existential in `SourceTransfer.exists_bounds_of_exact_compiler_of_hard_verifier`.
* `elementDistinctness_circuit_lower_bound_of_taggedHard`: conditional step deriving the joint
  batch-volume lower bound, the `c * N * (log₂ N)^ε` unrestricted full-binary circuit size lower
  bound, and eventual superlinearity from `TaggedPermutationHard R` (open in `#8448` / `#9127`).
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Filter Frontier Turing.MultiTapeTM Turing.MultiTapeTM.Universal
  Turing.MultiTapeTM.Universal.Signed

/-- **Polynomial-size universal signed verifier circuit family.** There is a single family of
two-output full-binary Boolean circuits `ver ℓ` on `ℓ + ℓ ^ 100` inputs of polynomial size
whose `signedPathCount` over every commutative ring `R` equals `(universalCount (List.ofFn x) : R)`
for every input word `x : Fin ℓ → Bool`. -/
public theorem exists_universalSignedVerifier :
    ∃ (ver : (ℓ : ℕ) → Circuit (fullSignature 2 Bool) (ℓ + ℓ ^ 100) 2) (A : ℕ),
      (∀ᶠ ℓ : ℕ in atTop, ℓ + ℓ ^ 100 + (ver ℓ).size + 1 ≤ ℓ ^ A) ∧
      ∀ (R : Type*) [CommRing R] (ℓ : ℕ) (x : Fin ℓ → Bool),
        signedPathCount R (ver ℓ) x = (universalCount (List.ofFn x) : R) := by
  have hbit (pred : SignType → Bool) :
      ∃ (d : ℕ) (C : (ℓ : ℕ) → Circuit (fullSignature 2 Bool) (ℓ + ℓ ^ 100) 1),
        (∀ᶠ ℓ : ℕ in atTop, (C ℓ).size ≤ ℓ ^ d) ∧
        ∀ (ℓ : ℕ) (x : Fin ℓ → Bool) (y : Fin (ℓ ^ 100) → Bool),
          (C ℓ).eval fullInterpretation (Fin.append x y) 0 =
            pred (signedWordVerdict (List.ofFn x) (List.ofFn y)) := by
    obtain ⟨q, hq, hC⟩ := Boolean.exists_fullBinary_circuits_of_polyTime
      ((ComputableInPolyTime.of_finite (encIn := encSign) pred).comp
        computableInPolyTime_signedWordVerdict) (p := fun n => n ^ 100) (by fun_prop)
    obtain ⟨d, hd⟩ := hq
    choose C hCsize hCeval using hC
    refine ⟨d, C, ?_, fun ℓ x y => ?_⟩
    · filter_upwards [hd] with ℓ hℓ
      exact (hCsize ℓ).trans hℓ
    · simpa only [Function.comp_def, Fin.append_left, Fin.append_right] using
        hCeval ℓ (Fin.append x y)
  obtain ⟨d₀, C₀, hbd₀, hev₀⟩ := hbit (fun z => decide (z = .pos))
  obtain ⟨d₁, C₁, hbd₁, hev₁⟩ := hbit (fun z => decide (z = .neg))
  let m := max 100 (max d₀ d₁)
  refine ⟨fun ℓ => (C₀ ℓ).append (C₁ ℓ), m + 1, ?_, fun R _ ℓ x => ?_⟩
  · filter_upwards [hbd₀, hbd₁, eventually_ge_atTop 5] with ℓ h₀ h₁ h5
    have h1 : 1 ≤ ℓ := by omega
    have hℓm : ℓ ≤ ℓ ^ m := Nat.le_self_pow (by omega : m ≠ 0) ℓ
    have h100 : ℓ ^ 100 ≤ ℓ ^ m := Nat.pow_le_pow_right h1 (le_max_left ..)
    have hd0 : ℓ ^ d₀ ≤ ℓ ^ m :=
      Nat.pow_le_pow_right h1 ((le_max_left d₀ d₁).trans (le_max_right ..))
    have hd1 : ℓ ^ d₁ ≤ ℓ ^ m :=
      Nat.pow_le_pow_right h1 ((le_max_right d₀ d₁).trans (le_max_right ..))
    have h1m : 1 ≤ ℓ ^ m := Nat.one_le_pow m ℓ h1
    have hsum : ℓ + ℓ ^ 100 + ((C₀ ℓ).size + (C₁ ℓ).size) + 1 ≤ 5 * ℓ ^ m := by omega
    calc
      ℓ + ℓ ^ 100 + ((C₀ ℓ).append (C₁ ℓ)).size + 1
        = ℓ + ℓ ^ 100 + ((C₀ ℓ).size + (C₁ ℓ).size) + 1 := by simp [Circuit.size_append]
      _ ≤ 5 * ℓ ^ m := hsum
      _ ≤ ℓ * ℓ ^ m := Nat.mul_le_mul_right _ h5
      _ = ℓ ^ (m + 1) := (pow_succ' ℓ m).symm
  · have hstep (y : Fin (ℓ ^ 100) → Bool) :
        let out := ((C₀ ℓ).append (C₁ ℓ)).eval fullInterpretation (Fin.append x y)
        ((if out 0 then (1 : R) else 0) - (if out 1 then 1 else 0)) =
          ((signedWordVerdict (List.ofFn x) (List.ofFn y) : ℤ) : R) := by
      dsimp only
      rw [Circuit.eval_append]
      let a := (C₀ ℓ).eval fullInterpretation (Fin.append x y)
      let b := (C₁ ℓ).eval fullInterpretation (Fin.append x y)
      change (if Fin.append a b (Fin.castAdd 1 0) then (1 : R) else 0) -
          (if Fin.append a b (Fin.natAdd 1 0) then 1 else 0) = _
      rw [Fin.append_left, Fin.append_right]
      simp only [a, b, hev₀ ℓ x y, hev₁ ℓ x y]
      cases signedWordVerdict (List.ofFn x) (List.ofFn y) <;> simp
    calc
      signedPathCount R ((C₀ ℓ).append (C₁ ℓ)) x
        = ∑ y : Fin (ℓ ^ 100) → Bool,
            ((signedWordVerdict (List.ofFn x) (List.ofFn y) : ℤ) : R) :=
          Finset.sum_congr rfl fun y _ => hstep y
      _ = ((∑ y : Fin (ℓ ^ 100) → Bool,
            (signedWordVerdict (List.ofFn x) (List.ofFn y) : ℤ)) : ℤ) := by
          rw [Int.cast_sum]
      _ = (universalCount (List.ofFn x) : R) := by
          rw [sum_signedWordVerdict, universalCount, List.length_ofFn]

/-- Hardness of joint batches of the universal clocked signed counting table `universalCount`
over `R`, stated directly without any verifier-circuit existential. -/
@[expose] public def HasHardUniversalCountBatches (R : Type) [CommRing R] (δ ξ : ℝ) : Prop :=
  ∀ᶠ ℓ : ℕ in atTop, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) →
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
      (N : OpenBitNetwork R (Fin j × Fin ℓ) V E), N.Trivalent →
      (∀ z, N.contraction z =
        ∏ i : Fin j, (universalCount (List.ofFn fun k => z (i, k)) : R)) →
      (j : ℝ) * (ℓ : ℝ) ^ (1 + δ) < N.volume

/-- One sufficiently hard large batch of `universalCount` with a unit entry implies
`HasHardUniversalCountBatches` over the entire exponential batch window. -/
public theorem hasHardUniversalCountBatches_of_large_batch (R : Type) [CommRing R] {δ ξ : ℝ}
    (hard : ∀ᶠ ℓ : ℕ in atTop, ∃ (k : ℕ) (a : Fin ℓ → Bool),
      (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) ≤ k ∧ IsUnit (universalCount (List.ofFn a) : R) ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
        (N : OpenBitNetwork R (Fin k × Fin ℓ) V E), N.Trivalent →
        (∀ z, N.contraction z =
          ∏ i : Fin k, (universalCount (List.ofFn fun l => z (i, l)) : R)) →
        2 * (k : ℝ) * (ℓ : ℝ) ^ (1 + δ) ≤ N.volume) :
    HasHardUniversalCountBatches R δ ξ := by
  obtain ⟨ver, _, _, hver⟩ := exists_universalSignedVerifier
  have hvb : HasHardVerifierBatches R ver δ ξ := by
    refine hasHardVerifierBatches_of_large_batch R ver ?_
    filter_upwards [hard] with ℓ ⟨k, a, hk, ha, hlow⟩
    refine ⟨k, a, hk, by rwa [hver R ℓ a], fun V E _ _ _ N hN hc => ?_⟩
    exact hlow V E N hN fun z => (hc z).trans (Finset.prod_congr rfl fun i _ => hver R ℓ _)
  filter_upwards [hvb] with ℓ hℓ j hj hjmax V E _ _ _ N hN hc
  exact hℓ j hj hjmax V E N hN fun z =>
    (hc z).trans (Finset.prod_congr rfl fun i _ => (hver R ℓ _).symm)

/-- Conditional transfer from the exact tagged compiler and batch hardness of `universalCount`
(with the verifier-circuit existential discharged by `exists_universalSignedVerifier`) to the
joint batch-volume and unrestricted superlinear circuit lower bounds for element distinctness. -/
public theorem exists_bounds_of_exact_compiler_of_hard_universalCount (K : Type) [Field K]
    (compiler : PartyTensor.HasPorts K →
      ∃ (a κ : ℝ) (C : ℕ), 0 < a ∧ HasExactTaggedCompiler K a κ C)
    (hard : PartyTensor.HasPorts K → ∃ δ ξ : ℝ, 0 < δ ∧ 0 < ξ ∧
      HasHardUniversalCountBatches K δ ξ) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      (∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 ^ w →
        (t * listBits w : ℕ) * (w : ℝ) ^ ε < batchVolume K w t) ∧
      (∀ᶠ m : ℕ in atTop, let N := m * (2 * Nat.clog 2 m)
        c * N * (Real.logb 2 N) ^ ε <
          complexity (fullInterpretation (k := 2))
            (single (elementDistinctness m (2 * Nat.clog 2 m)))) ∧
      ∀ A : ℝ, ∀ᶠ m : ℕ in atTop, A * (m * (2 * Nat.clog 2 m) : ℕ) <
        complexity (fullInterpretation (k := 2))
          (single (elementDistinctness m (2 * Nat.clog 2 m))) := by
  refine exists_bounds_of_exact_compiler_of_hard_verifier K compiler fun hports => ?_
  obtain ⟨δ, ξ, hδ, hξ, hh⟩ := hard hports
  obtain ⟨ver, A, hpoly, hver⟩ := exists_universalSignedVerifier
  refine ⟨fun ℓ => ℓ ^ 100, ver, δ, ξ, A, hδ, hξ, hpoly, ?_⟩
  filter_upwards [hh] with ℓ hℓ j hj hjmax V E _ _ _ N hN hc
  exact hℓ j hj hjmax V E N hN fun z =>
    (hc z).trans (Finset.prod_congr rfl fun i _ => hver K ℓ _)

/-- Conditional reduction step for the superlinear element-distinctness Boolean circuit lower
bound (`#8448`): given `TaggedPermutationHard R` over a commutative ring `R` (which remains open
in `#8448` / `#9127`), every unrestricted full-binary Boolean circuit computing
`elementDistinctness m (2 * ⌈log₂ m⌉)` on `N = m * (2 * ⌈log₂ m⌉)` input bits requires strictly
more than `c * N * (log₂ N)^ε` gates for all sufficiently large `m`, and the minimum circuit
complexity eventually exceeds every linear multiple of `N`. -/
public theorem elementDistinctness_circuit_lower_bound_of_taggedHard (R : Type) [CommRing R]
    (hard : TaggedPermutationHard R) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      (∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 ^ w →
        (t * listBits w : ℕ) * (w : ℝ) ^ ε < batchVolume R w t) ∧
      (∀ᶠ m : ℕ in atTop, let k := 2 * Nat.clog 2 m
        let N := m * k
        ∀ C : Circuit (fullSignature 2 Bool) N 1,
          C.Computes fullInterpretation (single (elementDistinctness m k)) →
          c * N * (Real.logb 2 N) ^ ε < C.size) ∧
      ∀ A : ℝ, ∀ᶠ m : ℕ in atTop, A * (m * (2 * Nat.clog 2 m) : ℕ) <
        complexity (fullInterpretation (k := 2))
          (single (elementDistinctness m (2 * Nat.clog 2 m))) := by
  obtain ⟨ε, hε, hvol⟩ := exists_batchVolume_lower_of_taggedPermutation_lower hard
  have hgates := eventual_complexity_of_single_copy_volume R (a := 1) hε zero_lt_one (by
    filter_upwards [hvol] with w h
    intro V E _ _ _ N hN hD
    have hM := batchVolume_one_le (w := w) hN hD
    have h' := (h 1 (by decide) Nat.one_le_two_pow).le.trans (Nat.cast_le.mpr hM)
    simpa only [one_mul] using h')
  refine ⟨ε, 1 / (64 * 4 ^ ε), hε, by positivity, hvol, ?_,
    eventually_gt_mul_of_log_power hε (by positivity) hgates⟩
  filter_upwards [hgates] with m hm
  dsimp only
  intro C hc
  exact lt_of_lt_of_le hm (Nat.cast_le.mpr (complexity_le_of_computes C hc))

end Cslib.Circuits.Boolean.ElementDistinctness
