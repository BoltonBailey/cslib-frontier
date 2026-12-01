/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.SharpSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.FineGrained.CountingPowerSearch

/-!
# The randomized Satisfiability Hypothesis

The bounded-error decision hypothesis of [MITHardnessGroup2026SH, v2, §7] implies its deterministic
counterpart. The fixed-width size formulation and exponent transfer preserve the seed error
bound through a single deterministic reduction. The variable-count equivalences amplify the
leaf solvers and combine their decisions using a shared seed across sparsification branches.
Exact counting uses parsimonious reductions for the size formulation and sums the disjoint
leaf counts after plurality amplification.

## Main definitions

* `Cslib.Complexity.rSH`: the bounded-error decision Satisfiability Hypothesis.
* `Cslib.Complexity.WeakRKETH` and `Cslib.Complexity.WeakRETH`: the decision variable-count
  hypotheses.
* `Cslib.Complexity.rSharpSH` and `Cslib.Complexity.WeakRSharpETH`: the randomized counting
  hypotheses in full CNF size and the width-three variable count.

## Main results

* `Cslib.Complexity.rSH.sh`: randomized SH implies deterministic SH.
* `Cslib.Complexity.rSH_iff_KSAT`: the fixed-width formula-size formulation.
* `Cslib.Complexity.rSH_iff_WeakRKETH` and `Cslib.Complexity.rSH_iff_WeakRETH`: the
  fixed-width variable-count equivalences.
* `Cslib.Complexity.rSharpSH_iff_SharpKSAT` and `Cslib.Complexity.rSharpSH_iff_WeakRSharpETH`:
  the randomized exact counting equivalences in formula size and variable count.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_of_reduction`: exponent transfer
  to bounded-error promise solvers under randomized SH.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, §7.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

/-- The randomized Satisfiability Hypothesis [MITHardnessGroup2026SH, v2, §7, p. 10].
It rules out any fixed power saving for unrestricted CNF satisfiability with two-sided error
at most `1 / 3`. The bound holds for every seed and measures occurring variables, clauses
and literal occurrences, with polynomial overhead in the native binary input length. -/
@[expose] def rSH : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ¬SolvesWithErrorInPowerExpTime (ofSet SAT) encCNF ErrorModel.bounded
      (fun φ => φ.numVars + φ.length + φ.vars.length) p

/-- The randomized Satisfiability Hypothesis implies SH. -/
theorem rSH.sh (h : rSH) : SH :=
  fun p hp hp₁ hdet =>
    h p hp hp₁ (solvesWithErrorInPowerExpTime_deterministic_iff.mpr hdet
      |>.mono_error (ErrorModel.deterministic_le ErrorModel.bounded))

/-- The randomized size formulation of [MITHardnessGroup2026SH, v2, §2.1, Lemma 2.1,
and §7, Theorem 7.1(a) proof]. For each fixed width `k ≥ 3`, randomized SH is equivalent to
the absence of bounded-error solvers with a fixed power saving in the number of occurring
variables plus clauses. Inputs exceeding the width bound are rejected. -/
theorem rSH_iff_KSAT {k : ℕ} (hk : 3 ≤ k) :
    rSH ↔ ∀ p : ℝ, 0 < p → p < 1 →
      ¬SolvesWithErrorInPowerExpTime (ofSet (KSAT k)) encCNF ErrorModel.bounded
        (fun φ => φ.numVars + φ.length) p := by
  obtain ⟨f, K, hf, hmem, hsize⟩ := SAT.exists_linear_size_reduction_toKSAT hk
  obtain ⟨g, L, hg, hmem', _, hsize'⟩ := KSAT.exists_linear_size_reduction_toSAT k
  constructor
  · intro h p hp hp₁ hsolver
    apply h p hp hp₁
    simpa only [one_mul] using hsolver.of_polyTime_promiseReduction (A := ofSet SAT) hf
      (fun φ hφ => (hmem φ).mp hφ) (fun φ hφ => mt (hmem φ).mpr hφ)
      (K := K) hsize zero_le_one hp.le
  · intro h p hp hp₁ hsolver
    apply h p hp hp₁
    simpa only [one_mul] using hsolver.of_polyTime_promiseReduction (A := ofSet (KSAT k)) hg
      (fun φ hφ => (hmem' φ).mp hφ) (fun φ hφ => mt (hmem' φ).mpr hφ)
      (K := L) hsize' zero_le_one hp.le

/-- Weak randomized `k`-ETH rules out any fixed power saving in the number of occurring
variables for width-`k` SAT with two-sided error at most one third. The time bound includes a
polynomial factor in the original binary encoding. This is the native variable-count form of
[MITHardnessGroup2026SH, v2, §7, Theorem 7.1(a)]. -/
@[expose] def WeakRKETH (k : ℕ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ¬SolvesWithErrorInPowerExpTime (ofSet (KSAT k)) encCNF ErrorModel.bounded CNF.numVars p

/-- Weak randomized ETH is the width-three instance of weak randomized `k`-ETH. -/
abbrev WeakRETH : Prop := WeakRKETH 3

private theorem numVars_le_formulaSize (φ : CNF ℕ) :
    (φ.numVars + 1 : ℝ) ≤
      (↑(0 : ℕ) + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (1 : ℝ) := by
  rw [Nat.cast_zero, zero_add, one_mul, Real.rpow_one]
  exact_mod_cast Nat.add_le_add_right (Nat.le_add_right φ.numVars φ.length) 1

/-- For every fixed width at least three, the randomized Satisfiability Hypothesis is
equivalent to weak randomized `k`-ETH [MITHardnessGroup2026SH, v2, §7, Theorem 7.1(a)].
Both directions use the native worst-case time and bounded-error predicates. -/
theorem rSH_iff_WeakRKETH {k : ℕ} (hk : 3 ≤ k) : rSH ↔ WeakRKETH k := by
  rw [rSH_iff_KSAT hk]
  constructor
  · intro h p hp hp₁ hsolver
    apply h p hp hp₁
    simpa only [one_mul] using hsolver.of_polyTime_promiseReduction (A := ofSet (KSAT k)) (r := id)
      ComputableInPolyTime.id' (fun _ ha => ha) (fun _ ha => ha)
      (K := 0) numVars_le_formulaSize zero_le_one hp.le
  · intro h p hp hp₁ hsolver
    obtain ⟨q, hq, hq₁, hqsolver⟩ :=
      hsolver.KSAT_numVars_of_size ((by decide : 2 ≤ 3).trans hk) hp hp₁
    exact h q hq hq₁ hqsolver

/-- The width-three equivalence in [MITHardnessGroup2026SH, v2, §7, Theorem 7.1(a)]. -/
theorem rSH_iff_WeakRETH : rSH ↔ WeakRETH :=
  rSH_iff_WeakRKETH (k := 3) le_rfl

/-- The randomized exponent transfer of [MITHardnessGroup2026SH, v2, §7, Theorem 7.1(b)],
with a promise problem as target. Under randomized SH, a deterministic reduction from 3SAT
of power `q < 1` and parameter blowup `O(s ^ (b + η))` for every `η > 0` rules out power
`p > 0` with `b * p < 1`. The source size `s` counts occurring variables plus clauses, and
the bounds include polynomial factors in the encoded input lengths. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_of_reduction (hSH : rSH)
    {β : Type} {enc : β ↪ List Bool} {B : PromiseProblem β} {μ : β → ℕ}
    {f : CNF ℕ → β} {q b p : ℝ} (hq : q < 1) (hb : 0 < b) (hp : 0 < p) (hbp : b * p < 1)
    (hf : ComputableInPowerExpTime f encCNF enc (fun φ => φ.numVars + φ.length) q)
    (hyes : ∀ φ ∈ ThreeSAT, f φ ∈ B.yes) (hno : ∀ φ ∉ ThreeSAT, f φ ∈ B.no)
    (hsize : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ φ,
      (μ (f φ) + 1 : ℝ) ≤ (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (b + η)) :
    ¬SolvesWithErrorInPowerExpTime B enc ErrorModel.bounded μ p := by
  intro h
  obtain ⟨η, hη, hηp⟩ := exists_pos_add_mul_lt_one hp hbp
  obtain ⟨K, hK⟩ := hsize η hη
  exact (rSH_iff_KSAT (k := 3) le_rfl).mp hSH (max q ((b + η) * p))
    (lt_max_of_lt_right (mul_pos (add_pos hb hη) hp)) (max_lt hq hηp)
    (h.of_promiseReduction (A := ofSet ThreeSAT) hf hyes hno (K := K) hK hp.le)

/-- The randomized counting Satisfiability Hypothesis [MITHardnessGroup2026SH, v2, §7, p. 10].
It rules out bounded-error exact counting with a fixed power saving for unrestricted CNF.
The exact count and size use occurring variables, as in `SharpSH`. Time is worst-case over the
seed and includes a polynomial in the original binary encoding length. -/
@[expose] def rSharpSH : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ¬ComputesWithErrorInPowerExpTime SharpSAT encCNF encNat (1 / 3)
      (fun φ => φ.numVars + φ.length + φ.vars.length) p

/-- Weak randomized #ETH for width-three CNF in the variable count
[MITHardnessGroup2026SH, v2, §7, Theorem 7.1(a)]. The output must equal the exact
occurring-variable count with probability at least `2 / 3`. The exponent measures those
variables, and the polynomial factor charges the original binary encoding length. -/
@[expose] def WeakRSharpETH : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ¬ComputesWithErrorInPowerExpTime SharpThreeSAT encCNF encNat (1 / 3) CNF.numVars p

/-- The fixed-width size formulation of the randomized counting hypothesis
[MITHardnessGroup2026SH, v2, §7, proof of Theorem 7.1(a)]. The deterministic reductions
preserve the entire count and therefore the probability of a correct answer. -/
theorem rSharpSH_iff_SharpKSAT {k : ℕ} (hk : 3 ≤ k) :
    rSharpSH ↔ ∀ p : ℝ, 0 < p → p < 1 →
      ¬ComputesWithErrorInPowerExpTime (SharpKSAT k) encCNF encNat (1 / 3)
        (fun φ => φ.numVars + φ.length) p := by
  obtain ⟨f, K, hf, heq, hsize⟩ := SharpSAT.exists_linear_size_reduction_toSharpKSAT hk
  obtain ⟨g, L, hg, heq', hsize'⟩ := SharpKSAT.exists_linear_size_reduction_toSharpSAT k
  constructor
  · intro h p hp hp₁ hsolver
    apply h p hp hp₁
    simpa only [heq, one_mul] using
      hsolver.of_polyTime_reduction hf (K := K) hsize zero_le_one hp.le
  · intro h p hp hp₁ hsolver
    apply h p hp hp₁
    simpa only [heq', one_mul] using
      hsolver.of_polyTime_reduction hg (K := L) hsize' zero_le_one hp.le

/-- The counting equivalence in [MITHardnessGroup2026SH, v2, §7, Theorem 7.1(a)].
The size-to-variable direction uses disjoint sparsification and a shared seed for the amplified
leaf counters. The paper measures declared variables, including unused ones (v2, footnote 2).
Here the endpoints measure and count over occurring variables. The sparsification proof declares
exactly the densely relabeled occurring variables at the root and preserves that range at every
leaf. The time bound includes a polynomial in the original encoded length. -/
theorem rSharpSH_iff_WeakRSharpETH : rSharpSH ↔ WeakRSharpETH := by
  rw [rSharpSH_iff_SharpKSAT (k := 3) le_rfl]
  constructor
  · intro h p hp hp₁ hsolver
    apply h p hp hp₁
    rw [SharpKSAT_three]
    simpa only [Function.comp_id, one_mul] using hsolver.of_polyTime_reduction
      (r := id) (ComputableInPolyTime.id' : ComputableInPolyTime id encCNF encCNF)
      (K := 0) numVars_le_formulaSize zero_le_one hp.le
  · intro h p hp hp₁ hsolver
    obtain ⟨q, hq, hq₁, hcount⟩ := hsolver.SharpKSAT_numVars_of_size (by decide) hp hp₁
    exact h q hq hq₁ (by simpa only [SharpKSAT_three] using hcount)

end Cslib.Complexity
