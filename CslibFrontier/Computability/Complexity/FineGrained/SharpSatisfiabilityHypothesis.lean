/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CountingExponents
public import CslibFrontier.Computability.Complexity.FineGrained.PowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.CountingPowerSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# The counting Satisfiability Hypothesis

`SharpSH` measures exact model counting in occurring variables, clauses, and literal
occurrences. The fixed-width formulation absorbs the literal count into the clause count.
The proof follows the counting argument of [MITHardnessGroup2026SH, v2, §2.1, Lemma 2.1].
Quantitative sparsification then gives the equivalence with Weak #ETH in the variable count.

The native encoding permits repeated clauses and arbitrarily large binary variable labels.
Running time allows polynomial dependence on the encoded input length. The model count is
over occurring variables. For a declared finite superset of those variables,
`CNF.modelCountOn_eq_mul_modelCount` supplies a factor of two per unused variable, and
`CNF.modelCountOn_denseRelabel` relates the occurring count to a compact declaration.

## Main definitions

* `Cslib.Complexity.SharpSH`: the counting hypothesis for unrestricted CNF.
* `Cslib.Complexity.WeakSharpETH`: the counting hypothesis for #3SAT in the variable count.

## Main results

* `Cslib.Complexity.SharpSAT.exists_linear_size_reduction_toSharpKSAT` and
  `Cslib.Complexity.SharpKSAT.exists_linear_size_reduction_toSharpSAT`: exact-count reductions
  between unrestricted CNF and fixed-width formulas.
* `Cslib.Complexity.SharpSH_iff_SharpKSAT`: the fixed-width size formulation.
* `Cslib.Complexity.SharpSH_iff_WeakSharpETH`: the variable-count formulation for #3SAT.
* `Cslib.Complexity.SH.sharpSH`: the decision hypothesis implies the counting hypothesis.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, §2 and
  §2.1, Lemma 2.1, §2.2, Corollary 2.3, and §2.3, Theorem 2.4.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The counting Satisfiability Hypothesis [MITHardnessGroup2026SH, v2, §2, p. 5]
in the native deterministic multitape model.
It rules out any fixed power saving in the exponent for computing `SharpSAT` from binary
CNF to binary counts, with size given by occurring variables, clauses, and literal occurrences. -/
@[expose] def SharpSH : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ¬ComputableInPowerExpTime SharpSAT encCNF encNat
      (fun φ => φ.numVars + φ.length + φ.vars.length) p

/-- Weak #ETH [MITHardnessGroup2026SH, v2, §2, p. 5] in the native deterministic multitape model.
It rules out a fixed power saving in the number of occurring variables for `SharpThreeSAT`,
allowing a polynomial factor in the binary CNF input length. `SharpThreeSAT` counts assignments
over occurring variables on formulas of width at most three and returns zero outside that width. -/
@[expose] def WeakSharpETH : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ¬ComputableInPowerExpTime SharpThreeSAT encCNF encNat CNF.numVars p

/-- The parsimonious width-three conversion has linear variable-plus-clause size in the
source variable and clause counts and number of literal occurrences. -/
theorem toSharpThreeSAT_size_le (φ : CNF ℕ) :
    (toSharpThreeSAT φ).numVars + (toSharpThreeSAT φ).length ≤
      11 * (φ.numVars + φ.length + φ.vars.length) := by
  have hclauses : (toSharpThreeSAT φ).length ≤ φ.length + 3 * φ.vars.length := by
    rw [toSharpThreeSAT, CNF.relabel, List.length_map, CNF.length_toExact3CNF]
    calc
      _ ≤ (φ.map fun c => 3 * c.length + 1).sum := List.sum_le_sum fun _ _ => by omega
      _ = _ := by
        rw [CNF.length_vars, List.sum_map_add, List.sum_map_mul_left, List.map_const',
          List.sum_replicate_nat]
        omega
  have hvars := (CNF.numVars_le_length_vars (toSharpThreeSAT φ)).trans
    (length_vars_toSharpThreeSAT φ).2
  omega

/-- The width-three compiler preserves the exact count when queried at any width
`k ≥ 3`. Its output variable-plus-clause size is linear in the full CNF size. -/
theorem SharpSAT.exists_linear_size_reduction_toSharpKSAT {k : ℕ} (hk : 3 ≤ k) :
    ∃ (f : CNF ℕ → CNF ℕ) (K : ℕ), ComputableInPolyTime f encCNF encCNF ∧
      SharpKSAT k ∘ f = SharpSAT ∧
      (∀ φ, (((f φ).numVars + (f φ).length : ℕ) + 1 : ℝ) ≤
        (K + 1 : ℝ) * ((φ.numVars + φ.length + φ.vars.length : ℕ) + 1 : ℝ) ^ (1 : ℝ)) := by
  refine ⟨toSharpThreeSAT, 11, computableInPolyTime_toSharpThreeSAT, funext fun φ => ?_, ?_⟩
  · exact (SharpKSAT_of_width fun _ hc =>
      (length_le_three_of_mem_toSharpThreeSAT hc).trans hk).trans (modelCount_toSharpThreeSAT φ)
  · intro φ
    rw [Real.rpow_one]
    have h := toSharpThreeSAT_size_le φ
    exact_mod_cast (by omega : (toSharpThreeSAT φ).numVars + (toSharpThreeSAT φ).length + 1 ≤
      (11 + 1) * (φ.numVars + φ.length + φ.vars.length + 1))

/-- The decision width guard also reduces exact counting. It preserves the formula within
width `k` and gives an unsatisfiable formula otherwise, with linear size in either case. -/
theorem SharpKSAT.exists_linear_size_reduction_toSharpSAT (k : ℕ) :
    ∃ (f : CNF ℕ → CNF ℕ) (K : ℕ), ComputableInPolyTime f encCNF encCNF ∧
      SharpSAT ∘ f = SharpKSAT k ∧
      (∀ φ, (((f φ).numVars + (f φ).length + (f φ).vars.length : ℕ) + 1 : ℝ) ≤
        (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (1 : ℝ)) := by
  obtain ⟨f, K, hf, hmem, hkeep, hsize⟩ := KSAT.exists_linear_size_reduction_toSAT k
  refine ⟨f, K, hf, funext fun φ => ?_, hsize⟩
  change SharpSAT (f φ) = SharpKSAT k φ
  by_cases hw : ∀ c ∈ φ, c.length ≤ k
  · rw [hkeep φ hw, SharpKSAT_of_width hw, SharpSAT]
  · rw [SharpKSAT_of_not_width hw]
    exact Nat.eq_zero_of_not_pos fun hpos => hw (((hmem φ).mpr (SharpSAT.mem_SAT_iff.mpr hpos)).1)

/-- The native counting size formulation [MITHardnessGroup2026SH, v2, §2.1, Lemma 2.1].
For any fixed width `k ≥ 3`, `SharpSH` is
equivalent to the absence of a fixed power saving for `SharpKSAT k` in the number of
occurring variables plus clauses. On wider inputs `SharpKSAT k` returns zero. -/
theorem SharpSH_iff_SharpKSAT {k : ℕ} (hk : 3 ≤ k) :
    SharpSH ↔ ∀ p : ℝ, 0 < p → p < 1 →
      ¬ComputableInPowerExpTime (SharpKSAT k) encCNF encNat (fun φ => φ.numVars + φ.length) p := by
  obtain ⟨f, K, hf, heq, hsize⟩ := SharpSAT.exists_linear_size_reduction_toSharpKSAT hk
  obtain ⟨g, L, hg, heq', hsize'⟩ := SharpKSAT.exists_linear_size_reduction_toSharpSAT k
  constructor
  · intro h p hp hp₁ hsolver
    apply h p hp hp₁
    simpa only [heq, one_mul] using hsolver.comp_polyTime hf (K := K) hsize zero_le_one hp.le
  · intro h p hp hp₁ hsolver
    apply h p hp hp₁
    simpa only [heq', one_mul] using hsolver.comp_polyTime hg (K := L) hsize' zero_le_one hp.le

/-- The counting equivalence of [MITHardnessGroup2026SH, v2, §2.3, Theorem 2.4].
The fixed-width size formulation and disjoint sparsification give the equivalence with
Weak #ETH on the native CNF encoding. The decision equivalence is proved in
`WeakExponentialTimeHypothesis`. -/
theorem SharpSH_iff_WeakSharpETH : SharpSH ↔ WeakSharpETH := by
  rw [SharpSH_iff_SharpKSAT (k := 3) le_rfl]
  constructor
  · intro h p hp hp1 hcount
    apply h p hp hp1
    rw [SharpKSAT_three]
    have hsize (φ : CNF ℕ) :
        (φ.numVars + 1 : ℝ) ≤ (0 + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (1 : ℝ) := by
      rw [zero_add, one_mul, Real.rpow_one]
      exact_mod_cast (show φ.numVars + 1 ≤ φ.numVars + φ.length + 1 by omega)
    have hid : ComputableInPolyTime (id : CNF ℕ → CNF ℕ) encCNF encCNF :=
      ComputableInPolyTime.id'
    simpa only [Function.comp_id, one_mul] using hcount.comp_polyTime
      hid (μA := fun φ => φ.numVars + φ.length)
      (K := 0) (b := 1) (fun φ => by simpa only [id_eq, Nat.cast_zero] using hsize φ)
      zero_le_one hp.le
  · intro h p hp hp1 hcount
    obtain ⟨q, hq, hq1, hcount'⟩ := hcount.SharpKSAT_numVars_of_size (by decide) hp hp1
    exact h q hq hq1 (by simpa only [SharpKSAT_three] using hcount')

/-- The Satisfiability Hypothesis implies its counting counterpart
[MITHardnessGroup2026SH, v2, §2, p. 5]. Testing the binary model count for positivity preserves
the exponent power because the count has polynomially bounded bit length. -/
theorem SH.sharpSH (h : SH) : SharpSH := by
  rintro p hp hp₁ ⟨C, e, hcount⟩
  obtain ⟨d, hdec⟩ := DecidableInTimeO.of_computableInTimeO_polyBounded
    (fun _ => by positivity) hcount polyBounded_length_encNat_SharpSAT
    ComputableInPolyTime.binary_pos
  rw [(Set.ext fun _ => by simp [SharpSAT.mem_SAT_iff] :
    {φ | decide (0 < SharpSAT φ) = true} = SAT)] at hdec
  exact h p hp hp₁ ⟨C, d, hdec⟩

end Cslib.Complexity
