/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearReduction
public import Cslib.Computability.Circuit.Full
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearSize
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.TableauReduction
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.FineGrained.CircuitLowerBoundBudget
import CslibFrontier.Computability.Circuit.Boolean.BitBlast
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.SqrtLog
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.SqrtLog.LowerBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.GCongr

/-!
# Infinitely often, a language in `E ^ NP` needs more than `c n √log n` gates

`exists_mem_ENP_frequently_lt_circuitComplexity` proves Corollary 1.4 of [OpenAI2026ETH]
(p. 3, proof in Appendix C.1, pp. 51–52, revision 25 October 2026). Noninput gates have
arbitrary Boolean truth tables of fan-in at most two and unrestricted fan-out. The language
and positive coefficient are fixed before the infinitely many lengths.

The proof uses the fixed-density counting algorithm via
`ContractionCounting.exists_circuitSatCounter_sizeBudget`. It follows the witness-circuit
argument of [Williams2010], Theorem 6.1, with the library's multitape tableau in place of
the manuscript's local reduction. The checker costs three copies of the guessed circuit and
linearly many further gates. Its counting exponent is measured against the original input
length, so linear clause-address width suffices. The witness language is the canonical SAT
assignment at the framed length `(delimit x).length + R.variableBits x`, which can vary
between instances of the same length. A constant-factor simulation transfers the separation
from De Morgan gates to all binary gates.

## References

* [OpenAI2026ETH], Corollary 1.4, equation (1.2), and Appendix C.1.
* [Williams2010], Theorem 6.1, author's full version of May 4, 2010.
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Cslib Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Filter
open Cslib.ForMathlib.Nat (mul_sqrt_logb_div_lt_of_div_lt)

private theorem framed_size_le_budget {K d n m v : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hdn : d ≤ n) (hn : 512 ≤ n)
    (hm : 0 < m) (hframe : m ≤ d * n)
    (hv : (v : ℝ) ≤ (m : ℝ) * Real.sqrt (Real.logb 2 m) / (2 * (K : ℝ) * d)) :
    v ≤ n * Nat.sqrt (Nat.log 2 (n + 2)) / K := by
  by_contra! h
  have hstrict := mul_sqrt_logb_div_lt_of_div_lt hK hd hdn hn h
  have hm' : (m : ℝ) ≤ ((d * n : ℕ) : ℝ) := by exact_mod_cast hframe
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hm : (0 : ℝ) < m) hm'
  have hmul := mul_le_mul hm' (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _) (by positivity)
  exact (not_lt_of_ge (hv.trans (div_le_div_of_nonneg_right hmul (by positivity)))) hstrict

/-- The framed witness slices are eventually small only if one gate budget, with a
constant for the finitely many exceptions, covers all of them. -/
private theorem exists_witness_budget {H : Set (List Bool)} (R : LinearReduction H)
    {K : ℕ} (hK : 0 < K)
    (hsmall : ∀ᶠ m : ℕ in atTop, (complexity interpretation
      (single (R.witnessLanguage.slice m)) : ℝ) ≤
        m * Real.sqrt (Real.logb 2 m) / (2 * (K : ℝ) * (2 * R.lin + 3 : ℕ))) :
    ∃ B : ℕ, ∀ x : List Bool, complexity interpretation (single
      (R.witnessLanguage.slice ((delimit x).length + R.variableBits x))) ≤
        x.length * Nat.sqrt (Nat.log 2 (x.length + 2)) / K + B := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hsmall
  let d := 2 * R.lin + 3
  let T := max M (max d 512)
  let f := fun m => complexity interpretation (single (R.witnessLanguage.slice m))
  refine ⟨(Finset.range (d * (T + 1) + 1)).sup f, fun x => ?_⟩
  let n := x.length
  let m := (delimit x).length + R.variableBits x
  have hlen : m = 2 * n + 1 + R.variableBits x := by simp only [m, n, length_delimit]
  have hvar : R.variableBits x ≤ R.lin * n + R.lin := R.variableBits_le x
  have hm : 0 < m := by omega
  change f m ≤ n * _ / K + _
  by_cases ht : T ≤ n
  · have hdn : d ≤ n := le_trans (by simp [T]) ht
    have hn : 512 ≤ n := le_trans (by simp [T]) ht
    have hf : m ≤ d * n := by
      dsimp [d]
      nlinarith [Nat.le_mul_of_pos_right R.lin (by omega : 0 < n)]
    have hMm : M ≤ m := (le_max_left M _).trans (ht.trans (by omega))
    exact (framed_size_le_budget hK (by dsimp [d]; omega) hdn hn hm hf (hM m hMm)).trans
      (Nat.le_add_right _ _)
  · have hmT : m < d * (T + 1) + 1 := by
      have h := Nat.mul_le_mul_left R.lin (show n ≤ T by omega)
      dsimp [d]
      nlinarith
    exact (Finset.le_sup (f := f) (Finset.mem_range.2 hmT)).trans (Nat.le_add_left _ _)

private theorem witnessLanguage_frequently_hard {H : Set (List Bool)} (R : LinearReduction H)
    {k : ℕ} (hH : H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k)) :
    ∃ a : ℝ, 0 < a ∧ ∃ᶠ m : ℕ in atTop, a * (m * Real.sqrt (Real.logb 2 m)) <
      complexity interpretation (single (R.witnessLanguage.slice m)) := by
  obtain ⟨count, T, S, A, e, _, hcount, hO, _, hbudget⟩ :=
    ContractionCounting.exists_circuitSatCounter_sizeBudget Boolean.encOp interpretation
  let K := 12 * (A + 1)
  let d := 2 * R.lin + 3
  have hK : 0 < K := by dsimp [K]; omega
  have hd : 0 < d := by dsimp [d]; omega
  refine ⟨(2 * (K : ℝ) * d)⁻¹, by positivity, ?_⟩
  by_contra h
  have hevent := not_frequently.1 h
  obtain ⟨B, hB⟩ := exists_witness_budget R hK (hevent.mono fun m hm => by
    simpa only [not_lt, div_eq_inv_mul, d] using hm)
  let b := fun n => n * Nat.sqrt (Nat.log 2 (n + 2)) / K
  let s := fun x : List Bool => b x.length + B + 2
  have heq := R.smallWitnessLanguage_eq_of_slice_complexity_le (s := s) fun x _ =>
    Nat.add_le_add_right (hB x) 2
  have hb : ComputableInPolyTime (fun x : List Bool => b x.length) encBits encUnary :=
    (ComputableInPolyTime.unary_mul_sqrt_log_two_div K).comp ComputableInPolyTime.length_bits
  have hs : ComputableInPolyTime s encBits encUnary := by
    exact (hb.unary_add' (.const B)).unary_add' (.const 2)
  let D := R.lin + 3 * B + 23
  have hsize (x : List Bool) :
      (R.decoder x).size + 3 * s x + 17 ≤ 3 * b x.length + D * (x.length + 1) := by
    have := R.size_decoder_le x
    dsimp [s, D]
    nlinarith [Nat.zero_le (B * x.length)]
  have hpoly (n : ℕ) : b n ≤ n * (n + 2) :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ <|
      (Nat.sqrt_le_self _).trans (Nat.log_le_self 2 _))
  obtain ⟨E, hE, henc⟩ := exists_polynomiallyBounded_length_encCircuit 1
    (q := fun n => R.lin * n + R.lin) (g := fun n => 3 * (n * (n + 2)) + D * (n + 1))
    (by fun_prop) (by fun_prop)
  let N := 2 ^ ((8 * A * (D + 1)) ^ 2)
  let t := fun n => 2 ^ (max n N / 2) * (E n + 1) ^ e
  have ht (x : List Bool) (c : Σ i, Circuit signature i 1) (hq : c.1 = R.addressBits x)
      (hc : c.2.size ≤ (R.decoder x).size + 3 * s x + 17) : T c ≤ t (encBits x).length := by
    let n := x.length
    let u := max n N
    have hnu : n ≤ u := le_max_left _ _
    have hNu : N ≤ u := le_max_right _ _
    have hu : 1 ≤ u := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hNu
    have hsqrt : 8 * A * (D + 1) ≤ Nat.sqrt (Nat.log 2 (u + 2)) :=
      Nat.le_sqrt'.2 (Nat.le_log_of_pow_le one_lt_two (hNu.trans (by omega)))
    have hbu : b n ≤ b u := Nat.div_le_div_right (Nat.mul_le_mul hnu
      (Nat.sqrt_log_two_mono (Nat.add_le_add_right hnu 2)))
    have hh : c.2.size ≤ 3 * b n + D * (n + 1) := hc.trans (hsize x)
    have hlen := henc n c (hq ▸ R.addressBits_le x)
      (hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hpoly n)) _))
    exact (hbudget D u hu hsqrt c (hh.trans (by
      change 3 * b n + D * (n + 1) ≤ 3 * b u + D * (u + 1)
      gcongr))).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) e))
  have hdec := ComputableInOWithOutput.not' (ComputableInDegree.natIsZero.inO_one.comp_linear hO)
  have hspec (c : Σ i, Circuit signature i 1) :
      (!(decide (count c = 0))) = true ↔ c ∈ CircuitSAT := by
    rw [hcount, mem_CircuitSAT, ← Circuit.satCount_pos_iff]
    simp [Nat.pos_iff_ne_zero]
  obtain ⟨p, hp, hmem⟩ := smallWitnessLanguage_mem_NTIME_of_polyTime
    R.addressBits_polyTime R.variableBits_polyTime hs R.decoder_polyTime hdec hspec ht
  rw [heq] at hmem
  apply hH (NTIME_mono_of_eventually_le _ hmem)
  have henv := hp.eventually_add_two_pow_half_mul_le_div_pow
    (q := fun n => (E n + 1) ^ e) (by fun_prop) k
  filter_upwards [eventually_ge_atTop N, henv] with n hn hbound
  simpa only [t, max_eq_left hn] using hbound

end Cslib.Complexity.AlgorithmsToLowerBounds

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean AlgorithmsToLowerBounds Filter

/-- **Corollary 1.4 of [OpenAI2026ETH].** A language in `E ^ NP` needs more than
`c n √log n` noninput gates at infinitely many input lengths for one positive real `c`.
Every binary Boolean gate and both constants are available, inputs and fan-out are free.
Unary Boolean functions can be represented by a binary gate ignoring an input. -/
theorem exists_mem_ENP_frequently_lt_circuitComplexity :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ ∃ c : ℝ, 0 < c ∧
      ∃ᶠ n : ℕ in atTop, c * n * Real.sqrt (Real.log n) <
        complexity (fullInterpretation (k := 2)) (single (L.slice n)) := by
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := nonempty_linearReduction hH
  obtain ⟨a, ha, hhard⟩ := witnessLanguage_frequently_hard R hHnot
  refine ⟨R.witnessLanguage, R.witnessLanguage_mem_ENP, a / 25, by positivity, ?_⟩
  apply (hhard.and_eventually (eventually_ge_atTop 1)).mono
  rintro n ⟨hn, hn1⟩
  let f := R.witnessLanguage.slice n
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity
    (I := fullInterpretation (k := 2)) (f := single f)
  have hs := Synthesis.bitBlast (w := 1) (fun b _ => b) (fun x => x 0) (fun _ => rfl)
    c (fun i x => x i) (s := inputs n) (fun i _ => ⟨i, rfl⟩)
  have hdm : complexity interpretation (single f) ≤ c.size * 25 := by
    apply Synthesis.complexity_le
    refine hs.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨(0, 0), ?_⟩) le_rfl
    exact funext fun x => congrFun (hc x) 0
  rw [hsize] at hdm
  have hlog : Real.log (n : ℝ) ≤ Real.logb 2 n := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    exact mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast hn1)) (by linarith)
  have hle := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (by positivity : 0 ≤ a * n)
  change a * ((n : ℝ) * _) < (complexity interpretation (single f) : ℝ) at hn
  change a / 25 * n * _ < (complexity (fullInterpretation (k := 2)) (single f) : ℝ)
  cast_linarith [mul_assoc a (n : ℝ) (Real.sqrt (Real.logb 2 n))]

end Cslib.Complexity
