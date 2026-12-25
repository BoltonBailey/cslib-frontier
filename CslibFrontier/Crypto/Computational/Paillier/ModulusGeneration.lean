/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.ModulusGeneration
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Native balanced-modulus generation and IND-CPA Paillier instantiation

Constructs a native uniform strict-PPT balanced-modulus generator `genBalancedModulus` and Paillier
key generator `nativeKeyGen` on top of `Cslib.Crypto.genModulus`, proves statistical closeness to
the conditioned balanced-modulus setup `balancedModulusSetup : ℕ → PMF BalancedModulus.Desc`, and
proves a step toward Paillier IND-CPA security (after [KatzLindell2020], Theorem 15.13, locator
not verified; closing the remaining assumption gap is tracked in #5293): `DCR` is assumed relative
to `balancedModulusSetup` (the output law of `genBalancedModulus n` conditioned on
`GoodBalancedPair n`), whereas [KatzLindell2020] states DCR relative to `GenModulus` itself.

## Main definitions

* `Cslib.Crypto.Paillier.isBalancedModulusPair`: decidable runtime check
  `2 < p ∧ 2 < q ∧ p ≠ q ∧ p.size = q.size`.
* `Cslib.Crypto.Paillier.balancedFallback`: canonical valid fallback factor pair `(5, 7)`.
* `Cslib.Crypto.Paillier.genBalancedModulus`: strict-PPT balanced-modulus pair generator wrapping
  `Cslib.Crypto.genModulus` with fallback `balancedFallback`.
* `Cslib.Crypto.Paillier.nativeKeyGen`: strict-PPT Paillier key generator returning
  `(encNat (p * q), encProd encNat encNat (p * q, (p - 1) * (q - 1)))`.
* `Cslib.Crypto.Paillier.GoodBalancedPair`: factor pairs yielding a `BalancedModulus.Desc` whose
  primes each have at least `n` bits.
* `Cslib.Crypto.Paillier.balancedModulusSetup`: `PMF BalancedModulus.Desc` obtained by conditioning
  `genBalancedModulus` on `GoodBalancedPair n`.
* `Cslib.Crypto.Paillier.nativeModulusErr`: failure-tail bound `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n`.

## Main results

* `Cslib.Crypto.Paillier.isPPTOn_genBalancedModulus`,
  `Cslib.Crypto.Paillier.isPPTOn_nativeKeyGen`: uniform strict-PPT certificates for the modulus
  and key generators.
* `Cslib.Crypto.Paillier.eval_genBalancedModulus_lt_three`: for `n < 3`, the generator
  deterministically returns `balancedFallback`.
* `Cslib.Crypto.Paillier.toOuterMeasure_genBalancedModulus_not_good_le`,
  `Cslib.Crypto.Paillier.toOuterMeasure_nativeKeyGen_not_desc_le`: the modulus and key generators
  fail to produce an `n`-bit balanced modulus or valid Paillier key pair with probability at most
  `(6 n² + 6 n + 2) / 2 ^ n`.
* `Cslib.Crypto.Paillier.map_val_balancedModulusSetup`: pushing `balancedModulusSetup n` forward
  along `Subtype.val` recovers `genBalancedModulus n` conditioned on `GoodBalancedPair n`.
* `Cslib.Crypto.Paillier.closeTo_genBalancedModulus_balancedModulusSetup`,
  `Cslib.Crypto.Paillier.closeTo_nativeKeyGen_idealKeyGen`: statistical closeness (`CloseTo`)
  between the native generators and `balancedModulusSetup`.
* `Cslib.Crypto.Paillier.closeTo_decrypt_encrypt_nativeKeyGen_of_lt`,
  `Cslib.Crypto.Paillier.closeTo_decrypt_addCiphertexts_nativeKeyGen_of_lt`,
  `Cslib.Crypto.Paillier.closeTo_addCiphertexts_nativeKeyGen`: statistical correctness and additive
  homomorphism under `nativeKeyGen`.
* `Cslib.Crypto.Paillier.advantage_nativeGame_le_dcr`,
  `Cslib.Crypto.Paillier.DCR.indcpaOn_nativePaillier`: quantitative and asymptotic step toward
  Paillier IND-CPA security for `(nativeKeyGen, encrypt)` under `DCR balancedModulusSetup` (after
  [KatzLindell2020], Theorem 15.13, locator not verified).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2.3 (`GenModulus`), Construction 15.11, and Theorem 15.13 (locators not verified).
-/

public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Native balanced-modulus and key generators -/

/-- Decidable check that `(p, q)` are distinct numbers above `2` of equal bit length. -/
@[expose] def isBalancedModulusPair (p q : ℕ) : Bool :=
  decide (2 < p ∧ 2 < q ∧ p ≠ q ∧ p.size = q.size)

/-- Canonical valid fallback factor pair `(5, 7)` (modulus `35`, totient `24`). -/
@[expose] def balancedFallback : ℕ × ℕ := (5, 7)

/-- The canonical fallback `(5, 7)` satisfies `BalancedModulus.Valid`. -/
theorem valid_balancedFallback : Valid balancedFallback := by
  dsimp only [balancedFallback]
  exact ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by decide⟩

/-- Encode the Paillier key pair `(N, ⟨N, φ(N)⟩)` from prime factors `(p, q)`. -/
@[expose] def keyPairOfFactors (pq : ℕ × ℕ) : List Bool × List Bool :=
  let (p, q) := pq
  let N := p * q
  let t := (p - 1) * (q - 1)
  (encNat N, encProd encNat encNat (N, t))

/-- Map an optional output of `genModulus` to a candidate balanced factor pair `(p, q)`. -/
private def pairOfGenModulusOut : Option (ℕ × ℕ × ℕ) → ℕ × ℕ
  | some (_, p, q) => if isBalancedModulusPair p q then (p, q) else balancedFallback
  | none => balancedFallback

/-- **Native balanced-modulus generator**: runs `genModulus n` and keeps `(p, q)` when it passes
`isBalancedModulusPair`, falling back to `balancedFallback` otherwise. -/
noncomputable def genBalancedModulus (n : ℕ) : ProbComp (ℕ × ℕ) := do
  let out ← genModulus n
  return pairOfGenModulusOut out

/-- **Native Paillier key generator**: samples `(p, q) ← genBalancedModulus n` and outputs
`pk = encNat (p * q)` and `sk = encProd encNat encNat (p * q, (p - 1) * (q - 1))`. -/
@[expose] noncomputable def nativeKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let pq ← genBalancedModulus n
  return keyPairOfFactors pq

/-- Failure-tail bound `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n` for native balanced-modulus generation. -/
noncomputable abbrev nativeModulusErr (n : ℕ) : ℝ≥0 :=
  ((6 * n ^ 2 + 6 * n + 2 : ℕ) : ℝ≥0) / 2 ^ n

private theorem coe_nativeModulusErr (n : ℕ) :
    (nativeModulusErr n : ℝ≥0∞) =
      (6 * (n : ℝ≥0∞) ^ 2 + 6 * (n : ℝ≥0∞) + 2) * (2 ^ n : ℝ≥0∞)⁻¹ := by
  simp only [nativeModulusErr, div_eq_mul_inv]
  push_cast
  ring

/-! ### Efficiency certificates -/

/-- Postprocessing `genModulus` into a candidate pair is computable in polynomial time. -/
private theorem computableInPolyTime_pairOfGenModulusOut :
    ComputableInPolyTime pairOfGenModulusOut
      (encSilentOption (encProd encNat (encProd encNat encNat))) (encProd encNat encNat) := by
  let EOut := encSilentOption (encProd encNat (encProd encNat encNat))
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun _ (x : ℕ × ℕ × ℕ) =>
      if isBalancedModulusPair x.snd.fst x.snd.snd then x.snd else balancedFallback)
    (ComputableInPolyTime.id' (encIn := EOut)) (.const balancedFallback)
    (by realize_ppt [isBalancedModulusPair])
  refine helim.of_enc_eq fun out => ?_
  cases out <;> rfl

/-- `genBalancedModulus` is uniform strict PPT in `n`. -/
theorem isPPTOn_genBalancedModulus :
    IsPPTOn encUnary (encProd encNat encNat) genBalancedModulus := by
  have _ := isPPTOn_genModulus
  have _ := computableInPolyTime_pairOfGenModulusOut
  realize_ppt [genBalancedModulus]

/-- `nativeKeyGen` is uniform strict PPT in `n`. -/
theorem isPPTOn_nativeKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) nativeKeyGen := by
  have _ := isPPTOn_genBalancedModulus
  realize_ppt [nativeKeyGen, keyPairOfFactors]

/-! ### Good balanced-modulus event and tail bound -/

/-- A balanced-modulus factor pair whose primes each have at least `n` bits. -/
@[expose] def GoodBalancedPair (n : ℕ) (pq : ℕ × ℕ) : Prop :=
  Valid pq ∧ n ≤ pq.fst.size ∧ n ≤ pq.snd.size

private theorem pairOfGenModulusOut_eq_fallback_of_lt_three {n : ℕ} (hn : n < 3)
    {out : Option (ℕ × ℕ × ℕ)} (hout : out ∈ (ProbComp.eval (genModulus n)).support) :
    pairOfGenModulusOut out = balancedFallback := by
  cases out with
  | none => rfl
  | some t =>
    rcases t with ⟨N, p, q⟩
    obtain ⟨hp_lo, hp_hi, hq_lo, hq_hi, _⟩ := mem_support_genModulus_bounds hout
    have hbal : isBalancedModulusPair p q = false := by
      simp only [isBalancedModulusPair, decide_eq_false_iff_not, not_and]
      intro hp2 hq2 hne
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        simp only [Nat.zero_sub, Nat.add_one_sub_one, pow_zero, pow_one]
          at hp_lo hp_hi hq_lo hq_hi <;>
        omega
    simp only [pairOfGenModulusOut, hbal, Bool.false_eq_true, ↓reduceIte]

/-- For `n < 3`, no distinct odd `n`-bit prime pair exists, so `genBalancedModulus n` reduces
to `PMF.pure balancedFallback`. -/
theorem eval_genBalancedModulus_lt_three {n : ℕ} (hn : n < 3) :
    ProbComp.eval (genBalancedModulus n) = PMF.pure balancedFallback := by
  ext pq
  simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
  have hcongr : ∀ out,
      (ProbComp.eval (genModulus n)) out * (PMF.pure (pairOfGenModulusOut out)) pq =
        (ProbComp.eval (genModulus n)) out * (PMF.pure balancedFallback) pq := fun out => by
    by_cases hout : out ∈ (ProbComp.eval (genModulus n)).support
    · rw [pairOfGenModulusOut_eq_fallback_of_lt_three hn hout]
    · rw [(PMF.apply_eq_zero_iff (ProbComp.eval (genModulus n)) out).mpr hout, zero_mul,
        zero_mul]
  rw [tsum_congr hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem goodBalancedPair_of_primes {n p q : ℕ} (hn : 3 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp_lo : 2 ^ (n - 1) ≤ p) (hp_hi : p < 2 ^ n)
    (hq_lo : 2 ^ (n - 1) ≤ q) (hq_hi : q < 2 ^ n) :
    GoodBalancedPair n (p, q) ∧ isBalancedModulusPair p q = true := by
  have h4 : 4 ≤ 2 ^ (n - 1) :=
    (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 < p := by omega
  have hq2 : 2 < q := by omega
  have hp_lt_sz : n - 1 < p.size := Nat.lt_size.mpr hp_lo
  have hq_lt_sz : n - 1 < q.size := Nat.lt_size.mpr hq_lo
  have hp_size : p.size = n := le_antisymm (Nat.size_le.mpr hp_hi) (by omega)
  have hq_size : q.size = n := le_antisymm (Nat.size_le.mpr hq_hi) (by omega)
  have hbal : isBalancedModulusPair p q = true := by
    simp only [isBalancedModulusPair, decide_eq_true_eq]
    exact ⟨hp2, hq2, hpq, hp_size.trans hq_size.symm⟩
  exact ⟨⟨⟨hp, hq, hpq, hp2, hq2, hp_size.trans hq_size.symm⟩,
    show n ≤ p.size by omega, show n ≤ q.size by omega⟩, hbal⟩

private theorem goodBalancedPair_fallback {n : ℕ} (hn : n < 3) :
    GoodBalancedPair n balancedFallback := by
  refine ⟨valid_balancedFallback, ?_, ?_⟩
  · have : balancedFallback.fst.size = 3 := by decide
    omega
  · have : balancedFallback.snd.size = 3 := by decide
    omega

/-- **Failure tail of `genBalancedModulus`**: for every `n`, the probability that
`genBalancedModulus n` fails to output a valid balanced prime pair whose factors each have at least
`n` bits is at most `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n`. -/
theorem toOuterMeasure_genBalancedModulus_not_good_le (n : ℕ) :
    (ProbComp.eval (genBalancedModulus n)).toOuterMeasure {pq | ¬ GoodBalancedPair n pq} ≤
      (nativeModulusErr n : ℝ≥0∞) := by
  by_cases hn : n < 3
  · rw [eval_genBalancedModulus_lt_three hn]
    have hgood := goodBalancedPair_fallback hn
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hgood, not_true_eq_false,
      ↓reduceIte, zero_le]
  · have hn3 : 3 ≤ n := by omega
    let badGen : Set (Option (ℕ × ℕ × ℕ)) :=
      {out | ¬ ∃ p q, out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧
        2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n}
    let diagGen : Set (Option (ℕ × ℕ × ℕ)) :=
      {out | ∃ p, out = some (p * p, p, p) ∧ p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n}
    have hmap : ProbComp.eval (genBalancedModulus n) =
        (ProbComp.eval (genModulus n)).map pairOfGenModulusOut := by
      simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
        Function.comp_def]
    have hsub : (ProbComp.eval (genBalancedModulus n)).toOuterMeasure
        {pq | ¬ GoodBalancedPair n pq} ≤
        (ProbComp.eval (genModulus n)).toOuterMeasure badGen +
          (ProbComp.eval (genModulus n)).toOuterMeasure diagGen := by
      rw [hmap, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono fun out hout => ?_).trans
        (MeasureTheory.measure_union_le _ _)
      by_cases hbad : out ∈ badGen
      · exact Or.inl hbad
      · right
        simp only [badGen, Set.mem_ofPred_eq, not_not] at hbad
        rcases hbad with ⟨p, q, rfl, hp, hq, hp_lo, hp_hi, hq_lo, hq_hi⟩
        by_cases hpq : p = q
        · subst hpq
          exact ⟨p, rfl, hp, hp_lo, hp_hi⟩
        · obtain ⟨hgood, hbal⟩ :=
            goodBalancedPair_of_primes hn3 hp hq hpq hp_lo hp_hi hq_lo hq_hi
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, pairOfGenModulusOut, hbal, ↓reduceIte]
            at hout
          exact False.elim (hout hgood)
    calc (ProbComp.eval (genBalancedModulus n)).toOuterMeasure {pq | ¬ GoodBalancedPair n pq}
        ≤ (ProbComp.eval (genModulus n)).toOuterMeasure badGen +
            (ProbComp.eval (genModulus n)).toOuterMeasure diagGen := hsub
      _ ≤ (6 * (n : ℝ≥0∞) ^ 2 + 2) * (2 ^ n : ℝ≥0∞)⁻¹ +
            (6 * (n : ℝ≥0∞)) * (2 ^ n : ℝ≥0∞)⁻¹ :=
          add_le_add (toOuterMeasure_genModulus_invalid_le_inv_two_pow n)
            (toOuterMeasure_genModulus_diag_le n)
      _ = (nativeModulusErr n : ℝ≥0∞) := by rw [coe_nativeModulusErr]; ring

/-- For every `n`, `genBalancedModulus n` assigns positive probability to `GoodBalancedPair n`. -/
theorem exists_goodBalancedPair_mem_support (n : ℕ) :
    ∃ pq ∈ {pq | GoodBalancedPair n pq},
      pq ∈ (ProbComp.eval (genBalancedModulus n)).support := by
  by_cases hn : n < 3
  · refine ⟨balancedFallback, goodBalancedPair_fallback hn, ?_⟩
    rw [eval_genBalancedModulus_lt_three hn, PMF.support_pure]
    exact Set.mem_singleton _
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨p, q, hp, hq, hp_prime, hq_prime, hpq⟩ := Nat.exists_two_primes_Ico (by omega : 1 < n)
    rw [Finset.mem_Ico] at hp hq
    have hprime_sup : ∀ r, 2 ^ (n - 1) ≤ r → r < 2 ^ n → r.Prime →
        some r ∈ (ProbComp.eval (randomPrime n)).support := fun r hr_lo hr_hi hr_p => by
      rw [PMF.mem_support_iff, eval_randomPrime_some hr_lo hr_hi hr_p]
      refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))) ?_
      have hpos : 0 < 3 * n ^ 2 := by nlinarith
      have h0 : (0 : ℕ) ∈ Finset.range (3 * n ^ 2) := Finset.mem_range.mpr hpos
      have hle1 : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (3 * n ^ 2),
          ((ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.snd = true}) ^ i := by
        simpa using Finset.single_le_sum (f := fun i =>
          ((ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.snd = true}) ^ i)
          (fun _ _ => zero_le) h0
      exact (lt_of_lt_of_le zero_lt_one hle1).ne'
    have hgen_sup : some (p * q, p, q) ∈ (ProbComp.eval (genModulus n)).support :=
      mem_support_genModulus_iff.mpr
        ⟨hprime_sup p hp.left hp.right hp_prime, hprime_sup q hq.left hq.right hq_prime, rfl⟩
    obtain ⟨hgood, hbal⟩ :=
      goodBalancedPair_of_primes hn3 hp_prime hq_prime hpq hp.left hp.right hq.left hq.right
    refine ⟨(p, q), hgood, ?_⟩
    simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff]
    refine ⟨some (p * q, p, q), hgen_sup, ?_⟩
    simp only [pairOfGenModulusOut, hbal, ↓reduceIte]

/-! ### Conditioned `BalancedModulus.Desc` setup and `CloseTo` transfer -/

open Classical in
/-- Convert a factor pair to a `BalancedModulus.Desc`, falling back to `balancedFallback` when
invalid. -/
private noncomputable def toBalancedDesc (pq : ℕ × ℕ) : Desc :=
  if h : Valid pq then ⟨pq, h⟩ else ⟨balancedFallback, valid_balancedFallback⟩

/-- **Conditioned balanced-modulus setup**: conditions `genBalancedModulus n` on producing a
valid balanced modulus pair whose primes each have at least `n` bits. -/
noncomputable def balancedModulusSetup (n : ℕ) : PMF Desc :=
  ((ProbComp.eval (genBalancedModulus n)).filter {pq | GoodBalancedPair n pq}
    (exists_goodBalancedPair_mem_support n)).map toBalancedDesc

/-- Every modulus description in the support of `balancedModulusSetup n` has factors of at least
`n` bits. -/
theorem mem_support_balancedModulusSetup_size (n : ℕ) :
    ∀ d ∈ (balancedModulusSetup n).support, n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  rw [balancedModulusSetup, PMF.support_map] at hd
  obtain ⟨pq, hpq, rfl⟩ := hd
  rw [PMF.mem_support_filter_iff] at hpq
  obtain ⟨⟨hvalid, hp_sz, hq_sz⟩, _⟩ := hpq
  have hdesc : toBalancedDesc pq = ⟨pq, hvalid⟩ := dite_eq_left hvalid
  simpa only [hdesc, Desc.p, Desc.q] using And.intro hp_sz hq_sz

/-- Pushing `balancedModulusSetup n` forward along `Subtype.val` recovers `genBalancedModulus n`
conditioned on `GoodBalancedPair n`. -/
theorem map_val_balancedModulusSetup (n : ℕ) :
    (balancedModulusSetup n).map Subtype.val =
      (ProbComp.eval (genBalancedModulus n)).filter {pq | GoodBalancedPair n pq}
        (exists_goodBalancedPair_mem_support n) := by
  ext pq
  rw [balancedModulusSetup, PMF.map_comp, PMF.map_apply]
  refine Eq.trans ?_ (tsum_ite_eq' pq _)
  refine tsum_congr fun x => ?_
  dsimp only [Function.comp_apply]
  by_cases hx : x ∈ ((ProbComp.eval (genBalancedModulus n)).filter {pq | GoodBalancedPair n pq}
      (exists_goodBalancedPair_mem_support n)).support
  · rw [PMF.mem_support_filter_iff] at hx
    have hv : Valid x := hx.left.left
    have hdesc : toBalancedDesc x = ⟨x, hv⟩ := dite_eq_left hv
    simp only [hdesc]
  · simp only [(PMF.apply_eq_zero_iff _ _).mpr hx, ite_self]

/-- `genBalancedModulus n` is within `nativeModulusErr n` statistical distance (`CloseTo`) of the
conditioned law `balancedModulusSetup n`. -/
theorem closeTo_genBalancedModulus_balancedModulusSetup (n : ℕ) :
    CloseTo (ProbComp.eval (genBalancedModulus n))
      ((balancedModulusSetup n).map Subtype.val) (nativeModulusErr n : ℝ≥0∞) := by
  rw [map_val_balancedModulusSetup]
  exact closeTo_self_filter_of_le _ _ _ (toOuterMeasure_genBalancedModulus_not_good_le n)

private theorem eval_nativeKeyGen (n : ℕ) :
    ProbComp.eval (nativeKeyGen n) =
      (ProbComp.eval (genBalancedModulus n)).map keyPairOfFactors := by
  rw [nativeKeyGen, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  exact PMF.bind_pure_comp keyPairOfFactors _

/-- The public-key marginal of `nativeKeyGen n` is within `nativeModulusErr n` statistical
distance of `(balancedModulusSetup n).map (fun d => encNat d.modulus)`. -/
theorem closeTo_nativeKeyGen_idealKeyGen (n : ℕ) :
    CloseTo ((ProbComp.eval (nativeKeyGen n)).map Prod.fst)
      ((balancedModulusSetup n).map fun d => encNat d.modulus) (nativeModulusErr n : ℝ≥0∞) := by
  have h1 : (ProbComp.eval (nativeKeyGen n)).map Prod.fst =
      (ProbComp.eval (genBalancedModulus n)).map fun pq => encNat (pq.fst * pq.snd) := by
    rw [eval_nativeKeyGen, PMF.map_comp]
    rfl
  have h2 : (balancedModulusSetup n).map (fun d => encNat d.modulus) =
      ((balancedModulusSetup n).map Subtype.val).map fun pq => encNat (pq.fst * pq.snd) := by
    simp only [PMF.map_comp, Function.comp_def, Desc.modulus, Desc.p, Desc.q]
  rw [h1, h2]
  exact (closeTo_genBalancedModulus_balancedModulusSetup n).map _

private def goodKeyPairs (n : ℕ) : Set (List Bool × List Bool) :=
  {keys | ∃ d : Desc, n ≤ d.p.size ∧ n ≤ d.q.size ∧
    keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))}

/-- Outside probability `nativeModulusErr n`, `nativeKeyGen n` outputs a valid Paillier key pair
`(encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))` with `n`-bit factors. -/
theorem toOuterMeasure_nativeKeyGen_not_desc_le (n : ℕ) :
    (ProbComp.eval (nativeKeyGen n)).toOuterMeasure
      {keys | ¬ ∃ d : Desc, n ≤ d.p.size ∧ n ≤ d.q.size ∧
        keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))} ≤
      (nativeModulusErr n : ℝ≥0∞) := by
  rw [eval_nativeKeyGen, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono ?_).trans
    (toOuterMeasure_genBalancedModulus_not_good_le n)
  intro pq hpq hgood
  apply hpq
  let d : Desc := ⟨pq, hgood.left⟩
  exact ⟨d, hgood.right.left, hgood.right.right, by
    simp [keyPairOfFactors, d, Desc.modulus, Desc.totient, Desc.p, Desc.q]⟩

/-! ### Conditional and statistical correctness and homomorphism -/

private theorem closeTo_nativeKeyGen_bind_pure {β : Type} (n : ℕ)
    (K : List Bool × List Bool → PMF β) (target : β)
    (hK : ∀ d : Desc, n ≤ d.p.size → n ≤ d.q.size →
      K (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) = PMF.pure target) :
    CloseTo ((ProbComp.eval (nativeKeyGen n)).bind K) (PMF.pure target)
      (nativeModulusErr n : ℝ≥0∞) := by
  rw [closeTo_pure_iff]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le (ProbComp.eval (nativeKeyGen n)) K
    (goodKeyPairs n) {target}ᶜ 0 ?_).trans ?_
  · rintro keys _ ⟨d, hp, hq, rfl⟩
    rw [hK d hp hq, PMF.toOuterMeasure_pure_apply]
    simp
  · rw [add_zero]
    exact toOuterMeasure_nativeKeyGen_not_desc_le n

private theorem mem_support_keyGen_pure (d : Desc) (n : ℕ) :
    (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) ∈
      (ProbComp.eval (keyGen (fun _ => pure d) n)).support := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.support_pure,
    Set.mem_singleton_iff]

private theorem two_pow_le_modulus_of_size {n : ℕ} (hn : 3 ≤ n) {d : Desc}
    (hp : n ≤ d.p.size) (hq : n ≤ d.q.size) :
    2 ^ (2 * n - 2) ≤ d.modulus := by
  have hp_lo : 2 ^ (n - 1) ≤ d.p := Nat.lt_size.mp (by omega : n - 1 < d.p.size)
  have hq_lo : 2 ^ (n - 1) ≤ d.q := Nat.lt_size.mp (by omega : n - 1 < d.q.size)
  rw [show 2 * n - 2 = (n - 1) + (n - 1) by omega, pow_add]
  exact Nat.mul_le_mul hp_lo hq_lo

/-- Unconditional statistical decryption correctness under `nativeKeyGen` for `3 ≤ n` and every
`n`-bit-safe message `m < 2 ^ (2 * n - 2)`. -/
theorem closeTo_decrypt_encrypt_nativeKeyGen_of_lt {n m : ℕ} (hn : 3 ≤ n)
    (hm : m < 2 ^ (2 * n - 2)) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct ← encrypt n keys.fst m
        return decrypt keys.snd ct)
      (PMF.pure (some (encNat m))) (nativeModulusErr n : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine closeTo_nativeKeyGen_bind_pure n _ (some (encNat m)) fun d hp hq => ?_
  exact PMF.bind_eq_pure_of_forall_mem_support fun ct hct =>
    congrArg PMF.pure (decrypt_encrypt (mem_support_keyGen_pure d n)
      (by rw [ofBits_encNat]; exact lt_of_lt_of_le hm (two_pow_le_modulus_of_size hn hp hq)) hct)

/-- Statistical plaintext-addition correctness under `nativeKeyGen` for `3 ≤ n` and
`m₁ + m₂ < 2 ^ (2 * n - 2)`. -/
theorem closeTo_decrypt_addCiphertexts_nativeKeyGen_of_lt {n m₁ m₂ : ℕ} (hn : 3 ≤ n)
    (hm : m₁ + m₂ < 2 ^ (2 * n - 2)) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct₁ ← encrypt n keys.fst m₁
        let ct₂ ← encrypt n keys.fst m₂
        return decrypt keys.snd (addCiphertexts keys.fst ct₁ ct₂))
      (PMF.pure (some (encNat (m₁ + m₂)))) (nativeModulusErr n : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine closeTo_nativeKeyGen_bind_pure n _ (some (encNat (m₁ + m₂))) fun d hp hq => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct₁ hct₁ => ?_
  exact PMF.bind_eq_pure_of_forall_mem_support fun ct₂ hct₂ => congrArg PMF.pure (by
    rw [decrypt_addCiphertexts (mem_support_keyGen_pure d n) hct₁ hct₂, ofBits_encNat,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hm (two_pow_le_modulus_of_size hn hp hq))])

private theorem closeTo_addCiphertexts_pair (d : Desc) (n m₁ m₂ : ℕ)
    (hp : n ≤ d.p.size) (hq : n ≤ d.q.size) :
    CloseTo
      ((ProbComp.eval (encrypt n (encNat d.modulus) m₁)).bind fun ct₁ =>
        (ProbComp.eval (encrypt n (encNat d.modulus) m₂)).bind fun ct₂ =>
          PMF.pure (encNat d.modulus, addCiphertexts (encNat d.modulus) ct₁ ct₂))
      ((ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).bind fun ct =>
        PMF.pure (encNat d.modulus, ct))
      (10 / 2 ^ n) := by
  have h := (closeTo_addCiphertexts d n m₁ m₂ ⟨hp, hq⟩).map (fun ct => (encNat d.modulus, ct))
  have hlhs :
      (ProbComp.eval (do
        let ct₁ ← encrypt n (encNat d.modulus) m₁
        let ct₂ ← encrypt n (encNat d.modulus) m₂
        return addCiphertexts (encNat d.modulus) ct₁ ct₂)).map
          (fun ct => (encNat d.modulus, ct)) =
        (ProbComp.eval (encrypt n (encNat d.modulus) m₁)).bind fun ct₁ =>
          (ProbComp.eval (encrypt n (encNat d.modulus) m₂)).bind fun ct₂ =>
            PMF.pure (encNat d.modulus, addCiphertexts (encNat d.modulus) ct₁ ct₂) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hrhs :
      (ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).map
          (fun ct => (encNat d.modulus, ct)) =
        (ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).bind fun ct =>
          PMF.pure (encNat d.modulus, ct) :=
    (PMF.bind_pure_comp (fun ct => (encNat d.modulus, ct)) _).symm
  rwa [hlhs, hrhs] at h

/-- Statistical rerandomization under `nativeKeyGen`: multiplying two independent word encryptions
with the generated public key is within `(6 n² + 6 n + 12) / 2 ^ n` of fresh encryption of the sum
under the same public key. -/
theorem closeTo_addCiphertexts_nativeKeyGen (n m₁ m₂ : ℕ) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct₁ ← encrypt n keys.fst m₁
        let ct₂ ← encrypt n keys.fst m₂
        return (keys.fst, addCiphertexts keys.fst ct₁ ct₂))
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct ← encrypt n keys.fst (m₁ + m₂)
        return (keys.fst, ct))
      (((6 * n ^ 2 + 6 * n + 12 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0∞) := by
  classical
  let err : List Bool × List Bool → ℝ≥0∞ := fun keys =>
    if keys ∈ goodKeyPairs n then 10 / 2 ^ n else 1
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine (CloseTo.bind_right_tsum (ProbComp.eval (nativeKeyGen n)) (err := err) fun keys _ =>
    ?_).mono ?_
  · by_cases hgood : keys ∈ goodKeyPairs n
    · obtain ⟨d, hp, hq, rfl⟩ := hgood
      have hmem : (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) ∈
          goodKeyPairs n := ⟨d, hp, hq, rfl⟩
      have herr_eq : err (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) =
          10 / 2 ^ n := by dsimp only [err]; exact ite_eq_left hmem
      rw [herr_eq]
      exact closeTo_addCiphertexts_pair d n m₁ m₂ hp hq
    · intro E
      have herr_eq : err keys = 1 := by dsimp only [err]; exact ite_eq_right hgood
      rw [herr_eq]
      exact (Probability.PMF.toOuterMeasure_le_one _ E).trans le_add_self
  · have hsplit : (∑' keys, ProbComp.eval (nativeKeyGen n) keys * err keys) ≤
        10 / 2 ^ n + (ProbComp.eval (nativeKeyGen n)).toOuterMeasure (goodKeyPairs n)ᶜ := by
      have hterm : ∀ keys, ProbComp.eval (nativeKeyGen n) keys * err keys ≤
          ProbComp.eval (nativeKeyGen n) keys * (10 / 2 ^ n) +
            (goodKeyPairs n)ᶜ.indicator (ProbComp.eval (nativeKeyGen n)) keys := fun keys => by
        by_cases hgood : keys ∈ goodKeyPairs n
        · simp [err, hgood]
        · simp [err, hgood]
      refine (tsum_le_tsum hterm).trans ?_
      rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ← PMF.toOuterMeasure_apply]
    refine hsplit.trans ?_
    calc 10 / 2 ^ n + (ProbComp.eval (nativeKeyGen n)).toOuterMeasure (goodKeyPairs n)ᶜ
        ≤ 10 / 2 ^ n + (nativeModulusErr n : ℝ≥0∞) :=
          add_le_add le_rfl (toOuterMeasure_nativeKeyGen_not_desc_le n)
      _ = (((6 * n ^ 2 + 6 * n + 12 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0∞) := by
          rw [coe_nativeModulusErr]
          push_cast
          simp only [div_eq_mul_inv]
          ring

/-! ### IND-CPA step under DCR on `balancedModulusSetup` -/

/-- Quantitative IND-CPA security bound for native Paillier (step after [KatzLindell2020],
Theorem 15.13, locator not verified): the chosen-message distinguishing advantage of `adversary`
against `(nativeKeyGen, encrypt)` at parameter `n` is bounded by the two DCR advantages of
`dcrDistinguisher` relative to `balancedModulusSetup` plus `(12 * n ^ 2 + 12 * n + 14) / 2 ^ n`. -/
theorem advantage_nativeGame_le_dcr (adversary : AdversaryOf ℕ) (n : ℕ) :
    Encryption.advantage (gameOn validMessages nativeKeyGen encrypt adversary) n ≤
      Game.advantage (dcrRealGame balancedModulusSetup (dcrDistinguisher adversary false) n)
        (dcrRandomGame balancedModulusSetup (dcrDistinguisher adversary false) n) +
      Game.advantage (dcrRealGame balancedModulusSetup (dcrDistinguisher adversary true) n)
        (dcrRandomGame balancedModulusSetup (dcrDistinguisher adversary true) n) +
      ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n := by
  refine (advantage_gameOn_le_dcr_of_closeTo (closeTo_nativeKeyGen_idealKeyGen n)
    (mem_support_balancedModulusSetup_size n) adversary).trans_eq ?_
  congr 1
  dsimp only [nativeModulusErr]
  push_cast
  ring

/-- Step toward Paillier IND-CPA security (after [KatzLindell2020], Theorem 15.13, locator not
verified; closing this gap is tracked in #5293): if decisional composite residuosity is hard
relative to `balancedModulusSetup` (the output law of `genBalancedModulus n` conditioned on
`GoodBalancedPair n`, whereas [KatzLindell2020] states DCR relative to `GenModulus` itself), then
`(nativeKeyGen, encrypt)` satisfies `Encryption.INDCPAOn validMessages encNat`. -/
theorem DCR.indcpaOn_nativePaillier (hDCR : DCR balancedModulusSetup) :
    INDCPAOn validMessages encNat nativeKeyGen encrypt :=
  DCR.indcpaOn_of_closeTo closeTo_nativeKeyGen_idealKeyGen
    (PolynomiallyBounded.negligible_div_two_pow (by fun_prop))
    mem_support_balancedModulusSetup_size hDCR

end Cslib.Crypto.Paillier
