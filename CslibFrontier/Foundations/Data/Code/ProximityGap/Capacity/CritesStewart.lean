/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.SubfieldAlgebra
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.SubfieldObstruction
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reed–Solomon Proximity Gap Disproofs and Correlated-Agreement-to-List-Decoding Reduction

Formalizes the main coding-theoretic results of Crites and Stewart
[CritesStewart2026] (CRYPTO 2026 / IACR ePrint 2025/2046; abstract and secondary citations
verified, full PDF gated), complementing `SubfieldObstruction` and `MDSThreshold` directly over
canonical `Cslib.Code.reedSolomon`, `Cslib.Code.IsListDecodable`, and
`Cslib.Code.Capacity.IsCorrelatedAgreeLe`:

1. **Out-of-domain `(X - β)` quotient reduction (Correlated Agreement ⇒ List Decoding,
   [CritesStewart2026]):** For any injective evaluation map `α : ι → F` into a finite
   field `F` (`|ι| < |F|`) and any Hamming radius `e < |ι| - k`, dividing a received word
   `u : ι → F` by `X - β` at an out-of-domain point `β ∉ range α` produces an affine line
   `(quotientLineBase α β u, quotientLineDir α β)` whose direction has unconditional distance
   `≥ |ι| - k` from `reedSolomon α k` (hence `IsCorrelatedAgreeLe … k`), while every nearby
   codeword `p ∈ reedSolomon α (k + 1)` yields a close line scalar `p(β)` for `reedSolomon α k`.
   Averaging pairwise polynomial collisions over `F \ range α` via Cauchy–Schwarz shows:
   * Any list-decoding counterexample `L` for `reedSolomon α (k + 1)` yields an explicit affine line
     with `L.card * (|F| - |ι|) ≤ |lineBadSet| * ((|F| - |ι|) + (L.card - 1) * k)` and identical
     mutual correlated agreement (MCA) bad set (`critesStewart_listCounterexample_to_lineBadSet`).
   * Conversely, line correlated agreement (or WHIR mutual correlated agreement) for
     `reedSolomon α k` with error count `E` satisfying `E * k < |F| - |ι|` implies classical
     combinatorial `Cslib.Code.IsListDecodable` for `reedSolomon α (k + 1)` with explicit list-size
     bound `E * (|F| - |ι| - k) / (|F| - |ι| - E * k)`
     (`critesStewart_correlatedAgreement_implies_listDecodable`,
     `critesStewart_mca_implies_listDecodable`).

2. **Arbitrarily-large-field superpolynomial refutation of BCIKS20 Conjecture 8.4, WHIR MCA, and
   DEEP-FRI list-decodability:** Combining the `(X - β)` reduction with the Ben-Sasson–Kopparty–
   Radhakrishnan subfield list-size explosion (`reedSolomon_superpolynomial_listSize_explosion`,
   [BenSassonKoppartyRadhakrishnan2006]) refutes the DEEP-FRI up-to-capacity list-decodability
   conjecture ([BenSassonGoldbergKoppartySaraf2020]) directly via `¬ IsListDecodable`
   (`critesStewart_refutes_deepfri_listDecodability`), and refutes polynomial-numerator CA and WHIR
   MCA bounds (`C₀ * n ^ c / |K|`) over **arbitrarily large** finite field extensions `K / Fq`
   (`Q_min ≤ |K|`), escaping the fixed-extension `Q = n ^ d` regime of `SubfieldObstruction`
   (`critesStewart_bkr_superpolynomial_ca_mca_lower_bound`,
   `critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca`).

3. **All-characteristic error-probability-1 affine lines and pure MCA-vs-CA separation:** Over any
   quadratic finite field `F` of size `q ^ 2` (`q = p ^ a ≥ 3`) and every dimension `k = r + 1`
   with `1 ≤ r` and `2 * r ≤ q`, the explicit affine line
   `(x ↦ x ^ (r * (q + 1)), x ↦ x ^ (r * q))` has correlated agreement `≤ 2 * r < q + 1`, lies
   strictly past the Johnson bound and strictly below capacity, and makes **every** scalar `z ∈ F`
   bad for both CA and WHIR MCA (`lineBadSet = univ`, `mcaBadSet = univ`, exact error probability
   `1`; `critesStewart_errorProbOne_affineLine`). Modifying the `r = 1` line to `(0, 0)` on one
   norm fiber of size `q + 1` yields a pair that **satisfies** correlated agreement at agreement
   `q - 1` yet breaks WHIR MCA on every nonzero scalar `z ≠ 0` (error probability `≥ 1 - 1 / q ^ 2`;
   `critesStewart_mca_strictly_stronger_than_ca`).

## Main definitions

* `Cslib.Code.Capacity.lineBadSet`, `Cslib.Code.Capacity.mcaBadSet`: CA and WHIR MCA bad-scalar
  sets for an affine line `(u₀, u₁)`.
* `Cslib.Code.Capacity.HasLineCorrelatedAgreement`,
  `Cslib.Code.Capacity.HasLineMutualCorrelatedAgreement`: line CA and WHIR MCA contracts.
* `Cslib.Code.Capacity.quotientLineBase`, `Cslib.Code.Capacity.quotientLineDir`: out-of-domain
  `(X - β)` quotient affine line.
* `Cslib.Code.Capacity.frobPowerBase`, `Cslib.Code.Capacity.frobPowerDir`: all-characteristic
  Frobenius-power error-probability-1 affine line.

## Main results

* `Cslib.Code.Capacity.quotientLineDir_hammingDist_ge`,
  `Cslib.Code.Capacity.quotientLine_isCorrelatedAgreeLe`: unconditional maximum-MDS distance and
  correlated-agreement ceiling `≤ k` for the `(X - β)` quotient line.
* `Cslib.Code.Capacity.critesStewart_listCounterexample_to_lineBadSet`: list-decoding
  counterexamples for `reedSolomon α (k + 1)` yield explicit CA and MCA error lower bounds for
  `reedSolomon α k`.
* `Cslib.Code.Capacity.critesStewart_correlatedAgreement_implies_listDecodable`,
  `Cslib.Code.Capacity.critesStewart_mca_implies_listDecodable`,
  `Cslib.Code.Capacity.critesStewart_correlatedAgreement_implies_listDecodable_two_mul`:
  correlated agreement (or MCA) with small enough error implies classical list decoding of
  `reedSolomon α (k + 1)`.
* `Cslib.Code.Capacity.critesStewart_refutes_deepfri_listDecodability`,
  `Cslib.Code.Capacity.critesStewart_bkr_superpolynomial_ca_mca_lower_bound`,
  `Cslib.Code.Capacity.critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca`:
  DEEP-FRI list-decodability refutation and arbitrarily-large-field superpolynomial CA/MCA error
  lower bounds.
* `Cslib.Code.Capacity.critesStewart_errorProbOne_affineLine`,
  `Cslib.Code.Capacity.critesStewart_mca_strictly_stronger_than_ca`: all-characteristic
  error-probability-1 CA/MCA affine line and pure MCA-vs-CA separation.

## References

* [E. Crites, A. Stewart, *On Reed–Solomon Proximity Gaps Conjectures*][CritesStewart2026]
  (CRYPTO 2026 / ePrint 2025/2046; abstract and secondary citations verified, full PDF gated).
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [E. Ben-Sasson, L. Goldberg, S. Kopparty, S. Saraf,
  *DEEP-FRI: Sampling Outside the Box Improves Soundness*][BenSassonGoldbergKoppartySaraf2020]
* [E. Ben-Sasson, S. Kopparty, J. Radhakrishnan,
  *Subspace Polynomials and List Decoding of Reed–Solomon Codes*]
  [BenSassonKoppartyRadhakrishnan2006]
* [G. Arnon, A. Chiesa, G. Fenzi, E. Yogev,
  *WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification*][ArnonChiesaFenziYogev2025]
-/

@[expose] public section

namespace Cslib.Code.Capacity

open scoped BigOperators
open Finset Polynomial Cslib.Code

/-! ### Core Definitions and 4-Tier Automation API -/

section Defs

variable {F ι : Type*} [Field F]

/-- The set of scalars `z ∈ F` for which the affine-line point `u₀ + z • u₁` lies within Hamming
distance `e` of the code `C`. -/
noncomputable def lineBadSet [Fintype F] [Fintype ι] [DecidableEq F]
    (C : Set (ι → F)) (e : ℕ) (u₀ u₁ : ι → F) : Finset F :=
  open scoped Classical in
  univ.filter fun z : F => ∃ c ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) c ≤ e

/-- The WHIR mutual correlated agreement (MCA) bad-combining set
([ArnonChiesaFenziYogev2025], [CritesStewart2026]): scalars `z ∈ F` for which `u₀ + z • u₁` lies
within Hamming distance `e` of some `c ∈ C` whose agreement set with `u₀ + z • u₁` is **not**
explained by any correlated codeword pair `(v₀, v₁) ∈ C × C`. -/
noncomputable def mcaBadSet [Fintype F] [Fintype ι] [DecidableEq F]
    (C : Set (ι → F)) (e : ℕ) (u₀ u₁ : ι → F) : Finset F :=
  open scoped Classical in
  univ.filter fun z : F =>
    ∃ c ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) c ≤ e ∧
      ¬∃ v₀ ∈ C, ∃ v₁ ∈ C, ∀ i : ι, u₀ i + z * u₁ i = c i → u₀ i = v₀ i ∧ u₁ i = v₁ i

/-- Line correlated agreement contract at Hamming distance `e` with exceptional-scalar budget `E`:
whenever strictly more than `E` scalars land within distance `e` of `C`, the line `(u₀, u₁)` has
simultaneous correlated agreement of size at least `|ι| - e` with `C`. -/
def HasLineCorrelatedAgreement [Fintype F] [Fintype ι] [DecidableEq F]
    (C : Set (ι → F)) (e E : ℕ) : Prop :=
  ∀ u₀ u₁ : ι → F, E < (lineBadSet C e u₀ u₁).card →
    ∃ (T : Finset ι) (v₀ v₁ : ι → F),
      v₀ ∈ C ∧ v₁ ∈ C ∧ Fintype.card ι - e ≤ T.card ∧
      ∀ i ∈ T, u₀ i = v₀ i ∧ u₁ i = v₁ i

/-- WHIR line mutual correlated agreement (MCA) contract at Hamming distance `e` with bad-scalar
budget `E`: every affine line `(u₀, u₁)` has at most `E` MCA bad-combining scalars. -/
def HasLineMutualCorrelatedAgreement [Fintype F] [Fintype ι] [DecidableEq F]
    (C : Set (ι → F)) (e E : ℕ) : Prop :=
  ∀ u₀ u₁ : ι → F, (mcaBadSet C e u₀ u₁).card ≤ E

/-- Out-of-domain quotient line base word `i ↦ u i / (α i - β)` for `β ∉ range α`. -/
def quotientLineBase (α : ι → F) (β : F) (u : ι → F) : ι → F :=
  fun i => u i / (α i - β)

/-- Out-of-domain quotient line direction word `i ↦ -(α i - β)⁻¹` for `β ∉ range α`. -/
def quotientLineDir (α : ι → F) (β : F) : ι → F :=
  fun i => -(α i - β)⁻¹

/-- All-characteristic Frobenius-power affine-line base word `x ↦ x ^ (r * (q + 1))`. -/
def frobPowerBase (q r : ℕ) : F → F :=
  fun x => x ^ (r * (q + 1))

/-- All-characteristic Frobenius-power affine-line direction word `x ↦ x ^ (r * q)`. -/
def frobPowerDir (q r : ℕ) : F → F :=
  fun x => x ^ (r * q)

/-- Membership characterization for `lineBadSet`. -/
@[simp, scoped grind =]
theorem mem_lineBadSet [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Set (ι → F)} {e : ℕ} {u₀ u₁ : ι → F} {z : F} :
    z ∈ lineBadSet C e u₀ u₁ ↔ ∃ c ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) c ≤ e := by
  classical
  simp only [lineBadSet, mem_filter, mem_univ, true_and]

/-- Membership characterization for `mcaBadSet`. -/
@[simp, scoped grind =]
theorem mem_mcaBadSet [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Set (ι → F)} {e : ℕ} {u₀ u₁ : ι → F} {z : F} :
    z ∈ mcaBadSet C e u₀ u₁ ↔
      ∃ c ∈ C, hammingDist (fun i => u₀ i + z * u₁ i) c ≤ e ∧
        ¬∃ v₀ ∈ C, ∃ v₁ ∈ C, ∀ i : ι, u₀ i + z * u₁ i = c i → u₀ i = v₀ i ∧ u₁ i = v₁ i := by
  classical
  simp only [mcaBadSet, mem_filter, mem_univ, true_and]

/-- Evaluation equation for `quotientLineBase`. -/
@[simp, scoped grind =]
theorem quotientLineBase_apply (α : ι → F) (β : F) (u : ι → F) (i : ι) :
    quotientLineBase α β u i = u i / (α i - β) := rfl

/-- Evaluation equation for `quotientLineDir`. -/
@[simp, scoped grind =]
theorem quotientLineDir_apply (α : ι → F) (β : F) (i : ι) :
    quotientLineDir α β i = -(α i - β)⁻¹ := rfl

/-- Evaluation equation for `frobPowerBase`. -/
@[simp, scoped grind =]
theorem frobPowerBase_apply (q r : ℕ) (x : F) :
    frobPowerBase q r x = x ^ (r * (q + 1)) := rfl

/-- Evaluation equation for `frobPowerDir`. -/
@[simp, scoped grind =]
theorem frobPowerDir_apply (q r : ℕ) (x : F) :
    frobPowerDir q r x = x ^ (r * q) := rfl

/-- Algebraic simplification of the quotient affine line:
`quotientLineBase α β u i + z * quotientLineDir α β i = (u i - z) / (α i - β)`. -/
@[scoped grind =]
theorem quotientLine_combo_apply (α : ι → F) (β : F) (u : ι → F) (z : F) (i : ι) :
    quotientLineBase α β u i + z * quotientLineDir α β i = (u i - z) / (α i - β) := by
  simp only [quotientLineBase_apply, quotientLineDir_apply, div_eq_mul_inv]
  ring

/-- Every MCA bad scalar is also a CA close scalar. -/
theorem mcaBadSet_subset_lineBadSet [Fintype F] [Fintype ι] [DecidableEq F]
    (C : Set (ι → F)) (e : ℕ) (u₀ u₁ : ι → F) :
    mcaBadSet C e u₀ u₁ ⊆ lineBadSet C e u₀ u₁ := fun _ hz =>
  mem_lineBadSet.2 <| let ⟨c, hc, hd, _⟩ := mem_mcaBadSet.1 hz; ⟨c, hc, hd⟩

/-- Whenever correlated agreement of `(u₀, u₁)` with `C` is strictly below `|ι| - e`, the MCA
bad-combining set coincides with `lineBadSet`. -/
theorem mcaBadSet_eq_lineBadSet_of_corrAgreeLe [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Set (ι → F)} {e : ℕ} {u₀ u₁ : ι → F} (he : e < Fintype.card ι)
    (hca : IsCorrelatedAgreeLe C u₀ u₁ (Fintype.card ι - e - 1)) :
    mcaBadSet C e u₀ u₁ = lineBadSet C e u₀ u₁ := by
  refine Subset.antisymm (mcaBadSet_subset_lineBadSet C e u₀ u₁) fun z hz => ?_
  obtain ⟨c, hc, hd⟩ := mem_lineBadSet.1 hz
  refine mem_mcaBadSet.2 ⟨c, hc, hd, ?_⟩
  rintro ⟨v₀, hv₀, v₁, hv₁, hagree⟩
  let T : Finset ι := univ.filter fun i : ι => u₀ i + z * u₁ i = c i
  have hT_le : T.card ≤ Fintype.card ι - e - 1 :=
    hca T v₀ v₁ hv₀ hv₁ fun i hi => hagree i (mem_filter.1 hi).2
  have htot := card_filter_eq_add_hammingDist (fun i => u₀ i + z * u₁ i) c
  change T.card + hammingDist (fun i => u₀ i + z * u₁ i) c = Fintype.card ι at htot
  omega

/-- Mutual correlated agreement implies standard correlated agreement with the same distance and
error budget. -/
theorem HasLineMutualCorrelatedAgreement.to_correlatedAgreement
    [Fintype F] [Fintype ι] [DecidableEq F] {C : Set (ι → F)} {e E : ℕ}
    (hmca : HasLineMutualCorrelatedAgreement C e E) :
    HasLineCorrelatedAgreement C e E := by
  intro u₀ u₁ hgt
  by_contra hno
  by_cases he : e < Fintype.card ι
  · have hca : IsCorrelatedAgreeLe C u₀ u₁ (Fintype.card ι - e - 1) := fun T v₀ v₁ hv₀ hv₁ hT => by
      by_contra hge
      exact hno ⟨T, v₀, v₁, hv₀, hv₁, by omega, hT⟩
    have heq := mcaBadSet_eq_lineBadSet_of_corrAgreeLe he hca
    exact absurd (heq ▸ hmca u₀ u₁) (not_le.2 hgt)
  · obtain ⟨z, hz⟩ := Finset.card_pos.1 ((Nat.zero_le E).trans_lt hgt)
    obtain ⟨c, hc, _⟩ := mem_lineBadSet.1 hz
    exact hno ⟨∅, c, c, hc, hc, by omega, fun _ hi => (notMem_empty _ hi).elim⟩

/-- Contrapositive form of `HasLineCorrelatedAgreement`: if correlated agreement is strictly below
`|ι| - e`, then at most `E` scalars lie in `lineBadSet`. -/
theorem HasLineCorrelatedAgreement.card_lineBadSet_le
    [Fintype F] [Fintype ι] [DecidableEq F] {C : Set (ι → F)} {e E : ℕ}
    (hca_contract : HasLineCorrelatedAgreement C e E) (he : e < Fintype.card ι)
    {u₀ u₁ : ι → F} (hca : IsCorrelatedAgreeLe C u₀ u₁ (Fintype.card ι - e - 1)) :
    (lineBadSet C e u₀ u₁).card ≤ E := by
  by_contra hgt
  obtain ⟨T, v₀, v₁, hv₀, hv₁, hTge, hT⟩ := hca_contract u₀ u₁ (not_le.1 hgt)
  have hTle := hca T v₀ v₁ hv₀ hv₁ hT
  omega

end Defs

/-! ### Layer A: Out-of-Domain `(X - β)` Quotient Line Algebra & Collision Averaging -/

section QuotientLineAlgebra

variable {F ι : Type*} [Field F]

/-- Polynomial division by `X - C β` lowers degree `< k + 1` to degree `< k`. -/
private theorem quotientLine_exists_quotient_poly {k : ℕ} {p : F[X]}
    (hp : p.degree < ((k + 1 : ℕ) : WithBot ℕ)) (β : F) :
    ∃ q : F[X], q.degree < (k : WithBot ℕ) ∧ (X - C β) * q = p - C (p.eval β) := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 (show (p - C (p.eval β)).IsRoot β by simp)
  refine ⟨q, ?_, hq.symm⟩
  by_cases hq0 : q = 0
  · simp [hq0]
  · have hsub : (p - C (p.eval β)).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt hp (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.2 (Nat.succ_pos k))))
    rw [hq, Polynomial.degree_mul, Polynomial.degree_X_sub_C,
      Polynomial.degree_eq_natDegree hq0] at hsub
    have hnat : 1 + q.natDegree < k + 1 :=
      WithBot.coe_lt_coe.1 (show ((1 + q.natDegree : ℕ) : WithBot ℕ) < ((k + 1 : ℕ) : WithBot ℕ) by
        simpa [Nat.cast_add] using hsub)
    rw [Polynomial.degree_eq_natDegree hq0]
    exact WithBot.coe_lt_coe.2 (by omega : q.natDegree < k)

/-- Exact Hamming distance preservation under `(X - β)` quotienting: for `β ∉ range α` and
`(X - C β) * q = p - C (p.eval β)`, the quotient line at scalar `p.eval β` has the exact same
Hamming distance to `eval q` as `u` has to `eval p`. -/
private theorem quotientLine_hammingDist_eq [Fintype ι] [DecidableEq F]
    {α : ι → F} {β : F} (hβ : ∀ i, α i ≠ β) (u : ι → F) {p q : F[X]}
    (hq : (X - C β) * q = p - C (p.eval β)) :
    hammingDist (fun i => quotientLineBase α β u i + p.eval β * quotientLineDir α β i)
      (fun i => q.eval (α i)) = hammingDist u (fun i => p.eval (α i)) := by
  unfold hammingDist
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, quotientLine_combo_apply]
  have hne : α i - β ≠ 0 := sub_ne_zero.2 (hβ i)
  have hq_eval : (α i - β) * q.eval (α i) = p.eval (α i) - p.eval β := by
    have h := congrArg (Polynomial.eval (α i)) hq
    simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      using h
  have hiff : (u i - p.eval β) / (α i - β) = q.eval (α i) ↔ u i = p.eval (α i) := by
    rw [div_eq_iff hne, mul_comm (q.eval (α i)), hq_eval]
    constructor <;> intro h <;> linear_combination h
  exact not_congr hiff

/-- Finite-subset agreement ceiling for `quotientLineDir α β`: for injective `α` and `β ∉ range α`,
any finite subset `T` on which `quotientLineDir α β` agrees with `v ∈ reedSolomon α k` has
cardinality at most `k`. -/
private theorem quotientLineDir_card_subset_agree_le
    {α : ι → F} (hα : Function.Injective α) {β : F} (hβ : ∀ i, α i ≠ β) {k : ℕ}
    {v : ι → F} (hv : v ∈ reedSolomon α k) (T : Finset ι)
    (hT : ∀ i ∈ T, quotientLineDir α β i = v i) :
    T.card ≤ k := by
  obtain ⟨g, hg_deg, rfl⟩ := mem_reedSolomon.1 hv
  let H : F[X] := (X - C β) * g + 1
  have hH_ne : H ≠ 0 := fun h0 => by
    have hev := congrArg (Polynomial.eval β) h0
    simp [H] at hev
  have hH_natDeg : H.natDegree ≤ k := by
    by_cases hg0 : g = 0
    · simp [H, hg0]
    · have hg_nat : g.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hg0).2 hg_deg
      dsimp only [H]
      compute_degree!
      omega
  have hle := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hH_ne hα.injOn fun i hi => by
    have heq : -(α i - β)⁻¹ = g.eval (α i) := hT i hi
    have hne : α i - β ≠ 0 := sub_ne_zero.2 (hβ i)
    simp only [H, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, ← heq]
    field_simp [hne]
    ring
  exact hle.trans hH_natDeg

/-- Unconditional maximum-MDS Hamming distance lower bound
`|ι| - k ≤ hammingDist (quotientLineDir α β) v` for every `v ∈ reedSolomon α k` when
`β ∉ range α`. -/
theorem quotientLineDir_hammingDist_ge [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) {β : F} (hβ : ∀ i, α i ≠ β) {k : ℕ}
    {v : ι → F} (hv : v ∈ reedSolomon α k) :
    Fintype.card ι - k ≤ hammingDist (quotientLineDir α β) v := by
  have htot := card_filter_eq_add_hammingDist (quotientLineDir α β) v
  have hle := quotientLineDir_card_subset_agree_le hα hβ hv
    (univ.filter fun i : ι => quotientLineDir α β i = v i) fun _ hi => (mem_filter.1 hi).2
  omega

/-- Unconditional correlated-agreement ceiling `IsCorrelatedAgreeLe (reedSolomon α k) u₀ u₁ k` for
every `(X - β)` quotient line `(quotientLineBase α β u, quotientLineDir α β)` with
`β ∉ range α`. -/
theorem quotientLine_isCorrelatedAgreeLe
    {α : ι → F} (hα : Function.Injective α) {β : F} (hβ : ∀ i, α i ≠ β) (k : ℕ) (u : ι → F) :
    IsCorrelatedAgreeLe (reedSolomon α k : Set (ι → F))
      (quotientLineBase α β u) (quotientLineDir α β) k :=
  fun T _ _ _ hv₁ hT => quotientLineDir_card_subset_agree_le hα hβ hv₁ T fun i hi => (hT i hi).2

/-- Natural-number fiber Cauchy–Schwarz:
`s.card ^ 2 ≤ (s.image f).card * ∑ y ∈ s.image f, (fiber y).card ^ 2`. -/
private theorem nat_card_sq_le_card_image_mul_sum_fiber_sq {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) :
    s.card ^ 2 ≤ (s.image f).card * ∑ y ∈ s.image f, (s.filter fun a => f a = y).card ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := s.image f)
    (f := fun y => ((s.filter fun a => f a = y).card : ℤ))
  have hsum : ∑ y ∈ s.image f, ((s.filter fun a => f a = y).card : ℤ) = (s.card : ℤ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun _ ha => mem_image_of_mem f ha)).symm
  rw [hsum] at hcs
  exact_mod_cast hcs

/-- Pairwise polynomial collision sum over an evaluation set `B`: for any finset `L` of polynomials
of degree `< k + 1`, the sum of squared fiber sizes of `p ↦ p.eval β` across `β ∈ B` is at most
`L.card * (B.card + (L.card - 1) * k)`. -/
private theorem sum_poly_eval_collisions_le [DecidableEq F] {k : ℕ} (B : Finset F) (L : Finset F[X])
    (hL_deg : ∀ p ∈ L, p.degree < ((k + 1 : ℕ) : WithBot ℕ)) :
    ∑ β ∈ B, ∑ y ∈ L.image (fun p : F[X] => p.eval β), (L.filter fun p => p.eval β = y).card ^ 2 ≤
      L.card * (B.card + (L.card - 1) * k) := by
  have hcoll_eq : ∀ β : F,
      ∑ y ∈ L.image (fun p : F[X] => p.eval β), (L.filter fun p => p.eval β = y).card ^ 2 =
        ∑ p ∈ L, ∑ q ∈ L, (if p.eval β = q.eval β then 1 else 0) := fun β => by
    calc ∑ y ∈ L.image (fun p : F[X] => p.eval β), (L.filter fun p => p.eval β = y).card ^ 2
        = ∑ y ∈ L.image (fun p : F[X] => p.eval β),
            ∑ p ∈ L.filter (fun p => p.eval β = y), (L.filter fun q => p.eval β = q.eval β).card :=
          Finset.sum_congr rfl fun y _ => by
            rw [sq, ← smul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun p hp => ?_
            congr 1; ext q; simp [eq_comm, (mem_filter.1 hp).2]
      _ = ∑ p ∈ L, (L.filter fun q => p.eval β = q.eval β).card :=
          Finset.sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem _ hp) _
      _ = ∑ p ∈ L, ∑ q ∈ L, (if p.eval β = q.eval β then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hcoll_eq]
  rw [Finset.sum_comm]
  calc ∑ p ∈ L, ∑ β ∈ B, ∑ q ∈ L, (if p.eval β = q.eval β then 1 else 0)
      ≤ ∑ _p ∈ L, (B.card + (L.card - 1) * k) := Finset.sum_le_sum fun p hp => by
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hp]
        simp only [↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
        refine Nat.add_le_add_left ?_ _
        calc ∑ q ∈ L.erase p, ∑ β ∈ B, (if p.eval β = q.eval β then 1 else 0)
            ≤ ∑ _q ∈ L.erase p, k := Finset.sum_le_sum fun q hq => by
              rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
              have hsub_ne : p - q ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hq).symm
              have hsub_deg : (p - q).natDegree ≤ k :=
                Nat.lt_succ_iff.1 <| (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).2 <|
                  lt_of_le_of_lt (Polynomial.degree_sub_le p q)
                    (max_lt (hL_deg p hp) (hL_deg q (Finset.mem_of_mem_erase hq)))
              have hflt : (B.filter fun β => p.eval β = q.eval β) =
                  B.filter fun β => (p - q).eval β = 0 := by
                ext β; simp [sub_eq_zero]
              rw [hflt]
              exact (Polynomial.card_filter_eval_eq_zero_le hsub_ne B).trans hsub_deg
          _ = (L.card - 1) * k := by rw [Finset.sum_const, Finset.card_erase_of_mem hp, smul_eq_mul]
    _ = L.card * (B.card + (L.card - 1) * k) := by rw [Finset.sum_const, smul_eq_mul]

/-- Pairwise polynomial collision averaging + Cauchy–Schwarz over any nonempty evaluation set
`B : Finset F`: for any finset `L` of polynomials of degree `< k + 1`, there exists `β ∈ B` whose
evaluation image satisfies
`L.card * B.card ≤ (L.image (fun p => p.eval β)).card * (B.card + (L.card - 1) * k)`. -/
private theorem exists_outOfDomain_eval_image_card_ge [DecidableEq F]
    {k : ℕ} (B : Finset F) (hB : B.Nonempty) (L : Finset F[X])
    (hL_deg : ∀ p ∈ L, p.degree < ((k + 1 : ℕ) : WithBot ℕ)) :
    ∃ β ∈ B,
      L.card * B.card ≤
        (L.image fun p : F[X] => p.eval β).card * (B.card + (L.card - 1) * k) := by
  by_cases hL : L.Nonempty
  · let coll : F → ℕ := fun β =>
      ∑ y ∈ L.image (fun p : F[X] => p.eval β), (L.filter fun p => p.eval β = y).card ^ 2
    obtain ⟨β, hβB, hβmin⟩ := Finset.exists_min_image B coll hB
    have hmul_min : B.card * coll β ≤ L.card * (B.card + (L.card - 1) * k) := by
      calc B.card * coll β = ∑ _γ ∈ B, coll β := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ γ ∈ B, coll γ := Finset.sum_le_sum fun γ hγ => hβmin γ hγ
        _ ≤ L.card * (B.card + (L.card - 1) * k) := sum_poly_eval_collisions_le B L hL_deg
    have hcs : L.card ^ 2 ≤ (L.image fun p : F[X] => p.eval β).card * coll β :=
      nat_card_sq_le_card_image_mul_sum_fiber_sq L (fun p : F[X] => p.eval β)
    have hcomb : L.card * (L.card * B.card) ≤
        L.card * ((L.image fun p : F[X] => p.eval β).card * (B.card + (L.card - 1) * k)) := by
      nlinarith [Nat.mul_le_mul_left B.card hcs,
        Nat.mul_le_mul_left (L.image fun p : F[X] => p.eval β).card hmul_min]
    exact ⟨β, hβB, Nat.le_of_mul_le_mul_left hcomb hL.card_pos⟩
  · obtain ⟨β, hβB⟩ := hB
    exact ⟨β, hβB, by simp [Finset.not_nonempty_iff_eq_empty.1 hL]⟩

end QuotientLineAlgebra

/-! ### Layer B.1: Out-of-Domain `(X - β)` Correlated-Agreement-to-List-Decoding Reduction -/

section CorrelatedAgreementToListDecoding

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Crites–Stewart Reduction (List-Decoding Counterexample ⇒ CA & MCA Error Lower Bound,
[CritesStewart2026]):** Given a received word `u : ι → F` and a finite list `L` of distinct
codewords in `reedSolomon α (k + 1)` within Hamming distance `e < |ι| - k` of `u` over an injective
domain `α : ι → F` (`|ι| < |F|`), there exists an out-of-domain point `β ∉ range α` such that the
explicit quotient line `(quotientLineBase α β u, quotientLineDir α β)` over `reedSolomon α k` has:
1. unconditional correlated-agreement ceiling `IsCorrelatedAgreeLe … k` (strictly below `|ι| - e`),
2. `mcaBadSet = lineBadSet` (exact equality of WHIR MCA and CA bad sets), and
3. `L.card * (|F| - |ι|) ≤ |lineBadSet| * ((|F| - |ι|) + (L.card - 1) * k)`. -/
theorem critesStewart_listCounterexample_to_lineBadSet
    {α : ι → F} (hα : Function.Injective α) {k e : ℕ}
    (hnQ : Fintype.card ι < Fintype.card F) (hke : k + e < Fintype.card ι)
    (u : ι → F) (L : Finset (ι → F))
    (hL_mem : ∀ c ∈ L, c ∈ reedSolomon α (k + 1) ∧ hammingDist u c ≤ e) :
    ∃ β : F, (∀ i : ι, α i ≠ β) ∧
      let u₀ := quotientLineBase α β u
      let u₁ := quotientLineDir α β
      IsCorrelatedAgreeLe (reedSolomon α k : Set (ι → F)) u₀ u₁ k ∧
      mcaBadSet (reedSolomon α k : Set (ι → F)) e u₀ u₁ =
        lineBadSet (reedSolomon α k : Set (ι → F)) e u₀ u₁ ∧
      L.card * (Fintype.card F - Fintype.card ι) ≤
        (lineBadSet (reedSolomon α k : Set (ι → F)) e u₀ u₁).card *
          ((Fintype.card F - Fintype.card ι) + (L.card - 1) * k) := by
  classical
  choose pOf hp_deg hp_eq using fun c hc => mem_reedSolomon.1 (hL_mem c hc).1
  let P : Finset F[X] := L.attach.image fun c => pOf c.val c.property
  have hP_card : P.card = L.card := by
    rw [Finset.card_image_of_injOn (fun c₁ _ c₂ _ heq =>
      Subtype.ext (by rw [← hp_eq c₁.val c₁.property, ← hp_eq c₂.val c₂.property, heq])),
      Finset.card_attach]
  have hP_deg : ∀ p ∈ P, p.degree < ((k + 1 : ℕ) : WithBot ℕ) := fun p hp => by
    obtain ⟨c, _, rfl⟩ := mem_image.1 hp
    exact hp_deg c.val c.property
  let B : Finset F := univ \ (univ.image α)
  have hB_card : B.card = Fintype.card F - Fintype.card ι := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_image_of_injective _ hα, Finset.card_univ]
  have hB_nonempty : B.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨β, hβB, hβ_bound⟩ :=
    exists_outOfDomain_eval_image_card_ge B hB_nonempty P hP_deg
  have hβ_ne : ∀ i : ι, α i ≠ β := fun i hi =>
    (Finset.mem_sdiff.1 hβB).2 (mem_image.2 ⟨i, mem_univ i, hi⟩)
  refine ⟨β, hβ_ne, ?_, ?_, ?_⟩
  · exact quotientLine_isCorrelatedAgreeLe hα hβ_ne k u
  · refine mcaBadSet_eq_lineBadSet_of_corrAgreeLe (by omega) ?_
    intro T v₀ v₁ hv₀ hv₁ hT
    exact (quotientLine_isCorrelatedAgreeLe hα hβ_ne k u T v₀ v₁ hv₀ hv₁ hT).trans (by omega)
  · have himg_sub : P.image (fun p : F[X] => p.eval β) ⊆
        lineBadSet (reedSolomon α k : Set (ι → F)) e (quotientLineBase α β u)
          (quotientLineDir α β) := by
      intro z hz
      obtain ⟨p, hpP, rfl⟩ := mem_image.1 hz
      obtain ⟨c, _, rfl⟩ := mem_image.1 hpP
      obtain ⟨q, hq_deg, hq_eq⟩ := quotientLine_exists_quotient_poly (hp_deg c.val c.property) β
      refine mem_lineBadSet.2 ⟨fun i => q.eval (α i), eval_mem_reedSolomon α hq_deg, ?_⟩
      rw [quotientLine_hammingDist_eq hβ_ne u hq_eq, hp_eq c.val c.property]
      exact (hL_mem c.val c.property).2
    rw [hP_card, hB_card] at hβ_bound
    exact hβ_bound.trans (Nat.mul_le_mul_right _ (Finset.card_le_card himg_sub))

/-- Shared algebraic reduction from a per-word out-of-domain quotient-line bad-set bound `≤ E`
(with `E * k < |F| - |ι|`) to classical combinatorial list decodability of
`reedSolomon α (k + 1)`. -/
theorem critesStewart_listDecodable_of_quotientLine_bound
    {α : ι → F} (hα : Function.Injective α) {k e E : ℕ}
    (hnQ : Fintype.card ι < Fintype.card F) (hke : k + e < Fintype.card ι)
    (hEk : E * k < Fintype.card F - Fintype.card ι)
    (hbad : ∀ (w : ι → F) (β : F), (∀ i, α i ≠ β) →
      (lineBadSet (reedSolomon α k : Set (ι → F)) e
        (quotientLineBase α β w) (quotientLineDir α β)).card ≤ E) :
    IsListDecodable (reedSolomon α (k + 1) : Set (ι → F))
      ((e : ℝ) / (Fintype.card ι : ℝ))
      (E * (Fintype.card F - Fintype.card ι - k) / (Fintype.card F - Fintype.card ι - E * k)) := by
  rw [isListDecodable_iff_forall_finset]
  intro w L hL_sub
  by_cases hL : L.Nonempty
  · have hL_mem : ∀ c ∈ L, c ∈ reedSolomon α (k + 1) ∧ hammingDist w c ≤ e := by
      intro c hc
      have hmem := hL_sub (Finset.mem_coe.2 hc)
      refine ⟨hmem.1, ?_⟩
      have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
      have hle : (hammingDist c w : ℝ) ≤ (e : ℝ) := by
        have := hmem.2
        rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
      rw [hammingDist_comm]
      exact Nat.cast_le.1 hle
    obtain ⟨β, hβ_ne, _, _, hbound⟩ :=
      critesStewart_listCounterexample_to_lineBadSet hα hnQ hke w L hL_mem
    have hE_bound : L.card * (Fintype.card F - Fintype.card ι) ≤
        E * ((Fintype.card F - Fintype.card ι) + (L.card - 1) * k) :=
      hbound.trans (Nat.mul_le_mul_right _ (hbad w β hβ_ne))
    have hL1 : 1 ≤ L.card := hL.card_pos
    have hE1 : 1 ≤ E := by
      by_contra hE0
      have hEz : E = 0 := by omega
      rw [hEz, zero_mul] at hE_bound
      have : 0 < L.card * (Fintype.card F - Fintype.card ι) := Nat.mul_pos hL1 (by omega)
      omega
    have hk_le_gap : k ≤ Fintype.card F - Fintype.card ι :=
      (Nat.le_mul_of_pos_left k hE1).trans hEk.le
    have hmul : L.card * (Fintype.card F - Fintype.card ι - E * k) ≤
        E * (Fintype.card F - Fintype.card ι - k) := by
      zify [hL1, hEk.le, hk_le_gap] at hE_bound ⊢
      linarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < Fintype.card F - Fintype.card ι - E * k)).2 hmul
  · simp [Finset.not_nonempty_iff_eq_empty.1 hL]

/-- **Crites–Stewart Reduction (Correlated Agreement Implies Classical List Decoding,
[CritesStewart2026]):** If `reedSolomon α k` satisfies line correlated agreement at Hamming
distance `e < |ι| - k` with exceptional-scalar budget `E` small enough that `E * k < |F| - |ι|`,
then `reedSolomon α (k + 1)` is combinatorially `((e / |ι|), L)`-list-decodable with explicit list
size `L = E * (|F| - |ι| - k) / (|F| - |ι| - E * k)`. -/
theorem critesStewart_correlatedAgreement_implies_listDecodable
    {α : ι → F} (hα : Function.Injective α) {k e E : ℕ}
    (hnQ : Fintype.card ι < Fintype.card F) (hke : k + e < Fintype.card ι)
    (hEk : E * k < Fintype.card F - Fintype.card ι)
    (hca : HasLineCorrelatedAgreement (reedSolomon α k : Set (ι → F)) e E) :
    IsListDecodable (reedSolomon α (k + 1) : Set (ι → F))
      ((e : ℝ) / (Fintype.card ι : ℝ))
      (E * (Fintype.card F - Fintype.card ι - k) / (Fintype.card F - Fintype.card ι - E * k)) :=
  critesStewart_listDecodable_of_quotientLine_bound hα hnQ hke hEk fun w β hβ_ne =>
    hca.card_lineBadSet_le (by omega) fun T v₀ v₁ hv₀ hv₁ hT =>
      (quotientLine_isCorrelatedAgreeLe hα hβ_ne k w T v₀ v₁ hv₀ hv₁ hT).trans (by omega)

/-- Corollary of `critesStewart_correlatedAgreement_implies_listDecodable`: WHIR mutual correlated
agreement with `E * k < |F| - |ι|` implies classical list decoding of `reedSolomon α (k + 1)`. -/
theorem critesStewart_mca_implies_listDecodable
    {α : ι → F} (hα : Function.Injective α) {k e E : ℕ}
    (hnQ : Fintype.card ι < Fintype.card F) (hke : k + e < Fintype.card ι)
    (hEk : E * k < Fintype.card F - Fintype.card ι)
    (hmca : HasLineMutualCorrelatedAgreement (reedSolomon α k : Set (ι → F)) e E) :
    IsListDecodable (reedSolomon α (k + 1) : Set (ι → F))
      ((e : ℝ) / (Fintype.card ι : ℝ))
      (E * (Fintype.card F - Fintype.card ι - k) / (Fintype.card F - Fintype.card ι - E * k)) :=
  critesStewart_correlatedAgreement_implies_listDecodable
    hα hnQ hke hEk hmca.to_correlatedAgreement

/-- Clean `2 * E` list-size corollary when the correlated-agreement error satisfies the
half-threshold `2 * E * k ≤ |F| - |ι|`. -/
theorem critesStewart_correlatedAgreement_implies_listDecodable_two_mul
    {α : ι → F} (hα : Function.Injective α) {k e E : ℕ}
    (hnQ : Fintype.card ι < Fintype.card F) (hke : k + e < Fintype.card ι)
    (h2Ek : 2 * E * k ≤ Fintype.card F - Fintype.card ι)
    (hca : HasLineCorrelatedAgreement (reedSolomon α k : Set (ι → F)) e E) :
    IsListDecodable (reedSolomon α (k + 1) : Set (ι → F))
      ((e : ℝ) / (Fintype.card ι : ℝ)) (2 * E) := by
  have h2Ek' : 2 * (E * k) ≤ Fintype.card F - Fintype.card ι := by rwa [← mul_assoc]
  have hEk : E * k < Fintype.card F - Fintype.card ι := by omega
  refine (critesStewart_correlatedAgreement_implies_listDecodable hα hnQ hke hEk hca).mono
    Set.Subset.rfl le_rfl ?_
  refine Nat.div_le_of_le_mul ?_
  have hsub : Fintype.card F - Fintype.card ι - k ≤ Fintype.card F - Fintype.card ι :=
    Nat.sub_le _ _
  have hhalf : Fintype.card F - Fintype.card ι ≤
      2 * (Fintype.card F - Fintype.card ι - E * k) := by omega
  calc E * (Fintype.card F - Fintype.card ι - k)
      ≤ E * (Fintype.card F - Fintype.card ι) := Nat.mul_le_mul_left E hsub
    _ ≤ E * (2 * (Fintype.card F - Fintype.card ι - E * k)) := Nat.mul_le_mul_left E hhalf
    _ = (Fintype.card F - Fintype.card ι - E * k) * (2 * E) := by ring

end CorrelatedAgreementToListDecoding

/-! ### Layer B.2: DEEP-FRI Refutation & Arbitrarily-Large-Field CA/MCA Refutation via BKR06 -/

section LargeFieldDisproof

/-- **Refutation of the DEEP-FRI Up-to-Capacity List-Decodability Conjecture
([BenSassonGoldbergKoppartySaraf2020], [CritesStewart2026]):** For any prime `p`, `m ≥ 4`,
`t = m / 2`, `k = p ^ (t - 1) + 1`, and every extension `K / Fq` (`|Fq| = p ^ m`), the Reed–Solomon
code `reedSolomon (algebraMap Fq K) k` fails combinatorial `(1 - p ^ t / p ^ m, L)`-list
decodability for every `L ≤ p ^ (t * (m - t))`, strictly past the Johnson bound
`(p ^ t) ^ 2 < k * p ^ m`. -/
theorem critesStewart_refutes_deepfri_listDecodability {p m : ℕ} [Fact p.Prime]
    {Fq K : Type*} [Field Fq] [Fintype Fq] [CharP Fq p]
    [Field K] [DecidableEq K] [Algebra Fq K]
    (hm4 : 4 ≤ m) (hcardq : Fintype.card Fq = p ^ m) :
    let t := m / 2
    let k := p ^ (t - 1) + 1
    (p ^ t) ^ 2 < k * p ^ m ∧
    k < p ^ t ∧
    ∀ L : ℕ, L ≤ p ^ (t * (m - t)) →
      ¬IsListDecodable (reedSolomon (algebraMap Fq K) k : Set (Fq → K))
        (((p ^ m - p ^ t : ℕ) : ℝ) / ((p ^ m : ℕ) : ℝ)) L := by
  intro t k
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hgb_gt, hJ, Lfin, hL_card, hL_prop⟩ :=
    reedSolomon_superpolynomial_listSize_explosion (K := K) hm4 hcardq
  have hk_lt : k < p ^ t := by
    have hpt : p ^ t = p * p ^ (t - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
    have hp1 : 2 ≤ p ^ (t - 1) := calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [k]; nlinarith
  refine ⟨hJ, hk_lt, fun L hL hld => ?_⟩
  rw [isListDecodable_iff_forall_finset] at hld
  have hpm_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos (by omega) m)
  have hsub : (Lfin : Set (Fq → K)) ⊆
      {c ∈ (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) |
        (hammingDist c (fun x : Fq => (algebraMap Fq K x) ^ (p ^ t)) : ℝ) ≤
          (((p ^ m - p ^ t : ℕ) : ℝ) / ((p ^ m : ℕ) : ℝ)) * (Fintype.card Fq : ℝ)} := by
    intro c hc
    obtain ⟨hc_mem, hc_dist⟩ := hL_prop c (Finset.mem_coe.1 hc)
    refine ⟨hc_mem, ?_⟩
    rw [hcardq, div_mul_cancel₀ _ hpm_pos.ne', hammingDist_comm]
    exact Nat.cast_le.2 hc_dist
  have hcard_le := hld (fun x : Fq => (algebraMap Fq K x) ^ (p ^ t)) Lfin hsub
  have hL_le : Lfin.card ≤ L := hcard_le
  dsimp only [t] at hL
  omega

/-- **Field-Size-Independent Superpolynomial CA & MCA Lower Bound (Crites–Stewart + BKR06):**
For any prime `p`, `m ≥ 4`, `t = m / 2`, `k = p ^ (t - 1)`, and **every** proper finite field
extension `K / Fq` (`|Fq| = p ^ m < |K|`), `reedSolomon (algebraMap Fq K) k` at distance
`e = p ^ m - p ^ t` lies strictly past the Johnson bound and strictly below capacity, yet admits an
explicit `(X - β)` quotient line `(u₀, u₁)` with correlated agreement `≤ k` whose CA and WHIR MCA
bad sets coincide and satisfy
`gaussianBinom p m t * (|K| - p ^ m) ≤`
`|mcaBadSet| * ((|K| - p ^ m) + (gaussianBinom p m t - 1) * k)`. -/
theorem critesStewart_bkr_superpolynomial_ca_mca_lower_bound {p m : ℕ} [Fact p.Prime]
    {Fq K : Type*} [Field Fq] [Fintype Fq] [CharP Fq p]
    [Field K] [Fintype K] [DecidableEq K] [Algebra Fq K]
    (hm4 : 4 ≤ m) (hcardq : Fintype.card Fq = p ^ m) (hproper : p ^ m < Fintype.card K) :
    let t := m / 2
    let k := p ^ (t - 1)
    let e := p ^ m - p ^ t
    (p ^ t) ^ 2 < k * p ^ m ∧
    k < p ^ t ∧
    p ^ (t * (m - t)) < gaussianBinom p m t ∧
    ∃ β : K, (∀ x : Fq, algebraMap Fq K x ≠ β) ∧
      let u : Fq → K := fun x => (algebraMap Fq K x) ^ (p ^ t)
      let u₀ := quotientLineBase (algebraMap Fq K) β u
      let u₁ := quotientLineDir (algebraMap Fq K) β
      IsCorrelatedAgreeLe (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) u₀ u₁ k ∧
      mcaBadSet (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e u₀ u₁ =
        lineBadSet (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e u₀ u₁ ∧
      gaussianBinom p m t * (Fintype.card K - p ^ m) ≤
        (mcaBadSet (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e u₀ u₁).card *
          ((Fintype.card K - p ^ m) + (gaussianBinom p m t - 1) * k) := by
  intro t k e
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h2tm : 2 * t ≤ m := Nat.mul_div_le m 2
  have hJ : (p ^ t) ^ 2 < k * p ^ m := by
    calc (p ^ t) ^ 2 = p ^ (2 * t) := by rw [← pow_mul, mul_comm]
      _ < p ^ (t - 1 + m) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ = k * p ^ m := pow_add p (t - 1) m
  have hk_lt : k < p ^ t := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨hgb_gt, _, Lfin, hL_card, hL_prop⟩ :=
    reedSolomon_superpolynomial_listSize_explosion (K := K) hm4 hcardq
  obtain ⟨Lsub, hLsub, hLsub_card⟩ := Finset.exists_subset_card_eq hL_card
  have hke : k + e < Fintype.card Fq := by
    rw [hcardq]
    have hpt_le : p ^ t ≤ p ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨β, hβ_ne, hca_line, hmca_eq, hbound⟩ :=
    critesStewart_listCounterexample_to_lineBadSet (algebraMap Fq K).injective
      (hcardq ▸ hproper) hke (fun x : Fq => (algebraMap Fq K x) ^ (p ^ t)) Lsub
      (fun c hc => hL_prop c (hLsub hc))
  rw [hLsub_card, hcardq, ← hmca_eq] at hbound
  exact ⟨hJ, hk_lt, hgb_gt, β, hβ_ne, hca_line, hmca_eq, hbound⟩

/-- Helper: real Johnson-bound and capacity inequalities from integer conditions
`(a ^ 2 < k * n)` and `k < a ≤ n`. -/
private theorem johnson_and_capacity_of_nat {k a n : ℕ} (han : a ≤ n) (hka : k < a)
    (hJ : a ^ 2 < k * n) :
    1 - Real.sqrt ((k : ℝ) / n) < ((n - a : ℕ) : ℝ) / n ∧
      ((n - a : ℕ) : ℝ) / n < 1 - (k : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have he_eq : ((n - a : ℕ) : ℝ) / n = 1 - (a : ℝ) / n := by
    rw [Nat.cast_sub han, sub_div, div_self hn_pos.ne']
  rw [he_eq]
  refine ⟨?_, ?_⟩
  · have hsq : ((a : ℝ) / n) ^ 2 < (k : ℝ) / n := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) hn_pos]
      cast_nlinarith [hJ]
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rw [Real.sqrt_sq (by positivity)] at hsqrt
    linarith
  · have hk_r : (k : ℝ) < a := Nat.cast_lt.2 hka
    linarith [div_lt_div_of_pos_right hk_r hn_pos]

/-- **Arbitrarily-Large-Field Refutation of Polynomial-Numerator CA & WHIR MCA Bounds
([CritesStewart2026]):** For every constant `C₀ : ℝ`, every fixed exponent `c : ℕ`, and every
minimum field-size floor `Q_min : ℕ`, there exist a finite field `K` of size `|K| ≥ Q_min`, an
injective subfield domain `α : ι → K` (`n = 2 ^ m`), a degree bound `k`, a distance
`δ ∈ (1 - √ρ, 1 - ρ)`, and an explicit affine line `(u₀, u₁)` with correlated agreement `≤ k` whose
CA and WHIR MCA bad-scalar sets coincide and satisfy both `C₀ * n ^ c < |mcaBadSet|` and
`C₀ * n ^ c / |K| < |mcaBadSet| / |K|`. -/
theorem critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca
    (C₀ : ℝ) (c Q_min : ℕ) :
    ∃ (K ι : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype ι)
      (α : ι → K) (_ : Function.Injective α) (k e : ℕ) (u₀ u₁ : ι → K),
      Q_min ≤ Fintype.card K ∧
      0 < k ∧ k + e < Fintype.card ι ∧
      1 - Real.sqrt ((k : ℝ) / Fintype.card ι) < (e : ℝ) / Fintype.card ι ∧
      (e : ℝ) / Fintype.card ι < 1 - (k : ℝ) / Fintype.card ι ∧
      IsCorrelatedAgreeLe (reedSolomon α k : Set (ι → K)) u₀ u₁ k ∧
      mcaBadSet (reedSolomon α k : Set (ι → K)) e u₀ u₁ =
        lineBadSet (reedSolomon α k : Set (ι → K)) e u₀ u₁ ∧
      C₀ * (Fintype.card ι : ℝ) ^ c <
        (mcaBadSet (reedSolomon α k : Set (ι → K)) e u₀ u₁).card ∧
      C₀ * (Fintype.card ι : ℝ) ^ c / (Fintype.card K : ℝ) <
        ((mcaBadSet (reedSolomon α k : Set (ι → K)) e u₀ u₁).card : ℝ) /
          (Fintype.card K : ℝ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * max 0 C₀)
  set m := max 4 (4 * c + 2 * M₀ + 4)
  set t := m / 2
  set k := 2 ^ (t - 1)
  set L := gaussianBinom 2 m t
  set d := max 2 (Q_min + L * k + 2)
  obtain ⟨Fq, K, _, _, _, _, _, _, _, _, _, hcardq, hcardK, _⟩ :=
    exists_finiteField_powerBasis 2 m d (by omega) (by omega)
  let : DecidableEq K := Classical.decEq K
  have hQ_ge_big : Q_min + 2 ^ m + L * k + 1 ≤ Fintype.card K := by
    have hprod : 2 ^ m * (Q_min + L * k + 2) ≤ (2 ^ m) ^ d := by
      have h1 : Q_min + L * k + 2 ≤ 2 ^ (d - 1) := by
        have hlt := Nat.lt_two_pow_self (n := d - 1)
        omega
      calc 2 ^ m * (Q_min + L * k + 2)
          ≤ 2 ^ m * 2 ^ (d - 1) := Nat.mul_le_mul_left _ h1
        _ ≤ 2 ^ m * (2 ^ m) ^ (d - 1) := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (Nat.le_self_pow (by omega) 2) _)
        _ = (2 ^ m) ^ d := by rw [← pow_succ', show d - 1 + 1 = d by omega]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    rw [hcardK]
    calc Q_min + 2 ^ m + L * k + 1
        = 2 ^ m + (Q_min + L * k + 1) := by omega
      _ ≤ 2 ^ m + 2 ^ m * (Q_min + L * k + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
      _ = 2 ^ m * (Q_min + L * k + 2) := by ring
      _ ≤ (2 ^ m) ^ d := hprod
  have hproper : 2 ^ m < Fintype.card K := by omega
  obtain ⟨hJ, hk_lt, hgb_gt, β, _, hca_line, hmca_eq, hbound⟩ :=
    critesStewart_bkr_superpolynomial_ca_mca_lower_bound (p := 2) (m := m) (Fq := Fq) (K := K)
      (le_max_left _ _) hcardq hproper
  set e := 2 ^ m - 2 ^ t
  set u : Fq → K := fun x => (algebraMap Fq K x) ^ (2 ^ t)
  set u₀ := quotientLineBase (algebraMap Fq K) β u
  set u₁ := quotientLineDir (algebraMap Fq K) β
  set Nbad := (mcaBadSet (reedSolomon (algebraMap Fq K) k : Set (Fq → K)) e u₀ u₁).card
  have hbound' : L * (Fintype.card K - 2 ^ m) ≤
      Nbad * ((Fintype.card K - 2 ^ m) + (L - 1) * k) := hbound
  have h2Nbad : L ≤ 2 * Nbad := by
    have hgap_ge : (L - 1) * k ≤ Fintype.card K - 2 ^ m :=
      (Nat.mul_le_mul_right k (Nat.sub_le L 1)).trans (by omega)
    have h2 : L * (Fintype.card K - 2 ^ m) ≤ (2 * Nbad) * (Fintype.card K - 2 ^ m) := by
      have hstep : L * (Fintype.card K - 2 ^ m) ≤ Nbad * (2 * (Fintype.card K - 2 ^ m)) :=
        hbound'.trans (Nat.mul_le_mul_left Nbad (by omega))
      linarith
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hpow_dom : 2 * M₀ * (2 ^ m) ^ c < L := by
    have hexp : M₀ + c * m + 1 ≤ t * (m - t) := by
      have : 2 * c + M₀ + 2 ≤ t := by dsimp only [t, m]; omega
      have : 2 * c + M₀ + 2 ≤ m - t := by dsimp only [t, m]; omega
      have : m ≤ 2 * t + 1 := by dsimp only [t]; omega
      nlinarith
    calc 2 * M₀ * (2 ^ m) ^ c
        < 2 * 2 ^ M₀ * 2 ^ (m * c) := by
          rw [← pow_mul]
          exact Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by norm_num)) (by positivity)
      _ = 2 ^ (M₀ + c * m + 1) := by
          rw [show 2 * 2 ^ M₀ * 2 ^ (m * c) = 2 ^ 1 * 2 ^ M₀ * 2 ^ (c * m) by ring_nf,
            ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (t * (m - t)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ < L := hgb_gt
  have hNbad_gt : C₀ * (Fintype.card Fq : ℝ) ^ c < (Nbad : ℝ) := by
    rw [hcardq]
    have hC0 : C₀ ≤ max 0 C₀ := le_max_right _ _
    have hpow_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ c := by positivity
    cast_nlinarith [hpow_dom, h2Nbad, hM₀]
  have h2t_le : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ⟨hδ_lo, hδ_hi⟩ := johnson_and_capacity_of_nat h2t_le hk_lt hJ
  have hk_lt' : k < 2 ^ t := hk_lt
  have hke_lt : k + e < Fintype.card Fq := by rw [hcardq]; dsimp only [e]; omega
  refine ⟨K, Fq, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap Fq K, (algebraMap Fq K).injective, k, e, u₀, u₁,
    by omega, by positivity, hke_lt, by rwa [hcardq], by rwa [hcardq],
    hca_line, hmca_eq, hNbad_gt, div_lt_div_of_pos_right hNbad_gt (Nat.cast_pos.2 (by omega))⟩

end LargeFieldDisproof

/-! ### Layer B.3: All-Characteristic Error-Probability-1 Affine Line & MCA-vs-CA Separation -/

section ErrorProbOne

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- Shared Frobenius norm expansion `(u + v) ^ (p ^ a + 1)` in characteristic `p`. -/
private theorem add_pow_char_pow_succ {p a : ℕ} [Fact p.Prime] [CharP F p] (u v : F) :
    (u + v) ^ (p ^ a + 1) =
      u ^ (p ^ a + 1) + v * u ^ (p ^ a) + v ^ (p ^ a) * u + v ^ (p ^ a + 1) := by
  rw [pow_succ, add_pow_char_pow u v p a]
  have hu : u ^ (p ^ a + 1) = u ^ (p ^ a) * u := pow_succ u (p ^ a)
  have hv : v ^ (p ^ a + 1) = v ^ (p ^ a) * v := pow_succ v (p ^ a)
  rw [hu, hv]
  ring

/-- Pigeonhole norm-fiber existence over `𝔽_{q^2}`: for any `q` (`|F| = q ^ 2`), `1 ≤ r < q`, and
any `z : F`, there exists `c ∈ F` (`c ≠ 0 ∧ c ^ q = c`) such that `(x ^ r + z) ^ (q + 1) = c` for
at least `q + 1` elements `x : F`. -/
private theorem exists_frobPower_norm_fiber_ge [DecidableEq F] {q r : ℕ}
    (hcard : Fintype.card F = q ^ 2) (hr1 : 1 ≤ r) (hrq : r < q) (z : F) :
    ∃ c : F, c ≠ 0 ∧ c ^ q = c ∧
      q + 1 ≤ (univ.filter fun x : F => (x ^ r + z) ^ (q + 1) = c).card := by
  let Fsub : Finset F := univ.filter fun c : F => c ≠ 0 ∧ c ^ q = c
  have hFsub_le : Fsub.card ≤ q - 1 := by
    let g : F[X] := X ^ q - X
    have hg_deg : g.natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow q
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        omega
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hg_deg
      omega
    have hle : (insert (0 : F) Fsub).card ≤ q :=
      (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hg_ne fun x hx => by
        rcases mem_insert.1 hx with rfl | hx
        · simp [g, zero_pow (by omega : q ≠ 0)]
        · simp [g, (mem_filter.1 hx).2.2]).trans (le_of_eq hg_deg)
    have h0 : (0 : F) ∉ Fsub := by simp [Fsub]
    finset_card
  let A : Finset F := univ.filter fun x : F => x ^ r + z ≠ 0
  have hA_ge : q ^ 2 - r ≤ A.card := by
    let h : F[X] := X ^ r + C z
    have hh_deg : h.natDegree = r := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow r
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        omega
    have hh_ne : h ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hh_deg
      omega
    have hzeros : (univ.filter fun x : F => x ^ r + z = 0).card ≤ r :=
      (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hh_ne fun x hx => by
        simpa [h] using (mem_filter.1 hx).2).trans (le_of_eq hh_deg)
    have hsplit : (univ.filter fun x : F => x ^ r + z = 0).card + A.card = q ^ 2 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
        (p := fun x : F => x ^ r + z = 0)
      simpa [A, hcard] using this
    omega
  have hmaps : ∀ x ∈ A, (x ^ r + z) ^ (q + 1) ∈ Fsub := by
    intro x hx
    refine mem_filter.2 ⟨mem_univ _, pow_ne_zero _ (mem_filter.1 hx).2, ?_⟩
    have hpow_q2 : (x ^ r + z) ^ (q ^ 2) = x ^ r + z := by
      rw [← hcard]
      exact FiniteField.pow_card _
    calc ((x ^ r + z) ^ (q + 1)) ^ q
        = (x ^ r + z) ^ (q ^ 2 + q) := by
          rw [← pow_mul]
          congr 1
          ring
      _ = (x ^ r + z) ^ (q ^ 2) * (x ^ r + z) ^ q := pow_add _ _ _
      _ = (x ^ r + z) * (x ^ r + z) ^ q := by rw [hpow_q2]
      _ = (x ^ r + z) ^ (q + 1) := by rw [pow_succ']
  have hlt : Fsub.card * q < A.card := by
    have hmul : Fsub.card * q ≤ (q - 1) * q := Nat.mul_le_mul_right q hFsub_le
    have hq2_eq : (q - 1) * q + q = q ^ 2 := by
      zify [show 1 ≤ q by omega]
      ring
    omega
  obtain ⟨c, hcFsub, hc_lt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  have hsub : A.filter (fun x => (x ^ r + z) ^ (q + 1) = c) ⊆
      univ.filter fun x : F => (x ^ r + z) ^ (q + 1) = c := fun x hx =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  exact ⟨c, (mem_filter.1 hcFsub).2.1, (mem_filter.1 hcFsub).2.2,
    (Nat.succ_le_of_lt hc_lt).trans (Finset.card_le_card hsub)⟩

/-- Correlated agreement ceiling `≤ 2 * r` for the Frobenius-power affine line `(frobPowerBase q r,
frobPowerDir q r)` against `reedSolomon id (r + 1)` over `𝔽_{q^2}`. -/
theorem frobPower_isCorrelatedAgreeLe {q r : ℕ} (hcard : Fintype.card F = q ^ 2) (hr1 : 1 ≤ r) :
    IsCorrelatedAgreeLe (reedSolomon (id : F → F) (r + 1) : Set (F → F))
      (frobPowerBase q r) (frobPowerDir q r) (2 * r) := by
  intro T v₀ v₁ hv₀ hv₁ hT
  obtain ⟨g₀, hg₀_deg, rfl⟩ := mem_reedSolomon.1 hv₀
  obtain ⟨g₁, hg₁_deg, rfl⟩ := mem_reedSolomon.1 hv₁
  have hdeg_le : ∀ g : F[X], g.degree < ((r + 1 : ℕ) : WithBot ℕ) → g.natDegree ≤ r := by
    intro g hg
    by_cases h0 : g = 0
    · simp [h0]
    · exact Nat.lt_succ_iff.1 ((Polynomial.natDegree_lt_iff_degree_lt h0).2 hg)
  have hg₀_nat : g₀.natDegree ≤ r := hdeg_le g₀ hg₀_deg
  have hg₁_nat : g₁.natDegree ≤ r := hdeg_le g₁ hg₁_deg
  let H : F[X] := X ^ r * g₁ - g₀
  have hH_van : ∀ x ∈ T, H.eval x = 0 := by
    intro x hx
    obtain ⟨h0, h1⟩ := hT x hx
    have h0' : g₀.eval x = x ^ (r * (q + 1)) := h0.symm
    have h1' : g₁.eval x = x ^ (r * q) := h1.symm
    simp only [H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      h0', h1']
    rw [← pow_add, show r + r * q = r * (q + 1) by ring, sub_self]
  by_cases hH0 : H ≠ 0
  · have hH_deg : H.natDegree ≤ 2 * r := by
      dsimp only [H]
      compute_degree!
      omega
    exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hH0 hH_van).trans hH_deg
  · push Not at hH0
    have heq : X ^ r * g₁ = g₀ := sub_eq_zero.1 hH0
    have hg₁_deg0 : g₁.natDegree = 0 := by
      by_cases h0 : g₁ = 0
      · simp [h0]
      · have hmul : (X ^ r * g₁).natDegree = r + g₁.natDegree := by
          rw [Polynomial.natDegree_mul (pow_ne_zero r Polynomial.X_ne_zero) h0,
            Polynomial.natDegree_X_pow]
        rw [heq] at hmul
        omega
    let c : F := g₁.coeff 0
    have hg₁_C : g₁ = C c := Polynomial.eq_C_of_natDegree_eq_zero hg₁_deg0
    let K : F[X] := X ^ r - C (c ^ q)
    have hK_deg : K.natDegree = r := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow r
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        omega
    have hK_ne : K ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hK_deg; omega
    have hK_van : ∀ x ∈ T, K.eval x = 0 := fun x hx => by
      have h1 : x ^ (r * q) = c := by
        simpa [frobPowerDir_apply, hg₁_C] using (hT x hx).2
      have hpow_q2 : x ^ (q ^ 2) = x := by rw [← hcard]; exact FiniteField.pow_card x
      have hxr : x ^ r = c ^ q := by
        calc x ^ r = (x ^ (q ^ 2)) ^ r := by rw [hpow_q2]
          _ = x ^ (q ^ 2 * r) := (pow_mul x (q ^ 2) r).symm
          _ = x ^ (r * q * q) := by congr 1; ring
          _ = (x ^ (r * q)) ^ q := pow_mul x (r * q) q
          _ = c ^ q := by rw [h1]
      simp [K, hxr]
    exact ((Polynomial.card_le_natDegree_of_forall_eval_eq_zero hK_ne hK_van).trans
      (le_of_eq hK_deg)).trans (by omega)

/-- **All-Characteristic Error-Probability-1 Affine-Line Disproof of CA & WHIR MCA
([CritesStewart2026]):** Over any quadratic finite field `F` of size `q ^ 2` (`q = p ^ a ≥ 3`) and
every dimension `k = r + 1` with `1 ≤ r` and `2 * r ≤ q`, the explicit affine line
`(frobPowerBase q r, frobPowerDir q r)` against `Code = reedSolomon id (r + 1)` at distance
`e = q ^ 2 - (q + 1)` satisfies:
1. strictly past the Johnson bound `(q + 1) ^ 2 < (r + 1) * q ^ 2` and strictly below capacity
   `2 * r < q + 1`,
2. `IsCorrelatedAgreeLe Code u₀ u₁ (2 * r)`,
3. `lineBadSet Code e u₀ u₁ = Finset.univ` AND `mcaBadSet Code e u₀ u₁ = Finset.univ` (exact error
   probability `1`), refuting `HasLineCorrelatedAgreement Code e E` and
   `HasLineMutualCorrelatedAgreement Code e E` for every `E < q ^ 2`. -/
theorem critesStewart_errorProbOne_affineLine [DecidableEq F] {p a r : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = (p ^ a) ^ 2) (hr1 : 1 ≤ r) (h2r : 2 * r ≤ p ^ a) (hq3 : 3 ≤ p ^ a) :
    let q := p ^ a
    let Code : Set (F → F) := (reedSolomon (id : F → F) (r + 1) : Set (F → F))
    let u₀ := frobPowerBase (F := F) q r
    let u₁ := frobPowerDir (F := F) q r
    let e := q ^ 2 - (q + 1)
    (q + 1) ^ 2 < (r + 1) * q ^ 2 ∧
    2 * r < q + 1 ∧
    IsCorrelatedAgreeLe Code u₀ u₁ (2 * r) ∧
    lineBadSet Code e u₀ u₁ = univ ∧
    mcaBadSet Code e u₀ u₁ = univ ∧
    ∀ E < q ^ 2,
      ¬HasLineCorrelatedAgreement Code e E ∧ ¬HasLineMutualCorrelatedAgreement Code e E := by
  intro q Code u₀ u₁ e
  have hcard_q : Fintype.card F = q ^ 2 := hcard
  have hq_sq : q + 1 ≤ q ^ 2 := by have : 3 ≤ q := hq3; nlinarith
  have hJ_ineq : (q + 1) ^ 2 < (r + 1) * q ^ 2 := by
    have : 3 ≤ q := hq3
    nlinarith
  have hca : IsCorrelatedAgreeLe Code u₀ u₁ (2 * r) := frobPower_isCorrelatedAgreeLe hcard hr1
  have hline_univ : lineBadSet Code e u₀ u₁ = univ := by
    ext z
    simp only [mem_lineBadSet, mem_univ, iff_true]
    obtain ⟨c, _, _, hfib⟩ := exists_frobPower_norm_fiber_ge hcard hr1 (by omega) z
    change q + 1 ≤ (univ.filter fun x : F => (x ^ r + z) ^ (q + 1) = c).card at hfib
    let g : F[X] := C (c - z ^ (q + 1)) - C (z ^ q) * X ^ r
    have hg_deg : g.degree < ((r + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.2 (Nat.succ_pos r)))
          ((Polynomial.degree_C_mul_X_pow_le r _).trans_lt
            (WithBot.coe_lt_coe.2 (Nat.lt_succ_self r))))
    refine ⟨fun x => g.eval x, eval_mem_reedSolomon id hg_deg, ?_⟩
    have hsub : (univ.filter fun x : F => (x ^ r + z) ^ (q + 1) = c) ⊆
        univ.filter fun x : F => u₀ x + z * u₁ x = g.eval x := by
      intro x hx
      have hnorm : (x ^ r + z) ^ (q + 1) = c := (mem_filter.1 hx).2
      have hexp := add_pow_char_pow_succ (p := p) (a := a) (x ^ r) z
      rw [← pow_mul, ← pow_mul] at hexp
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [u₀, u₁, frobPowerBase_apply, frobPowerDir_apply, g, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination hnorm - hexp
    have htot := card_filter_eq_add_hammingDist (fun x => u₀ x + z * u₁ x) (fun x => g.eval x)
    rw [hcard_q] at htot
    have hle := Finset.card_le_card hsub
    dsimp only [e]; omega
  have he_lt : e < Fintype.card F := by
    rw [hcard_q]; dsimp only [e]; omega
  have h2r_le : 2 * r ≤ Fintype.card F - e - 1 := by
    rw [hcard_q]; dsimp only [e]; omega
  have hmca_univ : mcaBadSet Code e u₀ u₁ = univ := by
    rw [mcaBadSet_eq_lineBadSet_of_corrAgreeLe he_lt
      (fun T v₀ v₁ hv₀ hv₁ hT => (hca T v₀ v₁ hv₀ hv₁ hT).trans h2r_le), hline_univ]
  refine ⟨hJ_ineq, by omega, hca, hline_univ, hmca_univ, fun E hE => ?_⟩
  have hnot_ca : ¬HasLineCorrelatedAgreement Code e E := fun h => by
    have hle := h.card_lineBadSet_le he_lt
      (fun T v₀ v₁ hv₀ hv₁ hT => (hca T v₀ v₁ hv₀ hv₁ hT).trans h2r_le)
    rw [hline_univ, Finset.card_univ, hcard_q] at hle
    omega
  exact ⟨hnot_ca, fun hm => hnot_ca hm.to_correlatedAgreement⟩

/-- Two distinct translates of a norm fiber `W = {x | x ^ (q + 1) = c₀}` in `𝔽_{q^2}` intersect in
at most `2` points (roots of the nonzero quadratic `z ^ q * X ^ 2 + z ^ (q + 1) * X + z * c₀`). -/
private theorem normFiber_shift_inter_card_le [DecidableEq F] {p a : ℕ} [Fact p.Prime] [CharP F p]
    (c₀ z : F) (hz0 : z ≠ 0) :
    let q := p ^ a
    let W : Finset F := univ.filter fun x : F => x ^ (q + 1) = c₀
    ((W.image fun y => y - z) ∩ W).card ≤ 2 := by
  intro q W
  let Q : F[X] := C (z ^ q) * X ^ 2 + C (z ^ (q + 1)) * X + C (z * c₀)
  have hQ_deg : Q.natDegree = 2 := by
    dsimp only [Q]
    compute_degree!
    exact fun h => absurd h hz0
  have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hQ_ne fun x hx => by
    obtain ⟨hxWz, hxW⟩ := mem_inter.1 hx
    obtain ⟨y, hyW, rfl⟩ := mem_image.1 hxWz
    have hy_norm : y ^ (q + 1) = c₀ := (mem_filter.1 hyW).2
    have hx_norm : (y - z) ^ (q + 1) = c₀ := (mem_filter.1 hxW).2
    have hexp := add_pow_char_pow_succ (p := p) (a := a) (y - z) z
    rw [sub_add_cancel, hy_norm, hx_norm] at hexp
    have hlin : z * (y - z) ^ q + z ^ q * (y - z) + z ^ (q + 1) = 0 := by
      linear_combination -hexp
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hpow1 : (y - z) ^ (q + 1) = (y - z) ^ q * (y - z) := pow_succ _ q
    linear_combination (y - z) * hlin - z * hx_norm + z * hpow1).trans (le_of_eq hQ_deg)

/-- **Pure MCA-vs-CA Separation over `𝔽_{q^2}` (`q ≥ 4`, `k = 2`):** Zeroing out the `r = 1`
Frobenius-power line `(x ↦ x ^ (q + 1), x ↦ x ^ q)` on a single norm fiber `W` of size `≥ q + 1`
yields a pair `(u₀', u₁')` that **satisfies** correlated agreement at agreement threshold `q - 1`
(distance `e = q ^ 2 - (q - 1)`, strictly past the Johnson bound), yet puts **every nonzero scalar**
`z ≠ 0` into `mcaBadSet` (`q ^ 2 - 1 ≤ |mcaBadSet|`, MCA error probability `≥ 1 - 1 / q ^ 2`). -/
theorem critesStewart_mca_strictly_stronger_than_ca [DecidableEq F] {p a : ℕ} [Fact p.Prime]
    [CharP F p] (hcard : Fintype.card F = (p ^ a) ^ 2) (hq4 : 4 ≤ p ^ a) :
    let q := p ^ a
    let Code : Set (F → F) := (reedSolomon (id : F → F) 2 : Set (F → F))
    let e := q ^ 2 - (q - 1)
    (q - 1) ^ 2 < 2 * q ^ 2 ∧
    ∃ u₀' u₁' : F → F,
      (∃ (T : Finset F) (v₀ v₁ : F → F),
        v₀ ∈ Code ∧ v₁ ∈ Code ∧ q - 1 ≤ T.card ∧ ∀ x ∈ T, u₀' x = v₀ x ∧ u₁' x = v₁ x) ∧
      q ^ 2 - 1 ≤ (mcaBadSet Code e u₀' u₁').card := by
  intro q Code e
  have hJ : (q - 1) ^ 2 < 2 * q ^ 2 := by
    have : 4 ≤ q := hq4
    zify [show 1 ≤ q by omega]
    nlinarith
  obtain ⟨c₀, _, _, hW_ge⟩ := exists_frobPower_norm_fiber_ge (r := 1) hcard le_rfl (by omega) 0
  let W : Finset F := univ.filter fun x : F => x ^ (q + 1) = c₀
  have hW_card : q + 1 ≤ W.card := by simpa [W] using hW_ge
  let u₀' : F → F := fun x => if x ∈ W then 0 else x ^ (q + 1)
  let u₁' : F → F := fun x => if x ∈ W then 0 else x ^ q
  refine ⟨hJ, u₀', u₁', ?_, ?_⟩
  · refine ⟨W, 0, 0, (reedSolomon id 2).zero_mem, (reedSolomon id 2).zero_mem, by omega,
      fun x hx => by simp [u₀', u₁', hx]⟩
  · have hsub_nz : (univ.erase (0 : F)) ⊆ mcaBadSet Code e u₀' u₁' := by
      intro z hz
      have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz
      let Wz : Finset F := W.image fun y => y - z
      have hWz_card : q + 1 ≤ Wz.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.1 h)]
        exact hW_card
      have hinter_le : (Wz ∩ W).card ≤ 2 := normFiber_shift_inter_card_le (a := a) c₀ z hz0
      let S : Finset F := Wz \ W
      have hS_ge : q - 1 ≤ S.card := by
        have hsd : S.card + (Wz ∩ W).card = Wz.card := Finset.card_sdiff_add_card_inter Wz W
        omega
      let g : F[X] := C (c₀ - z ^ (q + 1)) - C (z ^ q) * X
      have hg_deg : g.degree < ((2 : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.2 (by decide))) ?_)
        rw [← pow_one (X : F[X])]
        exact (Polynomial.degree_C_mul_X_pow_le 1 (z ^ q)).trans_lt
          (WithBot.coe_lt_coe.2 (by decide))
      have hS_agree : ∀ x ∈ S, u₀' x + z * u₁' x = g.eval x := by
        intro x hx
        obtain ⟨hxWz, hxNotW⟩ := mem_sdiff.1 hx
        obtain ⟨y, hyW, rfl⟩ := mem_image.1 hxWz
        have hy_norm : y ^ (q + 1) = c₀ := (mem_filter.1 hyW).2
        have hexp := add_pow_char_pow_succ (p := p) (a := a) (y - z) z
        rw [sub_add_cancel, hy_norm] at hexp
        simp only [u₀', u₁', hxNotW, ↓reduceIte, g, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X]
        linear_combination -hexp
      refine mem_mcaBadSet.2 ⟨fun x => g.eval x, eval_mem_reedSolomon id hg_deg, ?_, ?_⟩
      · have htot := card_filter_eq_add_hammingDist (fun x => u₀' x + z * u₁' x) (fun x => g.eval x)
        have hcard_q : Fintype.card F = q ^ 2 := hcard
        have hq_le_sq : q - 1 ≤ q ^ 2 := by
          have : 4 ≤ q := hq4
          nlinarith
        rw [hcard_q] at htot
        have hle := Finset.card_le_card (s := S)
          (t := univ.filter fun x : F => u₀' x + z * u₁' x = g.eval x)
          fun x hx => mem_filter.2 ⟨mem_univ _, hS_agree x hx⟩
        dsimp only [e]
        omega
      · rintro ⟨v₀, hv₀, v₁, hv₁, hagree⟩
        have hS_corr : ∀ x ∈ S, frobPowerBase q 1 x = v₀ x ∧ frobPowerDir q 1 x = v₁ x := by
          intro x hx
          have hxNotW : x ∉ W := (mem_sdiff.1 hx).2
          simpa [u₀', u₁', hxNotW, frobPowerBase_apply, frobPowerDir_apply] using
            hagree x (hS_agree x hx)
        have hle2 := frobPower_isCorrelatedAgreeLe (r := 1) hcard le_rfl S v₀ v₁ hv₀ hv₁ hS_corr
        omega
    have hcard_er : (univ.erase (0 : F)).card = q ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, hcard]
    exact hcard_er ▸ Finset.card_le_card hsub_nz

end ErrorProbOne

end Cslib.Code.Capacity
