/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRTranslation
import CslibFrontier.Foundations.BooleanAnalysis.AffineDegree
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialEvaluationBounds
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.LinearCombination

/-!
# Degree bounds for subset sum

The **subset-sum polynomial** `m - ∑ᵢ cᵢ xᵢ` (`Cslib.Logic.PL.Algebraic.subsetSumPoly`) over a field
`F`, with the Boolean axioms, asks for a subset of the coefficients `cᵢ` summing to `m`.
Theorem 5.1 of the author manuscript of Impagliazzo, Pudlák and Sgall [ImpagliazzoPudlakSgall1999]
(Section 4 of ECCC TR97-042) states that for nonzero real `c₁, …, cₙ` and arbitrary real `m`, this
polynomial has no polynomial calculus refutation of degree `⌈n/2⌉`. Here this is
`Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`, for the polynomial calculus proofs
`Cslib.Logic.PL.PC.IsProof` with the Boolean axioms as inputs. Since the Nullstellensatz proofs
`Cslib.Logic.PL.NS.IsProof` are simulated in the same degree
(`Cslib.Logic.PL.PC.RefutableInDegree.of_ns`), the bound also holds for Nullstellensatz
(`Cslib.Logic.PL.NS.not_refutableInDegree_subsetSumPoly`). When `m` is not a subset sum of the
`cᵢ`, the system is refutable in degree `n + 1` by completeness
(`Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_iff`), so this is a genuine degree lower bound.

For unit weights `c = 1` and `m ∉ {0, …, n}`, this file also formalizes:

* **Matching polynomial calculus upper bound**
  (`Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one`):
  extending the variable-splitting argument of Section 4, Theorem 4.2 of the author manuscript of
  [ImpagliazzoPudlakSgall1999] (numbered Theorem 3.2 in ECCC TR97-042) to arbitrary fields `F` and
  arbitrary field elements `m` satisfying `∀ j ≤ n, (j : F) ≠ m`. (The manuscript's proof uses
  `m ∉ {0, …, n}` in the field; a literal reading of the printed characteristic comparison can
  admit satisfiable instances such as `m = 4`, `n = 1` in `𝔽₃`. Stating `∀ j ≤ n, (j : F) ≠ m`
  directly and handling repeated roots via coprimality and degree-bounded Euclidean reduction
  yields a refutation of degree at most `⌈n/2⌉ + 1`, and `0` when `n = 0`, over every field `F`.)
  Combining with the lower bound pins the exact PC degree threshold to `⌈n/2⌉ + 1` whenever
  `n ≥ 1` and `⌈n/2⌉! ≠ 0` (`Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one_iff`).
* **Cube-inverse degree lower bound and exact static Nullstellensatz threshold**
  (`Cslib.Logic.PL.Algebraic.card_le_totalDegree_of_eval_mul_subsetSumPoly_one`,
  `Cslib.Logic.PL.NS.not_refutableInDegree_subsetSumPoly_one`,
  `Cslib.Logic.PL.NS.refutableInDegree_subsetSumPoly_one_iff`):
  over any field with `n! ≠ 0`, every polynomial `p` whose product with `m - ∑ Xᵢ` equals `1` on
  the Boolean cube `{0, 1}ⁿ` has total degree at least `n` (Corollary 5.4 of
  [ForbesShpilkaTzameretWigderson2021], §5.2 of ECCC TR16-098): the unique multilinear inverse on
  the cube evaluates to `(m - |T|)⁻¹` at `1_T`, whose top subset Möbius coefficient equals
  `n! / (m)_{n + 1} ≠ 0` (the opposite-sign counterpart of the Appendix B proof via
  Proposition B.1 and Subclaim B.2 of ECCC TR16-098 for `∑ Xᵢ - β`). As a static Nullstellensatz
  consequence, for `n ≥ 1` and every `m : F`, there is no Nullstellensatz refutation of degree at
  most `n`; pairing this lower bound with degree-`n + 1` Nullstellensatz completeness pins the
  exact NS threshold to `n + 1` when `m ∉ {0, …, n}`. Under `n ≥ 1`, `m ∉ {0, …, n}`, and the
  respective factorial hypotheses (`⌈n/2⌉! ≠ 0` for PC, `n! ≠ 0` for NS), the exact thresholds are
  `⌈n/2⌉ + 1` for PC and `n + 1` for NS, whose ratio approaches `2` as `n → ∞` (e.g., `3` vs. `5`
  at `n = 4`, and both equal `2` at `n = 1`).

The proof of the lower bound in Theorem 5.1 holds over every field in which `⌈n/2⌉!` is nonzero,
so in characteristic zero and in every characteristic larger than `⌈n/2⌉`; the source states it
over `ℝ`. This is a mild generalization of the source statement, with the same proof: Lemma 5.2 is
applied only to functions of degree below `⌈n/2⌉`, and needs `1, …, deg r + 1` to be nonzero.

The lower-bound proof follows the source, through the invariant method
(`Cslib.Logic.PL.PC.IsProof.mem_of_degree_le`). Let `L x = m - ∑ᵢ cᵢ xᵢ`, and let `M` be the
polynomials that agree on the cube with `L * r` for a function `r` of degree at most `d - 1`.

* `M` is a submodule containing the subset-sum polynomial (`r = 1`) and the Boolean axioms
  (`r = 0`).
* If `p ∈ M` and `X i * p` has degree at most `d`, then `p` has degree at most `d - 1`, and so
  has `L * r`. Lemma 5.2 of the source (`Cslib.BitString.totalDegree_affine_mul`) bounds the
  degree of `r` by `d - 2`, which leaves room for the factor `xᵢ`.
* A refutation would put `1` in `M`, so `1 = L * r` on the cube with `r ≠ 0`. Lemma 5.2 would
  then give the constant `1` degree at least one.

## Main definitions

* `Cslib.Logic.PL.Algebraic.subsetSumPoly`: the polynomial `m - ∑ᵢ cᵢ xᵢ`.

## Main results

* `Cslib.Logic.PL.Algebraic.totalDegree_subsetSumPoly`: exact total degree `1` when some `cᵢ ≠ 0`.
* `Cslib.Logic.PL.Algebraic.isBoolSolution_subsetSumPoly_iff`,
  `Cslib.Logic.PL.Algebraic.isBoolSolution_subsetSumPoly_one_iff`: the `0/1` solutions are the
  subsets summing to `m` (and for unit weights, subsets whose cardinality casts to `m`).
* `Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`: manuscript Theorem 5.1 of
  [ImpagliazzoPudlakSgall1999], extended to fields with `⌈n/2⌉! ≠ 0`.
* `Cslib.Logic.PL.PC.not_refutableInDegree_pcr_subsetSumPoly`: twin-variable `PCR` transfer of that
  bound to `PC.toPCRSystem [subsetSumPoly c m]` via the degree-preserving `PCR → PC` projection of
  [AlekhnovichBenSassonRazborovWigderson2002, §4.1].
* `Cslib.Logic.PL.NS.not_refutableInDegree_subsetSumPoly`: the same bound for Nullstellensatz.
* `Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_iff`: refutability in degree `n + 1`
  exactly when no subset sums to `m`.
* `Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one`: arbitrary-field extension of manuscript
  Theorem 4.2 (ECCC TR97-042 Theorem 3.2) of [ImpagliazzoPudlakSgall1999], giving a
  degree-`⌈n/2⌉ + 1` PC refutation for unit weights over every field when `m ∉ {0, …, n}`.
* `Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one_iff`: exact PC degree threshold
  `⌈n/2⌉ + 1` for unit-weight subset sum when `n ≥ 1`, `m ∉ {0, …, n}`, and `⌈n/2⌉! ≠ 0`.
* `Cslib.Logic.PL.Algebraic.card_le_totalDegree_of_eval_mul_subsetSumPoly_one`: Corollary 5.4 of
  [ForbesShpilkaTzameretWigderson2021] (`n ≤ p.totalDegree` for any cube inverse `p` of
  `m - ∑ Xᵢ` when `n! ≠ 0`).
* `Cslib.Logic.PL.NS.not_refutableInDegree_subsetSumPoly_one`,
  `Cslib.Logic.PL.NS.refutableInDegree_subsetSumPoly_one_iff`: static Nullstellensatz degree lower
  bound (`> n`) and exact `n + 1` threshold for unit-weight subset sum when `n ≥ 1` and `n! ≠ 0`.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space complexity in propositional
  calculus*, §4.1][AlekhnovichBenSassonRazborovWigderson2002]
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
* [M. A. Forbes, A. Shpilka, I. Tzameret, A. Wigderson, *Proof complexity lower bounds from
  algebraic circuit complexity*][ForbesShpilkaTzameretWigderson2021]
-/

open MvPolynomial Cslib.BitString

namespace Cslib.Logic.PL

namespace Algebraic

variable {ι F : Type*} [Field F] [Fintype ι]

/-- The **subset-sum polynomial** `m - ∑ᵢ cᵢ xᵢ`, whose `0/1` zeros are the subsets of the
coefficients `cᵢ` summing to `m`. -/
@[expose] public noncomputable def subsetSumPoly (c : ι → F) (m : F) : MvPolynomial ι F :=
  C m - ∑ i, C (c i) * X i

/-- The subset-sum polynomial has degree at most one. -/
public theorem totalDegree_subsetSumPoly_le (c : ι → F) (m : F) :
    (subsetSumPoly c m).totalDegree ≤ 1 := by
  unfold subsetSumPoly
  total_degree

/-- The subset-sum polynomial has exact degree `1` whenever some coefficient `c i₀` is nonzero. -/
public theorem totalDegree_subsetSumPoly {c : ι → F} {i₀ : ι} (hi : c i₀ ≠ 0) (m : F) :
    (subsetSumPoly c m).totalDegree = 1 := by
  classical
  refine le_antisymm (totalDegree_subsetSumPoly_le c m) ?_
  have hmem : Finsupp.single i₀ 1 ∈ (subsetSumPoly c m).support := by
    rw [mem_support_iff, subsetSumPoly, show (C m - ∑ i, C (c i) * X i).coeff (Finsupp.single i₀ 1)
      = (C m).coeff (Finsupp.single i₀ 1) - (∑ i, C (c i) * X i).coeff (Finsupp.single i₀ 1)
      from rfl, coeff_C, coeff_sum]
    rw [ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), Finset.sum_eq_single i₀]
    · simp [coeff_C_mul, coeff_X, hi]
    · intro j _ hji
      simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  simpa using le_totalDegree hmem

/-- The `0/1` solutions of the subset-sum polynomial are the subsets of the coefficients summing
to `m`. -/
public theorem isBoolSolution_subsetSumPoly_iff (c : ι → F) (m : F) (x : ι → Bool) :
    IsBoolSolution [subsetSumPoly c m] x ↔ ∑ i, c i * bitVal F (x i) = m := by
  simp only [IsBoolSolution, List.mem_singleton, forall_eq, subsetSumPoly, map_sub, eval_C,
    map_sum, map_mul, eval_X]
  rw [sub_eq_zero, eq_comm]

/-- A `0/1` assignment satisfies the unit-weight subset-sum polynomial `m - ∑ Xᵢ` iff the
cardinality of its `true` coordinates casts to `m`. -/
public theorem isBoolSolution_subsetSumPoly_one_iff (m : F) (x : ι → Bool) :
    IsBoolSolution [subsetSumPoly (fun _ : ι => (1 : F)) m] x ↔
      ((Finset.univ.filter fun i => x i = true).card : F) = m := by
  rw [isBoolSolution_subsetSumPoly_iff]
  simp [bitVal, Finset.sum_boole]

/-- Evaluation on the cube, as an algebra map into functions on the cube. -/
private noncomputable abbrev cube : MvPolynomial ι F →ₐ[F] ((ι → Bool) → F) :=
  aeval fun i (x : ι → Bool) => bitVal F (x i)

omit [Fintype ι] in
private theorem cube_mem_lowDegree (p : MvPolynomial ι F) :
    cube p ∈ lowDegree F ι p.totalDegree := by
  rw [lowDegree_eq_map_restrictTotalDegree]
  exact ⟨p, (mem_restrictTotalDegree _ _ _).2 le_rfl, rfl⟩

private theorem cube_subsetSumPoly (c : ι → F) (m : F) :
    cube (subsetSumPoly c m) = fun x => m - ∑ i, c i * bitVal F (x i) := by
  funext x
  simp [subsetSumPoly, Finset.sum_apply]

omit [Fintype ι] in
private theorem cube_boolAxiom (i : ι) : cube (boolAxiom i : MvPolynomial ι F) = 0 := by
  funext x
  simp [boolAxiom, bitVal_pow _ two_ne_zero]

/-- The invariant of the proof of Theorem 5.1: the polynomials that agree on the cube with
`L * r` for some `r` of degree at most `k`, where `L x = m - ∑ᵢ cᵢ xᵢ`. -/
private noncomputable def invariant (c : ι → F) (m : F) (k : ℕ) :
    Submodule F (MvPolynomial ι F) :=
  (Submodule.map (LinearMap.mulLeft F (fun x : ι → Bool => m - ∑ i, c i * bitVal F (x i)))
    (lowDegree F ι k)).comap cube.toLinearMap

private theorem mem_invariant {c : ι → F} {m : F} {k : ℕ} {p : MvPolynomial ι F} :
    p ∈ invariant c m k ↔
      ∃ r ∈ lowDegree F ι k, (fun x => m - ∑ i, c i * bitVal F (x i)) * r = cube p := by
  simp [invariant]

/-- Multiplying by a variable stays in the invariant within degree `d`, when `2 (d - 1) < n`. -/
private theorem mulVar_mem_invariant {c : ι → F} (hc : ∀ i, c i ≠ 0) (m : F) {d : ℕ}
    (hd : 2 * (d - 1) < Fintype.card ι)
    (hF : ∀ j : ℕ, 0 < j → j ≤ (Fintype.card ι + 1) / 2 → (j : F) ≠ 0) (i : ι)
    (p : MvPolynomial ι F)
    (hp : p ∈ invariant c m (d - 1)) (hXp : (X i * p).totalDegree ≤ d) :
    X i * p ∈ invariant c m (d - 1) := by
  obtain ⟨r, hr, hp⟩ := mem_invariant.1 hp
  rw [mem_invariant]
  by_cases hp0 : p = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [mul_zero, hp0, mul_zero, map_zero]⟩
  by_cases hr0 : r = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [map_mul, ← hp, hr0, mul_zero, mul_zero]⟩
  -- `p` has degree at most `d - 1`, hence so has `L * r`, and `r` has degree at most `d - 2`
  have hdeg : p.totalDegree ≤ d - 1 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero i) hp0, totalDegree_X] at hXp; omega
  have hrk : BitString.totalDegree r ≤ d - 1 := totalDegree_le_of_mem_lowDegree hr
  have h52 := totalDegree_affine_mul hc m (fun j hj hjr => hF j hj (by omega)) hr0 (by omega)
  have hLr : BitString.totalDegree ((fun x => m - ∑ i, c i * bitVal F (x i)) * r) ≤ d - 1 :=
    hp ▸ totalDegree_le_of_mem_lowDegree (lowDegree_mono hdeg (cube_mem_lowDegree p))
  exact ⟨(fun x => bitVal F (x i)) * r, lowDegree_mono (by omega)
      (mul_mem_lowDegree (bitVal_mem_lowDegree i) (mem_lowDegree_totalDegree r)),
    by rw [map_mul, ← hp, aeval_X]; ring⟩

end Algebraic

open Algebraic

variable {ι F : Type*} [Field F] [Fintype ι]

/-- **Theorem 5.1 of [ImpagliazzoPudlakSgall1999].** Let `c₁, …, cₙ` be nonzero, `n ≥ 1`, and `m`
arbitrary, over a field in which `⌈n/2⌉!` is nonzero. Then the subset-sum polynomial `m - ∑ᵢ cᵢ xᵢ`,
with the Boolean axioms, has no polynomial calculus refutation of degree `⌈n/2⌉ = (n + 1) / 2`.
The source states the theorem over `ℝ`. For `n = 0` and `m ≠ 0` the constant `m` refutes itself
in degree `0`. -/
public theorem PC.not_refutableInDegree_subsetSumPoly [Nonempty ι] {c : ι → F}
    (hc : ∀ i, c i ≠ 0) (m : F) (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ}
    (hd : d ≤ (Fintype.card ι + 1) / 2) :
    ¬ PC.RefutableInDegree ([subsetSumPoly c m] ++ boolAxioms ι F) d := by
  classical
  rintro ⟨ls, hls, h1, hdeg⟩
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hF' : ∀ j : ℕ, 0 < j → j ≤ (Fintype.card ι + 1) / 2 → (j : F) ≠ 0 := fun j hj hjn hj0 => by
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hj hjn
    exact hF (by rw [hq, Nat.cast_mul, hj0, zero_mul])
  have hmem := hls.mem_of_degree_le hdeg (invariant c m (d - 1)) ?_
    (fun i p hp hXp => mulVar_mem_invariant hc m (by omega) hF' i p hp hXp) 1 h1
  · obtain ⟨r, hr, h1⟩ := mem_invariant.1 hmem
    rw [map_one] at h1
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h1
      exact zero_ne_one h1
    have hrd := totalDegree_le_of_mem_lowDegree hr
    have h52 := totalDegree_affine_mul hc m (fun j hj hjr => hF' j hj (by omega)) hr0 (by omega)
    rw [h1] at h52
    have h0 : BitString.totalDegree (1 : (ι → Bool) → F) = 0 :=
      Nat.le_zero.1 (totalDegree_le_of_mem_lowDegree (one_mem_lowDegree 0))
    omega
  · rintro f hf _
    rcases List.mem_append.1 hf with hf | hf
    · obtain rfl := List.mem_singleton.1 hf
      exact mem_invariant.2 ⟨1, one_mem_lowDegree _, by rw [mul_one, cube_subsetSumPoly]⟩
    · obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hf
      exact mem_invariant.2 ⟨0, Submodule.zero_mem _, by rw [cube_boolAxiom, mul_zero]⟩

/-- **Theorem 5.1 of [ImpagliazzoPudlakSgall1999] for Nullstellensatz.** Under the hypotheses of
`Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`, the subset-sum polynomial, with the
Boolean axioms, has no Nullstellensatz refutation of degree `⌈n/2⌉`. -/
public theorem NS.not_refutableInDegree_subsetSumPoly [Nonempty ι] {c : ι → F}
    (hc : ∀ i, c i ≠ 0) (m : F) (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ}
    (hd : d ≤ (Fintype.card ι + 1) / 2) :
    ¬ NS.RefutableInDegree ([subsetSumPoly c m] ++ boolAxioms ι F) d := fun h =>
  PC.not_refutableInDegree_subsetSumPoly hc m hF hd (.of_ns h)

/-- **Twin-variable `PCR` transfer of the subset-sum degree lower bound.** Under the hypotheses of
`Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`, the twin-variable subset-sum system
`PC.toPCRSystem [subsetSumPoly c m]` has no polynomial calculus refutation of degree at most
`⌈n/2⌉`. Transferred from the single-variable `PC` lower bound (manuscript Theorem 5.1 of
[ImpagliazzoPudlakSgall1999]) via the degree-preserving `PCR → PC` projection of
[AlekhnovichBenSassonRazborovWigderson2002, §4.1]. -/
public theorem PC.not_refutableInDegree_pcr_subsetSumPoly [Nonempty ι] {c : ι → F}
    (hc : ∀ i, c i ≠ 0) (m : F) (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ}
    (hd : d ≤ (Fintype.card ι + 1) / 2) :
    ¬ PC.RefutableInDegree (PC.toPCRSystem [subsetSumPoly c m]) d := fun h =>
  PC.not_refutableInDegree_subsetSumPoly hc m hF hd (PC.refutableInDegree_toPCRSystem_iff.1 h)

/-- The subset-sum polynomial, with the Boolean axioms, has a polynomial calculus refutation of
degree `n + 1` exactly when no subset of the coefficients sums to `m`. -/
public theorem PC.refutableInDegree_subsetSumPoly_iff (c : ι → F) (m : F) :
    PC.RefutableInDegree ([subsetSumPoly c m] ++ boolAxioms ι F) (Fintype.card ι + 1) ↔
      ∀ x : ι → Bool, ∑ i, c i * bitVal F (x i) ≠ m := by
  have hdegree : max 1 (Fintype.card ι + 1) = Fintype.card ι + 1 := max_eq_right (by lia)
  simpa only [hdegree, isBoolSolution_subsetSumPoly_iff] using
    (PC.refutableInDegree_max_iff (F := [subsetSumPoly c m]) (D := 1)
      (by simpa using totalDegree_subsetSumPoly_le c m))

/-! ### Matching `⌈n/2⌉ + 1` PC upper bound for unit-weight subset sum -/

omit [Fintype ι] in
private theorem totalDegree_aeval_le_natDegree {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1)
    (p : Polynomial F) : (Polynomial.aeval S p).totalDegree ≤ p.natDegree :=
  (Cslib.ForMathlib.Polynomial.totalDegree_aeval_mvPolynomial_le p S).trans (by
    simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree hS)

omit [Fintype ι] in
private theorem totalDegree_sum_X_le (A : Finset ι) :
    (∑ i ∈ A, (X i : MvPolynomial ι F)).totalDegree ≤ 1 := by
  total_degree

omit [Fintype ι] in
private theorem totalDegree_descPochhammer_aeval_le {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1)
    (r : ℕ) : (Polynomial.aeval S (descPochhammer F r)).totalDegree ≤ r :=
  (totalDegree_aeval_le_natDegree hS _).trans (descPochhammer_natDegree F r).le

omit [Fintype ι] in
/-- From the Boolean axioms alone, polynomial calculus derives the falling-factorial annihilator
`descPochhammer F (#A + 1)` evaluated at `∑ i ∈ A, X i` in degree `d ≥ #A + 1`: it vanishes on
`{0, 1}^ι` since `∑ i ∈ A, x i ≤ #A < #A + 1`, so Boolean Combinatorial Nullstellensatz writes it
as a bounded-degree combination of Boolean axioms. -/
private theorem descPochhammer_sum_X_mem_derivable [Finite ι] {L : List (MvPolynomial ι F)} {d : ℕ}
    (hbool : ∀ i : ι, boolAxiom i ∈ L) (A : Finset ι) (hcard : A.card + 1 ≤ d) :
    Polynomial.aeval (∑ i ∈ A, (X i : MvPolynomial ι F)) (descPochhammer F (A.card + 1)) ∈
      PC.derivable L d := by
  classical
  have := Fintype.ofFinite ι
  set p := Polynomial.aeval (∑ i ∈ A, (X i : MvPolynomial ι F)) (descPochhammer F (A.card + 1))
  have hpdeg : p.totalDegree ≤ d :=
    (totalDegree_descPochhammer_aeval_le (totalDegree_sum_X_le A) (A.card + 1)).trans hcard
  have hvanish : ∀ x : ι → Bool, eval (bitPoint x) p = 0 := fun x => by
    have hev : eval (bitPoint x) p =
        (descPochhammer F (A.card + 1)).eval (eval (bitPoint x) (∑ i ∈ A, X i)) := by
      have h := (Polynomial.aeval_algHom_apply (aeval (bitPoint x) : MvPolynomial ι F →ₐ[F] F)
        (∑ i ∈ A, (X i : MvPolynomial ι F)) (descPochhammer F (A.card + 1))).symm
      have hcoe (q : MvPolynomial ι F) : aeval (bitPoint x) q = eval (bitPoint x) q :=
        DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval (bitPoint x)) q
      simpa only [p, hcoe, Polynomial.coe_aeval_eq_eval] using h
    have hsum : eval (bitPoint x) (∑ i ∈ A, (X i : MvPolynomial ι F)) =
        (((A.filter fun i => x i = true).card : ℕ) : F) := by
      simp [bitPoint, bitVal, Finset.sum_boole]
    rw [hev, hsum]
    exact descPochhammer_eval_natCast_of_lt (Nat.lt_succ_of_le (Finset.card_filter_le A _))
  obtain ⟨q, hqdeg, hqsum⟩ := exists_sum_mul_boolAxiom_eq_of_forall_eval_bitPoint hvanish
  rw [hqsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hqi : q i = 0
  · simp [hqi]
  · have htot := totalDegree_mul_of_isDomain (boolAxiom_ne_zero (R := F) i) hqi
    have hle : (boolAxiom i : MvPolynomial ι F).totalDegree + (q i).totalDegree ≤ d :=
      htot ▸ (hqdeg i).trans hpdeg
    exact PC.mul_mem_derivable (PC.mem_derivable_of_mem (hbool i) (by omega)) hle

omit [Fintype ι] in
/-- Degree-preserving substitution along a derived linear equation `Y - Z ∈ PC.derivable L d`:
for any univariate polynomial `q` of degree at most `d`, `aeval Y q - aeval Z q` lies in
`PC.derivable L d`. -/
private theorem aeval_sub_mem_derivable {L : List (MvPolynomial ι F)} {d : ℕ}
    {Y Z : MvPolynomial ι F} (hY : Y.totalDegree ≤ 1) (hZ : Z.totalDegree ≤ 1)
    (hYZ : Y - Z ∈ PC.derivable L d) (q : Polynomial F) (hq : q.natDegree ≤ d) :
    Polynomial.aeval Y q - Polynomial.aeval Z q ∈ PC.derivable L d := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← mul_sub, algebraMap_eq, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  have hkd : k ≤ d := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hq
  rcases k with _ | k
  · simp
  · rw [← geom_sum₂_mul]
    refine PC.mul_mem_derivable hYZ ?_
    have hYZd : (Y - Z).totalDegree ≤ 1 := by total_degree
    have hgs : (∑ j ∈ Finset.range (k + 1), Y ^ j * Z ^ (k - j)).totalDegree ≤ k := by total_degree
    simpa only [Nat.add_sub_cancel] using (Nat.add_le_add hYZd hgs).trans (by omega)

omit [Fintype ι] in
/-- Degree-preserving Euclidean algorithm in `PC.derivable`: if `aeval S p` and `aeval S q` are
derivable in degree `d` with `S.totalDegree ≤ 1` and `p.natDegree, q.natDegree ≤ d`, then
`aeval S (EuclideanDomain.gcd p q)` is also derivable in degree `d`. -/
private theorem aeval_gcd_mem_derivable [DecidableEq F] {L : List (MvPolynomial ι F)} {d : ℕ}
    {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1) (p q : Polynomial F)
    (hpd : p.natDegree ≤ d) (hqd : q.natDegree ≤ d)
    (hdp : Polynomial.aeval S p ∈ PC.derivable L d)
    (hdq : Polynomial.aeval S q ∈ PC.derivable L d) :
    Polynomial.aeval S (EuclideanDomain.gcd p q) ∈ PC.derivable L d := by
  induction p using Polynomial.degree_lt_wf.induction generalizing q with
  | h p ih =>
    by_cases hpz : p = 0
    · subst hpz; simpa [EuclideanDomain.gcd_zero_left] using hdq
    have hlt : (q % p).degree < p.degree := Polynomial.degree_mod_lt q hpz
    have hrem : Polynomial.aeval S (q % p) ∈ PC.derivable L d := by
      rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm, map_sub, map_mul]
      refine Submodule.sub_mem _ hdq ?_
      by_cases hdiv : q / p = 0
      · rw [hdiv, map_zero, zero_mul]; exact Submodule.zero_mem _
      have hpq : p.degree ≤ q.degree :=
        not_lt.1 ((Polynomial.div_eq_zero_iff hpz).not.1 hdiv)
      have hq0 : q ≠ 0 := fun h0 => hdiv (by simp [h0])
      have hadd := Polynomial.degree_add_div hpz hpq
      rw [Polynomial.degree_eq_natDegree hpz, Polynomial.degree_eq_natDegree hdiv,
        Polynomial.degree_eq_natDegree hq0] at hadd
      norm_cast at hadd
      exact PC.mul_mem_derivable hdp (by
        have h1 := totalDegree_aeval_le_natDegree hS p
        have h2 := totalDegree_aeval_le_natDegree hS (q / p)
        omega)
    have hrem_deg : (q % p).natDegree ≤ d := by
      rw [Polynomial.degree_eq_natDegree hpz] at hlt
      nat_degree
    rw [EuclideanDomain.gcd_val]
    exact ih (q % p) hlt p hrem_deg hpd hrem hdp

/-- Coprimality of `descPochhammer F (a + 1)` and `(descPochhammer F (b + 1)).comp (C m - X)`
whenever `m` is not any natural number `≤ a + b`. -/
private theorem isCoprime_descPochhammer_comp {a b : ℕ} {m : F}
    (hm : ∀ j : ℕ, j ≤ a + b → (j : F) ≠ m) :
    IsCoprime (descPochhammer F (a + 1))
      ((descPochhammer F (b + 1)).comp (Polynomial.C m - Polynomial.X)) := by
  let g : Polynomial F := (descPochhammer F (b + 1)).comp (Polynomial.C m - Polynomial.X)
  suffices ∀ r : ℕ, r ≤ a + 1 → IsCoprime (descPochhammer F r) g from this (a + 1) le_rfl
  intro r
  induction r with
  | zero => intro _; simpa using isCoprime_one_left
  | succ r' ih =>
    intro hr
    rw [descPochhammer_succ_right]
    refine IsCoprime.mul_left (ih (by omega))
      ((Polynomial.irreducible_X_sub_C (r' : F)).coprime_iff_not_dvd.2 ?_)
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    simp only [g, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      descPochhammer_eval_eq_prod_range]
    refine Finset.prod_ne_zero_iff.2 fun s hs hz => ?_
    have hs' : s < b + 1 := Finset.mem_range.1 hs
    have hkeq : ((r' + s : ℕ) : F) = m := by
      push_cast
      linear_combination -hz
    exact hm (r' + s) (by omega) hkeq

omit [Fintype ι] in
/-- Any pair of coprime univariate polynomials `p, q` of degree at most `d` that evaluate to
elements of `PC.derivable L d` at a degree-`≤ 1` polynomial `S` yields `1 ∈ PC.derivable L d`. -/
private theorem one_mem_derivable_of_isCoprime {L : List (MvPolynomial ι F)} {d : ℕ}
    {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1) {p q : Polynomial F}
    (hpd : p.natDegree ≤ d) (hqd : q.natDegree ≤ d)
    (hdp : Polynomial.aeval S p ∈ PC.derivable L d)
    (hdq : Polynomial.aeval S q ∈ PC.derivable L d) (hcop : IsCoprime p q) :
    (1 : MvPolynomial ι F) ∈ PC.derivable L d := by
  classical
  have hgcd := aeval_gcd_mem_derivable hS p q hpd hqd hdp hdq
  obtain ⟨u, hu, hueq⟩ := Polynomial.isUnit_iff.1 (EuclideanDomain.gcd_isUnit_iff.mpr hcop)
  rw [← hueq, Polynomial.aeval_C, algebraMap_eq] at hgcd
  have h1 := Submodule.smul_mem (PC.derivable L d) u⁻¹ hgcd
  rwa [smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hu.ne_zero, map_one] at h1

/-- **Arbitrary-field extension of manuscript Theorem 4.2 (ECCC TR97-042 Theorem 3.2) of
[ImpagliazzoPudlakSgall1999]** (unit-weight subset sum upper bound): over every field `F` and every
`m : F` with `∀ j ≤ n, (j : F) ≠ m`, the unit-weight subset-sum system
`[subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F` has a polynomial calculus refutation of degree at
most `⌈n/2⌉ + 1 = (n + 1) / 2 + 1` (and degree `0` when `n = 0`). -/
public theorem PC.refutableInDegree_subsetSumPoly_one {m : F}
    (hm : ∀ j : ℕ, j ≤ Fintype.card ι → (j : F) ≠ m) :
    PC.RefutableInDegree ([subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F)
      (if Fintype.card ι = 0 then 0 else (Fintype.card ι + 1) / 2 + 1) := by
  classical
  set L := [subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F
  have hax_mem : subsetSumPoly (fun _ => 1) m ∈ L :=
    List.mem_append_left _ (List.mem_singleton_self _)
  by_cases hn0 : Fintype.card ι = 0
  · rw [ite_eq_left hn0]
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn0
    have hm0 : m ≠ 0 := by simpa using (hm 0 (Nat.zero_le _)).symm
    have hax : subsetSumPoly (fun _ : ι => (1 : F)) m = C m := by simp [subsetSumPoly]
    have h1 : (1 : MvPolynomial ι F) ∈ PC.derivable L 0 := by
      have := Submodule.smul_mem (PC.derivable L 0) m⁻¹
        (PC.mem_derivable_of_mem hax_mem (by rw [hax, totalDegree_C]))
      rwa [hax, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hm0, map_one] at this
    exact PC.exists_isProof_of_mem_derivable hax_mem (by rw [hax, totalDegree_C]) h1
  · rw [ite_eq_right hn0]
    set k : ℕ := (Fintype.card ι + 1) / 2
    set d : ℕ := k + 1
    obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := k)
      (by rw [Finset.card_univ]; omega)
    set B : Finset ι := Finset.univ \ A
    have hBcard : B.card = Fintype.card ι - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hAcard]
    set SA : MvPolynomial ι F := ∑ i ∈ A, X i
    set SB : MvPolynomial ι F := ∑ i ∈ B, X i
    have hSA : SA.totalDegree ≤ 1 := totalDegree_sum_X_le A
    have hbool : ∀ i : ι, boolAxiom i ∈ L := fun i =>
      List.mem_append_right _ (boolAxiom_mem_boolAxioms i)
    have hderA := descPochhammer_sum_X_mem_derivable (d := d) hbool A (by omega)
    have hderB := descPochhammer_sum_X_mem_derivable (d := d) hbool B (by omega)
    have hlin : SB - (C m - SA) ∈ PC.derivable L d := by
      have heq : SB - (C m - SA) = -subsetSumPoly (fun _ => 1) m := by
        have hpart := Finset.sum_sdiff (Finset.subset_univ A)
          (f := fun i : ι => (X i : MvPolynomial ι F))
        simp only [SA, SB, B, subsetSumPoly, map_one, one_mul]; linear_combination hpart
      exact heq ▸ Submodule.neg_mem _ (PC.mem_derivable_of_mem hax_mem
        ((totalDegree_subsetSumPoly_le _ _).trans (by dsimp only [d, k]; omega)))
    have hsub := aeval_sub_mem_derivable (totalDegree_sum_X_le B) (by total_degree) hlin
      (descPochhammer F (B.card + 1))
      ((descPochhammer_natDegree F _).le.trans (by dsimp only [d, k]; omega))
    let g : Polynomial F := (descPochhammer F (B.card + 1)).comp (Polynomial.C m - Polynomial.X)
    have hderg : Polynomial.aeval SA g ∈ PC.derivable L d := by
      have hdiff : Polynomial.aeval SA g = Polynomial.aeval SB (descPochhammer F (B.card + 1)) -
          (Polynomial.aeval SB (descPochhammer F (B.card + 1)) -
            Polynomial.aeval (C m - SA) (descPochhammer F (B.card + 1))) := by
        simp only [g, Polynomial.aeval_comp, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
          algebraMap_eq]; ring
      exact hdiff ▸ Submodule.sub_mem _ hderB hsub
    have hgd : g.natDegree ≤ d := by
      have _ := descPochhammer_natDegree F (B.card + 1)
      dsimp only [d, k]
      nat_degree
    exact PC.exists_isProof_of_mem_derivable hax_mem
      ((totalDegree_subsetSumPoly_le _ _).trans (by dsimp only [d, k]; omega))
      (one_mem_derivable_of_isCoprime hSA
        ((descPochhammer_natDegree F _).le.trans (by dsimp only [d]; omega))
        hgd hderA hderg (isCoprime_descPochhammer_comp (fun j hj => hm j (by omega))))

/-- **Exact PC degree threshold for unit-weight subset sum** (combining the extensions of
manuscript Theorems 4.2 and 5.1 of [ImpagliazzoPudlakSgall1999]): for `n ≥ 1`, `m ∉ {0, …, n}`, and
`⌈n/2⌉! ≠ 0`, the unit-weight subset-sum system has a polynomial calculus refutation of degree at
most `d` exactly when `⌈n/2⌉ + 1 ≤ d`. -/
public theorem PC.refutableInDegree_subsetSumPoly_one_iff [Nonempty ι] {m : F}
    (hm : ∀ j : ℕ, j ≤ Fintype.card ι → (j : F) ≠ m)
    (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ} :
    PC.RefutableInDegree ([subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F) d ↔
      (Fintype.card ι + 1) / 2 + 1 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    exact PC.not_refutableInDegree_subsetSumPoly (fun _ => one_ne_zero) m hF (by omega) h
  · intro hd
    have hpos : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    have hub := PC.refutableInDegree_subsetSumPoly_one hm
    rw [ite_eq_right hpos] at hub
    exact hub.mono (List.Subset.refl _) hd

/-! ### Exact `n + 1` static Nullstellensatz lower bound for unit-weight subset sum -/

omit [Fintype ι] in
private theorem descPochhammer_eval_ne_zero {k : ℕ} {x : F} (hx : ∀ j < k, (j : F) ≠ x) :
    (descPochhammer F k).eval x ≠ 0 := by
  rw [descPochhammer_eval_eq_prod_range]
  exact Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hx j (Finset.mem_range.1 hj)).symm

omit [Fintype ι] in
/-- The subset Möbius transform of `T ↦ (m - T.card)⁻¹` at any `S` equals
`S.card! / (m)_{S.card + 1}` (provided `m ≠ 0, …, S.card`), the opposite-sign counterpart of the
Appendix B proof (Proposition B.1 and Subclaim B.2) in ECCC TR16-098 of
[ForbesShpilkaTzameretWigderson2021]. -/
private theorem subsetMobius_inv_sub_card :
    ∀ (S : Finset ι) (m : F), (∀ j : ℕ, j ≤ S.card → (j : F) ≠ m) →
      subsetMobius (fun T : Finset ι => (m - (T.card : F))⁻¹) S =
        ((S.card.factorial : F)) / (descPochhammer F (S.card + 1)).eval m := by
  classical
  intro S
  induction S using Finset.induction with
  | empty => intro m _; simp [subsetMobius, descPochhammer_one, one_div]
  | @insert i B hi ih =>
    intro m hm
    have hcard : (insert i B).card = B.card + 1 := Finset.card_insert_of_notMem hi
    have hsplit : subsetMobius (fun T : Finset ι => (m - (T.card : F))⁻¹) (insert i B) =
        subsetMobius (fun T : Finset ι => ((m - 1) - (T.card : F))⁻¹) B -
          subsetMobius (fun T : Finset ι => (m - (T.card : F))⁻¹) B := by
      rw [subsetMobius_insert _ hi, ← subsetMobius_sub]
      refine Finset.sum_congr rfl fun T hT => ?_
      dsimp only
      rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_powerset.1 hT h))]
      congr 2; push_cast; ring
    have hmB : ∀ j : ℕ, j ≤ B.card → (j : F) ≠ m := fun j hj => hm j (by omega)
    have hm1 : ∀ j : ℕ, j ≤ B.card → (j : F) ≠ m - 1 := fun j hj heq =>
      hm (j + 1) (by omega) (by push_cast; linear_combination heq)
    rw [hsplit, ih (m - 1) hm1, ih m hmB, hcard]
    have hdm := descPochhammer_eval_ne_zero fun j (hj : j < B.card + 1) => hmB j (by omega)
    have hdm1 := descPochhammer_eval_ne_zero fun j (hj : j < B.card + 1) => hm1 j (by omega)
    have hdm2 := descPochhammer_eval_ne_zero fun j (hj : j < B.card + 2) => hm j (by omega)
    have hrec_l : (descPochhammer F (B.card + 2)).eval m =
        m * (descPochhammer F (B.card + 1)).eval (m - 1) := by
      rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    have h1 : (descPochhammer F (B.card + 1)).eval m * (m - ((B.card + 1 : ℕ) : F)) =
        m * (descPochhammer F (B.card + 1)).eval (m - 1) :=
      (descPochhammer_succ_eval (S := F) (B.card + 1) m).symm.trans hrec_l
    rw [div_sub_div _ _ hdm1 hdm, div_eq_div_iff (mul_ne_zero hdm1 hdm) hdm2,
      Nat.factorial_succ, Nat.cast_mul, hrec_l]
    linear_combination (B.card.factorial : F) * (descPochhammer F (B.card + 1)).eval (m - 1) * h1

/-- **Corollary 5.4 of [ForbesShpilkaTzameretWigderson2021]** (§5.2 of ECCC TR16-098): over any
field `F` with `n! ≠ 0`, every polynomial `p` whose product with `subsetSumPoly (fun _ => 1) m`
evaluates to `1` on the Boolean cube `{0, 1}ⁿ` has total degree at least `n`. The proof computes the
top subset Möbius coefficient of the unique multilinear inverse `T ↦ (m - |T|)⁻¹` on the cube
(opposite-sign counterpart of the Appendix B proof via Proposition B.1 and Subclaim B.2 of ECCC
TR16-098 for `∑ Xᵢ - β`). -/
public theorem Algebraic.card_le_totalDegree_of_eval_mul_subsetSumPoly_one {m : F}
    (hF : ((Fintype.card ι).factorial : F) ≠ 0) {p : MvPolynomial ι F}
    (hp : ∀ x : ι → Bool, eval (bitPoint x) (subsetSumPoly (fun _ => 1) m * p) = 1) :
    Fintype.card ι ≤ p.totalDegree := by
  classical
  have hsub (T : Finset ι) :
      eval (bitPoint fun i => decide (i ∈ T)) (subsetSumPoly (fun _ => 1) m) = m - (T.card : F) :=
    by simp [subsetSumPoly, bitPoint, bitVal]
  have hnosol : ∀ j : ℕ, j ≤ Fintype.card ι → (j : F) ≠ m := fun j hj hjm => by
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := j)
      (by rwa [Finset.card_univ])
    have h1 := hp (fun i => decide (i ∈ S))
    rw [map_mul, hsub S, hScard, hjm, sub_self, zero_mul] at h1
    exact zero_ne_one h1
  have heval (T : Finset ι) :
      eval (fun i => bitVal F (decide (i ∈ T))) p = (m - (T.card : F))⁻¹ := by
    have h1 := hp (fun i => decide (i ∈ T))
    rw [map_mul, hsub T] at h1
    exact eq_inv_of_mul_eq_one_right h1
  by_contra hlt
  have hmob0 := subsetMobius_eq_zero_of_mem_lowDegree (eval_mem_lowDegree p le_rfl)
    (S := Finset.univ) (by rw [Finset.card_univ]; omega)
  rw [show (fun T : Finset ι => eval (fun i => bitVal F (decide (i ∈ T))) p) =
      fun T => (m - (T.card : F))⁻¹ from funext heval,
    subsetMobius_inv_sub_card Finset.univ m (by simpa [Finset.card_univ] using hnosol),
    Finset.card_univ] at hmob0
  have hden := descPochhammer_eval_ne_zero fun j (hj : j < Fintype.card ι + 1) =>
    hnosol j (Nat.lt_succ_iff.1 hj)
  exact hF ((div_eq_zero_iff.1 hmob0).resolve_right hden)

/-- **Static Nullstellensatz degree lower bound for unit-weight subset sum:** for `n ≥ 1`, any
`m : F`, and `n! ≠ 0`, `[subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F` has no Nullstellensatz
refutation of degree at most `n` (static NS consequence of Corollary 5.4 of
[ForbesShpilkaTzameretWigderson2021], `card_le_totalDegree_of_eval_mul_subsetSumPoly_one`).
When additionally `m ∉ {0, …, n}`, pairing this with
`Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one_iff` and
`Cslib.Logic.PL.NS.refutableInDegree_subsetSumPoly_one_iff` gives exact thresholds `⌈n/2⌉ + 1` for
PC and `n + 1` for NS, whose ratio approaches `2` as `n → ∞`. -/
public theorem NS.not_refutableInDegree_subsetSumPoly_one [Nonempty ι] (m : F)
    (hF : ((Fintype.card ι).factorial : F) ≠ 0) {d : ℕ} (hd : d ≤ Fintype.card ι) :
    ¬ NS.RefutableInDegree ([subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F) d := by
  classical
  rintro ⟨P, hP, hdeg⟩
  let G := [subsetSumPoly (fun _ : ι => (1 : F)) m] ++ boolAxioms ι F
  let i0 : Fin G.length := ⟨0, by simp [G]⟩
  have heval : ∀ x : ι → Bool, eval (bitPoint x) (subsetSumPoly (fun _ => 1) m * P i0) = 1 := by
    intro x
    have h1 := congrArg (eval (bitPoint x)) hP
    rw [map_sum, map_one, Finset.sum_eq_single i0] at h1
    · exact h1
    · rintro ⟨k, hk⟩ _ hi
      cases k with
      | zero => exact absurd rfl hi
      | succ k =>
        obtain ⟨j, hj⟩ := mem_boolAxioms.1
          (List.get_mem (boolAxioms ι F) ⟨k, by simpa [G] using hk⟩)
        have hget : G.get ⟨k + 1, hk⟩ = boolAxiom j := by simpa [G] using hj.symm
        rw [map_mul, hget, eval_boolAxiom, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hp0 : P i0 ≠ 0 := fun h0 => by
    have h := heval (fun _ => false)
    rw [h0, mul_zero, map_zero] at h
    exact zero_ne_one h
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  have hdeg0 := totalDegree_subsetSumPoly (c := fun _ : ι => (1 : F)) (i₀ := v₀) one_ne_zero m
  have hle : (subsetSumPoly (fun _ : ι => (1 : F)) m).totalDegree + (P i0).totalDegree ≤ d :=
    (NS.degree_le_iff.1 hdeg) i0 hp0
  have hcard := card_le_totalDegree_of_eval_mul_subsetSumPoly_one hF heval
  omega

/-- **Exact static Nullstellensatz degree threshold for unit-weight subset sum:** for `n ≥ 1`,
`m ∉ {0, …, n}`, and `n! ≠ 0`, `[subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F` has a
Nullstellensatz refutation of degree at most `d` exactly when `n + 1 ≤ d`. -/
public theorem NS.refutableInDegree_subsetSumPoly_one_iff [Nonempty ι] {m : F}
    (hm : ∀ j : ℕ, j ≤ Fintype.card ι → (j : F) ≠ m)
    (hF : ((Fintype.card ι).factorial : F) ≠ 0) {d : ℕ} :
    NS.RefutableInDegree ([subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F) d ↔
      Fintype.card ι + 1 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    exact NS.not_refutableInDegree_subsetSumPoly_one m hF (by omega) h
  · intro hd
    have hub : NS.RefutableInDegree ([subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F)
        (Fintype.card ι + 1) := by
      refine (NS.refutableInDegree_iff (D := 1)
        (by simpa using totalDegree_subsetSumPoly_le (fun _ : ι => (1 : F)) m)).2 fun x hx => ?_
      rw [isBoolSolution_subsetSumPoly_one_iff] at hx
      exact hm _ (Finset.card_le_univ _) hx
    exact hub.mono (List.Subset.refl _) hd

end Cslib.Logic.PL
