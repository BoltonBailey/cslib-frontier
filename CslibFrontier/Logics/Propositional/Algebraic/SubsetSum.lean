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
  total_degree [subsetSumPoly]

/-- The subset-sum polynomial has exact degree `1` whenever some coefficient `c i₀` is nonzero. -/
public theorem totalDegree_subsetSumPoly {c : ι → F} {i₀ : ι} (hi : c i₀ ≠ 0) (m : F) :
    (subsetSumPoly c m).totalDegree = 1 := by
  classical
  refine le_antisymm (totalDegree_subsetSumPoly_le c m) ?_
  simpa using le_totalDegree (s := Finsupp.single i₀ 1) <| mem_support_iff.2 <| by
    simp [subsetSumPoly, coeff_C, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, hi]

/-- The `0/1` solutions of the subset-sum polynomial are the subsets of the coefficients summing
to `m`. -/
public theorem isBoolSolution_subsetSumPoly_iff (c : ι → F) (m : F) (x : ι → Bool) :
    IsBoolSolution [subsetSumPoly c m] x ↔ ∑ i, c i * bitVal F (x i) = m := by
  simpa [IsBoolSolution, subsetSumPoly, bitPoint, sub_eq_zero] using eq_comm

/-- A `0/1` assignment satisfies the unit-weight subset-sum polynomial `m - ∑ Xᵢ` iff the
cardinality of its `true` coordinates casts to `m`. -/
public theorem isBoolSolution_subsetSumPoly_one_iff (m : F) (x : ι → Bool) :
    IsBoolSolution [subsetSumPoly (fun _ : ι => (1 : F)) m] x ↔
      ((Finset.univ.filter fun i => x i = true).card : F) = m := by
  simp [isBoolSolution_subsetSumPoly_iff, bitVal, Finset.sum_boole]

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
  let L : (ι → Bool) → F := fun x => m - ∑ i, c i * bitVal F (x i)
  let cube := aeval (R := F) fun i (x : ι → Bool) => bitVal F (x i)
  let M := (Submodule.map (LinearMap.mulLeft F L) (lowDegree F ι (d - 1))).comap cube.toLinearMap
  have hM (p) : p ∈ M ↔ ∃ r ∈ lowDegree F ι (d - 1), L * r = cube p := by simp [M]
  have hdeg_mul {r : (ι → Bool) → F} (hr : r ∈ lowDegree F ι (d - 1)) (hr0 : r ≠ 0) :
      BitString.totalDegree (L * r) = BitString.totalDegree r + 1 :=
    have := totalDegree_le_of_mem_lowDegree hr
    have := Fintype.card_pos (α := ι)
    totalDegree_affine_mul hc m (fun _ hj _ hj0 => hF <| zero_dvd_iff.1 <| hj0 ▸
      Nat.cast_dvd_cast (Nat.dvd_factorial hj (by omega))) hr0 (by omega)
  refine (fun ⟨r, hr, h1⟩ => Nat.not_succ_le_zero _ <|
    (map_one cube ▸ h1 ▸ hdeg_mul hr fun h0 => by simp [h0] at h1) ▸
      totalDegree_le_of_mem_lowDegree (one_mem_lowDegree 0))
    ((hM 1).1 (hls.mem_of_degree_le hdeg M ?_ ?_ 1 h1))
  · rintro f hf _
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (hM _).2 ⟨1, one_mem_lowDegree _,
        funext fun _ => by simp [L, cube, subsetSumPoly, Finset.sum_apply]⟩
    · exact (mem_boolAxioms.1 hf).elim fun _ hi => (hM _).2 ⟨0, Submodule.zero_mem _,
        hi ▸ funext fun _ => by simp [cube, boolAxiom, bitVal_pow _ two_ne_zero]⟩
  · intro i p hp hXp
    obtain ⟨r, hr, hp⟩ := (hM p).1 hp
    by_cases h0 : p = 0 ∨ r = 0
    · exact (hM _).2 ⟨0, Submodule.zero_mem _, by rcases h0 with rfl | rfl <;> [simp; simp [← hp]]⟩
    exact (hM _).2 ⟨(fun x => bitVal F (x i)) * r, lowDegree_mono (Nat.add_comm _ 1 ▸
        hdeg_mul hr (mt Or.inr h0) ▸ hp ▸ totalDegree_le_of_mem_lowDegree
        ((lowDegree_eq_map_restrictTotalDegree (d - 1)).ge ⟨p, (mem_restrictTotalDegree _ _ _).2 <|
          Nat.le_sub_of_add_le' (totalDegree_X (R := F) i ▸ totalDegree_mul_of_isDomain
            (X_ne_zero i) (mt Or.inl h0) ▸ hXp), rfl⟩))
        (mul_mem_lowDegree (bitVal_mem_lowDegree i) (mem_lowDegree_totalDegree r)),
      by rw [map_mul, ← hp, aeval_X, mul_left_comm]⟩

/-- **Theorem 5.1 of [ImpagliazzoPudlakSgall1999] for Nullstellensatz.** Under the hypotheses of
`Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`, the subset-sum polynomial, with the
Boolean axioms, has no Nullstellensatz refutation of degree `⌈n/2⌉`. -/
public theorem NS.not_refutableInDegree_subsetSumPoly [Nonempty ι] {c : ι → F}
    (hc : ∀ i, c i ≠ 0) (m : F) (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ}
    (hd : d ≤ (Fintype.card ι + 1) / 2) :
    ¬ NS.RefutableInDegree ([subsetSumPoly c m] ++ boolAxioms ι F) d :=
  fun h => PC.not_refutableInDegree_subsetSumPoly hc m hF hd (.of_ns h)

/-- **Twin-variable `PCR` transfer of the subset-sum degree lower bound.** Under the hypotheses of
`Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`, the twin-variable subset-sum system
`PC.toPCRSystem [subsetSumPoly c m]` has no polynomial calculus refutation of degree at most
`⌈n/2⌉`. Transferred from the single-variable `PC` lower bound (manuscript Theorem 5.1 of
[ImpagliazzoPudlakSgall1999]) via the degree-preserving `PCR → PC` projection of
[AlekhnovichBenSassonRazborovWigderson2002, §4.1]. -/
public theorem PC.not_refutableInDegree_pcr_subsetSumPoly [Nonempty ι] {c : ι → F}
    (hc : ∀ i, c i ≠ 0) (m : F) (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ}
    (hd : d ≤ (Fintype.card ι + 1) / 2) :
    ¬ PC.RefutableInDegree (PC.toPCRSystem [subsetSumPoly c m]) d :=
  PC.not_refutableInDegree_subsetSumPoly hc m hF hd ∘ PC.refutableInDegree_toPCRSystem_iff.1

/-- The subset-sum polynomial, with the Boolean axioms, has a polynomial calculus refutation of
degree `n + 1` exactly when no subset of the coefficients sums to `m`. -/
public theorem PC.refutableInDegree_subsetSumPoly_iff (c : ι → F) (m : F) :
    PC.RefutableInDegree ([subsetSumPoly c m] ++ boolAxioms ι F) (Fintype.card ι + 1) ↔
      ∀ x : ι → Bool, ∑ i, c i * bitVal F (x i) ≠ m := by
  simpa only [max_eq_right (Nat.le_add_left 1 _), isBoolSolution_subsetSumPoly_iff] using
    PC.refutableInDegree_max_iff (F := [subsetSumPoly c m]) (D := 1)
      (by simpa using totalDegree_subsetSumPoly_le c m)

/-! ### Matching `⌈n/2⌉ + 1` PC upper bound for unit-weight subset sum -/

omit [Fintype ι] in
private theorem descPochhammer_eval_ne_zero {k : ℕ} {x : F} (hx : ∀ j < k, (j : F) ≠ x) :
    (descPochhammer F k).eval x ≠ 0 :=
  descPochhammer_eval_eq_prod_range k x ▸
    Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hx j (Finset.mem_range.1 hj)).symm

omit [Fintype ι] in
private theorem totalDegree_aeval_le_natDegree {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1)
    (p : Polynomial F) : (Polynomial.aeval S p).totalDegree ≤ p.natDegree := by
  total_degree [Polynomial.aeval_def, algebraMap_eq, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Polynomial.le_natDegree_of_mem_supp _ ‹_›

omit [Fintype ι] in
private theorem one_mem_derivable_of_C_mem {L : List (MvPolynomial ι F)} {d : ℕ} {u : F}
    (hu : u ≠ 0) (h : C u ∈ PC.derivable L d) : (1 : MvPolynomial ι F) ∈ PC.derivable L d := by
  simpa only [smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hu, map_one] using
    Submodule.smul_mem (PC.derivable L d) u⁻¹ h

omit [Fintype ι] in
/-- From the Boolean axioms alone, polynomial calculus derives the falling-factorial annihilator
`descPochhammer F (#A + 1)` evaluated at `∑ i ∈ A, X i` in degree `d ≥ #A + 1`. -/
private theorem descPochhammer_sum_X_mem_derivable {L : List (MvPolynomial ι F)} {d : ℕ}
    (hbool : ∀ i : ι, boolAxiom i ∈ L) (A : Finset ι) (hcard : A.card + 1 ≤ d) :
    Polynomial.aeval (∑ i ∈ A, (X i : MvPolynomial ι F)) (descPochhammer F (A.card + 1)) ∈
      PC.derivable L d := by
  classical
  simpa only [sub_zero] using PC.sub_mem_derivable_of_forall_eval_bitPoint (q := 0) hbool
    ((totalDegree_aeval_le_natDegree (by total_degree) _).trans
      ((descPochhammer_natDegree F _).le.trans hcard)) (by simp) fun x => by
    simpa [← MvPolynomial.aeval_eq_eval, ← Polynomial.aeval_algHom_apply,
      Polynomial.coe_aeval_eq_eval, bitPoint, bitVal, Finset.sum_boole] using
      descPochhammer_eval_natCast_of_lt (R := F)
        (Nat.lt_succ_of_le (Finset.card_filter_le A fun i => x i = true))

omit [Fintype ι] in
/-- Degree-preserving substitution along a derived linear equation `Y - Z ∈ PC.derivable L d`:
if `aeval Z q` is derivable in degree `d` and `q.natDegree ≤ d`, then `aeval Y q` is too. -/
private theorem aeval_sub_mem_derivable {L : List (MvPolynomial ι F)} {d : ℕ}
    {Y Z : MvPolynomial ι F} (hY : Y.totalDegree ≤ 1) (hZ : Z.totalDegree ≤ 1)
    (hYZ : Y - Z ∈ PC.derivable L d) {q : Polynomial F} (hq : q.natDegree ≤ d)
    (hZmem : Polynomial.aeval Z q ∈ PC.derivable L d) :
    Polynomial.aeval Y q ∈ PC.derivable L d := by
  refine sub_add_cancel (Polynomial.aeval Y q) (Polynomial.aeval Z q) ▸ add_mem ?_ hZmem
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib,
    algebraMap_eq, ← smul_eq_C_mul, ← smul_sub]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ <| match k, hk with
    | 0, _ => by simp
    | k + 1, hk => geom_sum₂_mul Y Z (k + 1) ▸ PC.mul_mem_derivable hYZ
        ((Nat.add_le_add (b := 1) (d := k) (by total_degree) (by total_degree)).trans
          (Nat.add_comm k 1 ▸ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans hq))

/-- Coprimality of `descPochhammer F a` and `(descPochhammer F b).comp (C m - X)`
whenever `m` is not any natural number `< a + b - 1`. -/
private theorem isCoprime_descPochhammer_comp :
    ∀ {a b : ℕ} {m : F}, (∀ j : ℕ, j + 1 < a + b → (j : F) ≠ m) →
      IsCoprime (descPochhammer F a)
        ((descPochhammer F b).comp (Polynomial.C m - Polynomial.X))
  | 0, _, _, _ => descPochhammer_zero (R := F) ▸ isCoprime_one_left
  | a + 1, b, m, hm => by
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast]
    refine (isCoprime_descPochhammer_comp fun j hj => hm j (by omega)).mul_left <|
      (Polynomial.irreducible_X_sub_C (a : F)).coprime_iff_not_dvd.2 fun hdvd =>
        descPochhammer_eval_ne_zero (k := b) (fun s hs heq => hm (a + s) (by omega)
          (by rw [Nat.cast_add, heq, add_sub_cancel]))
          (by simpa [Polynomial.IsRoot] using Polynomial.dvd_iff_isRoot.1 hdvd)

omit [Fintype ι] in
/-- Any pair of coprime univariate polynomials `p, q` of degree at most `d` that evaluate to
elements of `PC.derivable L d` at a degree-`≤ 1` polynomial `S` yields `1 ∈ PC.derivable L d`. -/
private theorem one_mem_derivable_of_isCoprime {L : List (MvPolynomial ι F)} {d : ℕ}
    {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1) {p q : Polynomial F}
    (hdp : Polynomial.aeval S p ∈ PC.derivable L d)
    (hdq : Polynomial.aeval S q ∈ PC.derivable L d)
    (hpd : p.natDegree ≤ d) (hqd : q.natDegree ≤ d) (hcop : IsCoprime p q) :
    (1 : MvPolynomial ι F) ∈ PC.derivable L d := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (isCoprime_zero_left.1 hcop)
    exact one_mem_derivable_of_C_mem hu.ne_zero
      (by simpa only [Polynomial.aeval_C, algebraMap_eq] using hdq)
  by_cases hn : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C, algebraMap_eq] at hdp
    exact one_mem_derivable_of_C_mem
      (by simpa only [Polynomial.leadingCoeff, hn] using Polynomial.leadingCoeff_ne_zero.2 hp0) hdp
  have hlt : (q % p).natDegree < p.natDegree := Polynomial.natDegree_mod_lt q hn
  have hqpd : (q % p).natDegree ≤ d := hlt.le.trans hpd
  obtain ⟨a, b, hab⟩ := hcop
  refine one_mem_derivable_of_isCoprime hS (by
      rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm, map_sub, map_mul]
      exact Submodule.sub_mem _ hdq <| PC.mul_mem_derivable hdp <| (Nat.add_le_add
        (totalDegree_aeval_le_natDegree hS p) (totalDegree_aeval_le_natDegree hS (q / p))).trans <|
        (eq_or_ne (q / p) 0).elim (fun h => by simpa [h] using hpd) fun hdiv =>
          Polynomial.natDegree_mul hp0 hdiv ▸
            (eq_sub_of_add_eq (EuclideanDomain.div_add_mod q p)).symm ▸ by nat_degree)
    hdp hqpd hpd
    ⟨b, a + b * (q / p), by linear_combination hab + b * EuclideanDomain.div_add_mod q p⟩
termination_by p.natDegree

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
  have hax_mem : subsetSumPoly (fun _ => 1) m ∈ L := List.mem_cons_self
  refine (PC.mem_derivable.1 ?_).resolve_left one_ne_zero
  split_ifs with hn0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn0
    have hax : subsetSumPoly (fun _ : ι => (1 : F)) m = C m := by simp [subsetSumPoly]
    exact one_mem_derivable_of_C_mem (by simpa using (hm 0 (Nat.zero_le _)).symm)
      (hax ▸ PC.mem_derivable_of_mem hax_mem (by rw [hax, totalDegree_C]))
  · set k := (Fintype.card ι + 1) / 2
    obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := k)
      (by simp only [Finset.card_univ]; omega)
    have hBcard : Aᶜ.card = Fintype.card ι - k := by rw [Finset.card_compl, hAcard]
    have hbool (i : ι) : boolAxiom i ∈ L := List.mem_cons_of_mem _ (boolAxiom_mem_boolAxioms i)
    have _ := descPochhammer_natDegree F (Aᶜ.card + 1)
    have hlin : (C m - ∑ i ∈ A, X i) - ∑ i ∈ Aᶜ, X i = subsetSumPoly (fun _ => 1) m := by
      simp [subsetSumPoly, sub_sub, Finset.sum_add_sum_compl]
    exact one_mem_derivable_of_isCoprime (by total_degree)
      (descPochhammer_sum_X_mem_derivable hbool A (by omega))
      (by
        simpa only [Polynomial.aeval_comp, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
          algebraMap_eq] using aeval_sub_mem_derivable (by total_degree) (by total_degree)
          (hlin ▸ PC.mem_derivable_of_mem hax_mem
            ((totalDegree_subsetSumPoly_le _ _).trans (by omega)))
          (by omega) (descPochhammer_sum_X_mem_derivable hbool Aᶜ (by omega)))
      ((descPochhammer_natDegree F (A.card + 1)).le.trans (by omega)) (by nat_degree)
      (isCoprime_descPochhammer_comp fun j hj => hm j (by omega))

/-- **Exact PC degree threshold for unit-weight subset sum** (combining the extensions of
manuscript Theorems 4.2 and 5.1 of [ImpagliazzoPudlakSgall1999]): for `n ≥ 1`, `m ∉ {0, …, n}`, and
`⌈n/2⌉! ≠ 0`, the unit-weight subset-sum system has a polynomial calculus refutation of degree at
most `d` exactly when `⌈n/2⌉ + 1 ≤ d`. -/
public theorem PC.refutableInDegree_subsetSumPoly_one_iff [Nonempty ι] {m : F}
    (hm : ∀ j : ℕ, j ≤ Fintype.card ι → (j : F) ≠ m)
    (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ} :
    PC.RefutableInDegree ([subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F) d ↔
      (Fintype.card ι + 1) / 2 + 1 ≤ d :=
  ⟨fun h => by_contra fun hlt =>
    PC.not_refutableInDegree_subsetSumPoly (fun _ => one_ne_zero) m hF (by omega) h,
   fun hd => (ite_eq_right (Fintype.card_ne_zero (α := ι)) ▸
     PC.refutableInDegree_subsetSumPoly_one hm).mono (List.Subset.refl _) hd⟩

/-! ### Exact `n + 1` static Nullstellensatz lower bound for unit-weight subset sum -/

omit [Fintype ι] in
/-- The subset Möbius transform of `T ↦ (m - T.card)⁻¹` at any `S` equals
`S.card! / (m)_{S.card + 1}` (provided `m ≠ 0, …, S.card`), the opposite-sign counterpart of the
Appendix B proof (Proposition B.1 and Subclaim B.2) in ECCC TR16-098 of
[ForbesShpilkaTzameretWigderson2021]. -/
private theorem subsetMobius_inv_sub_card (S : Finset ι) :
    ∀ (m : F), (∀ j : ℕ, j ≤ S.card → (j : F) ≠ m) →
      subsetMobius (fun T : Finset ι => (m - (T.card : F))⁻¹) S =
        ((S.card.factorial : F)) / (descPochhammer F (S.card + 1)).eval m := by
  classical
  refine Finset.induction (fun m _ => by simp [subsetMobius, descPochhammer_one, one_div])
    (fun {i B} hi ih m hm => ?_) S
  rw [Finset.card_insert_of_notMem hi] at hm ⊢
  have hm1 : ∀ j ≤ B.card, (j : F) ≠ m - 1 := fun j hj heq =>
    hm (j + 1) (by omega) (by rw [Nat.cast_add, Nat.cast_one, heq, sub_add_cancel])
  have hd1 := descPochhammer_eval_ne_zero fun j (hj : j < B.card + 1) => hm1 j (by omega)
  have hd0 := descPochhammer_eval_ne_zero fun j (hj : j < B.card + 1) => hm j (by omega)
  have hrec : (descPochhammer F (B.card + 2)).eval m =
      m * (descPochhammer F (B.card + 1)).eval (m - 1) := by simp [descPochhammer_succ_left]
  rw [subsetMobius_insert _ hi, subsetMobius_sub,
    show subsetMobius (fun T => (m - ((insert i T).card : F))⁻¹) B =
      subsetMobius (fun T => ((m - 1) - (T.card : F))⁻¹) B from Finset.sum_congr rfl fun T hT => by
        simp only [Finset.card_insert_of_notMem fun h => hi (Finset.mem_powerset.1 hT h),
          Nat.cast_add, Nat.cast_one, sub_sub, add_comm (1 : F)],
    ih (m - 1) hm1, ih m fun j hj => hm j (by omega), div_sub_div _ _ hd1 hd0,
    div_eq_div_iff (mul_ne_zero hd1 hd0) (descPochhammer_eval_ne_zero fun j hj => hm j (by omega)),
    Nat.factorial_succ, Nat.cast_mul, hrec]
  linear_combination (B.card.factorial : F) * (descPochhammer F (B.card + 1)).eval (m - 1) *
    ((descPochhammer_succ_eval (S := F) (B.card + 1) m).symm.trans hrec)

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
  have hsub (T : Finset ι) : eval (bitPoint (decide <| · ∈ T)) (subsetSumPoly (fun _ => 1) m) =
      m - (T.card : F) := by simp [subsetSumPoly, bitPoint, bitVal]
  have hnosol (j : ℕ) (hj : j ≤ Fintype.card ι) (hjm : (j : F) = m) : False :=
    let ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (Finset.card_univ (α := ι).symm ▸ hj)
    zero_ne_one (α := F) (by simpa [hsub S, hScard, hjm] using hp (decide <| · ∈ S))
  by_contra hlt
  have hmob0 := subsetMobius_eq_zero_of_mem_lowDegree (eval_mem_lowDegree p le_rfl)
    (S := Finset.univ) (by simp only [Finset.card_univ]; omega)
  rw [show (fun T : Finset ι => eval (fun i => bitVal F (decide (i ∈ T))) p) =
      fun T => (m - (T.card : F))⁻¹ from funext fun T => eq_inv_of_mul_eq_one_right <| by
        simpa [hsub T] using hp fun i => decide (i ∈ T),
    subsetMobius_inv_sub_card Finset.univ m (by simpa using hnosol), Finset.card_univ] at hmob0
  exact hF <| (div_eq_zero_iff.1 hmob0).resolve_right <|
    descPochhammer_eval_ne_zero fun j hj => hnosol j (Nat.lt_succ_iff.1 hj)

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
  let i0 : Fin ((boolAxioms ι F).length + 1) := 0
  have heval (x : ι → Bool) : eval (bitPoint x) (subsetSumPoly (fun _ => 1) m * P i0) = 1 := by
    have h := congrArg (eval (bitPoint x)) hP
    dsimp only [List.cons_append, List.nil_append, List.length_cons] at h
    rw [map_sum, map_one, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero] at h
    · exact h
    · exact fun k _ => (mem_boolAxioms.1 (List.getElem_mem (l := boolAxioms ι F) k.isLt)).elim
        fun _ hj => by simp [← hj]
  exact Nat.not_succ_le_self (Fintype.card ι) <| Nat.add_comm 1 _ ▸
    (Nat.add_le_add
      (totalDegree_subsetSumPoly (c := fun _ => 1) (i₀ := Classical.arbitrary ι) one_ne_zero m).ge
      (card_le_totalDegree_of_eval_mul_subsetSumPoly_one hF heval)).trans <|
    ((NS.degree_le_iff.1 hdeg) i0 fun h0 =>
      zero_ne_one (α := F) (by simpa [h0] using heval fun _ => false)).trans hd

/-- **Exact static Nullstellensatz degree threshold for unit-weight subset sum:** for `n ≥ 1`,
`m ∉ {0, …, n}`, and `n! ≠ 0`, `[subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F` has a
Nullstellensatz refutation of degree at most `d` exactly when `n + 1 ≤ d`. -/
public theorem NS.refutableInDegree_subsetSumPoly_one_iff [Nonempty ι] {m : F}
    (hm : ∀ j : ℕ, j ≤ Fintype.card ι → (j : F) ≠ m)
    (hF : ((Fintype.card ι).factorial : F) ≠ 0) {d : ℕ} :
    NS.RefutableInDegree ([subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F) d ↔
      Fintype.card ι + 1 ≤ d :=
  ⟨fun h => by_contra fun hlt => NS.not_refutableInDegree_subsetSumPoly_one m hF (by omega) h,
   fun hd => ((NS.refutableInDegree_iff (D := 1)
      (by simpa using totalDegree_subsetSumPoly_le (fun _ : ι => (1 : F)) m)).2 fun x hx =>
      hm _ (Finset.card_le_univ _) ((isBoolSolution_subsetSumPoly_one_iff m x).1 hx)).mono
      (List.Subset.refl _) hd⟩

end Cslib.Logic.PL
