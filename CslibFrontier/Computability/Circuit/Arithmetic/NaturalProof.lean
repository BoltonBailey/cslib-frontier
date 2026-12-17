/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.LinearForms
import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization
import CslibFrontier.Computability.Circuit.Arithmetic.SeparatingModule
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-!
# Algebraic natural proofs and succinct hitting sets

Following [Grochow, Kumar, Saks, and Saraf][GrochowKumarSaksSaraf2017] and
[Forbes, Shpilka, and Volk][ForbesShpilkaVolk2018], an *algebraic natural proof* against a class
`𝒞` of `n`-variate degree-`≤ d` polynomials is a nonzero polynomial `D` in the
`N = |MonomialIndex n d|` coefficient variables that belongs to a low-complexity distinguisher
class `𝒟` (*constructivity*) and vanishes on the coefficient vector `coeffVec f` of every
degree-`≤ d` polynomial `f ∈ 𝒞` (*usefulness*). Algebraic non-vanishing (`D ≠ 0`) replaces the
Boolean largeness condition of [Razborov and Rudich][RazborovRudich1997]: over any finite integral
domain `K`, Schwartz–Zippel guarantees that `D` is nonzero on at least a `1 - deg(D) / |K|`
fraction of all coefficient vectors.

This module establishes six core pieces of the algebraic natural proofs framework:

1. **Bounded-degree monomial index and coefficient vectors:**
   `MonomialIndex n d`, `coeffVec`, `ofCoeffVec`, and their round-trip and degree-bound identities.
2. **Algebraic natural proofs, succinct hitting sets, and the barrier against `VP`:**
   `IsAlgebraicUseful`, `IsAlgebraicNatural`, `IsSuccinctHittingSet` (built directly on
   `Cslib.Circuits.Arithmetic.IsHittingSet`), the exact duality
   `exists_isAlgebraicNatural_iff_not_hits`, the finite barrier
   `not_isAlgebraicNatural_of_isSuccinctHittingSet`, the asymptotic barrier
   `not_isAlgebraicUseful_VP_of_hasVPSuccinctHittingSets` (may be informative only for infinite `K`
   — no infinite-field instance is checked — since `not_hasVPSuccinctHittingSets_of_finite` shows
   `HasVPSuccinctHittingSets` is false over every finite field due to `X α₀ ^ q - X α₀`),
   ([ForbesShpilkaVolk2018]; [GrochowKumarSaksSaraf2017]).
3. **Unconditional border-closure transfer (`VP` → `VPBar`):**
   Over any infinite field `K`, any distinguisher vanishing on all circuits of size `s` also
   vanishes on all border circuits of size `s` (`eval_coeffVec_eq_zero_of_approximatedWithin`).
   Combining Laurent-polynomial truncation (`ApproximatedWithin.exists_laurentPolynomial`) with
   division-free Strassen homogenization (`ComputedWithin.homogeneousComponent`, [Strassen1973])
   gives `ComputedWithin.truncateTotalDegree` and the unconditional equivalence
   `isAlgebraicUsefulFamily_VPBar_iff_VP` ([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]).
4. **Unconditional degree barrier:**
   Over any integral domain `K` with a subset `T` of size `> D.totalDegree` (in particular, any
   infinite integral domain), no nonzero distinguisher `D` of total degree `≤ δ` can vanish on all
   `δ`-sparse degree-`≤ d` polynomials (`not_vanishes_on_sparse_of_totalDegree_lt_card`,
   `not_vanishes_on_sparse_of_totalDegree_le`), nor on all degree-`≤ d` polynomials computed within
   `δ * (2 * d + 4) + 1` nodes (`not_isAlgebraicUseful_computedWithin_of_totalDegree_le`). Hence
   every distinguisher family useful against `VP K` has superpolynomial total degree in `n`
   (`not_polynomiallyBounded_totalDegree_of_isAlgebraicUseful_VP`, [ForbesShpilkaVolk2018]).
5. **Schwartz–Zippel largeness over finite integral domains:**
   Counting and density lower bounds (`card_filter_eval_ne_zero_ge_of_ne_zero`,
   `one_sub_totalDegree_div_card_le_density_eval_ne_zero`) directly from
   `MvPolynomial.schwartz_zippel_totalDegree_fintype`.
6. **Universal rank-method reduction:**
   For any `K`-linear map `L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K`, each
   `r × r` minor `minorPoly L I J` evaluates to `((L f).submatrix I J).det`, has total degree
   `≤ r`, and is computed within `3 * r ^ 4 + 3 * r ^ 2 * N + N + 5` nodes via Bird's determinant
   circuit (`exists_circuit_det`, [Bird2011]). Over any field `K`, any rank separation between `𝒞`
   and a degree-`≤ d` witness `g` yields an explicit low-degree, polynomial-size algebraic natural
   proof (`exists_isAlgebraicNatural_of_rank_separation`, `isVPConstructive_minorPoly`;
   [GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]; [Grochow2015]).

## Main definitions

* `Cslib.Circuits.Arithmetic.MonomialIndex`, `Cslib.Circuits.Arithmetic.coeffVec`,
  `Cslib.Circuits.Arithmetic.ofCoeffVec`: bounded-degree monomial indices and coefficient vectors.
* `Cslib.Circuits.Arithmetic.IsAlgebraicUseful`, `Cslib.Circuits.Arithmetic.IsAlgebraicNatural`,
  `Cslib.Circuits.Arithmetic.IsSuccinctHittingSet`: single-size algebraic natural proofs and
  succinct hitting sets.
* `Cslib.Circuits.Arithmetic.boundedDistinguishers`,
  `Cslib.Circuits.Arithmetic.IsAlgebraicUsefulFamily`,
  `Cslib.Circuits.Arithmetic.IsVPConstructive`,
  `Cslib.Circuits.Arithmetic.HasVPSuccinctHittingSets`: asymptotic `VP`-family definitions.
* `Cslib.Circuits.Arithmetic.linearMatrixEntryPoly`, `Cslib.Circuits.Arithmetic.minorPoly`:
  rank-method entry and minor distinguishers.

## Main results

* `Cslib.Circuits.Arithmetic.coeffVec_ofCoeffVec`,
  `Cslib.Circuits.Arithmetic.ofCoeffVec_coeffVec`,
  `Cslib.Circuits.Arithmetic.totalDegree_ofCoeffVec_le`: coefficient-vector round-trip and degree
  bounds.
* `Cslib.Circuits.Arithmetic.exists_isAlgebraicNatural_iff_not_hits`,
  `Cslib.Circuits.Arithmetic.not_isAlgebraicNatural_of_isSuccinctHittingSet`,
  `Cslib.Circuits.Arithmetic.not_isAlgebraicUseful_VP_of_hasVPSuccinctHittingSets`,
  `Cslib.Circuits.Arithmetic.not_hasVPSuccinctHittingSets_of_finite`:
  duality, succinct hitting-set barriers (may be informative only for infinite `K`; no
  infinite-field instance is checked), and finite-field obstruction.
* `Cslib.Circuits.Arithmetic.ComputedWithin.truncateTotalDegree`,
  `Cslib.Circuits.Arithmetic.eval_coeffVec_eq_zero_of_approximatedWithin`,
  `Cslib.Circuits.Arithmetic.eval_coeffVec_eq_zero_of_approximatedWithin_of_totalDegree_le`,
  `Cslib.Circuits.Arithmetic.isAlgebraicUsefulFamily_VPBar_iff_VP`:
  unconditional border-closure transfer from `VP` to `VPBar`.
* `Cslib.Circuits.Arithmetic.not_vanishes_on_sparse_of_totalDegree_lt_card`,
  `Cslib.Circuits.Arithmetic.not_vanishes_on_sparse_of_totalDegree_le`,
  `Cslib.Circuits.Arithmetic.not_isAlgebraicUseful_computedWithin_of_totalDegree_le`,
  `Cslib.Circuits.Arithmetic.not_polynomiallyBounded_totalDegree_of_isAlgebraicUseful_VP`:
  unconditional degree barriers for algebraic natural proofs.
* `Cslib.Circuits.Arithmetic.card_filter_eval_ne_zero_ge_of_ne_zero`,
  `Cslib.Circuits.Arithmetic.one_sub_totalDegree_div_card_le_density_eval_ne_zero`:
  Schwartz–Zippel largeness over finite integral domains.
* `Cslib.Circuits.Arithmetic.eval_coeffVec_minorPoly`,
  `Cslib.Circuits.Arithmetic.totalDegree_minorPoly_le`,
  `Cslib.Circuits.Arithmetic.computedWithin_minorPoly`,
  `Cslib.Circuits.Arithmetic.exists_isAlgebraicNatural_of_rank_separation`,
  `Cslib.Circuits.Arithmetic.isVPConstructive_minorPoly`:
  universal rank-method reduction to `VP`-constructive algebraic natural proofs.

## References

* [R. S. Bird, *A simple division-free algorithm for computing determinants*][Bird2011]
* [M. A. Forbes, A. Shpilka, B. L. Volk, *Succinct Hitting Sets and Barriers to Proving Lower
  Bounds for Algebraic Circuits*][ForbesShpilkaVolk2018]
* [J. A. Grochow, *Unifying and Generalizing Known Lower Bounds via Geometric Complexity
  Theory*][Grochow2015]
* [J. A. Grochow, M. Kumar, M. Saks, S. Saraf, *Towards an Algebraic Natural Proofs Barrier via
  Polynomial Identity Testing*][GrochowKumarSaksSaraf2017]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [V. Strassen, *Die Berechnungskomplexität von elementarsymmetrischen Funktionen und von
  Interpolationskoeffizienten*][Strassen1973]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Filter Finset MvPolynomial
open scoped LaurentPolynomial LaurentSeries

universe u

/-! ### Bounded-degree monomial indices and coefficient vectors -/

section MonomialIndex

/-- Bounded-degree exponent vectors in `n` variables of total degree at most `d`. -/
abbrev MonomialIndex (n d : ℕ) : Type :=
  {α : Fin n →₀ ℕ // α.sum (fun _ e => e) ≤ d}

/-- `MonomialIndex n d` is finite. -/
noncomputable instance instFintypeMonomialIndex (n d : ℕ) : Fintype (MonomialIndex n d) :=
  Fintype.subtype
    (((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).image
      (fun f => Finsupp.onFinset Finset.univ f (fun _ _ => Finset.mem_univ _))).filter
      fun α => α.sum (fun _ e => e) ≤ d) fun α => by
    simp only [Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
      Finset.mem_range, and_iff_right_iff_imp]
    intro hsum
    refine ⟨fun i => α i, fun i => ?_, ?_⟩
    · have hle : α i ≤ α.sum (fun _ e => e) := by
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.1 hi]
          exact Nat.zero_le _
      dsimp only
      omega
    · ext i
      simp [Finsupp.onFinset_apply]

/-- `MonomialIndex n d` is always nonempty, containing the constant monomial `0`. -/
instance instNonemptyMonomialIndex (n d : ℕ) : Nonempty (MonomialIndex n d) :=
  ⟨⟨0, by simp⟩⟩

variable {K : Type u} [CommSemiring K] {n d : ℕ}

/-- The coefficient vector of a polynomial `f : MvPolynomial (Fin n) K` restricted to monomials of
total degree at most `d`. -/
@[expose] def coeffVec (f : MvPolynomial (Fin n) K) : MonomialIndex n d → K :=
  fun α => f.coeff α.val

/-- Reconstruct a polynomial of total degree at most `d` from its bounded-degree coefficient
vector. -/
noncomputable def ofCoeffVec (c : MonomialIndex n d → K) : MvPolynomial (Fin n) K :=
  ∑ α : MonomialIndex n d, MvPolynomial.monomial α.val (c α)

/-- Reading back the coefficient vector of `ofCoeffVec c` recovers `c`. -/
@[simp] theorem coeffVec_ofCoeffVec (c : MonomialIndex n d → K) :
    coeffVec (d := d) (ofCoeffVec c) = c := by
  funext α
  classical
  simp only [coeffVec, ofCoeffVec, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    rw [ite_eq_right fun h => hβα (Subtype.ext h.symm)]
  · intro hnot
    exact absurd (Finset.mem_univ α) hnot

/-- Reconstructing from `coeffVec f` recovers `f` whenever `f.totalDegree ≤ d`. -/
theorem ofCoeffVec_coeffVec {f : MvPolynomial (Fin n) K} (hf : f.totalDegree ≤ d) :
    ofCoeffVec (coeffVec (d := d) f) = f := by
  classical
  ext β
  simp only [ofCoeffVec, coeffVec, coeff_sum, coeff_monomial]
  by_cases hβ : β.sum (fun _ e => e) ≤ d
  · rw [Finset.sum_eq_single (⟨β, hβ⟩ : MonomialIndex n d)]
    · simp
    · intro α _ hα
      rw [ite_eq_right fun h => hα (Subtype.ext h.symm)]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · have hzero : f.coeff β = 0 :=
      coeff_eq_zero_of_totalDegree_lt (hf.trans_lt (lt_of_not_ge hβ))
    rw [hzero]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [ite_eq_right fun (h : β = α.val) => hβ (h.symm ▸ α.property)]

/-- Every polynomial constructed via `ofCoeffVec` has total degree at most `d`. -/
theorem totalDegree_ofCoeffVec_le (c : MonomialIndex n d → K) :
    (ofCoeffVec c).totalDegree ≤ d := by
  total_degree [ofCoeffVec]
  exact ‹MonomialIndex n d›.property

end MonomialIndex

/-! ### Algebraic natural proofs and succinct hitting sets -/

section AlgebraicNatural

variable {K : Type u} [CommSemiring K] {n d : ℕ}

/-- A polynomial `D` in the degree-`≤ d` coefficients is *algebraically useful against `𝒞`*
([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]) if `D ≠ 0` and `D` vanishes on `coeffVec f`
for every `f ∈ 𝒞` of total degree at most `d`. -/
@[expose] def IsAlgebraicUseful (𝒞 : Set (MvPolynomial (Fin n) K))
    (D : MvPolynomial (MonomialIndex n d) K) : Prop :=
  D ≠ 0 ∧ ∀ f ∈ 𝒞, f.totalDegree ≤ d → MvPolynomial.eval (coeffVec (d := d) f) D = 0

/-- A distinguisher `D` is an *algebraic natural proof* in `𝒟` useful against `𝒞`
([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]) if `D ∈ 𝒟` and `D` is algebraically useful
against `𝒞`. -/
@[expose] def IsAlgebraicNatural (𝒟 : Set (MvPolynomial (MonomialIndex n d) K))
    (𝒞 : Set (MvPolynomial (Fin n) K))
    (D : MvPolynomial (MonomialIndex n d) K) : Prop :=
  D ∈ 𝒟 ∧ IsAlgebraicUseful 𝒞 D

/-- A finite set `H` of coefficient vectors is a *`𝒞`-succinct hitting set for `𝒟`*
([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]) if every point of `H` is the coefficient
vector of some degree-`≤ d` polynomial in `𝒞` and `H` hits every nonzero polynomial of `𝒟`. -/
@[expose] def IsSuccinctHittingSet (H : Finset (MonomialIndex n d → K))
    (𝒞 : Set (MvPolynomial (Fin n) K))
    (𝒟 : Set (MvPolynomial (MonomialIndex n d) K)) : Prop :=
  (∀ a ∈ H, ∃ f ∈ 𝒞, f.totalDegree ≤ d ∧ coeffVec (d := d) f = a) ∧ IsHittingSet H 𝒟

/-- **Exact duality between algebraic natural proofs and hitting**: an algebraic natural proof in
`𝒟` useful against `𝒞` exists if and only if the coefficient vectors of degree-`≤ d` polynomials in
`𝒞` fail to hit some nonzero distinguisher in `𝒟`. -/
theorem exists_isAlgebraicNatural_iff_not_hits
    {𝒞 : Set (MvPolynomial (Fin n) K)} {𝒟 : Set (MvPolynomial (MonomialIndex n d) K)} :
    (∃ D, IsAlgebraicNatural 𝒟 𝒞 D) ↔
      ¬ ∀ D ∈ 𝒟, D ≠ 0 →
        ∃ a ∈ coeffVec (d := d) '' {f ∈ 𝒞 | f.totalDegree ≤ d}, MvPolynomial.eval a D ≠ 0 := by
  constructor
  · rintro ⟨D, hD𝒟, hD0, hvan⟩ hhit
    obtain ⟨a, ⟨f, ⟨hf𝒞, hfdeg⟩, rfl⟩, hne⟩ := hhit D hD𝒟 hD0
    exact hne (hvan f hf𝒞 hfdeg)
  · intro hnot
    push Not at hnot
    obtain ⟨D, hD𝒟, hD0, hvan⟩ := hnot
    refine ⟨D, hD𝒟, hD0, fun f hf𝒞 hfdeg => ?_⟩
    exact hvan (coeffVec (d := d) f) ⟨f, ⟨hf𝒞, hfdeg⟩, rfl⟩

/-- **Finite succinct hitting-set barrier**: if `H` is a `𝒞`-succinct hitting set for `𝒟`, then no
distinguisher `D` is an algebraic natural proof in `𝒟` useful against `𝒞`. -/
theorem not_isAlgebraicNatural_of_isSuccinctHittingSet
    {H : Finset (MonomialIndex n d → K)}
    {𝒞 : Set (MvPolynomial (Fin n) K)} {𝒟 : Set (MvPolynomial (MonomialIndex n d) K)}
    (hH : IsSuccinctHittingSet H 𝒞 𝒟) (D : MvPolynomial (MonomialIndex n d) K) :
    ¬ IsAlgebraicNatural 𝒟 𝒞 D := by
  rintro ⟨hD𝒟, hD0, hvan⟩
  obtain ⟨a, haH, haeval⟩ := hH.2 D hD𝒟 hD0
  obtain ⟨f, hf𝒞, hfdeg, rfl⟩ := hH.1 a haH
  exact haeval (hvan f hf𝒞 hfdeg)

/-! ### Asymptotic `VP`-family natural proofs and succinct hitting sets -/

/-- Distinguishers on `MonomialIndex n d` of circuit size (`ComputedWithin`) and total degree at
most `t`. -/
@[expose] def boundedDistinguishers (K : Type u) [CommSemiring K] (n d t : ℕ) :
    Set (MvPolynomial (MonomialIndex n d) K) :=
  {D | ComputedWithin D t ∧ D.totalDegree ≤ t}

/-- A distinguisher family `D` at parameter schedule `(v, d)` is *algebraically useful against a
class `𝒞` of polynomial families* if `D n ≠ 0` for infinitely many `n`, and for every family
`⟨v, f⟩ ∈ 𝒞` with `∀ n, (f n).totalDegree ≤ d n`, `D n` eventually vanishes on `coeffVec (f n)`. -/
@[expose] def IsAlgebraicUsefulFamily {v d : ℕ → ℕ} (𝒞 : Set (PolynomialFamily K))
    (D : ∀ n, MvPolynomial (MonomialIndex (v n) (d n)) K) : Prop :=
  (∃ᶠ n in atTop, D n ≠ 0) ∧
    ∀ f : ∀ n, MvPolynomial (Fin (v n)) K,
      ⟨v, f⟩ ∈ 𝒞 → (∀ n, (f n).totalDegree ≤ d n) →
        ∀ᶠ n in atTop, MvPolynomial.eval (coeffVec (d := d n) (f n)) (D n) = 0

/-- Usefulness against a larger family class implies usefulness against any subclass. -/
theorem IsAlgebraicUsefulFamily.anti {v d : ℕ → ℕ} {𝒞 𝒞' : Set (PolynomialFamily K)}
    {D : ∀ n, MvPolynomial (MonomialIndex (v n) (d n)) K}
    (hD : IsAlgebraicUsefulFamily 𝒞 D) (hsub : 𝒞' ⊆ 𝒞) :
    IsAlgebraicUsefulFamily 𝒞' D :=
  ⟨hD.1, fun f hf hfdeg => hD.2 f (hsub hf) hfdeg⟩

/-- **Patching lemma for usefulness against `VP`**: if a distinguisher family `D` at a polynomially
bounded schedule `(v, d)` is useful against `VP K`, then for every polynomially bounded circuit
size `s`, eventually `D n` vanishes on every degree-`≤ d n` polynomial computed within `s n`
nodes. -/
theorem IsAlgebraicUsefulFamily.eventually_eval_eq_zero_of_VP {v d : ℕ → ℕ}
    (hv : PolynomiallyBounded v) (hd : PolynomiallyBounded d)
    {D : ∀ n, MvPolynomial (MonomialIndex (v n) (d n)) K}
    (hD : IsAlgebraicUsefulFamily (VP K) D)
    {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∀ᶠ n in atTop, ∀ f : MvPolynomial (Fin (v n)) K,
      f.totalDegree ≤ d n → ComputedWithin f (s n) →
        MvPolynomial.eval (coeffVec (d := d n) f) (D n) = 0 := by
  classical
  let g (n : ℕ) : MvPolynomial (Fin (v n)) K :=
    if h : ∃ f : MvPolynomial (Fin (v n)) K,
        f.totalDegree ≤ d n ∧ ComputedWithin f (s n) ∧
          MvPolynomial.eval (coeffVec (d := d n) f) (D n) ≠ 0
    then h.choose else 0
  have hg_deg (n : ℕ) : (g n).totalDegree ≤ d n := by total_degree
  have hg_cw (n : ℕ) : ComputedWithin (g n) (s n + 1) := by
    dsimp only [g]
    split_ifs with h
    · exact h.choose_spec.2.1.mono (Nat.le_succ _)
    · simpa only [map_zero] using (computedWithin_C (0 : K)).mono (Nat.le_add_left 1 (s n))
  have hg_mem : (⟨v, g⟩ : PolynomialFamily K) ∈ VP K :=
    mem_VP_iff.2 ⟨⟨hv, hd.mono_of_le hg_deg⟩, fun n => s n + 1,
      hs.add (PolynomiallyBounded.const 1), hg_cw⟩
  filter_upwards [hD.2 g hg_mem hg_deg] with n hn f hfdeg hfcw
  by_contra hne
  have hex : ∃ f : MvPolynomial (Fin (v n)) K,
      f.totalDegree ≤ d n ∧ ComputedWithin f (s n) ∧
        MvPolynomial.eval (coeffVec (d := d n) f) (D n) ≠ 0 := ⟨f, hfdeg, hfcw, hne⟩
  have hspec := hex.choose_spec.2.2
  simp only [g, dite_eq_left hex] at hn
  exact hspec hn

/-- A distinguisher family `D` at schedule `(v, d)` is *`VP`-constructive*
([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]) if both the circuit size (`ComputedWithin`)
and the total degree of `D n` are polynomially bounded in the number of coefficient variables
`Fintype.card (MonomialIndex (v n) (d n))`. -/
@[expose] def IsVPConstructive {v d : ℕ → ℕ}
    (D : ∀ n, MvPolynomial (MonomialIndex (v n) (d n)) K) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ n, D n ∈ boundedDistinguishers K (v n) (d n)
      (p (Fintype.card (MonomialIndex (v n) (d n))))

/-- Existence of *`VP`-succinct hitting sets* at parameter schedule `(v, d)`
([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]): for every polynomially bounded
distinguisher budget `p` in the number of coefficient variables, there exist a polynomially
bounded circuit size `s` and a family of finite `ComputedWithin · (s n)`-succinct hitting sets
eventually hitting all distinguishers of circuit size and degree at most
`p (Fintype.card (MonomialIndex (v n) (d n)))`.

Over any finite field `K`, this predicate is false for every schedule `(v, d)` because the
low-degree distinguisher `X α₀ ^ |K| - X α₀` vanishes identically
(`not_hasVPSuccinctHittingSets_of_finite`); accordingly
`not_isAlgebraicUseful_VP_of_hasVPSuccinctHittingSets` may be informative only for infinite `K`
(no infinite-field instance is checked). -/
@[expose] def HasVPSuccinctHittingSets (K : Type u) [CommSemiring K] (v d : ℕ → ℕ) : Prop :=
  ∀ p : ℕ → ℕ, PolynomiallyBounded p →
    ∃ (s : ℕ → ℕ) (H : ∀ n, Finset (MonomialIndex (v n) (d n) → K)),
      PolynomiallyBounded s ∧
      ∀ᶠ n in atTop,
        IsSuccinctHittingSet (H n) {f | ComputedWithin f (s n)}
          (boundedDistinguishers K (v n) (d n)
            (p (Fintype.card (MonomialIndex (v n) (d n)))))

/-- **Asymptotic algebraic natural proofs barrier against `VP`** ([GrochowKumarSaksSaraf2017];
[ForbesShpilkaVolk2018]): if `VP`-succinct hitting sets exist at a polynomially bounded schedule
`(v, d)`, then no `VP`-constructive distinguisher family is algebraically useful against `VP K`.
Since `VP K ⊆ VPBar K`, this also rules out usefulness against `VPBar K` via
`IsAlgebraicUsefulFamily.anti VP_subset_VPBar`.

**Scope note:** This implication may be informative only for infinite `K` (no infinite-field
instance is checked); over every finite field `K`, its hypothesis `HasVPSuccinctHittingSets K v d`
is false for every schedule `(v, d)` (`not_hasVPSuccinctHittingSets_of_finite`), so the
finite-field instances hold vacuously. -/
theorem not_isAlgebraicUseful_VP_of_hasVPSuccinctHittingSets
    {v d : ℕ → ℕ} (hv : PolynomiallyBounded v) (hd : PolynomiallyBounded d)
    (hHS : HasVPSuccinctHittingSets K v d)
    {D : ∀ n, MvPolynomial (MonomialIndex (v n) (d n)) K}
    (hcon : IsVPConstructive D) :
    ¬ IsAlgebraicUsefulFamily (VP K) D := by
  intro huse
  obtain ⟨p, hp, hDp⟩ := hcon
  obtain ⟨s, H, hs, hH⟩ := hHS p hp
  have hvan := huse.eventually_eval_eq_zero_of_VP hv hd hs
  obtain ⟨n, hDn0, hHn, hvann⟩ := (huse.1.and_eventually (hH.and hvan)).exists
  exact not_isAlgebraicNatural_of_isSuccinctHittingSet hHn (D n)
    ⟨hDp n, hDn0, fun f hfcw hfdeg => hvann f hfdeg hfcw⟩

end AlgebraicNatural

/-- **Finite-field obstruction to `HasVPSuccinctHittingSets`:** over every finite field `K` of
cardinality `q`, the nonzero polynomial `X α₀ ^ q - X α₀` has constant degree `q` and constant
circuit size, yet vanishes at every point of `MonomialIndex (v n) (d n) → K` by
`FiniteField.pow_card`. Consequently no finite hitting set hits all polynomially bounded
distinguishers, and `HasVPSuccinctHittingSets K v d` is false for every schedule `(v, d)`. -/
theorem not_hasVPSuccinctHittingSets_of_finite {K : Type u} [Field K] [Finite K]
    (v d : ℕ → ℕ) : ¬ HasVPSuccinctHittingSets K v d := by
  intro hHS
  have : Fintype K := Fintype.ofFinite K
  set q : ℕ := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨s, H, -, hH⟩ := hHS (fun _ => 2 * q + 5) (PolynomiallyBounded.const _)
  obtain ⟨n, hHn⟩ := hH.exists
  let α₀ : MonomialIndex (v n) (d n) := ⟨0, by simp⟩
  let D₀ : MvPolynomial (MonomialIndex (v n) (d n)) K :=
    MvPolynomial.X α₀ ^ q - MvPolynomial.X α₀
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0
    have hcoeff : D₀.coeff (Finsupp.single α₀ q) = 0 := by simp [h0]
    have hne : Finsupp.single α₀ (1 : ℕ) ≠ Finsupp.single α₀ q := by
      intro heq
      have := congrArg (fun f : MonomialIndex (v n) (d n) →₀ ℕ => f α₀) heq
      simp only [Finsupp.single_eq_same] at this
      omega
    have hpow : (MvPolynomial.X α₀ ^ q : MvPolynomial (MonomialIndex (v n) (d n)) K) =
        MvPolynomial.monomial (Finsupp.single α₀ q) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    simp only [D₀, AddMonoidAlgebra.coeff_sub_apply, hpow, MvPolynomial.coeff_monomial, ↓reduceIte,
      MvPolynomial.coeff_X, hne.symm, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hD₀_deg : D₀.totalDegree ≤ 2 * q + 5 := by total_degree
  have hD₀_cw : ComputedWithin D₀ (2 * q + 5) := by
    have hpow_cw : ∀ k : ℕ, ComputedWithin
        (MvPolynomial.X α₀ ^ k : MvPolynomial (MonomialIndex (v n) (d n)) K) (2 * k + 1) := by
      intro k
      induction k with
      | zero => simpa using computedWithin_C (σ := MonomialIndex (v n) (d n)) (1 : K)
      | succ k ih =>
        rw [pow_succ]
        exact (ih.mul (computedWithin_X α₀)).mono (by omega)
    have hneg_cw : ComputedWithin
        (-(MvPolynomial.X α₀) : MvPolynomial (MonomialIndex (v n) (d n)) K) 3 := by
      rw [show -(MvPolynomial.X α₀ : MvPolynomial (MonomialIndex (v n) (d n)) K) =
        MvPolynomial.C (-1 : K) * MvPolynomial.X α₀ by simp]
      exact (computedWithin_C (-1 : K)).mul (computedWithin_X α₀)
    have hsub : D₀ = MvPolynomial.X α₀ ^ q + -(MvPolynomial.X α₀) := sub_eq_add_neg _ _
    rw [hsub]
    exact ((hpow_cw q).add hneg_cw).mono (by omega)
  obtain ⟨a, -, ha⟩ := hHn.2 D₀ ⟨hD₀_cw, hD₀_deg⟩ hD₀_ne
  apply ha
  simp [D₀, q, FiniteField.pow_card]

/-! ### Unconditional border-closure transfer (`VP` → `VPBar`) -/

section BorderTransfer

/-- **Division-free Strassen total-degree truncation for `ComputedWithin`** ([Strassen1973]):
over every commutative semiring `K`, if `P` is computed within `s` nodes, its degree-`≤ d`
truncation `MvPolynomial.truncateTotalDegree d P` is computed within
`(d + 1) * (3 * (d + 1) ^ 2 * s + 2) + 1` nodes. -/
theorem ComputedWithin.truncateTotalDegree {K : Type u} [CommSemiring K] {σ : Type*}
    {P : MvPolynomial σ K} {s : ℕ} (h : ComputedWithin P s) (d : ℕ) :
    ComputedWithin (MvPolynomial.truncateTotalDegree d P)
      ((d + 1) * (3 * (d + 1) ^ 2 * s + 2) + 1) := by
  have hsum : MvPolynomial.truncateTotalDegree d P =
      ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k P := by
    ext μ
    simp [MvPolynomial.coeff_truncateTotalDegree, coeff_homogeneousComponent]
  rw [hsum]
  have hres := ComputedWithin.sum (Finset.range (d + 1)) (s := 1 + 3 * (d + 1) ^ 2 * s) fun k hk =>
    by
      have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hsq : (k + 1) ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact (h.homogeneousComponent k).mono (by nlinarith)
  rw [Finset.card_range] at hres
  exact hres.mono (le_of_eq (by ring))

/-- The `i`-th coefficient of `Polynomial.toLaurent (LaurentPolynomial.trunc q)` agrees with
`q.coeff i` for `i ≥ 0` and vanishes for `i < 0`. -/
private theorem coeff_toLaurent_trunc {K : Type u} [CommRing K] (q : K[T;T⁻¹]) (i : ℤ) :
    (Polynomial.toLaurent (LaurentPolynomial.trunc q)).coeff i =
      if 0 ≤ i then q.coeff i else 0 := by
  induction q using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, add_apply, ha, hb,
      AddMonoidAlgebra.coeff_add, add_apply]
    split_ifs <;> simp
  | C_mul_T m r =>
    classical
    rw [LaurentPolynomial.trunc_C_mul_T]
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left hm, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
        show (m.toNat : ℤ) = m by omega, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hi : 0 ≤ i
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right (by omega)]
    · rw [ite_eq_right hm, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply,
        ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hi : 0 ≤ i
      · rw [ite_eq_left hi, ite_eq_right (by omega)]
      · rw [ite_eq_right hi]

/-- A Laurent polynomial with no negative-degree terms equals `Polynomial.toLaurent` of its
polynomial truncation. -/
private theorem toLaurent_trunc_eq_self {K : Type u} [CommRing K] {q : K[T;T⁻¹]}
    (hq : ∀ i : ℤ, i < 0 → q.coeff i = 0) :
    Polynomial.toLaurent (LaurentPolynomial.trunc q) = q := by
  refine LaurentPolynomial.ext fun i => ?_
  rw [coeff_toLaurent_trunc]
  by_cases hi : 0 ≤ i
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, hq i (lt_of_not_ge hi)]

/-- The constant term of `LaurentPolynomial.trunc q` is `q.coeff 0`. -/
private theorem eval_zero_trunc {K : Type u} [CommRing K] (q : K[T;T⁻¹]) :
    (LaurentPolynomial.trunc q).eval 0 = q.coeff 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  induction q using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, Polynomial.coeff_add, ha, hb, AddMonoidAlgebra.coeff_add, add_apply]
  | C_mul_T m r =>
    classical
    rw [LaurentPolynomial.trunc_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left hm]
      by_cases h0 : m = 0
      · subst h0
        simp
      · have hne : m.toNat ≠ 0 := by omega
        simp [Ne.symm h0, hne]
    · rw [ite_eq_right hm, Polynomial.coeff_zero, ite_eq_right (by omega)]

/-- Evaluating a univariate polynomial obtained via `MvPolynomial.aeval p D` at `t` evaluates `D`
at the pointwise evaluations `fun α => (p α).eval t`. -/
private theorem eval_aeval_polynomial {K : Type u} [CommRing K] {σ : Type*}
    (p : σ → Polynomial K) (D : MvPolynomial σ K) (t : K) :
    (MvPolynomial.aeval p D).eval t = MvPolynomial.eval (fun α => (p α).eval t) D := by
  change (Polynomial.aeval t : Polynomial K →ₐ[K] K) (MvPolynomial.aeval p D) = _
  rw [← AlgHom.comp_apply]
  have hcomp : (Polynomial.aeval t : Polynomial K →ₐ[K] K).comp (MvPolynomial.aeval p) =
      MvPolynomial.aeval (fun α => (p α).eval t) := by
    ext α
    simp
  rw [hcomp]
  rfl

/-- Core Laurent-polynomial specialization step for border transfer over an infinite field: if
`Q : MvPolynomial (Fin n) K[T;T⁻¹]` has no negative powers of `T` on degree-`≤ d` monomials,
agrees with `P` at `T = 0` on those monomials, and `D` vanishes on `coeffVec` of every nonzero
specialization `t ∈ Kˣ`, then `D` vanishes on `coeffVec P`. -/
private theorem eval_coeffVec_eq_zero_of_laurent_specializations
    {K : Type u} [Field K] [Infinite K] {n d : ℕ}
    {D : MvPolynomial (MonomialIndex n d) K}
    {P : MvPolynomial (Fin n) K} {Q : MvPolynomial (Fin n) K[T;T⁻¹]}
    (happrox : ∀ α : MonomialIndex n d, ∀ i : ℤ, i ≤ 0 →
      (Q.coeff α.val).coeff i = if i = 0 then P.coeff α.val else 0)
    (hspec : ∀ u : Kˣ,
      MvPolynomial.eval
        (coeffVec (d := d) (MvPolynomial.map (LaurentPolynomial.eval₂ (RingHom.id K) u) Q))
        D = 0) :
    MvPolynomial.eval (coeffVec (d := d) P) D = 0 := by
  let p : MonomialIndex n d → Polynomial K := fun α => LaurentPolynomial.trunc (Q.coeff α.val)
  let G : Polynomial K := MvPolynomial.aeval p D
  have hp_toLaurent (α : MonomialIndex n d) : Polynomial.toLaurent (p α) = Q.coeff α.val :=
    toLaurent_trunc_eq_self fun i hi => by
      simpa only [ne_of_lt hi, ite_false] using happrox α i (le_of_lt hi)
  have hG_eval (t : K) (ht : t ≠ 0) : G.eval t = 0 := by
    let u : Kˣ := Units.mk0 t ht
    rw [eval_aeval_polynomial]
    have hpt : (fun α : MonomialIndex n d => (p α).eval t) =
        coeffVec (d := d) (MvPolynomial.map (LaurentPolynomial.eval₂ (RingHom.id K) u) Q) := by
      funext α
      simp only [coeffVec, coeff_map]
      rw [← hp_toLaurent α, LaurentPolynomial.eval₂_toLaurent]
      rfl
    rw [hpt]
    exact hspec u
  have hG_zero : G = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot G
      (((Set.infinite_univ (α := K)).sdiff (Set.finite_singleton (0 : K))).mono
        fun t (ht : t ∈ Set.univ \ {0}) => hG_eval t (Set.mem_singleton_iff.not.1 ht.2))
  have hp0 : (fun α : MonomialIndex n d => (p α).eval 0) = coeffVec (d := d) P := by
    funext α
    simp only [p, eval_zero_trunc, coeffVec]
    simpa only [ite_true] using happrox α 0 le_rfl
  rw [← hp0, ← eval_aeval_polynomial, show MvPolynomial.aeval p D = G from rfl, hG_zero,
    Polynomial.eval_zero]

/-- **Unconditional border-closure transfer (fixed size `s`, unrestricted degree)**: over any
infinite field `K`, if `D` vanishes on `coeffVec f` for every polynomial `f` computed within `s`
nodes, then `D` vanishes on `coeffVec P` for every polynomial `P` approximated within `s` nodes
([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]). -/
theorem eval_coeffVec_eq_zero_of_approximatedWithin {K : Type u} [Field K] [Infinite K]
    {n d s : ℕ} {D : MvPolynomial (MonomialIndex n d) K} {P : MvPolynomial (Fin n) K}
    (hD : ∀ f : MvPolynomial (Fin n) K, ComputedWithin f s →
      MvPolynomial.eval (coeffVec (d := d) f) D = 0)
    (hP : ApproximatedWithin P s) :
    MvPolynomial.eval (coeffVec (d := d) P) D = 0 := by
  obtain ⟨Q, hQcw, hQapprox⟩ := hP.exists_laurentPolynomial
  refine eval_coeffVec_eq_zero_of_laurent_specializations (Q := Q) (fun α i hi => ?_) fun u => ?_
  · have h := hQapprox α.val i hi
    rwa [coeff_map, RingTheory.LaurentSeries.coeff_ofLaurentPolynomial] at h
  · exact hD _ (hQcw.map (LaurentPolynomial.eval₂ (RingHom.id K) u))

/-- **Unconditional border-closure transfer (degree-`≤ d` exact circuits via Strassen
homogenization)**: over any infinite field `K`, if `D` vanishes on `coeffVec f` for every
degree-`≤ d` polynomial `f` computed within `(d + 1) * (3 * (d + 1) ^ 2 * s + 2) + 1` nodes, then
`D` vanishes on `coeffVec P` for every polynomial `P` approximated within `s` nodes. -/
theorem eval_coeffVec_eq_zero_of_approximatedWithin_of_totalDegree_le
    {K : Type u} [Field K] [Infinite K]
    {n d s : ℕ} {D : MvPolynomial (MonomialIndex n d) K} {P : MvPolynomial (Fin n) K}
    (hD : ∀ f : MvPolynomial (Fin n) K, f.totalDegree ≤ d →
      ComputedWithin f ((d + 1) * (3 * (d + 1) ^ 2 * s + 2) + 1) →
      MvPolynomial.eval (coeffVec (d := d) f) D = 0)
    (hP : ApproximatedWithin P s) :
    MvPolynomial.eval (coeffVec (d := d) P) D = 0 := by
  obtain ⟨Q, hQcw, hQapprox⟩ := hP.exists_laurentPolynomial
  let Qt := MvPolynomial.truncateTotalDegree d Q
  have hQt_cw : ComputedWithin Qt ((d + 1) * (3 * (d + 1) ^ 2 * s + 2) + 1) :=
    ComputedWithin.truncateTotalDegree hQcw d
  have hQt_deg : Qt.totalDegree ≤ d := MvPolynomial.totalDegree_truncateTotalDegree_le d Q
  refine eval_coeffVec_eq_zero_of_laurent_specializations (Q := Qt) (fun α i hi => ?_) fun u => ?_
  · have h := hQapprox α.val i hi
    rw [coeff_map, RingTheory.LaurentSeries.coeff_ofLaurentPolynomial] at h
    have hα : α.val.degree ≤ d := α.property
    simpa only [Qt, MvPolynomial.coeff_truncateTotalDegree, hα, ite_true] using h
  · exact hD _ (by total_degree)
      (hQt_cw.map (LaurentPolynomial.eval₂ (RingHom.id K) u))

/-- **Unconditional border-closure equivalence for `VP` and `VPBar`**
([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]): over any infinite field `K` and any
polynomially bounded schedule `(v, d)`, a distinguisher family is algebraically useful against
`VPBar K` if and only if it is algebraically useful against `VP K`. -/
theorem isAlgebraicUsefulFamily_VPBar_iff_VP {K : Type u} [Field K] [Infinite K]
    {v d : ℕ → ℕ} (hv : PolynomiallyBounded v) (hd : PolynomiallyBounded d)
    {D : ∀ n, MvPolynomial (MonomialIndex (v n) (d n)) K} :
    IsAlgebraicUsefulFamily (VPBar K) D ↔ IsAlgebraicUsefulFamily (VP K) D := by
  refine ⟨fun h => h.anti VP_subset_VPBar, fun hD => ⟨hD.1, fun f hf hfdeg => ?_⟩⟩
  obtain ⟨-, b, hb, happrox⟩ := hf
  have hs : PolynomiallyBounded (fun n => (d n + 1) * (3 * (d n + 1) ^ 2 * b n + 2) + 1) := by
    fun_prop
  filter_upwards [hD.eventually_eval_eq_zero_of_VP hv hd hs] with n hn
  exact eval_coeffVec_eq_zero_of_approximatedWithin_of_totalDegree_le hn (happrox n)

end BorderTransfer

/-! ### Unconditional degree barrier for algebraic natural proofs -/

section DegreeBarrier

/-- A single monomial `monomial α a` is computed within `2 * deg(α) + 3` nodes. -/
private theorem computedWithin_monomial {K : Type u} [CommSemiring K] {σ : Type*}
    (α : σ →₀ ℕ) (a : K) :
    ComputedWithin (MvPolynomial.monomial α a) (2 * α.sum (fun _ e => e) + 3) := by
  have h1 : ∀ (k : ℕ) (β : σ →₀ ℕ), β.sum (fun _ e => e) = k →
      ComputedWithin (MvPolynomial.monomial β (1 : K)) (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := by
        ext i
        by_contra hne
        have hi : i ∈ β.support := Finsupp.mem_support_iff.2 hne
        have hpos : 0 < β.sum (fun _ e => e) :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero hne)
            (Finset.single_le_sum (f := fun j => β j) (fun _ _ => Nat.zero_le _) hi)
        omega
      subst hβ0
      simpa using computedWithin_C (σ := σ) (1 : K)
    | succ k ih =>
      intro β hβ
      classical
      have hne : β ≠ 0 := fun h0 => by simp [h0] at hβ
      obtain ⟨i, hi⟩ : β.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
      have hβi : 1 ≤ β i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
      let β' : σ →₀ ℕ := β - Finsupp.single i 1
      have hadd : Finsupp.single i 1 + β' = β := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [β', add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
          omega
        · simp [β', Ne.symm hj]
      have hsum : β'.sum (fun _ e => e) = k := by
        have h1' : (Finsupp.single i 1 + β').sum (fun _ e => e) =
            (Finsupp.single i 1).sum (fun _ e => e) + β'.sum (fun _ e => e) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [hadd, hβ, Finsupp.sum_single_index rfl] at h1'
        omega
      have hmul : MvPolynomial.monomial β (1 : K) =
          MvPolynomial.X i * MvPolynomial.monomial β' 1 := by
        rw [← hadd, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmul]
      exact ((computedWithin_X i).mul (ih β' hsum)).mono (by omega)
  have ha : MvPolynomial.monomial α a = MvPolynomial.C a * MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [ha]
  exact ((computedWithin_C a).mul (h1 _ α rfl)).mono (by omega)

/-- Every `δ`-sparse polynomial of total degree at most `d` is computed within
`δ * (2 * d + 4) + 1` nodes. -/
theorem computedWithin_of_support_card_le {K : Type u} [CommSemiring K] {σ : Type*}
    {f : MvPolynomial σ K} {d δ : ℕ} (hdeg : f.totalDegree ≤ d) (hcard : f.support.card ≤ δ) :
    ComputedWithin f (δ * (2 * d + 4) + 1) := by
  have hsum : ComputedWithin (∑ α ∈ f.support, MvPolynomial.monomial α (f.coeff α))
      (f.support.card * ((2 * d + 3) + 1) + 1) :=
    ComputedWithin.sum f.support fun α hα =>
      (computedWithin_monomial α (f.coeff α)).mono <| by
        have hαd : α.sum (fun _ e => e) ≤ d := (le_totalDegree hα).trans hdeg
        omega
  rw [← f.as_sum] at hsum
  exact hsum.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1)

/-- Restricting a polynomial `D` by setting variables outside `S` to `0` keeps all monomials
supported in `S` and kills all others. -/
private theorem aeval_ite_mem_eq_sum_filter {K : Type u} [CommSemiring K] {σ : Type*}
    [DecidableEq σ] (S : Finset σ) (D : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i : σ => if i ∈ S then (MvPolynomial.X i : MvPolynomial σ K) else 0) D =
      ∑ m ∈ D.support.filter (fun m => m.support ⊆ S), MvPolynomial.monomial m (D.coeff m) := by
  classical
  conv_lhs => rw [D.as_sum, map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  by_cases hm : m.support ⊆ S
  · rw [ite_eq_left hm]
    have hite : (m.prod fun i e =>
        (if i ∈ S then (MvPolynomial.X i : MvPolynomial σ K) else 0) ^ e) =
        m.prod fun i e => (MvPolynomial.X i : MvPolynomial σ K) ^ e :=
      Finsupp.prod_congr fun i hi => by rw [ite_eq_left (hm hi)]
    rw [hite]
    change MvPolynomial.C (D.coeff m) * m.prod (fun i e => MvPolynomial.X i ^ e) =
      MvPolynomial.monomial m (D.coeff m)
    rw [← MvPolynomial.monomial_eq]
  · rw [ite_eq_right hm]
    rw [Finset.not_subset] at hm
    obtain ⟨i, hi_supp, hi_notS⟩ := hm
    have hne : m i ≠ 0 := Finsupp.mem_support_iff.1 hi_supp
    have hzero : (m.prod fun j e =>
        (if j ∈ S then (MvPolynomial.X j : MvPolynomial σ K) else 0) ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hi_supp (by rw [ite_eq_right hi_notS, zero_pow hne])
    rw [hzero, mul_zero]

/-- Zeroing coefficients outside a finite set `S` produces a polynomial of sparsity at most
`S.card`. -/
private theorem card_support_ofCoeffVec_ite_le {K : Type u} [CommSemiring K] {n d : ℕ}
    (S : Finset (MonomialIndex n d)) (x : MonomialIndex n d → K) :
    (ofCoeffVec (fun α => if α ∈ S then x α else 0)).support.card ≤ S.card := by
  classical
  let c : MonomialIndex n d → K := fun α => if α ∈ S then x α else 0
  have hsupp : (ofCoeffVec c).support ⊆ S.image Subtype.val := by
    intro β hβ
    have hne : (ofCoeffVec c).coeff β ≠ 0 := mem_support_iff.1 hβ
    have hβd : β.sum (fun _ e => e) ≤ d :=
      (le_totalDegree hβ).trans (totalDegree_ofCoeffVec_le c)
    have hcne : c ⟨β, hβd⟩ ≠ 0 := by
      have hEq := congrFun (coeffVec_ofCoeffVec (d := d) c) ⟨β, hβd⟩
      rw [← hEq]
      exact hne
    have hmemS : (⟨β, hβd⟩ : MonomialIndex n d) ∈ S := by
      by_contra hnot
      exact hcne (by simp [c, hnot])
    exact Finset.mem_image.2 ⟨⟨β, hβd⟩, hmemS, rfl⟩
  exact (Finset.card_le_card hsupp).trans Finset.card_image_le

/-- Evaluating `D` with variables outside `S` zeroed equals evaluating the restricted polynomial
`aeval (fun α => if α ∈ S then X α else 0) D` at `x`. -/
private theorem eval_ite_eq_eval_aeval_ite {K : Type u} [CommSemiring K] {σ : Type*}
    [DecidableEq σ] (S : Finset σ) (x : σ → K) (D : MvPolynomial σ K) :
    MvPolynomial.eval (fun α => if α ∈ S then x α else 0) D =
      MvPolynomial.eval x
        (MvPolynomial.aeval (fun α => if α ∈ S then (MvPolynomial.X α : MvPolynomial σ K) else 0)
          D) := by
  change MvPolynomial.aeval _ D = (MvPolynomial.aeval x) (MvPolynomial.aeval _ D)
  rw [← AlgHom.comp_apply]
  have hcomp : (MvPolynomial.aeval x : MvPolynomial σ K →ₐ[K] K).comp
      (MvPolynomial.aeval (fun α => if α ∈ S then (MvPolynomial.X α : MvPolynomial σ K) else 0)) =
      MvPolynomial.aeval (fun α => if α ∈ S then x α else 0) := by
    ext α
    simp only [AlgHom.comp_apply, aeval_X]
    split_ifs <;> simp
  rw [hcomp]

/-- **Unconditional sparse degree barrier (finite-grid form)** ([ForbesShpilkaVolk2018]): over any
integral domain `K` and finite set `T ⊆ K` with `D.totalDegree < T.card`, no nonzero distinguisher
`D` of total degree at most `δ` can vanish on all `δ`-sparse polynomials of degree at most `d`. -/
theorem not_vanishes_on_sparse_of_totalDegree_lt_card
    {K : Type u} [CommRing K] [IsDomain K] {n d δ : ℕ}
    {D : MvPolynomial (MonomialIndex n d) K}
    (hD0 : D ≠ 0) (hDdeg : D.totalDegree ≤ δ) {T : Finset K} (hT : D.totalDegree < T.card) :
    ∃ f : MvPolynomial (Fin n) K,
      f.totalDegree ≤ d ∧ f.support.card ≤ δ ∧
        MvPolynomial.eval (coeffVec (d := d) f) D ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ : D.support.Nonempty := MvPolynomial.support_nonempty.2 hD0
  set S : Finset (MonomialIndex n d) := m.support
  have hScard : S.card ≤ δ := by
    have h1 : S.card ≤ m.sum (fun _ e => e) := by
      calc S.card = ∑ _α ∈ m.support, 1 := by simp [S]
        _ ≤ ∑ α ∈ m.support, m α :=
          Finset.sum_le_sum fun α hα => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hα)
        _ = m.sum (fun _ e => e) := rfl
    exact h1.trans ((le_totalDegree hm).trans hDdeg)
  let DS : MvPolynomial (MonomialIndex n d) K :=
    MvPolynomial.aeval (fun α => if α ∈ S then MvPolynomial.X α else 0) D
  have hDS_eq : DS =
      ∑ k ∈ D.support.filter (fun k => k.support ⊆ S), MvPolynomial.monomial k (D.coeff k) :=
    aeval_ite_mem_eq_sum_filter S D
  have hDS_coeff_m : DS.coeff m = D.coeff m := by
    rw [hDS_eq, coeff_sum, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      rw [coeff_monomial, ite_eq_right (Ne.symm hkm)]
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨hm, Finset.Subset.rfl⟩) hnot
  have hDS0 : DS ≠ 0 := fun h => by
    have h0 : DS.coeff m = (0 : MvPolynomial (MonomialIndex n d) K).coeff m :=
      congrArg (fun p => p.coeff m) h
    rw [hDS_coeff_m, AddMonoidAlgebra.coeff_zero, zero_apply] at h0
    exact mem_support_iff.1 hm h0
  have hDS_deg : DS.totalDegree ≤ D.totalDegree := by total_degree
  obtain ⟨x, -, hx⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hDS0
      (hDS_deg.trans_lt hT)
  refine ⟨ofCoeffVec (fun α => if α ∈ S then x α else 0), totalDegree_ofCoeffVec_le _,
    (card_support_ofCoeffVec_ite_le S x).trans hScard, ?_⟩
  rw [coeffVec_ofCoeffVec, eval_ite_eq_eval_aeval_ite]
  exact hx

/-- **Unconditional sparse degree barrier over infinite domains** ([ForbesShpilkaVolk2018]): over
any infinite integral domain `K`, no nonzero distinguisher `D` of total degree at most `δ` can
vanish on all `δ`-sparse polynomials of degree at most `d`. -/
theorem not_vanishes_on_sparse_of_totalDegree_le
    {K : Type u} [CommRing K] [IsDomain K] [Infinite K] {n d δ : ℕ}
    {D : MvPolynomial (MonomialIndex n d) K} (hD0 : D ≠ 0) (hDdeg : D.totalDegree ≤ δ) :
    ∃ f : MvPolynomial (Fin n) K,
      f.totalDegree ≤ d ∧ f.support.card ≤ δ ∧
        MvPolynomial.eval (coeffVec (d := d) f) D ≠ 0 := by
  obtain ⟨T, hTcard⟩ := Infinite.exists_subset_card_eq K (D.totalDegree + 1)
  exact not_vanishes_on_sparse_of_totalDegree_lt_card hD0 hDdeg (T := T) (by omega)

/-- **Unconditional circuit-size degree barrier** ([ForbesShpilkaVolk2018]): over any infinite
integral domain `K`, no distinguisher `D` of total degree at most `δ` can be algebraically useful
against degree-`≤ d` polynomials computed within `s` nodes once `δ * (2 * d + 4) + 1 ≤ s`. -/
theorem not_isAlgebraicUseful_computedWithin_of_totalDegree_le
    {K : Type u} [CommRing K] [IsDomain K] [Infinite K] {n d δ s : ℕ}
    {D : MvPolynomial (MonomialIndex n d) K}
    (hDdeg : D.totalDegree ≤ δ) (hs : δ * (2 * d + 4) + 1 ≤ s) :
    ¬ IsAlgebraicUseful {f : MvPolynomial (Fin n) K | ComputedWithin f s} D := by
  rintro ⟨hD0, hvan⟩
  obtain ⟨f, hfdeg, hfcard, hne⟩ := not_vanishes_on_sparse_of_totalDegree_le hD0 hDdeg
  exact hne (hvan f ((computedWithin_of_support_card_le hfdeg hfcard).mono hs) hfdeg)

/-- **Superpolynomial degree lower bound for algebraic natural proofs against `VP`**
([ForbesShpilkaVolk2018]): over any infinite integral domain `K` and any polynomially bounded
schedule `(v, d)`, any distinguisher family algebraically useful against `VP K` has superpolynomial
total degree in `n`. -/
theorem not_polynomiallyBounded_totalDegree_of_isAlgebraicUseful_VP
    {K : Type u} [CommRing K] [IsDomain K] [Infinite K]
    {v d : ℕ → ℕ} (hv : PolynomiallyBounded v) (hd : PolynomiallyBounded d)
    {D : ∀ n, MvPolynomial (MonomialIndex (v n) (d n)) K}
    (hD : IsAlgebraicUsefulFamily (VP K) D) :
    ¬ PolynomiallyBounded (fun n => (D n).totalDegree) := by
  intro hdeg
  have hs : PolynomiallyBounded (fun n => (D n).totalDegree * (2 * d n + 4) + 1) := by
    fun_prop
  have hvan := hD.eventually_eval_eq_zero_of_VP hv hd hs
  obtain ⟨n, hDn0, hvann⟩ := (hD.1.and_eventually hvan).exists
  exact not_isAlgebraicUseful_computedWithin_of_totalDegree_le (le_refl (D n).totalDegree) le_rfl
    ⟨hDn0, fun f hfcw hfdeg => hvann f hfdeg hfcw⟩

end DegreeBarrier

/-! ### Schwartz–Zippel largeness over finite integral domains -/

section FiniteFieldLargeness

/-- **Schwartz–Zippel largeness (counting form)**: over any finite integral domain `K`, a nonzero
distinguisher `D` in `N = Fintype.card (MonomialIndex n d)` variables is nonzero on at least
`(|K| - D.totalDegree) * |K| ^ (N - 1)` coefficient vectors. -/
theorem card_filter_eval_ne_zero_ge_of_ne_zero
    {K : Type u} [CommRing K] [IsDomain K] [Fintype K] [DecidableEq K] {n d : ℕ}
    {D : MvPolynomial (MonomialIndex n d) K} (hD : D ≠ 0) :
    (Fintype.card K - D.totalDegree) *
        Fintype.card K ^ (Fintype.card (MonomialIndex n d) - 1) ≤
      (Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D ≠ 0).card := by
  set N := Fintype.card (MonomialIndex n d)
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hN_pos : 0 < N := Fintype.card_pos
  have hsz := MvPolynomial.schwartz_zippel_totalDegree_fintype hD (Finset.univ : Finset K)
  rw [Fintype.piFinset_univ, Finset.card_univ] at hsz
  have hsz_nat :
      (Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D = 0).card * q ≤
        D.totalDegree * q ^ N := by
    have hq_pos_nn : (0 : ℚ≥0) < q := by exact_mod_cast hq_pos
    rw [div_le_div_iff₀ (pow_pos hq_pos_nn N) hq_pos_nn] at hsz
    exact_mod_cast hsz
  have hpart :
      (Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D = 0).card +
        (Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D ≠ 0).card =
        q ^ N := by
    simpa only [Finset.card_univ, Fintype.card_fun] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (MonomialIndex n d → K)))
        (p := fun c => MvPolynomial.eval c D = 0)
  have hpow : q ^ N = q * q ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
  have hmul : (q - D.totalDegree) * q ^ N ≤
      (Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D ≠ 0).card * q := by
    by_cases hle : D.totalDegree ≤ q
    · zify [hle] at hsz_nat hpart ⊢
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), zero_mul]
      exact Nat.zero_le _
  rw [hpow, show (q - D.totalDegree) * (q * q ^ (N - 1)) =
    ((q - D.totalDegree) * q ^ (N - 1)) * q by ring] at hmul
  exact Nat.le_of_mul_le_mul_right hmul hq_pos

/-- **Schwartz–Zippel largeness (density form)**: over any finite integral domain `K`, the fraction
of coefficient vectors where a nonzero distinguisher `D` does not vanish is at least
`1 - D.totalDegree / |K|`, linking algebraic non-vanishing to Razborov–Rudich largeness
([RazborovRudich1997]; [ForbesShpilkaVolk2018]). -/
theorem one_sub_totalDegree_div_card_le_density_eval_ne_zero
    {K : Type u} [CommRing K] [IsDomain K] [Fintype K] [DecidableEq K] {n d : ℕ}
    {D : MvPolynomial (MonomialIndex n d) K} (hD : D ≠ 0) :
    1 - (D.totalDegree : ℚ) / Fintype.card K ≤
      ((Finset.univ.filter fun c : MonomialIndex n d → K =>
          MvPolynomial.eval c D ≠ 0).card : ℚ) /
        Fintype.card K ^ Fintype.card (MonomialIndex n d) := by
  set N := Fintype.card (MonomialIndex n d)
  set q := Fintype.card K
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (Fintype.card_pos (α := K))
  have hN_pos : 0 < N := Fintype.card_pos
  have hcnt := card_filter_eval_ne_zero_ge_of_ne_zero hD
  by_cases hle : D.totalDegree ≤ q
  · have hqN_pos : (0 : ℚ) < (q : ℚ) ^ N := pow_pos hq_pos N
    rw [le_div_iff₀ hqN_pos]
    have hpow : (q : ℚ) ^ N = (q : ℚ) * (q : ℚ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
    have hcast : ((q - D.totalDegree : ℕ) : ℚ) = (q : ℚ) - (D.totalDegree : ℚ) :=
      Nat.cast_sub hle
    have h1 : (1 - (D.totalDegree : ℚ) / q) * (q : ℚ) ^ N =
        ((q : ℚ) - (D.totalDegree : ℚ)) * (q : ℚ) ^ (N - 1) := by
      rw [hpow]
      field_simp [hq_pos.ne']
    rw [h1, ← hcast]
    exact_mod_cast hcnt
  · have hge : (1 : ℚ) ≤ (D.totalDegree : ℚ) / q :=
      (one_le_div hq_pos).2 (by exact_mod_cast (le_of_not_ge hle))
    exact (sub_nonpos.2 hge).trans (by positivity)

end FiniteFieldLargeness

/-! ### Universal rank-method reduction to `VP`-constructive algebraic natural proofs -/

section RankMethod

variable {K : Type u} [CommRing K] {n d a b r : ℕ}

/-- The linear form in `MonomialIndex n d` variables representing the `(i, j)` entry of `L f`
for a `K`-linear map `L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K`. -/
noncomputable def linearMatrixEntryPoly
    (L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K)
    (i : Fin a) (j : Fin b) : MvPolynomial (MonomialIndex n d) K :=
  ∑ α : MonomialIndex n d,
    MvPolynomial.C ((L (MvPolynomial.monomial α.val 1)) i j) * MvPolynomial.X α

/-- Evaluating `linearMatrixEntryPoly L i j` at `coeffVec f` gives `(L f) i j` whenever
`f.totalDegree ≤ d`. -/
theorem eval_coeffVec_linearMatrixEntryPoly
    (L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K)
    (i : Fin a) (j : Fin b) {f : MvPolynomial (Fin n) K} (hf : f.totalDegree ≤ d) :
    MvPolynomial.eval (coeffVec (d := d) f) (linearMatrixEntryPoly (d := d) L i j) =
      (L f) i j := by
  have hf_sum : f = ∑ α : MonomialIndex n d,
      f.coeff α.val • MvPolynomial.monomial α.val (1 : K) := by
    calc f = ofCoeffVec (coeffVec (d := d) f) := (ofCoeffVec_coeffVec hf).symm
      _ = ∑ α : MonomialIndex n d, f.coeff α.val • MvPolynomial.monomial α.val (1 : K) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [smul_monomial, smul_eq_mul, mul_one]
        rfl
  conv_rhs => rw [hf_sum, map_sum, Matrix.sum_apply]
  rw [linearMatrixEntryPoly, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, eval_C, eval_X, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Every entry linear form `linearMatrixEntryPoly L i j` has total degree at most `1`. -/
theorem totalDegree_linearMatrixEntryPoly_le
    (L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K)
    (i : Fin a) (j : Fin b) :
    (linearMatrixEntryPoly (d := d) L i j).totalDegree ≤ 1 := by
  rw [linearMatrixEntryPoly]
  total_degree

/-- The `r × r` minor distinguisher polynomial of a linear matrix map `L` on rows `I` and columns
`J`, in the degree-`≤ d` coefficient variables `MonomialIndex n d` ([GrochowKumarSaksSaraf2017];
[ForbesShpilkaVolk2018]; [Grochow2015]). -/
noncomputable def minorPoly
    (L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K)
    (I : Fin r → Fin a) (J : Fin r → Fin b) : MvPolynomial (MonomialIndex n d) K :=
  (Matrix.of fun u v : Fin r => linearMatrixEntryPoly (d := d) L (I u) (J v)).det

/-- Evaluating `minorPoly L I J` at `coeffVec f` gives the `r × r` minor `((L f).submatrix I J).det`
whenever `f.totalDegree ≤ d`. -/
theorem eval_coeffVec_minorPoly
    (L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K)
    (I : Fin r → Fin a) (J : Fin r → Fin b) {f : MvPolynomial (Fin n) K} (hf : f.totalDegree ≤ d) :
    MvPolynomial.eval (coeffVec (d := d) f) (minorPoly (d := d) L I J) =
      ((L f).submatrix I J).det := by
  rw [minorPoly, RingHom.map_det]
  congr 1
  ext u v
  exact eval_coeffVec_linearMatrixEntryPoly L (I u) (J v) hf

/-- Every `r × r` minor distinguisher has total degree at most `r`. -/
theorem totalDegree_minorPoly_le
    (L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K)
    (I : Fin r → Fin a) (J : Fin r → Fin b) :
    (minorPoly (d := d) L I J).totalDegree ≤ r := by
  total_degree [minorPoly, Matrix.det_apply, Matrix.of_apply, totalDegree_linearMatrixEntryPoly_le]

/-- **Polynomial-size arithmetic circuits for rank-method minors** ([Bird2011];
[GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]): over every commutative ring `K`, every
`r × r` minor polynomial of any linear matrix map `L` is computed within
`3 * r ^ 4 + 3 * r ^ 2 * N + N + 5` nodes, where `N = Fintype.card (MonomialIndex n d)`. -/
theorem computedWithin_minorPoly
    (L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K)
    (I : Fin r → Fin a) (J : Fin r → Fin b) :
    ComputedWithin (minorPoly (d := d) L I J)
      (3 * r ^ 4 + 3 * r ^ 2 * Fintype.card (MonomialIndex n d) +
        Fintype.card (MonomialIndex n d) + 5) :=
  computedWithin_det_linearForms fun u v (α : MonomialIndex n d) =>
    (L (MvPolynomial.monomial α.val 1)) (I u) (J v)

/-- Over any field `F`, a finite matrix `A` has rank at least `r` if and only if some `r × r`
submatrix has nonzero determinant. Reuses `rank_map_evalTest_le_iff_forall_minor_eq_zero` from
`SeparatingModule.lean`. -/
private theorem le_rank_iff_exists_submatrix_det_ne_zero {F : Type u} [Field F]
    {a b : ℕ} (A : Matrix (Fin a) (Fin b) F) (r : ℕ) :
    r ≤ A.rank ↔ ∃ (I : Fin r → Fin a) (J : Fin r → Fin b), (A.submatrix I J).det ≠ 0 := by
  cases r with
  | zero =>
    simp only [Nat.zero_le, true_iff]
    exact ⟨Fin.elim0, Fin.elim0, by simp⟩
  | succ k =>
    let M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin 0 →₀ ℕ) F) := A.map MvPolynomial.C
    have hM : M.map (fun T => evalTest T (0 : MvPolynomial (Fin 0) F)) = A := by
      ext i j
      simp [M, evalTest]
    have hmin (I : Fin (k + 1) → Fin a) (J : Fin (k + 1) → Fin b) :
        evalTest (matrixMinorTestPoly M I J) (0 : MvPolynomial (Fin 0) F) =
          (A.submatrix I J).det := by
      rw [← evalTestAlg_self, evalTestAlg_matrixMinorTestPoly]
      simp only [evalTestAlg_self, hM]
    have hiff := rank_map_evalTest_le_iff_forall_minor_eq_zero M (0 : MvPolynomial (Fin 0) F) k
    rw [hM] at hiff
    simp only [hmin] at hiff
    rw [show k + 1 ≤ A.rank ↔ ¬ A.rank ≤ k by omega, hiff]
    push Not
    rfl

private theorem le_pow_four (m : ℕ) : m ≤ m ^ 4 := by
  cases m with
  | zero => simp
  | succ k =>
    calc k + 1 = (k + 1) ^ 1 := (pow_one _).symm
      _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)

/-- **Universal rank-method reduction** ([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018];
[Grochow2015]): over any field `K`, if a linear matrix map `L` has rank `< r` on every degree-`≤ d`
polynomial in `𝒞` and rank `≥ r` on some degree-`≤ d` witness `g`, then some `r × r` minor
`minorPoly L I J` is an explicit low-degree, polynomial-size algebraic natural proof useful against
`𝒞`. -/
theorem exists_isAlgebraicNatural_of_rank_separation {K : Type u} [Field K] {n d a b r : ℕ}
    (L : MvPolynomial (Fin n) K →ₗ[K] Matrix (Fin a) (Fin b) K)
    {𝒞 : Set (MvPolynomial (Fin n) K)}
    (h𝒞 : ∀ f ∈ 𝒞, f.totalDegree ≤ d → (L f).rank < r)
    (hg : ∃ g : MvPolynomial (Fin n) K, g.totalDegree ≤ d ∧ r ≤ (L g).rank) :
    ∃ (I : Fin r → Fin a) (J : Fin r → Fin b),
      IsAlgebraicNatural
        (boundedDistinguishers K n d
          (3 * r ^ 4 + 3 * r ^ 2 * Fintype.card (MonomialIndex n d) +
            Fintype.card (MonomialIndex n d) + 5))
        𝒞
        (minorPoly (d := d) L I J) := by
  obtain ⟨g, hgdeg, hgrank⟩ := hg
  obtain ⟨I, J, hdet⟩ := (le_rank_iff_exists_submatrix_det_ne_zero (L g) r).1 hgrank
  refine ⟨I, J, ⟨computedWithin_minorPoly L I J, ?_⟩, ?_, fun f hf𝒞 hfdeg => ?_⟩
  · total_degree [totalDegree_minorPoly_le, le_pow_four r]
  · intro hzero
    have hev := eval_coeffVec_minorPoly (d := d) L I J hgdeg
    rw [hzero, map_zero] at hev
    exact hdet hev.symm
  · rw [eval_coeffVec_minorPoly (d := d) L I J hfdeg]
    by_contra hne
    have hge : r ≤ (L f).rank :=
      (le_rank_iff_exists_submatrix_det_ne_zero (L f) r).2 ⟨I, J, hne⟩
    exact (h𝒞 f hf𝒞 hfdeg).not_ge hge

/-- **Asymptotic `VP`-constructivity of rank-method minors**: any family of `r n × r n` minor
distinguishers whose rank threshold `r n` is polynomially bounded in the number of coefficient
variables `Fintype.card (MonomialIndex (v n) (d n))` is `VP`-constructive. -/
theorem isVPConstructive_minorPoly {K : Type u} [CommRing K] {v d a b r : ℕ → ℕ}
    (L : ∀ n, MvPolynomial (Fin (v n)) K →ₗ[K] Matrix (Fin (a n)) (Fin (b n)) K)
    (I : ∀ n, Fin (r n) → Fin (a n)) (J : ∀ n, Fin (r n) → Fin (b n))
    (hr : ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
      ∀ n, r n ≤ q (Fintype.card (MonomialIndex (v n) (d n)))) :
    IsVPConstructive (fun n => minorPoly (d := d n) (L n) (I n) (J n)) := by
  obtain ⟨q, hq, hrq⟩ := hr
  refine ⟨fun N => 3 * (q N) ^ 4 + 3 * (q N) ^ 2 * N + N + 5, by fun_prop, fun n => ?_⟩
  set N := Fintype.card (MonomialIndex (v n) (d n))
  have hle : r n ≤ q N := hrq n
  have hbound :
      3 * r n ^ 4 + 3 * r n ^ 2 * N + N + 5 ≤ 3 * (q N) ^ 4 + 3 * (q N) ^ 2 * N + N + 5 := by
    have h4 : r n ^ 4 ≤ (q N) ^ 4 := Nat.pow_le_pow_left hle 4
    have h2 : r n ^ 2 ≤ (q N) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  refine ⟨(computedWithin_minorPoly (L n) (I n) (J n)).mono hbound,
    (totalDegree_minorPoly_le (L n) (I n) (J n)).trans ?_⟩
  have hq4 := le_pow_four (q N)
  dsimp only
  omega

end RankMethod

end Cslib.Circuits.Arithmetic
