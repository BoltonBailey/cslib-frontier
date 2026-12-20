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
  classical
  funext α
  simp [coeffVec, ofCoeffVec, coeff_monomial, ← Subtype.ext_iff]

/-- Reconstructing from `coeffVec f` recovers `f` whenever `f.totalDegree ≤ d`. -/
theorem ofCoeffVec_coeffVec {f : MvPolynomial (Fin n) K} (hf : f.totalDegree ≤ d) :
    ofCoeffVec (coeffVec (d := d) f) = f := by
  classical
  ext β
  simp only [ofCoeffVec, coeffVec, coeff_sum, coeff_monomial]
  by_cases hβ : β.sum (fun _ e => e) ≤ d
  · rw [Finset.sum_eq_single_of_mem ⟨β, hβ⟩ (Finset.mem_univ _)
      fun _ _ h => ite_eq_right fun heq => h (Subtype.ext heq.symm), ite_eq_left rfl]
  · rw [coeff_eq_zero_of_totalDegree_lt (hf.trans_lt (lt_of_not_ge hβ))]
    exact Finset.sum_eq_zero fun α _ => ite_eq_right fun (h : β = α.val) => hβ (h ▸ α.property)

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
  simp only [IsAlgebraicNatural, IsAlgebraicUseful, Set.mem_image, Set.mem_ofPred_eq,
    exists_exists_and_eq_and]
  push Not
  simp only [and_imp]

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
  have hg_mem : (⟨v, g⟩ : PolynomialFamily K) ∈ VP K :=
    mem_VP_iff.2 ⟨⟨hv, hd.mono_of_le hg_deg⟩, fun n => s n + 1,
      hs.add (PolynomiallyBounded.const 1), fun n => by
        dsimp only [g]
        split_ifs with h
        · exact h.choose_spec.2.1.mono (Nat.le_succ _)
        · simpa only [map_zero] using (computedWithin_C (0 : K)).mono (Nat.le_add_left 1 (s n))⟩
  filter_upwards [hD.2 g hg_mem hg_deg] with n hn f hfdeg hfcw
  by_contra hne
  have hex : ∃ f : MvPolynomial (Fin (v n)) K,
      f.totalDegree ≤ d n ∧ ComputedWithin f (s n) ∧
        MvPolynomial.eval (coeffVec (d := d n) f) (D n) ≠ 0 := ⟨f, hfdeg, hfcw, hne⟩
  exact hex.choose_spec.2.2 (by simpa only [g, dite_eq_left hex] using hn)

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
  obtain ⟨n, hDn0, hHn, hvann⟩ :=
    (huse.1.and_eventually (hH.and (huse.eventually_eval_eq_zero_of_VP hv hd hs))).exists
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
  obtain ⟨s, H, -, hH⟩ := hHS (fun _ => 2 * q + 5) (PolynomiallyBounded.const _)
  obtain ⟨n, hHn⟩ := hH.exists
  let α₀ : MonomialIndex (v n) (d n) := ⟨0, by simp⟩
  let D₀ : MvPolynomial (MonomialIndex (v n) (d n)) K :=
    MvPolynomial.X α₀ ^ q - MvPolynomial.X α₀
  have hD₀_ne : D₀ ≠ 0 := fun h0 => by
    have hcoeff := congrArg (fun p : MvPolynomial _ K => p.coeff (Finsupp.single α₀ q)) h0
    simp [D₀, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff, show q ≠ 1 from (Fintype.one_lt_card (α := K)).ne'] at hcoeff
  have hD₀_cw : ComputedWithin D₀ (2 * q + 5) := by
    rw [show D₀ = MvPolynomial.X α₀ ^ q + -(MvPolynomial.X α₀) from sub_eq_add_neg _ _]
    refine (ComputedWithin.add (s := 2 * q + 1) (t := 3) ?_ ?_).mono (by omega)
    · simpa [Finset.prod_const, Finset.card_range, mul_comm] using
        ComputedWithin.prod (Finset.range q) (fun _ _ => computedWithin_X (K := K) α₀)
    · simpa using (computedWithin_C (-1 : K)).mul (computedWithin_X α₀)
  obtain ⟨a, -, ha⟩ := hHn.2 D₀ ⟨hD₀_cw, by total_degree⟩ hD₀_ne
  exact ha (by simp [D₀, q, FiniteField.pow_card])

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
  rw [show MvPolynomial.truncateTotalDegree d P =
      ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k P by
    ext μ; simp [MvPolynomial.coeff_truncateTotalDegree, coeff_homogeneousComponent]]
  refine (ComputedWithin.sum (Finset.range (d + 1)) (s := 1 + 3 * (d + 1) ^ 2 * s) fun k hk =>
    (h.homogeneousComponent k).mono ?_).mono (by rw [Finset.card_range]; exact le_of_eq (by ring))
  have hsq : (k + 1) ^ 2 ≤ (d + 1) ^ 2 := by
    rw [Finset.mem_range] at hk
    exact Nat.pow_le_pow_left (by omega) 2
  nlinarith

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
  have heval (t : K) : G.eval t = MvPolynomial.eval (fun α => (p α).eval t) D :=
    AlgHom.congr_fun
      (φ₁ := (Polynomial.aeval t : Polynomial K →ₐ[K] K).comp (MvPolynomial.aeval p))
      (φ₂ := MvPolynomial.aeval (fun α => (p α).eval t))
      (MvPolynomial.algHom_ext fun _ => by simp) D
  have hp_toLaurent (α : MonomialIndex n d) : Polynomial.toLaurent (p α) = Q.coeff α.val := by
    refine LaurentPolynomial.ext fun i => ?_
    rw [LaurentPolynomial.coeff_toLaurent]
    by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ i
    · rw [Finsupp.mapDomain_of_notMem_range]
      · simpa [show i ≠ 0 by omega] using (happrox α i (by omega)).symm
      · exact fun ⟨m, hm⟩ => hi (hm ▸ Nat.cast_nonneg m)
  have hG_zero : G = 0 := Polynomial.eq_zero_of_infinite_isRoot G <|
    ((Set.infinite_univ (α := K)).sdiff (Set.finite_singleton (0 : K))).mono fun t ht => by
      change G.eval t = 0
      rw [heval]
      convert hspec (Units.mk0 t (Set.mem_singleton_iff.not.1 ht.2)) using 3
      funext α
      simp only [coeffVec, coeff_map, ← hp_toLaurent α, LaurentPolynomial.eval₂_toLaurent]
      rfl
  have hp0 : (fun α : MonomialIndex n d => (p α).eval 0) = coeffVec (d := d) P :=
    funext fun α => by
      have h0 := congrArg (fun f : K[T;T⁻¹] => f.coeff 0) (hp_toLaurent α)
      rw [LaurentPolynomial.coeff_toLaurent, show (0 : ℤ) = Nat.castEmbedding 0 from rfl,
        Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective] at h0
      rw [← Polynomial.coeff_zero_eq_eval_zero,
        show (p α).coeff 0 = (Q.coeff α.val).coeff 0 from h0]
      simpa only [coeffVec, ite_true] using happrox α 0 le_rfl
  rw [← hp0, ← heval 0, hG_zero, Polynomial.eval_zero]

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
  refine eval_coeffVec_eq_zero_of_laurent_specializations (Q := Q) (fun α i hi => ?_)
    fun u => hD _ (hQcw.map (LaurentPolynomial.eval₂ (RingHom.id K) u))
  simpa only [coeff_map, RingTheory.LaurentSeries.coeff_ofLaurentPolynomial] using
    hQapprox α.val i hi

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
  have hQt_deg : Qt.totalDegree ≤ d := MvPolynomial.totalDegree_truncateTotalDegree_le d Q
  refine eval_coeffVec_eq_zero_of_laurent_specializations (Q := Qt) (fun α i hi => ?_) fun u =>
    hD _ (by total_degree) ((hQcw.truncateTotalDegree d).map _)
  simpa only [Qt, MvPolynomial.coeff_truncateTotalDegree, show α.val.degree ≤ d from α.property,
    ite_true, coeff_map, RingTheory.LaurentSeries.coeff_ofLaurentPolynomial] using
    hQapprox α.val i hi

/-- **Unconditional border-closure equivalence for `VP` and `VPBar`**
([GrochowKumarSaksSaraf2017]; [ForbesShpilkaVolk2018]): over any infinite field `K` and any
polynomially bounded schedule `(v, d)`, a distinguisher family is algebraically useful against
`VPBar K` if and only if it is algebraically useful against `VP K`. -/
theorem isAlgebraicUsefulFamily_VPBar_iff_VP {K : Type u} [Field K] [Infinite K]
    {v d : ℕ → ℕ} (hv : PolynomiallyBounded v) (hd : PolynomiallyBounded d)
    {D : ∀ n, MvPolynomial (MonomialIndex (v n) (d n)) K} :
    IsAlgebraicUsefulFamily (VPBar K) D ↔ IsAlgebraicUsefulFamily (VP K) D := by
  refine ⟨fun h => h.anti VP_subset_VPBar, fun hD => ⟨hD.1, fun f hf _ => ?_⟩⟩
  obtain ⟨-, b, hb, happrox⟩ := hf
  filter_upwards [hD.eventually_eval_eq_zero_of_VP hv hd (by fun_prop :
    PolynomiallyBounded fun n => (d n + 1) * (3 * (d n + 1) ^ 2 * b n + 2) + 1)] with n hn
  exact eval_coeffVec_eq_zero_of_approximatedWithin_of_totalDegree_le hn (happrox n)

end BorderTransfer

/-! ### Unconditional degree barrier for algebraic natural proofs -/

section DegreeBarrier

/-- Every `δ`-sparse polynomial of total degree at most `d` is computed within
`δ * (2 * d + 4) + 1` nodes. -/
theorem computedWithin_of_support_card_le {K : Type u} [CommSemiring K] {σ : Type*}
    {f : MvPolynomial σ K} {d δ : ℕ} (hdeg : f.totalDegree ≤ d) (hcard : f.support.card ≤ δ) :
    ComputedWithin f (δ * (2 * d + 4) + 1) := by
  rw [f.as_sum]
  refine (ComputedWithin.sum f.support (s := 2 * d + 3) fun α hα => ?_).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1)
  have h1 : MvPolynomial.monomial α (1 : K) =
      ∏ p ∈ α.support.sigma (fun i => Finset.range (α i)), MvPolynomial.X p.1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finset.prod_sigma]
    simp [Finset.prod_const]
  rw [← mul_one (f.coeff α), ← MvPolynomial.C_mul_monomial, h1]
  refine ((computedWithin_C (f.coeff α)).mul
    (ComputedWithin.prod _ fun p _ => computedWithin_X p.1)).mono ?_
  have hαd : α.sum (fun _ e => e) ≤ d := (le_totalDegree hα).trans hdeg
  simp only [Finset.card_sigma, Finset.card_range, Finsupp.sum] at hαd ⊢
  omega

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
  have hScard : S.card ≤ δ :=
    ((Finset.card_eq_sum_ones m.support).trans_le <| Finset.sum_le_sum fun α hα =>
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hα)).trans ((le_totalDegree hm).trans hDdeg)
  let DS : MvPolynomial (MonomialIndex n d) K :=
    MvPolynomial.aeval (fun α => if α ∈ S then MvPolynomial.X α else 0) D
  have hDS0 : DS ≠ 0 := fun h => mem_support_iff.1 hm <| by
    suffices DS.coeff m = D.coeff m by rw [← this, h, AddMonoidAlgebra.coeff_zero, zero_apply]
    have hmon (k : MonomialIndex n d →₀ ℕ) (hk : k.support ⊆ S) :
        (MvPolynomial.aeval (fun α => if α ∈ S then (MvPolynomial.X α : MvPolynomial _ K) else 0)
          (MvPolynomial.monomial k (D.coeff k))).coeff m = if m = k then D.coeff k else 0 := by
      rw [aeval_monomial, algebraMap_eq,
        Finsupp.prod_congr (g2 := fun i e => MvPolynomial.X i ^ e) fun i hi => by
          rw [ite_eq_left (hk hi)], ← MvPolynomial.monomial_eq, coeff_monomial]
    dsimp only [DS]
    conv_lhs => rw [D.as_sum, map_sum]
    rw [coeff_sum, Finset.sum_eq_single_of_mem m hm]
    · rw [hmon m Finset.Subset.rfl, ite_eq_left rfl]
    · intro k _ hkm
      by_cases hk : k.support ⊆ S
      · rw [hmon k hk, ite_eq_right hkm.symm]
      · obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 hk
        rw [aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hi
          (by rw [ite_eq_right hiS, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero,
          AddMonoidAlgebra.coeff_zero, zero_apply]
  obtain ⟨x, -, hx⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card
    hDS0 ((by total_degree : DS.totalDegree ≤ D.totalDegree).trans_lt hT)
  let c : MonomialIndex n d → K := fun α => if α ∈ S then x α else 0
  have hsupp : (ofCoeffVec c).support ⊆ S.image Subtype.val := fun β hβ => by
    have hβd := (le_totalDegree hβ).trans (totalDegree_ofCoeffVec_le c)
    refine Finset.mem_image.2 ⟨⟨β, hβd⟩,
      Classical.byContradiction fun hnot => mem_support_iff.1 hβ ?_, rfl⟩
    simpa [c, coeffVec, hnot] using congrFun (coeffVec_ofCoeffVec (d := d) c) ⟨β, hβd⟩
  refine ⟨ofCoeffVec c, totalDegree_ofCoeffVec_le c,
    ((Finset.card_le_card hsupp).trans Finset.card_image_le).trans hScard, ?_⟩
  rwa [coeffVec_ofCoeffVec, show MvPolynomial.eval c D = MvPolynomial.eval x DS from
    AlgHom.congr_fun (φ₁ := MvPolynomial.aeval c)
      (φ₂ := (MvPolynomial.aeval x).comp
        (MvPolynomial.aeval fun α => if α ∈ S then MvPolynomial.X α else 0))
      (MvPolynomial.algHom_ext fun α => by
        simp only [AlgHom.comp_apply, aeval_X, c]
        split_ifs <;> simp) D]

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
  obtain ⟨n, hDn0, hvann⟩ := (hD.1.and_eventually (hD.eventually_eval_eq_zero_of_VP hv hd
    (by fun_prop : PolynomiallyBounded fun n => (D n).totalDegree * (2 * d n + 4) + 1))).exists
  exact not_isAlgebraicUseful_computedWithin_of_totalDegree_le (le_refl (D n).totalDegree) le_rfl
    ⟨hDn0, fun f hfcw hfdeg => hvann f hfdeg hfcw⟩

end DegreeBarrier

/-! ### Schwartz–Zippel largeness over finite integral domains -/

section FiniteFieldLargeness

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
  have hsz :
      ((Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D = 0).card : ℚ) /
          (Fintype.card K : ℚ) ^ Fintype.card (MonomialIndex n d) ≤
        (D.totalDegree : ℚ) / Fintype.card K := by
    have h := (NNRat.cast_le (K := ℚ)).2
      (MvPolynomial.schwartz_zippel_totalDegree_fintype hD (Finset.univ : Finset K))
    push_cast at h
    simpa [Fintype.piFinset_univ] using h
  have hpart :
      ((Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D = 0).card : ℚ) +
        (Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D ≠ 0).card =
        (Fintype.card K : ℚ) ^ Fintype.card (MonomialIndex n d) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun c : MonomialIndex n d → K => MvPolynomial.eval c D = 0)).trans (by simp)
  have hpow_ne : ((Fintype.card K : ℚ) ^ Fintype.card (MonomialIndex n d)) ≠ 0 := by positivity
  have hsum :
      ((Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D = 0).card : ℚ) /
          (Fintype.card K : ℚ) ^ Fintype.card (MonomialIndex n d) +
        ((Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D ≠ 0).card : ℚ) /
          (Fintype.card K : ℚ) ^ Fintype.card (MonomialIndex n d) = 1 := by
    rw [← add_div, hpart, div_self hpow_ne]
  linarith

/-- **Schwartz–Zippel largeness (counting form)**: over any finite integral domain `K`, a nonzero
distinguisher `D` in `N = Fintype.card (MonomialIndex n d)` variables is nonzero on at least
`(|K| - D.totalDegree) * |K| ^ (N - 1)` coefficient vectors. -/
theorem card_filter_eval_ne_zero_ge_of_ne_zero
    {K : Type u} [CommRing K] [IsDomain K] [Fintype K] [DecidableEq K] {n d : ℕ}
    {D : MvPolynomial (MonomialIndex n d) K} (hD : D ≠ 0) :
    (Fintype.card K - D.totalDegree) *
        Fintype.card K ^ (Fintype.card (MonomialIndex n d) - 1) ≤
      (Finset.univ.filter fun c : MonomialIndex n d → K => MvPolynomial.eval c D ≠ 0).card := by
  by_cases hle : D.totalDegree ≤ Fintype.card K
  · set N := Fintype.card (MonomialIndex n d)
    set q := Fintype.card K with hq
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (Fintype.card_pos (α := K))
    have hN_pos : 0 < N := Fintype.card_pos
    have hdens := (le_div_iff₀ (pow_pos hq_pos N)).1
      (one_sub_totalDegree_div_card_le_density_eval_ne_zero hD)
    have hpow : (q : ℚ) ^ N = (q : ℚ) * (q : ℚ) ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN_pos, pow_succ, mul_comm]
    refine Nat.cast_le (α := ℚ).1 ?_
    push_cast [hle]
    rw [← hq, hpow] at hdens
    field_simp [hq_pos.ne'] at hdens ⊢
    nlinarith
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hle)]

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
  conv_rhs => rw [← ofCoeffVec_coeffVec hf, ofCoeffVec, map_sum, Matrix.sum_apply]
  rw [linearMatrixEntryPoly, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show MvPolynomial.monomial α.val (coeffVec (d := d) f α) =
      coeffVec (d := d) f α • MvPolynomial.monomial α.val (1 : K) by simp [smul_monomial],
    map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_comm]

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
  have hrank (A : Matrix (Fin a) (Fin b) K) :
      r ≤ A.rank ↔ ∃ (I : Fin r → Fin a) (J : Fin r → Fin b), (A.submatrix I J).det ≠ 0 := by
    cases r with
    | zero => exact ⟨fun _ => ⟨Fin.elim0, Fin.elim0, by simp⟩, fun _ => Nat.zero_le _⟩
    | succ k =>
      have hM : (A.map (MvPolynomial.C (σ := Fin 0 →₀ ℕ))).map
          (fun T => evalTest T (0 : MvPolynomial (Fin 0) K)) = A := by
        ext i j
        simp [evalTest]
      have hiff := rank_map_evalTest_le_iff_forall_minor_eq_zero
        (A.map (MvPolynomial.C (σ := Fin 0 →₀ ℕ))) (0 : MvPolynomial (Fin 0) K) k
      simp_rw [← evalTestAlg_self, evalTestAlg_matrixMinorTestPoly, evalTestAlg_self, hM] at hiff
      rw [show k + 1 ≤ A.rank ↔ ¬ A.rank ≤ k by omega, hiff]
      push Not
      rfl
  obtain ⟨g, hgdeg, hgrank⟩ := hg
  obtain ⟨I, J, hdet⟩ := (hrank (L g)).1 hgrank
  refine ⟨I, J, ⟨computedWithin_minorPoly L I J, ?_⟩, fun hzero => hdet ?_, fun f hf𝒞 hfdeg => ?_⟩
  · total_degree [totalDegree_minorPoly_le, Nat.le_self_pow (by decide : 4 ≠ 0) r]
  · rw [← eval_coeffVec_minorPoly (d := d) L I J hgdeg, hzero, map_zero]
  · rw [eval_coeffVec_minorPoly (d := d) L I J hfdeg]
    exact Classical.byContradiction fun hne =>
      (h𝒞 f hf𝒞 hfdeg).not_ge ((hrank (L f)).2 ⟨I, J, hne⟩)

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
  refine ⟨fun N => 3 * (q N) ^ 4 + 3 * (q N) ^ 2 * N + N + 5, by fun_prop, fun n =>
    ⟨(computedWithin_minorPoly (L n) (I n) (J n)).mono (by
        nlinarith [Nat.pow_le_pow_left (hrq n) 4, Nat.pow_le_pow_left (hrq n) 2]),
      (totalDegree_minorPoly_le (L n) (I n) (J n)).trans <| (hrq n).trans <|
        (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans <| by
          dsimp only
          omega⟩⟩

end RankMethod

end Cslib.Circuits.Arithmetic
