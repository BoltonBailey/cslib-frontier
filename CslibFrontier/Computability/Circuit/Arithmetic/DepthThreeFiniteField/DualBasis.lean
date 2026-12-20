/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentReduction
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Quadratic extension, Hankel Nullstellensatz dual basis, and degree-weighted span bound

Constructs a quadratic extension `QuadExt K = AdjoinRoot (quadPoly K)` of an arbitrary finite field
`K` (`|K| = q`, `|QuadExt K| = q ^ 2`) and proves the Grigoriev–Karpinski / Grigoriev–Razborov
Hankel–Nullstellensatz dual character basis theorem: there exist a unit character
`dualChar K : K → (QuadExt K)ˣ`, monic degree-`k` polynomials `b_k`, and dual remainder
polynomials `h_k` of degree at most `q - 1 - k` such that `b_k(a) = dualChar K a * h_k(a)` on `K`.

Applying the tensor product of `b_k` over `K ^ m` yields `card_good_le_bounded_degree_monoms`: any
set `G ⊆ K ^ m` on which `y ↦ ∏ i, dualChar K (y i)` agrees with a polynomial `Q` of total degree
at most `D` has cardinality at most the number of `q`-ary tuples `d : Fin m → Fin q` satisfying
`2 * ∑ i, d i ≤ (q - 1) * m + 2 * D`.

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.QuadExt`: quadratic extension
  `AdjoinRoot (quadPoly K)` of cardinality `|K| ^ 2`, with embedding `quadEmbed`, generator
  `quadAlpha`, and `K`-linear coordinates `quadCoord0`, `quadCoord1`.
* `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.dualChar`: canonical unit character
  `K → (QuadExt K)ˣ` realizing the Hankel dual basis.

## Main results

* `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.card_quadExt`:
  `Fintype.card (QuadExt K) = Fintype.card K ^ 2`.
* `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.quad_decomp`,
  `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.quad_coord_pair`: `K`-basis decomposition of
  `QuadExt K` in `{1, quadAlpha K}`.
* `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.dualChar_zero_ne_one_of_card_eq_two`: over `F_2`,
  `dualChar K 0 ≠ dualChar K 1`.
* `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.card_good_le_bounded_degree_monoms`:
  Smolensky-style degree-weighted monomial span bound on `G.card`.

## Implementation notes

* The irreducible quadratic `quadPoly K` is chosen via a finite-field Vieta counting argument
  (`exists_non_vieta_pair`) rather than assuming characteristic `≠ 2`, so the construction works
  uniformly over every finite field including characteristic `2`.
* Non-vanishing of all `q - 1` leading Hankel minors simultaneously is obtained by expanding each
  minor via Cauchy–Binet (`Matrix.det_mul_eq_sum_powersetCard`), reading off its lexicographic
  leading monomial (`subsetMonom (prefixSubset hk)`), and applying Alon's Combinatorial
  Nullstellensatz over `(QuadExt K) \ {0}` (of size `q ^ 2 - 1 > q - 1`).
* The auxiliary basis polynomials `dualBasisB` and `dualBasisH` stay private to this module; only
  `dualChar`, `dualChar_zero_ne_one_of_card_eq_two`, and `card_good_le_bounded_degree_monoms` are
  exported to `DualSymmetric`.

## References

* [D. Grigoriev and M. Karpinski, *An Exponential Lower Bound for Depth 3 Arithmetic
  Circuits*][GrigorievKarpinski1998]
* [D. Grigoriev and A. A. Razborov, *Exponential Lower Bounds for Depth 3 Arithmetic Circuits in
  Algebras of Functions over Finite Fields*][GrigorievRazborov2000]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthThreeFiniteField

open MvPolynomial Finset Fintype Set.powersetCard
open scoped Matrix MonomialOrder

universe u

/-! ### Quadratic field extension `QuadExt K` -/

section QuadraticExtension

private theorem exists_non_vieta_pair (K : Type u) [CommRing K] [Nontrivial K] [Finite K] :
    ∃ b c : K, ∀ r₁ r₂ : K, (-(r₁ + r₂), r₁ * r₂) ≠ (b, c) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let f : Sym2 K → K × K := Sym2.lift ⟨fun r₁ r₂ => (-(r₁ + r₂), r₁ * r₂),
    fun r₁ r₂ => by simp [add_comm, mul_comm]⟩
  have hnsurj : ¬ Function.Surjective f := fun h => by
    have hle := Fintype.card_le_of_surjective f h
    rw [Fintype.card_prod, Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel] at hle
    have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
    nlinarith [Nat.div_mul_le_self ((Fintype.card K + 1) * Fintype.card K) 2]
  rw [Function.Surjective] at hnsurj
  push Not at hnsurj
  obtain ⟨⟨b, c⟩, hbc⟩ := hnsurj
  exact ⟨b, c, fun r₁ r₂ => hbc s(r₁, r₂)⟩

private theorem exists_irreducible_quadratic (K : Type u) [Field K] [Finite K] :
    ∃ b c : K, Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
  obtain ⟨b, c, hbc⟩ := exists_non_vieta_pair K
  refine ⟨b, c, Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr =>
    hbc r (-b - r) ?_⟩
  · have hdeg :
        (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree = 2 := by
      compute_degree!
    simp [hdeg]
  · ext
    · simp
    · simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C] at hr
      linear_combination -hr

private noncomputable def quadCoeffs (K : Type u) [Field K] [Fintype K] : K × K :=
  ⟨Classical.choose (exists_irreducible_quadratic K),
    Classical.choose (Classical.choose_spec (exists_irreducible_quadratic K))⟩

/-- Linear coefficient `b₀` of the canonical monic irreducible quadratic `quadPoly K`. -/
noncomputable def quadB0 (K : Type u) [Field K] [Fintype K] : K :=
  (quadCoeffs K).1

/-- Constant coefficient `c₀` of the canonical monic irreducible quadratic `quadPoly K`. -/
noncomputable def quadC0 (K : Type u) [Field K] [Fintype K] : K :=
  (quadCoeffs K).2

/-- Canonical monic irreducible quadratic polynomial `X^2 + b₀ X + c₀` over the finite field `K`. -/
noncomputable def quadPoly (K : Type u) [Field K] [Fintype K] : Polynomial K :=
  Polynomial.X ^ 2 + Polynomial.C (quadB0 K) * Polynomial.X + Polynomial.C (quadC0 K)

private theorem irreducible_quadPoly (K : Type u) [Field K] [Fintype K] :
    Irreducible (quadPoly K) :=
  Classical.choose_spec (Classical.choose_spec (exists_irreducible_quadratic K))

private theorem monic_quadPoly (K : Type u) [Field K] [Fintype K] : (quadPoly K).Monic := by
  dsimp only [quadPoly]
  monicity!

private theorem natDegree_quadPoly (K : Type u) [Field K] [Fintype K] :
    (quadPoly K).natDegree = 2 := by
  dsimp only [quadPoly]
  compute_degree!

/-- The quadratic field extension `K[α] = AdjoinRoot (quadPoly K)` of cardinality `|K| ^ 2`. -/
noncomputable abbrev QuadExt (K : Type u) [Field K] [Fintype K] : Type u :=
  AdjoinRoot (quadPoly K)

/-- Irreducibility fact supplying the `Field` instance on `QuadExt K`. -/
noncomputable instance instFactIrredQuadPoly (K : Type u) [Field K] [Fintype K] :
    Fact (Irreducible (quadPoly K)) :=
  ⟨irreducible_quadPoly K⟩

/-- Canonical field embedding `K →+* QuadExt K`. -/
noncomputable def quadEmbed (K : Type u) [Field K] [Fintype K] : K →+* QuadExt K :=
  AdjoinRoot.of (quadPoly K)

/-- Adjoined quadratic root `α ∈ QuadExt K` satisfying `α^2 = -c₀ - b₀ α`. -/
noncomputable def quadAlpha (K : Type u) [Field K] [Fintype K] : QuadExt K :=
  AdjoinRoot.root (quadPoly K)

private theorem quadEmbed_injective (K : Type u) [Field K] [Fintype K] :
    Function.Injective (quadEmbed K) :=
  AdjoinRoot.coe_injective'

/-- Quadratic reduction relation `quadAlpha K ^ 2 = -c₀ - b₀ * quadAlpha K`. -/
theorem quadAlpha_sq (K : Type u) [Field K] [Fintype K] :
    quadAlpha K ^ 2 = -(quadEmbed K (quadC0 K)) - quadEmbed K (quadB0 K) * quadAlpha K := by
  have h0 : Polynomial.eval₂ (quadEmbed K) (quadAlpha K) (quadPoly K) = 0 :=
    AdjoinRoot.eval₂_root (quadPoly K)
  have h1 :
      quadAlpha K ^ 2 + quadEmbed K (quadB0 K) * quadAlpha K + quadEmbed K (quadC0 K) = 0 := by
    simpa [quadPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C] using h0
  linear_combination h1

private noncomputable def quadPB (K : Type u) [Field K] [Fintype K] :
    PowerBasis K (QuadExt K) :=
  AdjoinRoot.powerBasis' (monic_quadPoly K)

/-- Canonical `K`-linear equivalence `QuadExt K ≃ₗ[K] (Fin 2 → K)` in the power basis
`{1, quadAlpha K}`. -/
noncomputable def quadLinEquiv (K : Type u) [Field K] [Fintype K] :
    QuadExt K ≃ₗ[K] (Fin 2 → K) :=
  (quadPB K).basis.equivFun.trans
    (LinearEquiv.piCongrLeft K (fun _ => K) (finCongr (natDegree_quadPoly K)))

/-- `Fintype` instance on `QuadExt K` transferred from `Fin 2 → K`. -/
noncomputable instance instFintypeQuadExt (K : Type u) [Field K] [Fintype K] :
    Fintype (QuadExt K) :=
  Fintype.ofEquiv (Fin 2 → K) (quadLinEquiv K).toEquiv.symm

/-- The quadratic extension `QuadExt K` has cardinality `|K| ^ 2`. -/
theorem card_quadExt (K : Type u) [Field K] [Fintype K] :
    Fintype.card (QuadExt K) = Fintype.card K ^ 2 := by
  rw [Fintype.card_congr (quadLinEquiv K).toEquiv, Fintype.card_fun, Fintype.card_fin]

/-- First `K`-coordinate projection of `QuadExt K` in the basis `{1, quadAlpha K}`. -/
noncomputable def quadCoord0 (K : Type u) [Field K] [Fintype K] : QuadExt K →ₗ[K] K :=
  (LinearMap.proj 0).comp (quadLinEquiv K).toLinearMap

/-- Second `K`-coordinate projection of `QuadExt K` in the basis `{1, quadAlpha K}`. -/
noncomputable def quadCoord1 (K : Type u) [Field K] [Fintype K] : QuadExt K →ₗ[K] K :=
  (LinearMap.proj 1).comp (quadLinEquiv K).toLinearMap

private theorem quadPB_basis_zero (K : Type u) [Field K] [Fintype K] :
    (quadPB K).basis
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 0) = 1 := by
  rw [(quadPB K).basis_eq_pow]
  exact pow_zero _

private theorem quadPB_basis_one (K : Type u) [Field K] [Fintype K] :
    (quadPB K).basis
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 1) =
      quadAlpha K := by
  rw [(quadPB K).basis_eq_pow]
  exact pow_one _

/-- Every element `z : QuadExt K` decomposes as `quadCoord0 K z + quadAlpha K * quadCoord1 K z`. -/
theorem quad_decomp (K : Type u) [Field K] [Fintype K] (z : QuadExt K) :
    z = quadEmbed K (quadCoord0 K z) + quadAlpha K * quadEmbed K (quadCoord1 K z) := by
  let e : Fin (quadPB K).dim ≃ Fin 2 := finCongr (natDegree_quadPoly K)
  have hsum :=
    ((Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans ((quadPB K).basis.sum_repr z)).symm
  rw [Fin.sum_univ_two, quadPB_basis_zero K, quadPB_basis_one K, Algebra.smul_def, Algebra.smul_def,
    mul_one, mul_comm _ (quadAlpha K)] at hsum
  exact hsum

/-- `quadCoord0` and `quadCoord1` recover the coefficients of `a + quadAlpha K * b`. -/
theorem quad_coord_pair (K : Type u) [Field K] [Fintype K] (a b : K) :
    quadCoord0 K (quadEmbed K a + quadAlpha K * quadEmbed K b) = a ∧
      quadCoord1 K (quadEmbed K a + quadAlpha K * quadEmbed K b) = b := by
  let pb := quadPB K
  let e : Fin pb.dim ≃ Fin 2 := finCongr (natDegree_quadPoly K)
  have hz : quadEmbed K a + quadAlpha K * quadEmbed K b =
      a • pb.basis (e.symm 0) + b • pb.basis (e.symm 1) := by
    dsimp only [pb, e]
    rw [quadPB_basis_zero K, quadPB_basis_one K, Algebra.smul_def, Algebra.smul_def, mul_one,
      mul_comm (quadAlpha K)]
    rfl
  have hrepr : pb.basis.repr (quadEmbed K a + quadAlpha K * quadEmbed K b) =
      a • Finsupp.single (e.symm 0) 1 + b • Finsupp.single (e.symm 1) 1 := by
    rw [hz, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
  have hlin (i : Fin 2) : quadLinEquiv K (quadEmbed K a + quadAlpha K * quadEmbed K b) i =
      pb.basis.repr (quadEmbed K a + quadAlpha K * quadEmbed K b) (e.symm i) := rfl
  exact ⟨by simp [quadCoord0, hlin, hrepr], by simp [quadCoord1, hlin, hrepr]⟩

end QuadraticExtension

/-! ### Cauchy–Binet Hankel Nullstellensatz and dual character basis -/

section HankelDualBasis

private noncomputable def hankelMatLeft {L : Type*} [CommRing L] {q : ℕ}
    (aL : Fin q → L) (k : ℕ) :
    Matrix (Fin k) (Fin q) (MvPolynomial (Fin q) L) :=
  Matrix.of fun i s => C (aL s ^ (i : ℕ)) * X s

private noncomputable def hankelMatRight {L : Type*} [CommRing L] {q : ℕ}
    (aL : Fin q → L) (k : ℕ) :
    Matrix (Fin q) (Fin k) (MvPolynomial (Fin q) L) :=
  Matrix.of fun s j => C (aL s ^ (j : ℕ))

private noncomputable def hankelDetPoly {L : Type*} [CommRing L] {q : ℕ}
    (aL : Fin q → L) (k : ℕ) :
    MvPolynomial (Fin q) L :=
  (hankelMatLeft aL k * hankelMatRight aL k).det

private noncomputable def subsetMonom {q k : ℕ} (s : Set.powersetCard (Fin q) k) : Fin q →₀ ℕ :=
  ∑ a : Fin k, Finsupp.single ((ofFinEmbEquiv.symm s) a) 1

private theorem subsetMonom_apply {q k : ℕ} (s : Set.powersetCard (Fin q) k) (j : Fin q) :
    subsetMonom s j = if j ∈ s.val then 1 else 0 := by
  classical
  rw [subsetMonom, sum_apply]
  let emb := ofFinEmbEquiv.symm s
  split_ifs with hj
  · obtain ⟨a₀, ha₀⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s j).mpr hj
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by
      rw [Finsupp.single_apply, ite_eq_right fun h => ha (emb.injective (h.symm.trans ha₀.symm))])
      (by simp)]
    simp [ha₀]
  · exact Finset.sum_eq_zero fun a _ => by
      rw [Finsupp.single_apply,
        ite_eq_right fun h => hj ((mem_range_ofFinEmbEquiv_symm_iff_mem s j).mp ⟨a, h.symm⟩)]

private theorem subsetMonom_degree {q k : ℕ} (s : Set.powersetCard (Fin q) k) :
    (subsetMonom s).degree = k := by
  simp [subsetMonom]

private noncomputable def prefixSubset {q k : ℕ} (hk : k ≤ q) : Set.powersetCard (Fin q) k :=
  ofFinEmbEquiv ⟨Fin.castLEEmb hk, fun {a b} => by
    simp only [Fin.castLEEmb_apply, Fin.le_def, Fin.val_castLE]⟩

private theorem mem_prefixSubset_iff {q k : ℕ} (hk : k ≤ q) (j : Fin q) :
    j ∈ (prefixSubset hk).val ↔ (j : ℕ) < k := by
  change j ∈ prefixSubset hk ↔ _
  rw [prefixSubset, mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.isLt, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩

private theorem subsetMonom_lex_lt_prefix {q k : ℕ} (hk : k ≤ q)
    {s : Set.powersetCard (Fin q) k} (hs : s ≠ prefixSubset hk) :
    subsetMonom s ≺[MonomialOrder.lex] subsetMonom (prefixSubset hk) := by
  classical
  have hne : ((prefixSubset hk).val \ s.val).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
    hs (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by simp)).symm)
  let j₀ : Fin q := ((prefixSubset hk).val \ s.val).min' hne
  have hj₀_pre : j₀ ∈ (prefixSubset hk).val := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).1
  have hj₀_not_s : j₀ ∉ s.val := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
  have hj₀_lt : (j₀ : ℕ) < k := (mem_prefixSubset_iff hk j₀).mp hj₀_pre
  rw [MonomialOrder.lex_lt_iff]
  refine ⟨j₀, fun i hi => ?_, by simp [subsetMonom_apply, hj₀_pre, hj₀_not_s]⟩
  have hi_pre : i ∈ (prefixSubset hk).val := (mem_prefixSubset_iff hk i).mpr (lt_trans hi hj₀_lt)
  have hi_s : i ∈ s.val := by
    by_contra hns
    exact not_le_of_gt hi (Finset.min'_le _ i (Finset.mem_sdiff.mpr ⟨hi_pre, hns⟩))
  simp [subsetMonom_apply, hi_s, hi_pre]

/-- Product of all `q - 1` leading Hankel determinant polynomials `∏_{k=1}^{q-1} det(H_k)`. -/
private noncomputable def hankelProdPoly {L : Type*} [CommRing L] {q : ℕ} (aL : Fin q → L) :
    MvPolynomial (Fin q) L :=
  ∏ k ∈ Finset.Icc 1 (q - 1), hankelDetPoly aL k

/-- Lexicographic leading exponent of `hankelProdPoly`: the sum of prefix indicator monomials
for `1 ≤ k ≤ q - 1`. -/
private noncomputable def hankelLeadMonom (q : ℕ) : Fin q →₀ ℕ :=
  ∑ k ∈ Finset.Icc 1 (q - 1), if hk : k ≤ q then subsetMonom (prefixSubset hk) else 0

private theorem hankelDetPoly_eq_sum {L : Type*} [CommRing L] {q : ℕ}
    (aL : Fin q → L) (k : ℕ) :
    hankelDetPoly aL k = ∑ s : Set.powersetCard (Fin q) k,
      monomial (subsetMonom s)
        ((Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s) a))).det ^ 2) := by
  classical
  -- Expand the `k × k` Hankel determinant by Cauchy–Binet over `k`-subsets of `Fin q`.
  rw [hankelDetPoly, Matrix.det_mul_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun s _ => ?_
  let emb := ofFinEmbEquiv.symm s
  let V : Matrix (Fin k) (Fin k) L := Matrix.vandermonde fun a => aL (emb a)
  have hW : (hankelMatRight aL k).submatrix emb id = V.map C := by
    ext a j
    simp [hankelMatRight, V, Matrix.vandermonde_apply]
  have hM : (hankelMatLeft aL k).submatrix id emb =
      Vᵀ.map C * Matrix.diagonal (fun a => X (emb a)) := by
    ext i a
    simp [hankelMatLeft, Matrix.mul_diagonal, V, Matrix.vandermonde_apply]
  have hprod : (∏ a : Fin k, (X (emb a) : MvPolynomial (Fin q) L)) =
      monomial (subsetMonom s) 1 := by
    change _ = monomial (∑ a ∈ Finset.univ, Finsupp.single (emb a) 1) 1
    refine Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) fun a T ha ih => ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    simp [X]
  have hVdet : (V.map (C : L →+* MvPolynomial (Fin q) L)).det = C V.det :=
    (RingHom.map_det (C : L →+* MvPolynomial (Fin q) L) V).symm
  rw [hM, hW, Matrix.det_mul, Matrix.det_diagonal, hprod,
    show Vᵀ.map (C : L →+* MvPolynomial (Fin q) L) = (V.map C)ᵀ from rfl,
    Matrix.det_transpose, hVdet, mul_right_comm, ← map_mul, C_mul_monomial, mul_one, sq]

private theorem hankelDetPoly_lex_degree_leadingCoeff {L : Type*} [CommRing L] [IsDomain L] {q : ℕ}
    {aL : Fin q → L} (haL_inj : Function.Injective aL) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ q) :
    MonomialOrder.lex.degree (hankelDetPoly aL k) = subsetMonom (prefixSubset hk) ∧
      MonomialOrder.lex.leadingCoeff (hankelDetPoly aL k) ≠ 0 := by
  classical
  let m : MonomialOrder (Fin q) := MonomialOrder.lex
  let s₀ := prefixSubset hk
  let term : Set.powersetCard (Fin q) k → MvPolynomial (Fin q) L := fun s =>
    monomial (subsetMonom s)
      ((Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s) a))).det ^ 2)
  have hH_eq : hankelDetPoly aL k = term s₀ + ∑ s ∈ Finset.univ.erase s₀, term s := by
    rw [hankelDetPoly_eq_sum]
    exact (Finset.add_sum_erase Finset.univ term (Finset.mem_univ s₀)).symm
  have hcoeff0 :
      (Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s₀) a))).det ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr
      (haL_inj.comp (ofFinEmbEquiv.symm s₀).injective))
  have hm_t0_deg : m.degree (term s₀) = subsetMonom s₀ := by
    rw [MonomialOrder.degree_monomial, ite_eq_right hcoeff0]
  have hrest_lt : m.degree (∑ s ∈ Finset.univ.erase s₀, term s) ≺[m] m.degree (term s₀) := by
    rw [hm_t0_deg]
    have hne0 : m.toSyn (subsetMonom s₀) ≠ ⊥ := fun hbot => by
      have hdeg := congrArg Finsupp.degree (m.toSyn.injective (hbot.trans (map_zero m.toSyn).symm))
      rw [subsetMonom_degree, map_zero] at hdeg
      omega
    refine lt_of_le_of_lt m.degree_sum_le
      ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hne0)).mpr fun s hs => ?_)
    exact lt_of_le_of_lt (MonomialOrder.degree_monomial_le _)
      (subsetMonom_lex_lt_prefix hk (Finset.mem_erase.mp hs).1)
  rw [hH_eq, MonomialOrder.degree_add_of_lt hrest_lt, MonomialOrder.leadingCoeff_add_of_lt hrest_lt]
  exact ⟨hm_t0_deg, by simpa [MonomialOrder.leadingCoeff, hm_t0_deg, term] using hcoeff0⟩

private theorem hankelDetPoly_totalDegree_le {L : Type*} [CommRing L] {q : ℕ}
    (aL : Fin q → L) (k : ℕ) : (hankelDetPoly aL k).totalDegree ≤ k := by
  total_degree [hankelDetPoly_eq_sum]
  exact (subsetMonom_degree _).le

private theorem hankelProd_coeff_totalDegree {L : Type*} [CommRing L] [IsDomain L] {q : ℕ}
    {aL : Fin q → L} (haL_inj : Function.Injective aL) :
    (hankelProdPoly aL).coeff (hankelLeadMonom q) ≠ 0 ∧
      (hankelProdPoly aL).totalDegree = (hankelLeadMonom q).degree := by
  classical
  let m : MonomialOrder (Fin q) := MonomialOrder.lex
  have hnz_div : ∀ k ∈ Finset.Icc 1 (q - 1),
      m.leadingCoeff (hankelDetPoly aL k) ∈ nonZeroDivisors L := fun k hk => by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact mem_nonZeroDivisors_of_ne_zero
      (hankelDetPoly_lex_degree_leadingCoeff haL_inj hk1 (by omega)).2
  have hdeg_prod : m.degree (hankelProdPoly aL) = hankelLeadMonom q := by
    rw [hankelProdPoly, hankelLeadMonom, MonomialOrder.degree_prod_of_mem_nonZeroDivisors hnz_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    simpa [m, show k ≤ q by omega] using
      (hankelDetPoly_lex_degree_leadingCoeff haL_inj hk1 (by omega)).1
  have hcoeff_prod : (hankelProdPoly aL).coeff (hankelLeadMonom q) ≠ 0 := by
    rw [← hdeg_prod]
    change m.leadingCoeff (hankelProdPoly aL) ≠ 0
    rw [hankelProdPoly, MonomialOrder.leadingCoeff_prod_of_mem_nonZeroDivisors hnz_div]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact (hankelDetPoly_lex_degree_leadingCoeff haL_inj hk1 (by omega)).2
  refine ⟨hcoeff_prod, le_antisymm ?_
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_prod))⟩
  have := hankelDetPoly_totalDegree_le aL
  rw [hankelProdPoly, hankelLeadMonom]
  total_degree
  rw [map_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ q := by
    have := (Finset.mem_Icc.mp hk).2
    omega
  simp [hk_le, subsetMonom_degree]

/-- Evaluated `k × k` weighted Hankel Gram matrix `H_k(ψ)` at points `aL`. -/
private noncomputable def hankelGramMat {L : Type*} [CommRing L] {q : ℕ}
    (aL ψ : Fin q → L) (k : ℕ) : Matrix (Fin k) (Fin k) L :=
  (hankelMatLeft aL k * hankelMatRight aL k).map (MvPolynomial.eval ψ)

private theorem exists_hankel_unit_weights (K : Type u) [Field K] [Fintype K]
    (eK : Fin (Fintype.card K) ≃ K) :
    ∃ ψ : Fin (Fintype.card K) → QuadExt K,
      (∀ s, ψ s ≠ 0) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card K - 1 →
        (hankelGramMat (fun s => quadEmbed K (eK s)) ψ k).det ≠ 0 := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let aL : Fin q → QuadExt K := fun s => quadEmbed K (eK s)
  obtain ⟨hcoeff_prod, hdeg_eq⟩ :=
    hankelProd_coeff_totalDegree ((quadEmbed_injective K).comp eK.injective)
  let S : Fin q → Finset (QuadExt K) := fun _ => Finset.univ.erase 0
  have hdtot_lt (s : Fin q) : hankelLeadMonom q s < #(S s) := by
    have hS_card : #(S s) = q * q - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : QuadExt K)), card_quadExt, q, sq]
    have hle1 : hankelLeadMonom q s ≤ q - 1 := by
      rw [hankelLeadMonom, sum_apply]
      calc ∑ k ∈ Finset.Icc 1 (q - 1),
              (if hk : k ≤ q then subsetMonom (prefixSubset hk) else 0) s
          ≤ ∑ _k ∈ Finset.Icc 1 (q - 1), 1 := Finset.sum_le_sum fun k hk => by
            have hk_le : k ≤ q := by
              have := (Finset.mem_Icc.mp hk).2
              omega
            simp only [hk_le, ↓reduceDIte, subsetMonom_apply]
            split_ifs <;> omega
        _ = q - 1 := by simp [Nat.card_Icc]
    have hq_sq : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
    omega
  obtain ⟨ψ, hψS, hψ_ne⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    (hankelProdPoly aL) (hankelLeadMonom q) hcoeff_prod hdeg_eq S hdtot_lt
  refine ⟨ψ, fun s => (Finset.mem_erase.mp (hψS s)).1, fun k hk1 hk2 => ?_⟩
  have hdet_ne := Finset.prod_ne_zero_iff.mp
    (by simpa [hankelProdPoly, map_prod] using hψ_ne) k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  change (MvPolynomial.eval ψ) (hankelDetPoly aL k) ≠ 0 at hdet_ne
  rwa [hankelDetPoly, RingHom.map_det] at hdet_ne

private theorem sum_pow_card_sub_one (K : Type u) [Field K] [Fintype K] :
    (∑ a : K, a ^ (Fintype.card K - 1)) = -1 := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), zero_pow (by omega), zero_add,
    Finset.sum_congr rfl fun a ha =>
      FiniteField.pow_card_sub_one_eq_one a (Finset.mem_erase.mp ha).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
    mul_one, Nat.cast_sub (by omega), Nat.cast_card_eq_zero, Nat.cast_one, zero_sub]

private theorem sum_pow_eq_neg_one_iff_eq {K : Type u} [Field K] [Fintype K]
    {i m : ℕ} (hi : i ≤ Fintype.card K - 1) (hm : m < Fintype.card K - 1) :
    (∑ a : K, a ^ (i + m)) = if i + m = Fintype.card K - 1 then -1 else 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rcases lt_trichotomy (i + m) (Fintype.card K - 1) with hlt | heq | hgt
  · simp [hlt.ne, FiniteField.sum_pow_lt_card_sub_one K _ hlt]
  · simp [heq, sum_pow_card_sub_one]
  · have hsplit (a : K) : a ^ (i + m) = a ^ (i + m - (Fintype.card K - 1)) := by
      by_cases ha : a = 0
      · subst ha
        rw [zero_pow (by omega), zero_pow (by omega)]
      · conv_lhs => rw [show i + m = (Fintype.card K - 1) + (i + m - (Fintype.card K - 1)) by omega,
          pow_add, FiniteField.pow_card_sub_one_eq_one a ha, one_mul]
    simp_rw [hsplit]
    rw [ite_eq_right hgt.ne']
    exact FiniteField.sum_pow_lt_card_sub_one K _ (by omega)

private theorem monic_X_pow_sub_sum {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (u : Fin k → R) :
    (Polynomial.X ^ k - ∑ j : Fin k, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).Monic ∧
      (Polynomial.X ^ k - ∑ j : Fin k, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).natDegree =
        k := by
  have hdeg_sum : (∑ j : Fin k, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).degree <
      (Polynomial.X ^ k : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow]
    nat_degree
  refine ⟨(Polynomial.monic_X_pow k).sub_of_left hdeg_sum, ?_⟩
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_sum, Polynomial.degree_X_pow]

/-- Lagrange interpolating polynomial over `L` matching `v : K → L` on `φ '' K` with degree at
most `|K| - 1`. -/
private noncomputable def lagrangeInterp {K L : Type*} [Field K] [Fintype K] [CommRing L]
    (φ : K →+* L) (v : K → L) : Polynomial L :=
  ∑ a₀ : K, Polynomial.C (v a₀) * (1 - (Polynomial.X - Polynomial.C (φ a₀)) ^ (Fintype.card K - 1))

private theorem lagrange_interp_spec {K L : Type*} [Field K] [Fintype K] [CommRing L]
    (φ : K →+* L) (v : K → L) :
    (lagrangeInterp φ v).natDegree ≤ Fintype.card K - 1 ∧
      ∀ a : K, (lagrangeInterp φ v).eval (φ a) = v a := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  refine ⟨?_, fun a => ?_⟩
  · unfold lagrangeInterp
    nat_degree
  rw [lagrangeInterp, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single a]
  · simp [zero_pow (show Fintype.card K - 1 ≠ 0 by omega)]
  · intro a₀ _ ha₀
    have hpow : (φ a - φ a₀) ^ (Fintype.card K - 1) = 1 := by
      rw [← map_sub, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr ha₀.symm),
        map_one]
    simp [hpow]
  · simp

private theorem natDegree_le_of_vanishing_moments {K L : Type*} [Field K] [Fintype K] [CommRing L]
    (φ : K →+* L) {k : ℕ} (H : Polynomial L) (hdeg : H.natDegree ≤ Fintype.card K - 1)
    (hmoments : ∀ m : ℕ, m < k → ∑ a : K, H.eval (φ a) * (φ a) ^ m = 0) :
    H.natDegree ≤ Fintype.card K - 1 - k := by
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
  by_cases hdq : q - 1 < d
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hdq)
  · let m := q - 1 - d
    have hexp : (∑ a : K, H.eval (φ a) * (φ a) ^ m) = -H.coeff d := by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i ∈ Finset.range (H.natDegree + 1),
          (∑ a : K, (H.coeff i * (φ a) ^ i) * (φ a) ^ m) = if i = d then -H.coeff d else 0 := by
        intro i hi
        have hi_lt : i < H.natDegree + 1 := Finset.mem_range.mp hi
        simp_rw [mul_assoc, ← pow_add, ← Finset.mul_sum, ← map_pow, ← map_sum]
        rw [sum_pow_eq_neg_one_iff_eq (by omega) (by omega)]
        by_cases hid : i = d
        · rw [ite_eq_left (by omega), hid, map_neg, map_one, mul_neg, mul_one, ite_eq_left rfl]
        · rw [ite_eq_right (by omega), map_zero, mul_zero, ite_eq_right hid]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_not_le fun hle => hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
        rw [hzero, neg_zero]
    rw [hmoments m (by omega)] at hexp
    exact neg_eq_zero.mp hexp.symm

/-- Coefficient vector `u = H_k(ψ)⁻¹ *ᵥ rhs` of the degree-`k` Hankel-orthogonal monic
polynomial. -/
private noncomputable def hankelOrthoCoeff {L : Type*} [CommRing L] {q : ℕ}
    (aL ψ : Fin q → L) (k : ℕ) : Fin k → L :=
  (hankelGramMat aL ψ k)⁻¹ *ᵥ fun r : Fin k => ∑ s, ψ s * aL s ^ ((r : ℕ) + k)

/-- Monic degree-`k` polynomial orthogonal to `1, X, …, X^(k-1)` with respect to the weight `ψ`. -/
private noncomputable def hankelOrthoPoly {L : Type*} [CommRing L] {q : ℕ}
    (aL ψ : Fin q → L) (k : ℕ) : Polynomial L :=
  Polynomial.X ^ k - ∑ j : Fin k, Polynomial.C (hankelOrthoCoeff aL ψ k j) * Polynomial.X ^ (j : ℕ)

private theorem hankel_weighted_moment_eq_zero {L : Type*} [CommRing L] {q : ℕ}
    (aL ψ : Fin q → L) {k m : ℕ} (hm : m < k) (hdet : IsUnit (hankelGramMat aL ψ k).det) :
    ∑ s : Fin q, ψ s * (hankelOrthoPoly aL ψ k).eval (aL s) * aL s ^ m = 0 := by
  let rhs : Fin k → L := fun r => ∑ s, ψ s * aL s ^ ((r : ℕ) + k)
  let m' : Fin k := ⟨m, hm⟩
  have hHu : (hankelGramMat aL ψ k *ᵥ hankelOrthoCoeff aL ψ k) m' = rhs m' := by
    rw [hankelOrthoCoeff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hB_eval (s : Fin q) :
      (hankelOrthoPoly aL ψ k).eval (aL s) =
        aL s ^ k - ∑ j : Fin k, hankelOrthoCoeff aL ψ k j * aL s ^ (j : ℕ) := by
    dsimp only [hankelOrthoPoly]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom,
      map_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp
  have hsum_eq :
      (∑ s : Fin q, ψ s * (hankelOrthoPoly aL ψ k).eval (aL s) * aL s ^ m) =
        rhs m' - (hankelGramMat aL ψ k *ᵥ hankelOrthoCoeff aL ψ k) m' := by
    sum_ring [hB_eval, rhs, pow_add, Matrix.mulVec, dotProduct, hankelGramMat, Matrix.map_apply,
      Matrix.mul_apply, hankelMatLeft, hankelMatRight, Matrix.of_apply, map_sum, map_mul,
      eval_C, eval_X, m']
  rw [hsum_eq, hHu, sub_self]

/-- **Hankel–Nullstellensatz dual basis theorem** ([GrigorievKarpinski1998],
[GrigorievRazborov2000]): over any finite field `K` (`|K| = q`), there exist a unit character
weight `φ : K → (QuadExt K)ˣ` and monic polynomials `b k : Polynomial (QuadExt K)` of
degree `k` together with dual remainder polynomials `h k : Polynomial (QuadExt K)` of degree
at most `q - 1 - k` (`k < q`) satisfying `(b k).eval (quadEmbed K a) = (φ a : QuadExt K) *
(h k).eval (quadEmbed K a)` for all `a ∈ K`. -/
private theorem exists_dual_character_basis (K : Type u) [Field K] [Fintype K] :
    ∃ (φ : K → (QuadExt K)ˣ)
      (b h : Fin (Fintype.card K) → Polynomial (QuadExt K)),
      (∀ k, (b k).Monic ∧ (b k).natDegree = (k : ℕ)) ∧
      (∀ k, (h k).natDegree ≤ Fintype.card K - 1 - (k : ℕ)) ∧
      ∀ k a, (b k).eval (quadEmbed K a) = (φ a : QuadExt K) * (h k).eval (quadEmbed K a) := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let eK : Fin q ≃ K := (Fintype.equivFin K).symm
  let aL : Fin q → QuadExt K := fun s => quadEmbed K (eK s)
  obtain ⟨ψ, hψ_ne, hψ_hankel⟩ := exists_hankel_unit_weights K eK
  let φ : K → (QuadExt K)ˣ := fun a => (Units.mk0 (ψ (eK.symm a)) (hψ_ne _))⁻¹
  let mkB (k : Fin q) : Polynomial (QuadExt K) :=
    if (k : ℕ) = 0 then 1 else hankelOrthoPoly aL ψ k
  let mkH (k : Fin q) : Polynomial (QuadExt K) :=
    lagrangeInterp (quadEmbed K) fun a₀ => ψ (eK.symm a₀) * (mkB k).eval (quadEmbed K a₀)
  have hspec (k : Fin q) :
      (mkH k).natDegree ≤ Fintype.card K - 1 ∧
      ∀ a : K, (mkH k).eval (quadEmbed K a) = ψ (eK.symm a) * (mkB k).eval (quadEmbed K a) :=
    lagrange_interp_spec (quadEmbed K) fun a₀ =>
      ψ (eK.symm a₀) * (mkB k).eval (quadEmbed K a₀)
  refine ⟨φ, mkB, mkH, fun k => ?_, fun k => ?_, fun k a => ?_⟩
  · by_cases hk : (k : ℕ) = 0
    · simp only [mkB, hk, ↓reduceIte]
      exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    · simp only [mkB, hk, ↓reduceIte, hankelOrthoPoly]
      exact monic_X_pow_sub_sum (hankelOrthoCoeff aL ψ k)
  · refine natDegree_le_of_vanishing_moments (quadEmbed K) (mkH k) (hspec k).1 fun m hm => ?_
    have hk0 : (k : ℕ) ≠ 0 := by omega
    simp_rw [(hspec k).2]
    have hB : mkB k = hankelOrthoPoly aL ψ k := by
      dsimp only [mkB]
      exact ite_eq_right hk0
    rw [hB, ← Fintype.sum_equiv eK (fun s => ψ s * (hankelOrthoPoly aL ψ k).eval (aL s) * aL s ^ m)
      _ fun s => by simp [aL]]
    exact hankel_weighted_moment_eq_zero aL ψ hm
      (isUnit_iff_ne_zero.mpr (hψ_hankel k (by omega) (by omega)))
  · rw [(hspec k).2 a, ← mul_assoc]
    simp only [φ, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (hψ_ne _), one_mul]

/-- Canonical unit character weight `φ : K → (QuadExt K)ˣ` realizing the Grigoriev–Karpinski /
Grigoriev–Razborov Hankel dual basis over `QuadExt K`. -/
noncomputable def dualChar (K : Type u) [Field K] [Fintype K] : K → (QuadExt K)ˣ :=
  Classical.choose (exists_dual_character_basis K)

private noncomputable def dualBasisB (K : Type u) [Field K] [Fintype K] :
    Fin (Fintype.card K) → Polynomial (QuadExt K) :=
  Classical.choose (Classical.choose_spec (exists_dual_character_basis K))

private noncomputable def dualBasisH (K : Type u) [Field K] [Fintype K] :
    Fin (Fintype.card K) → Polynomial (QuadExt K) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_dual_character_basis K)))

private theorem dualBasisB_monic_natDegree (K : Type u) [Field K] [Fintype K]
    (k : Fin (Fintype.card K)) :
    (dualBasisB K k).Monic ∧ (dualBasisB K k).natDegree = (k : ℕ) :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_dual_character_basis K)))).1 k

private theorem dualBasisH_natDegree_le (K : Type u) [Field K] [Fintype K]
    (k : Fin (Fintype.card K)) :
    (dualBasisH K k).natDegree ≤ Fintype.card K - 1 - (k : ℕ) :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_dual_character_basis K)))).2.1 k

private theorem dualBasis_eval (K : Type u) [Field K] [Fintype K]
    (k : Fin (Fintype.card K)) (a : K) :
    (dualBasisB K k).eval (quadEmbed K a) =
      (dualChar K a : QuadExt K) * (dualBasisH K k).eval (quadEmbed K a) :=
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_dual_character_basis K)))).2.2 k a

/-- Over `F_2` (`|K| = 2`), the dual character takes distinct values at `0` and `1`. -/
theorem dualChar_zero_ne_one_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) :
    (dualChar K 0 : QuadExt K) ≠ (dualChar K 1 : QuadExt K) := by
  intro heq
  let i1 : Fin (Fintype.card K) := ⟨1, by omega⟩
  have hB := (dualBasisB_monic_natDegree K i1).1.eq_X_add_C (dualBasisB_monic_natDegree K i1).2
  have hH_deg : (dualBasisH K i1).natDegree = 0 := by
    have hle := dualBasisH_natDegree_le K i1
    have hval : (i1 : ℕ) = 1 := rfl
    omega
  have hH := Polynomial.eq_C_of_natDegree_eq_zero hH_deg
  have ev0 := dualBasis_eval K i1 0
  have ev1 := dualBasis_eval K i1 1
  rw [hB, hH, heq] at ev0
  rw [hB, hH] at ev1
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, map_zero, map_one,
    zero_add] at ev0 ev1
  exact one_ne_zero (by linear_combination ev1 - ev0 : (1 : QuadExt K) = 0)

/-! ### Tensor dual-basis span and degree-weighted monomial bound -/

private theorem linearIndependent_poly_eval_of_monic_natDegree {R : Type*} [CommSemiring R]
    {q : ℕ} (b : Fin q → Polynomial R) (hb : ∀ k : Fin q, (b k).Monic ∧ (b k).natDegree = k)
    (c : Fin q → R) (hc : ∑ k : Fin q, c k • b k = 0) : ∀ k : Fin q, c k = 0 := by
  classical
  by_contra hne
  push Not at hne
  let S : Finset (Fin q) := Finset.univ.filter fun k => c k ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ := S.max' hSne
  have hc_k₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hcoeff := congrArg (fun p : Polynomial R => p.coeff (k₀ : ℕ)) hc
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single k₀] at hcoeff
  · rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, ← (hb k₀).2, Polynomial.coeff_natDegree,
      (hb k₀).1.leadingCoeff, mul_one] at hcoeff
    exact hc_k₀ hcoeff
  · intro k _ hkne
    by_cases hck : c k = 0
    · simp [hck]
    · have hlt : (b k).natDegree < (k₀ : ℕ) := (hb k).2 ▸ lt_of_le_of_ne
        (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩))
        (Fin.val_ne_of_ne hkne)
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · simp

private theorem evalTail_eq_zero_of_tensor_sum_eq_zero (K : Type u) [Field K] [Fintype K]
    {m : ℕ} (c : (Fin (m + 1) → Fin (Fintype.card K)) → QuadExt K)
    (hc : (∑ d : Fin (m + 1) → Fin (Fintype.card K),
      c d • fun y : Fin (m + 1) → K =>
        ∏ i : Fin (m + 1), (dualBasisB K (d i)).eval (quadEmbed K (y i))) = 0)
    (yTail : Fin m → K) (k : Fin (Fintype.card K)) :
    (∑ d' : Fin m → Fin (Fintype.card K), c (Fin.cons k d') *
      ∏ i : Fin m, (dualBasisB K (d' i)).eval (quadEmbed K (yTail i))) = 0 := by
  classical
  let q := Fintype.card K
  let evalTail (j : Fin q) : QuadExt K :=
    ∑ d' : Fin m → Fin q, c (Fin.cons j d') *
      ∏ i : Fin m, (dualBasisB K (d' i)).eval (quadEmbed K (yTail i))
  let P : Polynomial (QuadExt K) := ∑ j : Fin q, evalTail j • dualBasisB K j
  have hP_deg : P.natDegree ≤ q - 1 := by
    have _ (j : Fin q) := (dualBasisB_monic_natDegree K j).2
    nat_degree
  have hP_roots (y₀ : K) : P.eval (quadEmbed K y₀) = 0 := by
    have hy := congrFun hc (Fin.cons y₀ yTail)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
    have hy' : (∑ p : Fin q × (Fin m → Fin q),
        c (Fin.cons p.1 p.2) * ((dualBasisB K p.1).eval (quadEmbed K y₀) *
          ∏ i : Fin m, (dualBasisB K (p.2 i)).eval (quadEmbed K (yTail i)))) = 0 :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin q)) _ _ fun p => by
        simp [Fin.prod_univ_succ]).trans hy
    rw [Fintype.sum_prod_type] at hy'
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
    convert hy' using 1
    sum_ring [evalTail]
  have hP_zero : P = 0 := by
    by_contra hPne
    have hle := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (s := (Finset.univ : Finset K))
      hPne (quadEmbed_injective K).injOn fun y₀ _ => hP_roots y₀
    have hq : 2 ≤ q := Fintype.one_lt_card
    rw [Finset.card_univ] at hle
    omega
  exact linearIndependent_poly_eval_of_monic_natDegree (dualBasisB K)
    (dualBasisB_monic_natDegree K) evalTail hP_zero k

private theorem linearIndependent_tensor_dualBasis (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    LinearIndependent (QuadExt K)
      (fun (d : Fin m → Fin (Fintype.card K)) (y : Fin m → K) =>
        ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y i))) := by
  classical
  induction m with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro c hc d
    have h0 := congrFun hc Fin.elim0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.prod_univ_zero, mul_one] at h0
    rwa [Finset.sum_eq_single d (fun d' _ hd' => absurd (Subsingleton.elim d' d) hd')
      (fun h => absurd (Finset.mem_univ d) h)] at h0
  | succ m ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc d
    have hcoeff_cons := Fintype.linearIndependent_iff.mp ih (fun d' => c (Fin.cons (d 0) d'))
      (funext fun yTail => by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          evalTail_eq_zero_of_tensor_sum_eq_zero K c hc yTail (d 0)) (Fin.tail d)
    simpa [Fin.cons_self_tail] using hcoeff_cons

open Cslib.FieldTheory.Finite
  (redExp redExp_zero redExp_le redExp_le_self reducePolyExponents eval_reducePolyExponents) in
private theorem lowDegree_eval_mem_monomSpan (K : Type u) [Field K] [Fintype K]
    {m D : ℕ} (G : Finset (Fin m → K)) (P : MvPolynomial (Fin m) (QuadExt K))
    (hPdeg : 2 * P.totalDegree ≤ (Fintype.card K - 1) * m + 2 * D) :
    (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) P) ∈
      Submodule.span (QuadExt K) (Set.range fun d :
        Finset.univ.filter (fun d : Fin m → Fin (Fintype.card K) =>
          2 * (∑ i : Fin m, (d i : ℕ)) ≤ (Fintype.card K - 1) * m + 2 * D) =>
        fun y : G => ∏ i : Fin m, quadEmbed K (y.val i) ^ (d.val i : ℕ)) := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let redMap : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) := Finsupp.mapRange (redExp q) (redExp_zero q)
  have hfun_eq : (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) P) =
      ∑ e ∈ P.support, P.coeff e •
        fun y : G => ∏ i : Fin m, quadEmbed K (y.val i) ^ (redMap e i) := by
    ext y
    rw [← eval_reducePolyExponents (quadEmbed K) P y.val]
    simp only [reducePolyExponents, map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun e _ => by rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hfun_eq]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  have he_deg : e.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree he
  have hred_lt (i : Fin m) : redMap e i < q := by
    have := redExp_le (n := e i) (show 1 < q by omega)
    simp only [redMap, Finsupp.mapRange_apply]
    omega
  refine Submodule.subset_span ⟨⟨fun i => ⟨redMap e i, hred_lt i⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
  have hsum_le : ∑ i : Fin m, redMap e i ≤ e.degree := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_le_sum fun i _ => by simpa [redMap] using redExp_le_self q (e i)
  dsimp only [q] at hPdeg ⊢
  omega

private theorem tensorB_mem_monomSpan (K : Type u) [Field K] [Fintype K]
    {m D : ℕ} (G : Finset (Fin m → K)) (Q : MvPolynomial (Fin m) (QuadExt K))
    (hQ_deg : Q.totalDegree ≤ D)
    (hQ_eq : ∀ y ∈ G, (∏ i : Fin m, (dualChar K (y i) : QuadExt K)) =
      MvPolynomial.eval (fun i => quadEmbed K (y i)) Q)
    (d : Fin m → Fin (Fintype.card K)) :
    (fun y : G => ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y.val i))) ∈
      Submodule.span (QuadExt K) (Set.range fun d :
        Finset.univ.filter (fun d : Fin m → Fin (Fintype.card K) =>
          2 * (∑ i : Fin m, (d i : ℕ)) ≤ (Fintype.card K - 1) * m + 2 * D) =>
        fun y : G => ∏ i : Fin m, quadEmbed K (y.val i) ^ (d.val i : ℕ)) := by
  classical
  let q := Fintype.card K
  have haeval_eval (i : Fin m) (p : Polynomial (QuadExt K)) (y : Fin m → K) :
      MvPolynomial.eval (fun j => quadEmbed K (y j))
        (Polynomial.aeval (X i : MvPolynomial (Fin m) (QuadExt K)) p) =
      p.eval (quadEmbed K (y i)) := by
    simpa [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_id] using
      (Polynomial.aeval_algHom_apply
        (MvPolynomial.aeval (R := QuadExt K) (fun j => quadEmbed K (y j))) (X i) p).symm
  have haeval_deg (i : Fin m) (p : Polynomial (QuadExt K)) :
      (Polynomial.aeval (X i : MvPolynomial (Fin m) (QuadExt K)) p).totalDegree ≤ p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range]
    total_degree
  by_cases hlow : 2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m
  · let Pb := ∏ i : Fin m,
      Polynomial.aeval (X i : MvPolynomial (Fin m) (QuadExt K)) (dualBasisB K (d i))
    have hPb_deg : 2 * Pb.totalDegree ≤ (q - 1) * m + 2 * D := by
      have h1 : Pb.totalDegree ≤ ∑ i : Fin m, (d i : ℕ) := by
        total_degree [fun i => (haeval_deg i _).trans_eq (dualBasisB_monic_natDegree K (d i)).2]
      omega
    have hPb_eq : (fun y : G => ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y.val i))) =
        (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) Pb) :=
      funext fun y => by simp [Pb, map_prod, haeval_eval]
    rw [hPb_eq]
    exact lowDegree_eval_mem_monomSpan K G Pb hPb_deg
  · let Ph := Q * ∏ i : Fin m,
      Polynomial.aeval (X i : MvPolynomial (Fin m) (QuadExt K)) (dualBasisH K (d i))
    have hPh_deg : 2 * Ph.totalDegree ≤ (q - 1) * m + 2 * D := by
      have hsum_le : (∑ i : Fin m, (q - 1 - (d i : ℕ))) + (∑ i : Fin m, (d i : ℕ)) =
          (q - 1) * m := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ =>
          Nat.sub_add_cancel (Nat.le_sub_one_of_lt (d i).isLt)]
        simp [q, mul_comm]
      have h1 : Ph.totalDegree ≤ D + ∑ i : Fin m, (q - 1 - (d i : ℕ)) := by
        total_degree [fun i =>
          ((haeval_deg i _).trans (dualBasisH_natDegree_le K (d i)) : _ ≤ q - 1 - (d i : ℕ))]
      omega
    have hPh_eq : (fun y : G => ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y.val i))) =
        (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) Ph) := funext fun y => by
      simp only [Ph, map_mul, ← hQ_eq y.val y.property, map_prod, haeval_eval,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => dualBasis_eval K (d i) (y.val i)
    rw [hPh_eq]
    exact lowDegree_eval_mem_monomSpan K G Ph hPh_deg

/-- **Tensor dual-basis span & polynomial degree-weighted bound**: on any subset `G ⊆ K ^ m`
where `y ↦ ∏ i, (dualChar K (y i) : QuadExt K)` agrees with a polynomial `Q : MvPolynomial (Fin m)
(QuadExt K)` of `totalDegree ≤ D`, the cardinality `G.card` is bounded above by the number of
`q`-ary exponent tuples `d : Fin m → Fin q` satisfying
`2 * ∑ i, (d i : ℕ) ≤ (q - 1) * m + 2 * D`. -/
theorem card_good_le_bounded_degree_monoms (K : Type u) [Field K] [Fintype K]
    (m D : ℕ) (G : Finset (Fin m → K)) (Q : MvPolynomial (Fin m) (QuadExt K))
    (hQ_deg : Q.totalDegree ≤ D)
    (hQ_eq : ∀ y ∈ G, (∏ i : Fin m, (dualChar K (y i) : QuadExt K)) =
      MvPolynomial.eval (fun i => quadEmbed K (y i)) Q) :
    G.card ≤ (Finset.univ.filter fun d : Fin m → Fin (Fintype.card K) =>
      2 * (∑ i : Fin m, (d i : ℕ)) ≤ (Fintype.card K - 1) * m + 2 * D).card := by
  classical
  let q := Fintype.card K
  let L := QuadExt K
  let goodMonoms : Finset (Fin m → Fin q) := Finset.univ.filter fun d =>
    2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * D
  let monomVec (d : goodMonoms) (y : G) : L :=
    ∏ i : Fin m, quadEmbed K (y.val i) ^ (d.val i : ℕ)
  have hV_top : Submodule.span L (Set.range monomVec) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let tensorB : (Fin m → Fin q) → (Fin m → K) → L := fun d y =>
      ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y i))
    have hspan_top : Submodule.span L (Set.range tensorB) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card (linearIndependent_tensor_dualBasis K m)]
      simp [Module.finrank_fintype_fun_eq_card]
    let fext : (Fin m → K) → L := fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0
    obtain ⟨coeffF, hcoeffF⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp
      (hspan_top ▸ Submodule.mem_top : fext ∈ Submodule.span L (Set.range tensorB))
    have hf_eq : f = ∑ d : Fin m → Fin q, coeffF d • (fun y : G => tensorB d y.val) := by
      ext y
      simpa [fext, y.property] using (congrFun hcoeffF y.val).symm
    rw [hf_eq]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _
      (tensorB_mem_monomSpan K G Q hQ_deg hQ_eq d)
  have h1 := (finrank_span_le_card (R := L) (Set.range monomVec)).trans
    ((Set.toFinset_range monomVec).symm ▸ Finset.card_image_le)
  rw [hV_top, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  simpa [Fintype.card_coe] using h1

end HankelDualBasis

end Cslib.Circuits.Arithmetic.DepthThreeFiniteField
