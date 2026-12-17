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
import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField.RankSplitting
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentReduction
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Combinatorics.Nullstellensatz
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

private theorem exists_non_vieta_pair (K : Type u) [Field K] [Finite K] :
    ∃ b c : K, ∀ r₁ r₂ : K, (-(r₁ + r₂), r₁ * r₂) ≠ (b, c) := by
  classical
  let _inst : Fintype K := Fintype.ofFinite K
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  -- Split `K × K` into diagonal and off-diagonal pairs under the Vieta map `f`.
  let f : K × K → K × K := fun p => (-(p.1 + p.2), p.1 * p.2)
  let diag : Finset (K × K) := Finset.univ.filter fun p => p.1 = p.2
  let off : Finset (K × K) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hdiag_le : diag.card ≤ Fintype.card K := by
    have hinj : Set.InjOn Prod.fst (diag : Set (K × K)) := fun p₁ hp₁ p₂ hp₂ hfst => by
      have h₁ := (Finset.mem_filter.mp hp₁).2
      have h₂ := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext hfst (h₁.symm.trans (hfst.trans h₂))
    exact (Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj).trans_eq
      Finset.card_univ
  have hsplit_card : diag.card + off.card = Fintype.card K * Fintype.card K := by
    rw [← Fintype.card_prod, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p : K × K => p.1 = p.2)
  -- Each off-diagonal fiber contains both `p` and `p.swap`, so `2 * |f(off)| ≤ |off|`.
  have hoff_card : 2 * (off.image f).card ≤ off.card := by
    have hfib : off.card = ∑ y ∈ off.image f, (off.filter fun p => f p = y).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => Finset.mem_image_of_mem f hp
    calc 2 * (off.image f).card
        = ∑ _y ∈ off.image f, 2 := by simp [mul_comm]
      _ ≤ ∑ y ∈ off.image f, (off.filter fun p => f p = y).card := by
          refine Finset.sum_le_sum fun y hy => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          have hswap_mem : p.swap ∈ off := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
          have hswap_eq : f p.swap = f p := by ext <;> simp [f, add_comm, mul_comm]
          have hpair_ne : p ≠ p.swap := fun h => hne (congrArg Prod.fst h)
          calc 2 = ({p, p.swap} : Finset (K × K)).card := (Finset.card_pair hpair_ne).symm
            _ ≤ (off.filter fun r => f r = f p).card := by
                refine Finset.card_le_card fun r hr => ?_
                rcases Finset.mem_insert.mp hr with rfl | hr'
                · exact Finset.mem_filter.mpr ⟨hp, rfl⟩
                · rw [Finset.mem_singleton.mp hr']
                  exact Finset.mem_filter.mpr ⟨hswap_mem, hswap_eq⟩
      _ = off.card := hfib.symm
  -- Total image size is at most `(q + q^2) / 2 < q^2`, leaving a missed pair `(b, c)`.
  have himg_union : Finset.univ.image f ⊆ diag.image f ∪ off.image f := by
    intro y hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
    by_cases h : p.1 = p.2
    · exact Finset.mem_union_left _
        (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have himg_card_le : (Finset.univ.image f).card ≤ (diag.image f).card + (off.image f).card := by
    finset_card [himg_union]
  have himg_lt : (Finset.univ.image f).card < Fintype.card (K × K) := by
    have hdiag_img : (diag.image f).card ≤ diag.card := Finset.card_image_le
    have h4 : Fintype.card K + Fintype.card K * Fintype.card K <
        2 * (Fintype.card K * Fintype.card K) := by nlinarith
    rw [Fintype.card_prod]
    omega
  obtain ⟨⟨b, c⟩, -, hbc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa using himg_lt : (Finset.univ.image f).card < (Finset.univ : Finset (K × K)).card)
  exact ⟨b, c, fun r₁ r₂ h => hbc (Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_univ _, h⟩)⟩

private theorem irreducible_quadratic_of_no_root {K : Type u} [Field K] (b c : K)
    (hno_root : ∀ r : K,
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).eval r ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
  let P : Polynomial K := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hP_natDeg : P.natDegree = 2 := by
    dsimp only [P]
    compute_degree!
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have isUnit_of_deg0 : ∀ {A : Polynomial K}, A ≠ 0 → A.natDegree = 0 → IsUnit A := fun hne h0 => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
  rw [irreducible_iff]
  refine ⟨fun hu => absurd (Polynomial.natDegree_eq_zero_of_isUnit hu ▸ hP_natDeg) (by decide),
    fun A B hAB => ?_⟩
  have hA_ne : A ≠ 0 := fun h => hP_ne <| by
    dsimp only [P]
    rw [hAB, h, zero_mul]
  have hB_ne : B ≠ 0 := fun h => hP_ne <| by
    dsimp only [P]
    rw [hAB, h, mul_zero]
  have hdeg_sum : A.natDegree + B.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hP_natDeg]
  -- If neither factor has degree `0`, `A` has degree `1` and provides a root of `P`.
  rcases Nat.eq_zero_or_pos A.natDegree with hA0 | hApos
  · exact Or.inl (isUnit_of_deg0 hA_ne hA0)
  · rcases Nat.eq_zero_or_pos B.natDegree with hB0 | hBpos
    · exact Or.inr (isUnit_of_deg0 hB_ne hB0)
    · have hA1 : A.natDegree = 1 := by omega
      have hlc : A.coeff 1 ≠ 0 := by
        rw [← hA1]
        exact Polynomial.leadingCoeff_ne_zero.mpr hA_ne
      have hA_eq : A = Polynomial.C (A.coeff 1) * Polynomial.X + Polynomial.C (A.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show A.natDegree < n + 2 by omega)]
      let r : K := -(A.coeff 0) * (A.coeff 1)⁻¹
      have hAr :
          (Polynomial.C (A.coeff 1) * Polynomial.X + Polynomial.C (A.coeff 0)).eval r = 0 := by
        dsimp only [r]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hlc]
        ring
      exact absurd (by rw [hAB, Polynomial.eval_mul, hA_eq, hAr, zero_mul]) (hno_root r)

private theorem exists_irreducible_quadratic (K : Type u) [Field K] [Finite K] :
    ∃ b c : K, Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
  obtain ⟨b, c, hbc⟩ := exists_non_vieta_pair K
  refine ⟨b, c, irreducible_quadratic_of_no_root b c fun r hr => hbc r (-b - r) ?_⟩
  ext
  · simp
  · simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C] at hr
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
  have hval :
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 0 : ℕ) = 0 := rfl
  rw [hval, pow_zero]

private theorem quadPB_basis_one (K : Type u) [Field K] [Fintype K] :
    (quadPB K).basis
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 1) =
      quadAlpha K := by
  rw [(quadPB K).basis_eq_pow]
  have hval :
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 1 : ℕ) = 1 := rfl
  rw [hval, pow_one]
  rfl

/-- Every element `z : QuadExt K` decomposes as `quadCoord0 K z + quadAlpha K * quadCoord1 K z`. -/
theorem quad_decomp (K : Type u) [Field K] [Fintype K] (z : QuadExt K) :
    z = quadEmbed K (quadCoord0 K z) + quadAlpha K * quadEmbed K (quadCoord1 K z) := by
  let pb := quadPB K
  let e : Fin pb.dim ≃ Fin 2 := finCongr (natDegree_quadPoly K)
  have hsum' : z = pb.basis.repr z (e.symm 0) • pb.basis (e.symm 0) +
      pb.basis.repr z (e.symm 1) • pb.basis (e.symm 1) := by
    have heq := ((Fintype.sum_equiv e.symm
      (fun j : Fin 2 => pb.basis.repr z (e.symm j) • pb.basis (e.symm j))
      (fun i : Fin pb.dim => pb.basis.repr z i • pb.basis i)
      (fun _ => rfl)).trans (pb.basis.sum_repr z)).symm
    rw [Fin.sum_univ_two] at heq
    exact heq
  have hc0 : quadCoord0 K z = pb.basis.repr z (e.symm 0) := rfl
  have hc1 : quadCoord1 K z = pb.basis.repr z (e.symm 1) := rfl
  rw [hc0, hc1]
  conv_lhs => rw [hsum']
  dsimp only [pb, e]
  rw [quadPB_basis_zero K, quadPB_basis_one K, Algebra.smul_def, Algebra.smul_def, mul_one,
    mul_comm (quadAlpha K)]
  rfl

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
  have hlin (v : QuadExt K) (i : Fin 2) : quadLinEquiv K v i = pb.basis.repr v (e.symm i) := rfl
  constructor
  · change quadLinEquiv K (quadEmbed K a + quadAlpha K * quadEmbed K b) 0 = a
    rw [hlin, hrepr]
    simp
  · change quadLinEquiv K (quadEmbed K a + quadAlpha K * quadEmbed K b) 1 = b
    rw [hlin, hrepr]
    simp

end QuadraticExtension

/-! ### Cauchy–Binet Hankel Nullstellensatz and dual character basis -/

section HankelDualBasis

private noncomputable def hankelMatLeft (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    Matrix (Fin k) (Fin (Fintype.card K)) (MvPolynomial (Fin (Fintype.card K)) (QuadExt K)) :=
  Matrix.of fun i s => C (aL s ^ (i : ℕ)) * X s

private noncomputable def hankelMatRight (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    Matrix (Fin (Fintype.card K)) (Fin k) (MvPolynomial (Fin (Fintype.card K)) (QuadExt K)) :=
  Matrix.of fun s j => C (aL s ^ (j : ℕ))

private noncomputable def hankelDetPoly (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    MvPolynomial (Fin (Fintype.card K)) (QuadExt K) :=
  (hankelMatLeft K aL k * hankelMatRight K aL k).det

private noncomputable def subsetMonom {q k : ℕ} (s : Set.powersetCard (Fin q) k) : Fin q →₀ ℕ :=
  ∑ a : Fin k, Finsupp.single ((ofFinEmbEquiv.symm s) a) 1

private theorem subsetMonom_apply {q k : ℕ} (s : Set.powersetCard (Fin q) k) (j : Fin q) :
    subsetMonom s j = if j ∈ s.val then 1 else 0 := by
  classical
  unfold subsetMonom
  rw [sum_apply]
  let emb := ofFinEmbEquiv.symm s
  by_cases hj : j ∈ s.val
  · have hmem : j ∈ Set.range emb := (mem_range_ofFinEmbEquiv_symm_iff_mem s j).mpr hj
    obtain ⟨a₀, ha₀⟩ := hmem
    have hite : (if j ∈ s.val then (1 : ℕ) else 0) = 1 := by simp [hj]
    rw [hite,
      Finset.sum_eq_single a₀ (fun a _ ha => by
        simp only [Finsupp.single_apply, ite_eq_right_iff]
        intro h
        exact absurd (emb.injective (h.symm.trans ha₀.symm)) ha)
        (fun h => absurd (Finset.mem_univ a₀) h)]
    simp [emb, ha₀]
  · have hite : (if j ∈ s.val then (1 : ℕ) else 0) = 0 := by simp [hj]
    rw [hite]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Finsupp.single_apply, ite_eq_right_iff]
    intro h
    exact absurd ((mem_range_ofFinEmbEquiv_symm_iff_mem s j).mp ⟨a, h.symm⟩) hj

private theorem subsetMonom_degree {q k : ℕ} (s : Set.powersetCard (Fin q) k) :
    (subsetMonom s).degree = k := by
  simp only [subsetMonom, map_sum, Finsupp.degree_single]
  simp

private noncomputable def prefixSubset {q k : ℕ} (hk : k ≤ q) : Set.powersetCard (Fin q) k :=
  ofFinEmbEquiv ⟨Fin.castLEEmb hk, fun {a b} => by
    simp only [Fin.castLEEmb_apply, Fin.le_def, Fin.val_castLE]⟩

private theorem mem_prefixSubset_iff {q k : ℕ} (hk : k ≤ q) (j : Fin q) :
    j ∈ (prefixSubset hk).val ↔ (j : ℕ) < k := by
  change j ∈ prefixSubset hk ↔ _
  rw [prefixSubset, mem_ofFinEmbEquiv_iff_mem_range]
  simp only [Set.mem_range, RelEmbedding.coe_mk, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.isLt
  · intro hj
    exact ⟨⟨j, hj⟩, rfl⟩

private theorem subsetMonom_lex_lt_prefix {q k : ℕ} (hk : k ≤ q)
    {s : Set.powersetCard (Fin q) k} (hs : s ≠ prefixSubset hk) :
    subsetMonom s ≺[MonomialOrder.lex] subsetMonom (prefixSubset hk) := by
  classical
  have hset_ne : s.val ≠ (prefixSubset hk).val := fun h => hs (Subtype.ext h)
  have hnot_sub : ¬((prefixSubset hk).val ⊆ s.val) := fun hsub =>
    hset_ne (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
  have hne : ((prefixSubset hk).val \ s.val).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub
  let j₀ : Fin q := ((prefixSubset hk).val \ s.val).min' hne
  have hj₀_mem := Finset.min'_mem _ hne
  have hj₀_lt : (j₀ : ℕ) < k := (mem_prefixSubset_iff hk j₀).mp (Finset.mem_sdiff.mp hj₀_mem).1
  have hj₀_not_s : j₀ ∉ s.val := (Finset.mem_sdiff.mp hj₀_mem).2
  rw [MonomialOrder.lex_lt_iff]
  refine ⟨j₀, fun i hi => ?_, ?_⟩
  · have hi_lt : (i : ℕ) < k := lt_trans hi hj₀_lt
    have hi_pre : i ∈ (prefixSubset hk).val := (mem_prefixSubset_iff hk i).mpr hi_lt
    have hi_not_diff : i ∉ (prefixSubset hk).val \ s.val := fun h =>
      not_le_of_gt hi (Finset.min'_le _ i h)
    have hi_s : i ∈ s.val := by
      by_contra hns
      exact hi_not_diff (Finset.mem_sdiff.mpr ⟨hi_pre, hns⟩)
    simp [subsetMonom_apply, hi_s, hi_pre]
  · have hj₀_pre : j₀ ∈ (prefixSubset hk).val := (mem_prefixSubset_iff hk j₀).mpr hj₀_lt
    simp [subsetMonom_apply, hj₀_not_s, hj₀_pre]

/-- Product of all `q - 1` leading Hankel determinant polynomials `∏_{k=1}^{q-1} det(H_k)`. -/
private noncomputable def hankelProdPoly (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) :
    MvPolynomial (Fin (Fintype.card K)) (QuadExt K) :=
  ∏ k ∈ Finset.Icc 1 (Fintype.card K - 1), hankelDetPoly K aL k

/-- Lexicographic leading exponent of `hankelProdPoly`: the sum of prefix indicator monomials
for `1 ≤ k ≤ q - 1`. -/
private noncomputable def hankelLeadMonom (q : ℕ) : Fin q →₀ ℕ :=
  ∑ k ∈ Finset.Icc 1 (q - 1), if hk : k ≤ q then subsetMonom (prefixSubset hk) else 0

private theorem hankelDetPoly_eq_sum (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    hankelDetPoly K aL k = ∑ s : Set.powersetCard (Fin (Fintype.card K)) k,
      monomial (subsetMonom s)
        ((Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s) a))).det ^ 2) := by
  classical
  -- Expand the `k × k` Hankel determinant by Cauchy–Binet over `k`-subsets of `Fin q`.
  rw [hankelDetPoly, Matrix.det_mul_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun s _ => ?_
  let emb := ofFinEmbEquiv.symm s
  let v : Fin k → QuadExt K := fun a => aL (emb a)
  let V : Matrix (Fin k) (Fin k) (QuadExt K) := Matrix.vandermonde v
  have hW : (hankelMatRight K aL k).submatrix emb id = V.map C := by
    ext a j
    simp [hankelMatRight, V, Matrix.vandermonde_apply, v]
  have hM : (hankelMatLeft K aL k).submatrix id emb =
      Vᵀ.map C * Matrix.diagonal (fun a => X (emb a)) := by
    ext i a
    rw [Matrix.submatrix_apply, hankelMatLeft, Matrix.of_apply, id_eq, Matrix.mul_apply]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [V, Matrix.vandermonde_apply, v]
  have hVdet : (V.map (C : QuadExt K →+* MvPolynomial (Fin (Fintype.card K)) (QuadExt K))).det =
      C V.det :=
    (RingHom.map_det (C : QuadExt K →+* MvPolynomial (Fin (Fintype.card K)) (QuadExt K)) V).symm
  have hVt : Vᵀ.map (C : QuadExt K →+* MvPolynomial (Fin (Fintype.card K)) (QuadExt K)) =
      (V.map C)ᵀ := rfl
  rw [hM, hW, Matrix.det_mul, Matrix.det_diagonal, hVt, Matrix.det_transpose, hVdet]
  -- Convert the diagonal product `∏ a, X (emb a)` into `monomial (subsetMonom s) 1`.
  have hprod : (∏ a : Fin k, (X (emb a) : MvPolynomial (Fin (Fintype.card K)) (QuadExt K))) =
      monomial (subsetMonom s) 1 := by
    simp only [subsetMonom]
    have hgen : ∀ S : Finset (Fin k),
        (∏ a ∈ S, (X (emb a) : MvPolynomial (Fin (Fintype.card K)) (QuadExt K))) =
          monomial (∑ a ∈ S, Finsupp.single (emb a) 1) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        change monomial (Finsupp.single (emb a) 1) (1 : QuadExt K) *
            monomial (∑ b ∈ T, Finsupp.single (emb b) 1) 1 = _
        rw [MvPolynomial.monomial_mul_monomial, one_mul]
    exact hgen Finset.univ
  rw [hprod]
  calc (C V.det * monomial (subsetMonom s) 1) * C V.det
      = C (V.det * V.det) * monomial (subsetMonom s) 1 := by
          rw [map_mul]
          ring
    _ = monomial (subsetMonom s) (V.det ^ 2) := by
          rw [C_mul_monomial, mul_one, sq]

private theorem hankelDetPoly_lex_degree_leadingCoeff (K : Type u) [Field K] [Fintype K]
    {aL : Fin (Fintype.card K) → QuadExt K} (haL_inj : Function.Injective aL)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card K) :
    MonomialOrder.lex.degree (hankelDetPoly K aL k) = subsetMonom (prefixSubset hk) ∧
      MonomialOrder.lex.leadingCoeff (hankelDetPoly K aL k) ≠ 0 := by
  classical
  let m : MonomialOrder (Fin (Fintype.card K)) := MonomialOrder.lex
  let s₀ := prefixSubset hk
  let term : Set.powersetCard (Fin (Fintype.card K)) k →
      MvPolynomial (Fin (Fintype.card K)) (QuadExt K) := fun s =>
    monomial (subsetMonom s)
      ((Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s) a))).det ^ 2)
  have hH_eq : hankelDetPoly K aL k = term s₀ + ∑ s ∈ Finset.univ.erase s₀, term s := by
    rw [hankelDetPoly_eq_sum]
    exact (Finset.add_sum_erase Finset.univ term (Finset.mem_univ s₀)).symm
  -- The prefix subset `s₀` has nonzero squared Vandermonde determinant.
  have hcoeff0 :
      (Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s₀) a))).det ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact haL_inj.comp (ofFinEmbEquiv.symm s₀).injective
  have hm_t0_deg : m.degree (term s₀) = subsetMonom s₀ := by
    dsimp only [term]
    rw [MonomialOrder.degree_monomial, ite_eq_right_iff]
    exact fun h => absurd h hcoeff0
  have hm_t0_lc : m.leadingCoeff (term s₀) =
      (Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s₀) a))).det ^ 2 := by
    simp [MonomialOrder.leadingCoeff, hm_t0_deg, term]
  -- Every other `k`-subset yields a strictly smaller monomial in lexicographic order.
  have hrest_lt : m.degree (∑ s ∈ Finset.univ.erase s₀, term s) ≺[m] m.degree (term s₀) := by
    rw [hm_t0_deg]
    have hne0 : m.toSyn (subsetMonom s₀) ≠ ⊥ := by
      intro hbot
      have h0 : subsetMonom s₀ = 0 := m.toSyn.injective (hbot.trans (map_zero m.toSyn).symm)
      have hdeg := congrArg Finsupp.degree h0
      rw [subsetMonom_degree, map_zero] at hdeg
      omega
    have hsup : (Finset.univ.erase s₀).sup (fun s => m.toSyn (m.degree (term s))) <
        m.toSyn (subsetMonom s₀) := by
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hne0)]
      intro s hs
      have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
      have hmono := MonomialOrder.degree_monomial_le (m := m) (d := subsetMonom s)
        ((Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s) a))).det ^ 2)
      exact lt_of_le_of_lt hmono (subsetMonom_lex_lt_prefix hk hne)
    exact lt_of_le_of_lt m.degree_sum_le hsup
  rw [hH_eq, MonomialOrder.degree_add_of_lt hrest_lt, MonomialOrder.leadingCoeff_add_of_lt hrest_lt]
  exact ⟨hm_t0_deg, hm_t0_lc ▸ hcoeff0⟩

private theorem hankelDetPoly_totalDegree_le (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    (hankelDetPoly K aL k).totalDegree ≤ k := by
  total_degree [hankelDetPoly_eq_sum]
  exact (subsetMonom_degree _).le

private theorem hankelProd_coeff_totalDegree (K : Type u) [Field K] [Fintype K]
    {aL : Fin (Fintype.card K) → QuadExt K} (haL_inj : Function.Injective aL) :
    (hankelProdPoly K aL).coeff (hankelLeadMonom (Fintype.card K)) ≠ 0 ∧
      (hankelProdPoly K aL).totalDegree = (hankelLeadMonom (Fintype.card K)).degree := by
  classical
  let q := Fintype.card K
  let m : MonomialOrder (Fin q) := MonomialOrder.lex
  let Hk : ℕ → MvPolynomial (Fin q) (QuadExt K) := fun k => hankelDetPoly K aL k
  let I := Finset.Icc 1 (q - 1)
  have hnz_div : ∀ k ∈ I, m.leadingCoeff (Hk k) ∈ nonZeroDivisors (QuadExt K) := fun k hk => by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact mem_nonZeroDivisors_of_ne_zero
      (hankelDetPoly_lex_degree_leadingCoeff K haL_inj hk1 (by omega)).2
  have hdeg_prod : m.degree (hankelProdPoly K aL) = hankelLeadMonom q := by
    rw [hankelProdPoly, hankelLeadMonom, MonomialOrder.degree_prod_of_mem_nonZeroDivisors hnz_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    simpa [Hk, m, show k ≤ q by omega] using
      (hankelDetPoly_lex_degree_leadingCoeff K haL_inj hk1 (by omega)).1
  have hcoeff_prod : (hankelProdPoly K aL).coeff (hankelLeadMonom q) ≠ 0 := by
    rw [← hdeg_prod]
    change m.leadingCoeff (hankelProdPoly K aL) ≠ 0
    rw [hankelProdPoly, MonomialOrder.leadingCoeff_prod_of_mem_nonZeroDivisors hnz_div]
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact (hankelDetPoly_lex_degree_leadingCoeff K haL_inj hk1 (by omega)).2
  refine ⟨hcoeff_prod, le_antisymm ?_
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_prod))⟩
  have := hankelDetPoly_totalDegree_le K aL
  rw [hankelProdPoly, hankelLeadMonom]
  total_degree
  rw [map_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ Fintype.card K := by
    have hk2 := (Finset.mem_Icc.mp hk).2
    omega
  simp [hk_le, subsetMonom_degree]

/-- Evaluated `k × k` weighted Hankel Gram matrix `H_k(ψ)` at points `quadEmbed (eK s)`. -/
private noncomputable def hankelGramMat (K : Type u) [Field K] [Fintype K]
    (eK : Fin (Fintype.card K) ≃ K) (ψ : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    Matrix (Fin k) (Fin k) (QuadExt K) :=
  (hankelMatLeft K (fun s => quadEmbed K (eK s)) k *
    hankelMatRight K (fun s => quadEmbed K (eK s)) k).map (MvPolynomial.eval ψ)

private theorem exists_hankel_unit_weights (K : Type u) [Field K] [Fintype K]
    (eK : Fin (Fintype.card K) ≃ K) :
    ∃ ψ : Fin (Fintype.card K) → QuadExt K,
      (∀ s, ψ s ≠ 0) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card K - 1 → (hankelGramMat K eK ψ k).det ≠ 0 := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let aL : Fin q → QuadExt K := fun s => quadEmbed K (eK s)
  have haL_inj : Function.Injective aL := (quadEmbed_injective K).comp eK.injective
  obtain ⟨hcoeff_prod, hdeg_eq⟩ := hankelProd_coeff_totalDegree K haL_inj
  -- Each exponent of `hankelLeadMonom q` is at most `q - 1 < q ^ 2 - 1 = |(QuadExt K)ˣ|`.
  let S : Fin q → Finset (QuadExt K) := fun _ => Finset.univ.erase 0
  have hdtot_lt (s : Fin q) : hankelLeadMonom q s < #(S s) := by
    have hS_card : #(S s) = q * q - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : QuadExt K)), card_quadExt, q, sq]
    have hle1 : hankelLeadMonom q s ≤ q - 1 := calc
      hankelLeadMonom q s =
          ∑ k ∈ Finset.Icc 1 (q - 1),
            (if hk : k ≤ q then subsetMonom (prefixSubset hk) else 0) s :=
        by rw [hankelLeadMonom, sum_apply]
      _ ≤ ∑ _k ∈ Finset.Icc 1 (q - 1), 1 := Finset.sum_le_sum fun k hk => by
          have hk2 := (Finset.mem_Icc.mp hk).2
          have hk_le : k ≤ q := by omega
          simp only [hk_le, ↓reduceDIte, subsetMonom_apply]
          split_ifs <;> omega
      _ = q - 1 := by simp [Nat.card_Icc]
    have hq_sq : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
    omega
  -- Apply Alon's Combinatorial Nullstellensatz to find nonzero weights avoiding all Hankel minors.
  obtain ⟨ψ, hψS, hψ_ne⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    (hankelProdPoly K aL) (hankelLeadMonom q) hcoeff_prod hdeg_eq S hdtot_lt
  refine ⟨ψ, fun s => (Finset.mem_erase.mp (hψS s)).1, fun k hk1 hk2 => ?_⟩
  have hdet_ne := Finset.prod_ne_zero_iff.mp
    (by simpa [hankelProdPoly, map_prod] using hψ_ne) k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  change (MvPolynomial.eval ψ) (hankelDetPoly K aL k) ≠ 0 at hdet_ne
  rwa [hankelDetPoly, RingHom.map_det] at hdet_ne

private theorem sum_pow_card_sub_one (K : Type u) [Field K] [Fintype K] :
    (∑ a : K, a ^ (Fintype.card K - 1)) = -1 := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hne : Fintype.card K - 1 ≠ 0 := by omega
  have hsub : (Finset.univ \ {(0 : K)}).card = Fintype.card K - 1 := by
    simp [Finset.card_sdiff]
  calc (∑ a : K, a ^ (Fintype.card K - 1))
      = ∑ a ∈ Finset.univ \ {(0 : K)}, a ^ (Fintype.card K - 1) := by
        rw [← Finset.sum_sdiff ({0} : Finset K).subset_univ, Finset.sum_singleton,
          zero_pow hne, add_zero]
    _ = ∑ a ∈ Finset.univ \ {(0 : K)}, (1 : K) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne_a : a ≠ 0 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha).2
        exact FiniteField.pow_card_sub_one_eq_one a hne_a
    _ = (Fintype.card K - 1 : K) := by
        rw [Finset.sum_const, hsub, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
    _ = -1 := by
        rw [Nat.cast_card_eq_zero, zero_sub]

private theorem sum_pow_eq_neg_one_iff_eq {K : Type u} [Field K] [Fintype K]
    {i m : ℕ} (hi : i ≤ Fintype.card K - 1) (hm : m < Fintype.card K - 1) :
    (∑ a : K, a ^ (i + m)) = if i + m = Fintype.card K - 1 then -1 else 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  by_cases hlt : i + m < Fintype.card K - 1
  · have hne : i + m ≠ Fintype.card K - 1 := by omega
    simp [hne, FiniteField.sum_pow_lt_card_sub_one K _ hlt]
  · by_cases heq : i + m = Fintype.card K - 1
    · simp [heq, sum_pow_card_sub_one]
    · have hgt : Fintype.card K - 1 < i + m := by omega
      have hsub : i + m - (Fintype.card K - 1) < Fintype.card K - 1 := by omega
      have hsplit : ∀ a : K, a ^ (i + m) = a ^ (i + m - (Fintype.card K - 1)) := fun a => by
        by_cases ha : a = 0
        · subst ha
          rw [zero_pow (by omega), zero_pow (by omega)]
        · have h1 := FiniteField.pow_card_sub_one_eq_one a ha
          have hpow : i + m = (Fintype.card K - 1) + (i + m - (Fintype.card K - 1)) := by omega
          conv_lhs => rw [hpow, pow_add, h1, one_mul]
      simp_rw [hsplit]
      simp [heq, FiniteField.sum_pow_lt_card_sub_one K _ hsub]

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

/-- Lagrange interpolating polynomial over `QuadExt K` matching `v : K → QuadExt K` on
`quadEmbed K '' K` with degree at most `|K| - 1`. -/
private noncomputable def lagrangeInterpQuad (K : Type u) [Field K] [Fintype K]
    (v : K → QuadExt K) : Polynomial (QuadExt K) :=
  ∑ a₀ : K, Polynomial.C (v a₀) *
    (1 - (Polynomial.X - Polynomial.C (quadEmbed K a₀)) ^ (Fintype.card K - 1))

private theorem lagrange_interp_quad_spec (K : Type u) [Field K] [Fintype K]
    (v : K → QuadExt K) :
    (lagrangeInterpQuad K v).natDegree ≤ Fintype.card K - 1 ∧
      ∀ a : K, (lagrangeInterpQuad K v).eval (quadEmbed K a) = v a := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  refine ⟨?_, fun a => ?_⟩
  · unfold lagrangeInterpQuad
    nat_degree
  rw [lagrangeInterpQuad, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  rw [Finset.sum_eq_single a]
  · simp [zero_pow (show Fintype.card K - 1 ≠ 0 by omega)]
  · intro a₀ _ ha₀
    have hne : a - a₀ ≠ 0 := sub_ne_zero.mpr ha₀.symm
    have hpow : (quadEmbed K a - quadEmbed K a₀) ^ (Fintype.card K - 1) = 1 := by
      rw [← map_sub, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ hne, map_one]
    simp [hpow]
  · intro h
    exact absurd (Finset.mem_univ a) h

private theorem natDegree_le_of_vanishing_moments (K : Type u) [Field K] [Fintype K]
    {k : ℕ} (H : Polynomial (QuadExt K)) (hdeg : H.natDegree ≤ Fintype.card K - 1)
    (hmoments : ∀ m : ℕ, m < k → ∑ a : K, H.eval (quadEmbed K a) * (quadEmbed K a) ^ m = 0) :
    H.natDegree ≤ Fintype.card K - 1 - k := by
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
  by_cases hdq : q - 1 < d
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hdq)
  · -- The complementary moment `m = q - 1 - d < k` isolates `-H.coeff d`.
    let m := q - 1 - d
    have hm_lt_k : m < k := by omega
    have hm_lt_q : m < q - 1 := by omega
    have hexp : (∑ a : K, H.eval (quadEmbed K a) * (quadEmbed K a) ^ m) = -H.coeff d := by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i ∈ Finset.range (H.natDegree + 1),
          (∑ a : K, (H.coeff i * (quadEmbed K a) ^ i) * (quadEmbed K a) ^ m) =
            if i = d then -H.coeff d else 0 := by
        intro i hi
        have hi_lt : i < H.natDegree + 1 := Finset.mem_range.mp hi
        have hi_le : i ≤ q - 1 := by omega
        simp_rw [mul_assoc, ← pow_add, ← Finset.mul_sum]
        have hpow_a : (∑ a : K, (quadEmbed K a) ^ (i + m)) =
            quadEmbed K (∑ a : K, a ^ (i + m)) := by simp [map_sum, map_pow]
        rw [hpow_a, sum_pow_eq_neg_one_iff_eq hi_le hm_lt_q]
        by_cases hid : i = d
        · have him : i + m = Fintype.card K - 1 := by omega
          have hite : (if i + m = Fintype.card K - 1 then (-1 : K) else 0) = -1 := by simp [him]
          rw [hite, hid, map_neg, map_one, mul_neg, mul_one]
          simp
        · have him : i + m ≠ Fintype.card K - 1 := by omega
          have hite : (if i + m = Fintype.card K - 1 then (-1 : K) else 0) = 0 := by simp [him]
          rw [hite, map_zero, mul_zero]
          simp [hid]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : d ∈ Finset.range (H.natDegree + 1)
      · simp [hmem]
      · have hd_gt : H.natDegree < d := Nat.lt_of_not_le fun hle =>
          hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd_gt]
    rw [hmoments m hm_lt_k] at hexp
    exact neg_eq_zero.mp hexp.symm

/-- Coefficient vector `u = H_k(ψ)⁻¹ *ᵥ rhs` of the degree-`k` Hankel-orthogonal monic
polynomial. -/
private noncomputable def hankelOrthoCoeff (K : Type u) [Field K] [Fintype K]
    (eK : Fin (Fintype.card K) ≃ K) (ψ : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    Fin k → QuadExt K :=
  (hankelGramMat K eK ψ k)⁻¹ *ᵥ
    fun r : Fin k => ∑ s, ψ s * quadEmbed K (eK s) ^ ((r : ℕ) + k)

/-- Monic degree-`k` polynomial orthogonal to `1, X, …, X^(k-1)` with respect to the weight `ψ`. -/
private noncomputable def hankelOrthoPoly (K : Type u) [Field K] [Fintype K]
    (eK : Fin (Fintype.card K) ≃ K) (ψ : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    Polynomial (QuadExt K) :=
  Polynomial.X ^ k -
    ∑ j : Fin k, Polynomial.C (hankelOrthoCoeff K eK ψ k j) * Polynomial.X ^ (j : ℕ)

private theorem hankel_weighted_moment_eq_zero (K : Type u) [Field K] [Fintype K]
    (eK : Fin (Fintype.card K) ≃ K) (ψ : Fin (Fintype.card K) → QuadExt K)
    {k m : ℕ} (hm : m < k) (hdet : (hankelGramMat K eK ψ k).det ≠ 0) :
    ∑ a : K, ψ (eK.symm a) * (hankelOrthoPoly K eK ψ k).eval (quadEmbed K a) *
        (quadEmbed K a) ^ m = 0 := by
  let aL : Fin (Fintype.card K) → QuadExt K := fun s => quadEmbed K (eK s)
  let rhs : Fin k → QuadExt K := fun r => ∑ s, ψ s * aL s ^ ((r : ℕ) + k)
  let m' : Fin k := ⟨m, hm⟩
  have hHu : (hankelGramMat K eK ψ k *ᵥ hankelOrthoCoeff K eK ψ k) m' = rhs m' := by
    rw [hankelOrthoCoeff, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (hankelGramMat K eK ψ k) (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hsum_eq :
      (∑ a : K, ψ (eK.symm a) * (hankelOrthoPoly K eK ψ k).eval (quadEmbed K a) *
          (quadEmbed K a) ^ m) =
        rhs m' - (hankelGramMat K eK ψ k *ᵥ hankelOrthoCoeff K eK ψ k) m' := by
    rw [← Fintype.sum_equiv eK (fun s => ψ s * (hankelOrthoPoly K eK ψ k).eval (aL s) * aL s ^ m)
      (fun a => ψ (eK.symm a) * (hankelOrthoPoly K eK ψ k).eval (quadEmbed K a) *
        (quadEmbed K a) ^ m)
      (fun s => by simp [aL])]
    have hB_eval (s : Fin (Fintype.card K)) :
        (hankelOrthoPoly K eK ψ k).eval (aL s) =
          aL s ^ k - ∑ j : Fin k, hankelOrthoCoeff K eK ψ k j * aL s ^ (j : ℕ) := by
      dsimp only [hankelOrthoPoly]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom,
        map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by simp
    sum_ring [hB_eval, rhs, pow_add, Matrix.mulVec, dotProduct, hankelGramMat, Matrix.map_apply,
      Matrix.mul_apply, hankelMatLeft, hankelMatRight, Matrix.of_apply, map_sum, map_mul,
      eval_C, eval_X, m', aL]
  exact hsum_eq.trans (by rw [hHu, sub_self])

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
  -- Choose nonzero Hankel weights `ψ` and define `φ(a) = ψ(a)⁻¹`.
  obtain ⟨ψ, hψ_ne, hψ_hankel⟩ := exists_hankel_unit_weights K eK
  let φ : K → (QuadExt K)ˣ := fun a => (Units.mk0 (ψ (eK.symm a)) (hψ_ne _))⁻¹
  have hφψ (a : K) : (φ a : QuadExt K) * ψ (eK.symm a) = 1 := by
    simp only [φ, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel₀ (hψ_ne _)
  -- Build monic orthogonal polynomials `mkB k` and their Lagrange-interpolated duals `mkH k`.
  let mkB (k : Fin q) : Polynomial (QuadExt K) :=
    if (k : ℕ) = 0 then 1 else hankelOrthoPoly K eK ψ k
  let mkH (k : Fin q) : Polynomial (QuadExt K) :=
    lagrangeInterpQuad K fun a₀ => ψ (eK.symm a₀) * (mkB k).eval (quadEmbed K a₀)
  have hspec (k : Fin q) := lagrange_interp_quad_spec K fun a₀ =>
    ψ (eK.symm a₀) * (mkB k).eval (quadEmbed K a₀)
  have hmkH_eval (k : Fin q) (a : K) :
      (mkH k).eval (quadEmbed K a) = ψ (eK.symm a) * (mkB k).eval (quadEmbed K a) :=
    (hspec k).2 a
  -- Verify monicity/degree of `mkB`, complementary degree bound of `mkH`, and pointwise duality.
  refine ⟨φ, mkB, mkH, fun k => ?_, fun k => ?_, fun k a => ?_⟩
  · by_cases hk : (k : ℕ) = 0
    · simp only [mkB, hk, ite_true]
      exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    · simp only [mkB, hk, ite_false, hankelOrthoPoly]
      exact monic_X_pow_sub_sum (hankelOrthoCoeff K eK ψ k)
  · refine natDegree_le_of_vanishing_moments K (mkH k) (hspec k).1 fun m hm => ?_
    have hk0 : (k : ℕ) ≠ 0 := by omega
    simp_rw [hmkH_eval k]
    have hB : mkB k = hankelOrthoPoly K eK ψ k :=
      ite_eq_right_iff.mpr fun hk => absurd hk hk0
    rw [hB]
    exact hankel_weighted_moment_eq_zero K eK ψ hm (hψ_hankel k (by omega) (by omega))
  · rw [hmkH_eval k a, ← mul_assoc, hφψ a, one_mul]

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
  have hB_monic := (dualBasisB_monic_natDegree K i1).1
  have hB_deg : (dualBasisB K i1).natDegree = 1 := (dualBasisB_monic_natDegree K i1).2
  have hH_deg : (dualBasisH K i1).natDegree = 0 := by
    have hle := dualBasisH_natDegree_le K i1
    have hval : (i1 : ℕ) = 1 := rfl
    omega
  have hB_eq : dualBasisB K i1 = Polynomial.X + Polynomial.C ((dualBasisB K i1).coeff 0) := by
    have hlc : (dualBasisB K i1).coeff 1 = 1 := by
      rw [← hB_deg]
      exact hB_monic.leadingCoeff
    ext n
    rcases n with _ | _ | n
    · simp
    · simp [hlc]
    · have hlt : (dualBasisB K i1).natDegree < n + 2 := by
        rw [hB_deg]
        omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_X_of_ne_one (show n + 1 + 1 ≠ 1 by omega)]
  have hH_eq : dualBasisH K i1 = Polynomial.C ((dualBasisH K i1).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hH_deg
  have ev0 := dualBasis_eval K i1 (0 : K)
  have ev1 := dualBasis_eval K i1 (1 : K)
  rw [hB_eq, hH_eq] at ev0 ev1
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, map_zero, map_one,
    zero_add] at ev0 ev1
  rw [heq] at ev0
  have h01 : (1 : QuadExt K) = 0 := by linear_combination ev1 - ev0
  exact one_ne_zero h01

/-! ### Tensor dual-basis span and degree-weighted monomial bound -/

private theorem linearIndependent_poly_eval_of_monic_natDegree {R : Type*} [CommRing R]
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
  have hk₀_mem := Finset.max'_mem S hSne
  have hc_k₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hcoeff : (∑ k : Fin q, c k • b k).coeff (k₀ : ℕ) = c k₀ := by
    have hcoeff_sum : ∀ S : Finset (Fin q),
        (∑ k ∈ S, c k • b k).coeff (k₀ : ℕ) = ∑ k ∈ S, (c k • b k).coeff (k₀ : ℕ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert k S hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, Polynomial.coeff_add, ih]
    rw [hcoeff_sum Finset.univ, Finset.sum_eq_single k₀]
    · rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, ← (hb k₀).2, Polynomial.coeff_natDegree,
        (hb k₀).1.leadingCoeff, mul_one]
    · intro k _ hkne
      by_cases hck : c k = 0
      · simp [hck]
      · have hle : k ≤ k₀ := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩)
        have hlt : (k : ℕ) < (k₀ : ℕ) := lt_of_le_of_ne hle (Fin.val_ne_of_ne hkne)
        have hdeg_lt : (b k).natDegree < (k₀ : ℕ) := by
          rw [(hb k).2]
          exact hlt
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k₀) h
  rw [hc, Polynomial.coeff_zero] at hcoeff
  exact hc_k₀ hcoeff.symm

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
  -- Collect the tail sums into a univariate polynomial `P` of degree `< q`.
  let evalTail (j : Fin q) : QuadExt K :=
    ∑ d' : Fin m → Fin q, c (Fin.cons j d') *
      ∏ i : Fin m, (dualBasisB K (d' i)).eval (quadEmbed K (yTail i))
  let P : Polynomial (QuadExt K) := ∑ j : Fin q, evalTail j • dualBasisB K j
  have hP_deg : P.natDegree ≤ q - 1 := by
    have _ (j : Fin q) := (dualBasisB_monic_natDegree K j).2
    nat_degree
  -- Evaluate `hc` at `Fin.cons y₀ yTail` to show `P` vanishes at all `q` embedded points of `K`.
  have hP_roots : ∀ y₀ : K, P.eval (quadEmbed K y₀) = 0 := by
    intro y₀
    let y : Fin (m + 1) → K := Fin.cons y₀ yTail
    have hy := congrFun hc y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
    let F : (Fin (m + 1) → Fin q) → QuadExt K := fun d =>
      c d * ∏ i : Fin (m + 1), (dualBasisB K (d i)).eval (quadEmbed K (y i))
    let Gp : Fin q × (Fin m → Fin q) → QuadExt K := fun p =>
      c (Fin.cons p.1 p.2) * ((dualBasisB K p.1).eval (quadEmbed K y₀) *
        ∏ i : Fin m, (dualBasisB K (p.2 i)).eval (quadEmbed K (yTail i)))
    have hy' : (∑ p : Fin q × (Fin m → Fin q), Gp p) = 0 :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin q)) Gp F fun p => by
        change Gp p = F (Fin.cons p.1 p.2)
        dsimp only [Gp, F, y]
        rw [Fin.prod_univ_succ]
        simp).trans hy
    rw [Fintype.sum_prod_type] at hy'
    have hP_eval : P.eval (quadEmbed K y₀) =
        ∑ j : Fin q, evalTail j * (dualBasisB K j).eval (quadEmbed K y₀) := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
    rw [hP_eval]
    convert hy' using 1
    sum_ring [evalTail, Gp]
  -- A polynomial of degree `≤ q - 1` with `q` distinct roots is identically zero.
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
    rw [Finset.sum_eq_single d (fun d' _ hd' => absurd (Subsingleton.elim d' d) hd')
      (fun h => absurd (Finset.mem_univ d) h)] at h0
    exact h0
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
  let d : Fin m → Fin q := fun i => ⟨redMap e i, hred_lt i⟩
  have hd_mem : d ∈ Finset.univ.filter (fun d : Fin m → Fin q =>
      2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * D) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsum_le : ∑ i : Fin m, (d i : ℕ) ≤ e.degree := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [d, redMap, Finsupp.mapRange_apply] using redExp_le_self q (e i)
    dsimp only [q] at hPdeg ⊢
    omega
  exact Submodule.subset_span ⟨⟨d, hd_mem⟩, rfl⟩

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
  let polyOf (i : Fin m) (p : Polynomial (QuadExt K)) : MvPolynomial (Fin m) (QuadExt K) :=
    ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * X i ^ j
  have hpolyOf_eval (i : Fin m) (p : Polynomial (QuadExt K)) (y : Fin m → K) :
      MvPolynomial.eval (fun j => quadEmbed K (y j)) (polyOf i p) = p.eval (quadEmbed K (y i)) := by
    simp [polyOf, Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, eval_C, eval_X]
  have hpolyOf_deg (i : Fin m) (p : Polynomial (QuadExt K)) :
      (polyOf i p).totalDegree ≤ p.natDegree := by total_degree
  -- Low-weight basis elements already have degree `≤ (q - 1) * m / 2`; high-weight ones flip to
  -- the complementary basis `dualBasisH` multiplied by `Q`.
  by_cases hlow : 2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m
  · let Pb := ∏ i : Fin m, polyOf i (dualBasisB K (d i))
    have hPb_deg : 2 * Pb.totalDegree ≤ (q - 1) * m + 2 * D := by
      have h1 : Pb.totalDegree ≤ ∑ i : Fin m, (d i : ℕ) := by
        total_degree [fun i => (hpolyOf_deg i _).trans_eq (dualBasisB_monic_natDegree K (d i)).2]
      omega
    have hPb_eq : (fun y : G => ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y.val i))) =
        (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) Pb) := by
      ext y
      simp [Pb, map_prod, hpolyOf_eval]
    rw [hPb_eq]
    exact lowDegree_eval_mem_monomSpan K G Pb hPb_deg
  · let Ph := Q * ∏ i : Fin m, polyOf i (dualBasisH K (d i))
    have hPh_deg : 2 * Ph.totalDegree ≤ (q - 1) * m + 2 * D := by
      have hsum_le : (∑ i : Fin m, (q - 1 - (d i : ℕ))) + (∑ i : Fin m, (d i : ℕ)) =
          (q - 1) * m := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin m, (q - 1 - (d i : ℕ) + (d i : ℕ))
            = ∑ _i : Fin m, (q - 1) := Finset.sum_congr rfl fun i _ => by
                have := (d i).isLt
                omega
          _ = (q - 1) * m := by simp [mul_comm]
      have h1 : Ph.totalDegree ≤ D + ∑ i : Fin m, (q - 1 - (d i : ℕ)) := by
        total_degree [fun i =>
          ((hpolyOf_deg i _).trans (dualBasisH_natDegree_le K (d i)) : _ ≤ q - 1 - (d i : ℕ))]
      omega
    have hPh_eq : (fun y : G => ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y.val i))) =
        (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) Ph) := by
      ext y
      simp only [Ph, map_mul, ← hQ_eq y.val y.property, map_prod, hpolyOf_eval,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => dualBasis_eval K (d i) (y.val i)
    rw [hPh_eq]
    exact lowDegree_eval_mem_monomSpan K G Ph hPh_deg

private theorem card_le_of_span_range_eq_top {L ι α : Type*} [Field L] [Fintype ι] [Fintype α]
    (v : ι → α → L) (hspan : Submodule.span L (Set.range v) = ⊤) :
    Fintype.card α ≤ Fintype.card ι := by
  let T : (ι → L) →ₗ[L] (α → L) :=
    { toFun := fun c y => ∑ i : ι, c i * v i y
      map_add' := fun c₁ c₂ => funext fun y => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => funext fun y => by
        sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hT_surj : Function.Surjective T := fun f => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (hspan ▸ Submodule.mem_top)
    exact ⟨c, funext fun y => by simpa [T] using congrFun hc y⟩
  simpa [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_surjective hT_surj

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
  -- Show the restricted low-degree monomials span the entire function space `G → L`.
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
  simpa [Fintype.card_coe] using card_le_of_span_range_eq_top monomVec hV_top

end HankelDualBasis

end Cslib.Circuits.Arithmetic.DepthThreeFiniteField
