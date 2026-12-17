/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurFirst
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LDL
import CslibFrontier.Tactic.SumRing
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.Maschke

/-!
# Finite-Group Peter–Weyl, Non-Abelian Fourier Inversion, Plancherel, and Parseval Theorem

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
non-Abelian harmonic analysis for arbitrary finite groups `G` over arbitrary fields `K` of coprime
characteristic `(|G| : K) ≠ 0`, reusing `CompleteIrrepSystem`, `exists_completeIrrepSystem`, and
`charInner` from `SchurMackeyBrauer.SchurFirst` and `Cslib.fourierMat`,
`Cslib.groupConv`, `Cslib.frobNormSq`, and `Cslib.MatrixFourier.matrixRepStd` from
`MatrixFourierConvolution`.

Compared with existing library modules:
* `PeterWeyl.centralIdempotent` is a function `G → K` weighted by the natural-number Schur weight
  `irrepWeight (S.rep i)` (valid over arbitrary non-split coprime fields, including positive
  characteristic where `(d_i : K)` can vanish), whereas `Cslib.GroupTheory.centralIdempotent` in
  `Foundations.GroupTheory.CentralPrimitiveIdempotents` is a `MonoidAlgebra k G` element scaled by
  `finrank k V / |G|` for split / characteristic-zero settings.
* `PeterWeyl.plancherel_inner`, `plancherel_split`, and the star-Hermitian / unitary / orthogonal
  Parseval theorems work over arbitrary (non-split or split) coprime fields with zero `Real` or
  `Complex` imports (whereas `GroupL2Convolution` develops analytic `[RCLike 𝕜]` `L²(G)`
  convolution, Weyl unitarization, and Gowers mixing over `ℝ`/`ℂ`).

The formalization covers three tiers:

1. **General (possibly non-split) coprime fields (`(|G| : K) ≠ 0`):**
   Using the exact natural-number Schur weight
   `irrepWeight ρ := finrank K V / finrank K (ρ.IntertwiningMap ρ)` (which avoids `0 / 0`
   cancellation in positive characteristic even when both `(d_i : K) = 0` and
   `(finrank K End_G(V_i) : K) = 0`), we prove:
   * unconditional Schur-division exactness `irrepWeight_mul_finrank_intertwiner` (arbitrary
     characteristic and arbitrary monoid `G`) and regular-representation dimension and character
     identities (`sum_irrepWeight_mul_dim`, `regularChar_eq_sum_irrepWeight`),
   * completeness builder from dimension saturation (`completeIrrepSystemOfSumEqCard`),
   * non-degeneracy of the module trace pairing `Tr_V(A * B)` on `End_G(V)` and existence of
     dual intertwiner bases (`DualIntertwinerBasis`, `trace_intertwiner_nondegenerate`,
     `exists_dualIntertwinerBasis`),
   * non-split Schur matrix-coefficient orthogonality (`schur_matrixCoeff_cross_eq_zero`,
     `schur_matrixCoeff_self_nonsplit`),
   * non-Abelian Fourier inversion, injectivity, and Plancherel identities
     (`peterWeyl_inversion`, `fourierMat_injective`, `plancherel_inner`),
   * central primitive idempotents `centralIdempotent S i` weighted by `irrepWeight`,
     unconditional non-vanishing `(irrepWeight (S.rep i) : K) ≠ 0`, centrality, mutual
     orthogonality, resolution of unity, and isotypic projection (`centralIdempotent_conj`,
     `fourierMat_centralIdempotent`, `irrepWeight_cast_ne_zero`,
     `groupConv_centralIdempotent_comm`, `groupConv_centralIdempotent_mul`,
     `sum_centralIdempotent_eq_single_one`, `fourierMat_groupConv_centralIdempotent`),
   * full non-split Wedderburn–Artin `K`-algebra equivalence onto the product of intertwiner
     centralizers (`intertwinerCentralizer`, `wedderburnArtinEquiv`).
2. **Split coprime systems (`∀ i, finrank K (End_G(S.rep i)) = 1`, no `[IsAlgClosed K]`):**
   * Maschke irreducibility criterion (`isIrreducible_of_finrank_intertwiner_eq_one`),
   * `irrepWeight = d_i` (`irrepWeight_eq_dim_of_split`), `(d_i : K) ≠ 0`,
     `∑ d_i ^ 2 = |G|` (`sum_dim_sq_eq_card_of_split`),
   * classical split Schur matrix-coefficient orthogonality, Fourier inversion, Plancherel, and
     class-function Fourier expansion without `[IsAlgClosed K]` (`schur_matrixCoeff_self_split`,
     `peterWeyl_inversion_split`, `plancherel_split`, `classFun_fourier_inversion_split`),
   * explicit Peter–Weyl matrix-coefficient basis `matrixCoeffBasis` of `G → K`,
   * explicit matrix-block `K`-algebra isomorphism
     `splitWedderburnArtinEquiv : MonoidAlgebra K G ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K`,
   * unconditional `[IsAlgClosed K]` instantiation (`exists_splitPeterWeyl_of_isAlgClosed`).
3. **Star-Hermitian, weighted-invariant, unitary, and ordered-field SPD Parseval:**
   Over any `[Field K] [StarRing K]`, given invertible `ρ_i`-invariant forms `H_i`
   (`IsInvariantForm`, i.e., `(matrixRepStd ρ_i g)ᴴ * H_i * matrixRepStd ρ_i g = H_i`):
   * exact non-split conjugate Schur orthogonality (`schur_matrixCoeff_conj_self_nonsplit`),
   * weighted Hermitian Plancherel (`plancherel_star_weighted`),
   * unitary and orthogonal Frobenius Parseval (`plancherel_unitary`, `parseval_unitary`,
     `parseval_orthogonal`),
   * zero-`Real` Weyl unitarian averaging `gramAvg` (symmetric `gramAvg_transpose`, invariant
     `gramAvg_invariant`, and positive-definite `gramAvg_posDef`) and canonical ordered-field
     weighted Parseval `parseval_gramAvg` over every linearly ordered field `K` (e.g. `ℚ`),
     combining `plancherel_star_weighted` with `Matrix.isUnit_of_posDef` and
     `Matrix.weightedHS_nonneg_and_eq_zero_iff` from
     `CslibFrontier.Foundations.LinearAlgebra.Matrix.LDL`.

## References

* F. G. Frobenius, *Über Gruppencharaktere*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1896)
  (locator not verified offline).
* I. Schur, *Neue Begründung der Theorie der Gruppencharaktere*, Sitzungsber. Preuss. Akad. Wiss.
  Berlin (1905) (locator not verified offline).
* J. H. M. Wedderburn, *On hypercomplex numbers*, Proc. LMS 6 (1907)
  (locator not verified offline).
* F. Peter and H. Weyl, *Die Vollständigkeit der primitiven Darstellungen einer geschlossenen
  kontinuierlichen Gruppe*, Math. Ann. 97 (1927) (locator not verified offline).
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer (1977)
  (locator not verified offline).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.RepresentationTheory.PeterWeyl

open Cslib Cslib.MatrixFourier Cslib.RepresentationTheory.CharactersAndMackey Matrix Finset
open scoped BigOperators Matrix

universe u v

/-! ### 1. Schur weights and Maschke decomposition -/

private theorem matrixRepOfBasis_inv_mul {K : Type u} {G : Type v} {d : ℕ} [Field K] [Group G]
    (ρ : Representation K G (Fin d → K)) (g : G) :
    matrixRepStd ρ g⁻¹ * matrixRepStd ρ g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

private theorem matrixRepOfBasis_mul_inv {K : Type u} {G : Type v} {d : ℕ} [Field K] [Group G]
    (ρ : Representation K G (Fin d → K)) (g : G) :
    matrixRepStd ρ g * matrixRepStd ρ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- Exact natural-number Schur weight `w_V := finrank K V / finrank K (End_G(V))` of a
representation `ρ`. For every finite-dimensional irreducible representation over an arbitrary field
`K` and monoid `G`, `finrank K (End_G(V)) ∣ finrank K V` (`irrepWeight_mul_finrank_intertwiner`);
for a finite group in coprime characteristic `(|G| : K) ≠ 0`, `w_V` equals the multiplicity of `ρ`
in the regular representation and satisfies `(w_V : K) ≠ 0` even when both `(finrank K V : K) = 0`
and `(finrank K (End_G(V)) : K) = 0`. -/
@[expose, nolint unusedArguments] noncomputable def irrepWeight {K : Type u} {G : Type v}
    {V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) : ℕ :=
  Module.finrank K V / Module.finrank K (ρ.IntertwiningMap ρ)

/-- A dual basis `(basis, dual)` of the intertwiner matrix algebra `End_G(ρ)` with respect to the
module trace pairing `(A, B) ↦ (A * B).trace`. -/
structure DualIntertwinerBasis {K : Type u} {G : Type v} {d : ℕ} [Field K] [Group G]
    (ρ : Representation K G (Fin d → K)) (k : ℕ) where
  /-- Primal basis matrices in `End_G(ρ)`. -/
  basis : Fin k → Matrix (Fin d) (Fin d) K
  /-- Dual basis matrices in `End_G(ρ)`. -/
  dual : Fin k → Matrix (Fin d) (Fin d) K
  /-- Each primal matrix commutes with the `G`-action. -/
  basis_comm : ∀ (α : Fin k) (g : G), basis α * matrixRepStd ρ g = matrixRepStd ρ g * basis α
  /-- Each dual matrix commutes with the `G`-action. -/
  dual_comm : ∀ (α : Fin k) (g : G), dual α * matrixRepStd ρ g = matrixRepStd ρ g * dual α
  /-- Trace biorthogonality `Tr(basis α * dual β) = δ_{α, β}`. -/
  trace_biorth : ∀ α β : Fin k, (basis α * dual β).trace = if α = β then 1 else 0
  /-- Every matrix commuting with the `G`-action lies in the span of `basis`. -/
  span_eq : ∀ M : Matrix (Fin d) (Fin d) K,
    (∀ g : G, M * matrixRepStd ρ g = matrixRepStd ρ g * M) →
    M = ∑ α : Fin k, (M * dual α).trace • basis α

section PrivateHelpers

private theorem toSubmodule_isCompl {K : Type u} {G : Type v} {V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] {ρ : Representation K G V} {W₁ W₂ : Subrepresentation ρ}
    (h : IsCompl W₁ W₂) : IsCompl W₁.toSubmodule W₂.toSubmodule :=
  isCompl_iff.mpr
    ⟨disjoint_iff.mpr (by rw [← Subrepresentation.toSubmodule_inf, h.inf_eq_bot]; rfl),
     codisjoint_iff.mpr (by rw [← Subrepresentation.toSubmodule_sup, h.sup_eq_top]; rfl)⟩

private theorem subrep_exists_isCompl {K : Type u} {G : Type v} {V : Type*} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) [AddCommGroup V] [Module K V]
    {ρ : Representation K G V} (W : Subrepresentation ρ) :
    ∃ W' : Subrepresentation ρ, IsCompl W W' := by
  have : NeZero (Nat.card G : K) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  exact exists_isCompl W

private noncomputable def intertwinerProdLeft {K : Type u} {G : Type v} {V₁ V₂ W : Type*}
    [Field K] [Monoid G] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W] [Module K W]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) (σ : Representation K G W) :
    ((ρ₁.prod ρ₂).IntertwiningMap σ) ≃ₗ[K]
      ((ρ₁.IntertwiningMap σ) × (ρ₂.IntertwiningMap σ)) where
  toFun T := (T.comp (.inl K ρ₁ ρ₂), T.comp (.inr K ρ₁ ρ₂))
  invFun p := p.1.comp (.fst K ρ₁ ρ₂) + p.2.comp (.snd K ρ₁ ρ₂)
  map_add' _ _ := Prod.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl))
    (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl))
  map_smul' _ _ := Prod.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl))
    (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl))
  left_inv T := Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
    have hv := congrArg (T ·) (LinearMap.congr_fun
      (congrArg Representation.IntertwiningMap.toLinearMap
        (Representation.IntertwiningMap.coprod_inl_inr (A := K) (ρ := ρ₁) (σ := ρ₂))) v)
    simpa only [Representation.IntertwiningMap.add_toLinearMap,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_id,
      Representation.IntertwiningMap.toLinearMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_add] using hv
  right_inv p := Prod.ext
    (Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
      change p.1 ((Representation.IntertwiningMap.fst K ρ₁ ρ₂).comp
          (Representation.IntertwiningMap.inl K ρ₁ ρ₂) v) +
        p.2 ((Representation.IntertwiningMap.snd K ρ₁ ρ₂).comp
          (Representation.IntertwiningMap.inl K ρ₁ ρ₂) v) = p.1 v
      simp only [Representation.IntertwiningMap.fst_comp_inl,
        Representation.IntertwiningMap.snd_comp_inl, Representation.IntertwiningMap.id_apply,
        Representation.IntertwiningMap.coe_zero, Pi.zero_apply, map_zero, add_zero])
    (Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
      change p.1 ((Representation.IntertwiningMap.fst K ρ₁ ρ₂).comp
          (Representation.IntertwiningMap.inr K ρ₁ ρ₂) v) +
        p.2 ((Representation.IntertwiningMap.snd K ρ₁ ρ₂).comp
          (Representation.IntertwiningMap.inr K ρ₁ ρ₂) v) = p.2 v
      simp only [Representation.IntertwiningMap.fst_comp_inr,
        Representation.IntertwiningMap.snd_comp_inr, Representation.IntertwiningMap.id_apply,
        Representation.IntertwiningMap.coe_zero, Pi.zero_apply, map_zero, zero_add])

private theorem completeInAnyUniv {K : Type u} {G : Type v} {V : Type*} [Field K]
    [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d)
    (ρ : Representation K G V) (hρ : ρ.IsIrreducible) :
    ∃ i : Fin r, Nonempty (ρ.Equiv (S.rep i)) := by
  let b := Module.finBasis K V
  let σ : Representation K G (Fin (Module.finrank K V) → K) :=
    { toFun := fun g => b.equivFun.toLinearMap.comp ((ρ g).comp b.equivFun.symm.toLinearMap)
      map_one' := LinearMap.ext fun f => by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_one,
          one_apply_eq_self] using b.equivFun.apply_symm_apply f
      map_mul' := fun g h => LinearMap.ext fun f => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_mul,
          mul_apply_eq_comp, b.equivFun.symm_apply_apply] }
  have e : ρ.Equiv σ := Representation.Equiv.mk b.equivFun fun g => LinearMap.ext fun v => by
    simp only [σ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, b.equivFun.symm_apply_apply]
  obtain ⟨i, ⟨ei⟩⟩ := S.complete σ (isIrreducible_of_equiv e hρ)
  exact ⟨i, ⟨e.trans ei⟩⟩

private theorem irred_mult_summary_of_isIrreducible {K : Type u} {G : Type v} {V : Type*} [Field K]
    [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d)
    (ρ : Representation K G V) (hirr : ρ.IsIrreducible) :
    ∃ mult : Fin r → ℕ,
      Module.finrank K V = ∑ i : Fin r, mult i * d i ∧
      (∀ g : G, ρ.character g = ∑ i : Fin r, (mult i : K) * (S.rep i).character g) ∧
      (∀ i : Fin r, Module.finrank K (ρ.IntertwiningMap (S.rep i)) =
        mult i * Module.finrank K ((S.rep i).IntertwiningMap (S.rep i))) := by
  obtain ⟨i₀, ⟨e⟩⟩ := completeInAnyUniv S ρ hirr
  refine ⟨fun i => if i = i₀ then 1 else 0, ?_, fun g => ?_, fun i => ?_⟩
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      e.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · simp only [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact congrFun (Representation.char_iso e) g
  · rw [(intertwinerCongrEquiv e (.refl _)).finrank_eq]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte, one_mul]
    · simp only [hi, ↓reduceIte, zero_mul]
      have := S.irred i₀
      have := S.irred i
      have : IsEmpty ((S.rep i₀).Equiv (S.rep i)) :=
        not_nonempty_iff.mp (S.pairwise_noniso i₀ i (Ne.symm hi))
      exact Module.finrank_zero_of_subsingleton

private theorem exists_irred_mult_summary {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Representation K G V), Module.finrank K V = n →
      ∃ mult : Fin r → ℕ,
        Module.finrank K V = ∑ i : Fin r, mult i * d i ∧
        (∀ g : G, ρ.character g = ∑ i : Fin r, (mult i : K) * (S.rep i).character g) ∧
        (∀ i : Fin r, Module.finrank K (ρ.IntertwiningMap (S.rep i)) =
          mult i * Module.finrank K ((S.rep i).IntertwiningMap (S.rep i))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ ρ hdim
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨fun _ => 0, by simp only [hdim, zero_mul, Finset.sum_const_zero], fun g => ?_,
        fun i => ?_⟩
      · have hg : ρ g = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
        simp only [Representation.character, hg, map_zero, Nat.cast_zero, zero_mul,
          Finset.sum_const_zero]
      · have : Subsingleton (ρ.IntertwiningMap (S.rep i)) := ⟨fun T₁ T₂ =>
          Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
            rw [Subsingleton.elim v 0, map_zero, map_zero])⟩
        simp only [Module.finrank_zero_of_subsingleton, zero_mul]
    · have hnt : Nontrivial V :=
        Module.nontrivial_of_finrank_pos (hdim.symm ▸ Nat.pos_of_ne_zero h0)
      by_cases hirr : ρ.IsIrreducible
      · exact irred_mult_summary_of_isIrreducible S ρ hirr
      · rw [isIrreducible_iff] at hirr
        push Not at hirr
        obtain ⟨W₁, hW₁, hW₁_ne, hW₁_top⟩ := hirr hnt
        let S₁ : Subrepresentation ρ := ⟨W₁, fun g _ hw => hW₁ g _ hw⟩
        obtain ⟨S₂, hcomplS⟩ := subrep_exists_isCompl hcard S₁
        let W₂ : Submodule K V := S₂.toSubmodule
        have hcompl : IsCompl W₁ W₂ := toSubmodule_isCompl hcomplS
        have hW₂_ne : W₂ ≠ ⊥ := fun h =>
          hW₁_top (by rw [← hcompl.sup_eq_top, h, sup_bot_eq])
        have hsum : Module.finrank K W₁ + Module.finrank K W₂ = n :=
          (Submodule.finrank_add_eq_of_isCompl hcompl).trans hdim
        have hpos₁ : 0 < Module.finrank K W₁ :=
          Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hW₁_ne)
        have hpos₂ : 0 < Module.finrank K W₂ :=
          Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hW₂_ne)
        let ρ₁ := ρ.subrepresentation W₁ hW₁
        let ρ₂ := ρ.subrepresentation W₂ fun g w hw => S₂.apply_mem_toSubmodule g hw
        obtain ⟨m₁, hd₁, hc₁, hi₁⟩ := ih (Module.finrank K W₁) (by omega) ρ₁ rfl
        obtain ⟨m₂, hd₂, hc₂, hi₂⟩ := ih (Module.finrank K W₂) (by omega) ρ₂ rfl
        let eP : ρ.Equiv (ρ₁.prod ρ₂) := equivProdOfIsCompl ρ hW₁
          (fun g w hw => S₂.apply_mem_toSubmodule g hw) hcompl
        refine ⟨fun i => m₁ i + m₂ i, ?_, fun g => ?_, fun i => ?_⟩
        · simp only [add_mul, Finset.sum_add_distrib, ← hd₁, ← hd₂, hsum, hdim]
        · rw [congrFun (Representation.char_iso eP) g, character_prod, hc₁ g, hc₂ g,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_add, add_mul]
        · rw [(intertwinerCongrEquiv eP (.refl _)).finrank_eq,
            (intertwinerProdLeft ρ₁ ρ₂ (S.rep i)).finrank_eq,
            Module.finrank_prod, hi₁ i, hi₂ i, add_mul]

private theorem leftRegular_character {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    [DecidableEq G] (g : G) :
    (Representation.leftRegular K G).character g = if g = 1 then (Fintype.card G : K) else 0 := by
  let b : Module.Basis G K (MonoidAlgebra K G) := MonoidAlgebra.basis G K
  change LinearMap.trace K (MonoidAlgebra K G) (Representation.leftRegular K G g) = _
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  have hdiag : ∀ x : G,
      LinearMap.toMatrix b b (Representation.leftRegular K G g) x x = if g = 1 then 1 else 0 :=
    fun x => by
      rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
        smul_eq_mul]
      change (MonoidAlgebra.single (g * x) (1 : K)).coeff x = _
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g = 1
      · subst hg; simp only [one_mul, ↓reduceIte]
      · have hne : g * x ≠ x := fun h => hg (mul_right_cancel (h.trans (one_mul x).symm))
        simp only [hne.symm, hg, ↓reduceIte]
  simp_rw [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ]
  split_ifs <;> simp only [nsmul_eq_mul, mul_one, mul_zero]

private noncomputable def avgMat {K : Type u} {G : Type v} {d₁ d₂ : ℕ} [Field K] [Group G]
    [Fintype G] (ρ₁ : Representation K G (Fin d₁ → K)) (ρ₂ : Representation K G (Fin d₂ → K))
    (T : Matrix (Fin d₁) (Fin d₂) K) : Matrix (Fin d₁) (Fin d₂) K :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, matrixRepStd ρ₁ g * T * matrixRepStd ρ₂ g⁻¹

private theorem avgMat_intertwine {K : Type u} {G : Type v} {d₁ d₂ : ℕ} [Field K] [Group G]
    [Fintype G] (ρ₁ : Representation K G (Fin d₁ → K)) (ρ₂ : Representation K G (Fin d₂ → K))
    (T : Matrix (Fin d₁) (Fin d₂) K) (h : G) :
    avgMat ρ₁ ρ₂ T * matrixRepStd ρ₂ h = matrixRepStd ρ₁ h * avgMat ρ₁ ρ₂ T := by
  simp only [avgMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft, Matrix.mul_assoc, ← map_mul]
  rw [← Matrix.mul_assoc (matrixRepStd ρ₁ h), ← map_mul, show h * (h⁻¹ * g) = g by group,
    show (h⁻¹ * g)⁻¹ = g⁻¹ * h by group]

private theorem trace_mul_avgMat {K : Type u} {G : Type v} {d : ℕ} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) (ρ : Representation K G (Fin d → K))
    {A : Matrix (Fin d) (Fin d) K} (hA : ∀ g : G, A * matrixRepStd ρ g = matrixRepStd ρ g * A)
    (T : Matrix (Fin d) (Fin d) K) :
    (A * avgMat ρ ρ T).trace = (A * T).trace := by
  simp only [avgMat, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul]
  have hterm : ∀ g : G,
      (A * (matrixRepStd ρ g * T * matrixRepStd ρ g⁻¹)).trace = (A * T).trace := fun g => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA g, Matrix.mul_assoc (matrixRepStd ρ g),
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, matrixRepOfBasis_inv_mul, Matrix.one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

private theorem mul_single_mul_entry {K : Type u} {d₁ d₂ : ℕ} [Semiring K]
    (A : Matrix (Fin d₁) (Fin d₁) K) (B : Matrix (Fin d₂) (Fin d₂) K)
    (a b : Fin d₁) (c d : Fin d₂) :
    (A * Matrix.single b c (1 : K) * B) a d = A a b * B c d := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro y _ hy; rw [Matrix.mul_single_apply_of_ne (1 : K) b c a y hy A, zero_mul]
  · intro h; exact absurd (Finset.mem_univ c) h

private theorem trace_single_mul {K : Type u} {d : ℕ} [Semiring K]
    (b c : Fin d) (M : Matrix (Fin d) (Fin d) K) :
    (Matrix.single b c (1 : K) * M).trace = M c b := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single b]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro y _ hy; exact Matrix.single_mul_apply_of_ne (1 : K) b c y y hy M
  · intro h; exact absurd (Finset.mem_univ b) h

private theorem toMatrix'_intertwine_iff {K : Type u} {G : Type v} {d₁ d₂ : ℕ} [Field K] [Group G]
    (ρ₁ : Representation K G (Fin d₁ → K)) (ρ₂ : Representation K G (Fin d₂ → K))
    (M : Matrix (Fin d₁) (Fin d₂) K) :
    (∀ g : G, M * matrixRepStd ρ₂ g = matrixRepStd ρ₁ g * M) ↔
      ∃ T : ρ₂.IntertwiningMap ρ₁, LinearMap.toMatrix' T.toLinearMap = M := by
  constructor
  · intro hM
    refine ⟨(Matrix.mulVecLin M).intertwiningMap_of_isIntertwiningMap ρ₂ ρ₁ fun g v => ?_,
      Matrix.toMatrix'_mulVecLin M⟩
    have hcomp := congrArg Matrix.mulVecLin (hM g)
    change Matrix.mulVecLin (M * LinearMap.toMatrix' (ρ₂ g)) =
      Matrix.mulVecLin (LinearMap.toMatrix' (ρ₁ g) * M) at hcomp
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix',
      LinearMap.mulVecLin_toMatrix'] at hcomp
    exact LinearMap.congr_fun hcomp v
  · rintro ⟨T, rfl⟩ g
    change LinearMap.toMatrix' T.toLinearMap * LinearMap.toMatrix' (ρ₂ g) =
      LinearMap.toMatrix' (ρ₁ g) * LinearMap.toMatrix' T.toLinearMap
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, T.isIntertwining' g]

end PrivateHelpers

/-! ### 2. Non-split Schur weights, trace duality, and general orthogonality -/

/-- For every finite-dimensional irreducible representation `ρ` over an arbitrary field `K` and
monoid `G` (in any characteristic), `End_G(ρ)` is a division `K`-algebra by Schur's lemma, so
`irrepWeight ρ * finrank K (End_G(ρ)) = finrank K V` (in particular
`finrank K (End_G(ρ)) ∣ finrank K V`). -/
theorem irrepWeight_mul_finrank_intertwiner {K : Type u} {G : Type v} {V : Type*}
    [Field K] [Monoid G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : ρ.IsIrreducible) :
    irrepWeight ρ * Module.finrank K (ρ.IntertwiningMap ρ) = Module.finrank K V := by
  have := hρ
  let D := Module.End (MonoidAlgebra K G) ρ.asModule
  have : IsScalarTower K D ρ.asModule := ⟨fun _ _ _ => rfl⟩
  have hD : Module.finrank K (ρ.IntertwiningMap ρ) = Module.finrank K D :=
    (Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)).toLinearEquiv.finrank_eq
  have hV : Module.finrank K ρ.asModule = Module.finrank K V := ρ.asModuleEquiv.finrank_eq
  have : FiniteDimensional K D :=
    (Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)).toLinearEquiv.finiteDimensional
  have hmul : Module.finrank K D * Module.finrank D ρ.asModule = Module.finrank K V := by
    rw [← hV]; exact Module.finrank_mul_finrank K D ρ.asModule
  rw [irrepWeight, hD, Nat.div_mul_cancel ⟨Module.finrank D ρ.asModule, hmul.symm⟩]

private theorem leftRegRep_mult_summary {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) :
    (∑ i : Fin r, irrepWeight (S.rep i) * d i = Fintype.card G) ∧
    (∀ g : G, (Representation.leftRegular K G).character g =
      ∑ i : Fin r, (irrepWeight (S.rep i) : K) * (S.rep i).character g) := by
  have : FiniteDimensional K (MonoidAlgebra K G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G K)
  have hreg : Module.finrank K (MonoidAlgebra K G) = Fintype.card G :=
    Module.finrank_eq_card_basis (MonoidAlgebra.basis G K)
  obtain ⟨mult, hdim, hchar, hint⟩ := exists_irred_mult_summary hcard S (Fintype.card G)
    (Representation.leftRegular K G) hreg
  have hmult : ∀ i : Fin r, mult i = irrepWeight (S.rep i) := fun i => by
    have heq : mult i * Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = d i := by
      rw [← hint i, (Representation.leftRegularMapEquiv (S.rep i)).finrank_eq, Module.finrank_pi,
        Fintype.card_fin]
    have hw : irrepWeight (S.rep i) * Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) =
        d i := by
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        irrepWeight_mul_finrank_intertwiner (S.irred i)
    have hpos : 0 < Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) := by
      have := S.irred i
      rw [(Representation.IntertwiningMap.equivAlgEnd (ρ := S.rep i)).toLinearEquiv.finrank_eq]
      have : FiniteDimensional K (Module.End (MonoidAlgebra K G) (S.rep i).asModule) :=
        (Representation.IntertwiningMap.equivAlgEnd (ρ := S.rep i)).toLinearEquiv.finiteDimensional
      exact Module.finrank_pos (R := K) (M := Module.End (MonoidAlgebra K G) (S.rep i).asModule)
    exact Nat.mul_right_cancel hpos (heq.trans hw.symm)
  refine ⟨?_, fun g => ?_⟩
  · rw [← hreg, hdim]
    exact Finset.sum_congr rfl fun i _ => by rw [hmult i]
  · rw [hchar g]
    exact Finset.sum_congr rfl fun i _ => by rw [hmult i]

/-- **Non-split Wedderburn dimension identity:** `∑ i, w_i * d_i = |G|` over every field `K` with
`(|G| : K) ≠ 0`. -/
theorem sum_irrepWeight_mul_dim {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) :
    ∑ i : Fin r, irrepWeight (S.rep i) * d i = Fintype.card G :=
  (leftRegRep_mult_summary hcard S).1

/-- **Non-split regular character identity:** over every field `K` with `(|G| : K) ≠ 0`,
`∑ i, (w_i : K) * χ_i(g) = if g = 1 then (|G| : K) else 0`. -/
theorem regularChar_eq_sum_irrepWeight {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    [DecidableEq G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (g : G) :
    ∑ i : Fin r, (irrepWeight (S.rep i) : K) * (S.rep i).character g =
      if g = 1 then (Fintype.card G : K) else 0 := by
  rw [← leftRegular_character (K := K) g, (leftRegRep_mult_summary hcard S).2 g]

/-- **Non-degeneracy of the module trace pairing on `End_G(ρ)`:** for every representation `ρ`
over any field `K` with `(|G| : K) ≠ 0`, if `A ∈ End_G(ρ)` satisfies `Tr(A * B) = 0` for all
`B ∈ End_G(ρ)`, then `A = 0`. -/
theorem trace_intertwiner_nondegenerate {K : Type u} {G : Type v} {d : ℕ} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) (ρ : Representation K G (Fin d → K))
    {A : Matrix (Fin d) (Fin d) K} (hA : ∀ g : G, A * matrixRepStd ρ g = matrixRepStd ρ g * A)
    (hperp : ∀ B : Matrix (Fin d) (Fin d) K,
      (∀ g : G, B * matrixRepStd ρ g = matrixRepStd ρ g * B) → (A * B).trace = 0) :
    A = 0 := by
  ext i j
  have h0 := hperp (avgMat ρ ρ (Matrix.single j i 1)) (avgMat_intertwine ρ ρ _)
  rw [trace_mul_avgMat hcard ρ hA, Matrix.trace_mul_comm, trace_single_mul] at h0
  exact h0

private theorem toLinearMap_sum_smul {K : Type u} {G : Type v} {V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] {ρ : Representation K G V} {ι : Type*}
    (s : Finset ι) (c : ι → K) (f : ι → ρ.IntertwiningMap ρ) :
    (∑ i ∈ s, c i • f i).toLinearMap = ∑ i ∈ s, c i • (f i).toLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((c a • (f a).toLinearMap) + ·) ih

private theorem toMatrix'_eq_sum_repr {K : Type u} {G : Type v} {d k : ℕ} [Field K] [Group G]
    {ρ : Representation K G (Fin d → K)} (b : Module.Basis (Fin k) K (ρ.IntertwiningMap ρ))
    (T : ρ.IntertwiningMap ρ) :
    LinearMap.toMatrix' T.toLinearMap =
      ∑ α : Fin k, (b.repr T α) • LinearMap.toMatrix' (b α).toLinearMap := by
  conv_lhs => rw [← b.sum_repr T]
  rw [toLinearMap_sum_smul, map_sum]
  exact Finset.sum_congr rfl fun α _ => map_smul _ _ _

private theorem gramIntertwiner_mulVec_injective {K : Type u} {G : Type v} {d : ℕ} [Field K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) (ρ : Representation K G (Fin d → K))
    (b : Module.Basis (Fin (Module.finrank K (ρ.IntertwiningMap ρ))) K (ρ.IntertwiningMap ρ)) :
    Function.Injective (Matrix.of fun α β =>
      (LinearMap.toMatrix' (b α).toLinearMap * LinearMap.toMatrix' (b β).toLinearMap).trace).mulVec
    := by
  let e := fun α => LinearMap.toMatrix' (b α).toLinearMap
  let Gmat : Matrix (Fin _) (Fin _) K := Matrix.of fun α β => (e α * e β).trace
  have hker : ∀ v, Gmat *ᵥ v = 0 → v = 0 := fun v hv => by
    let C : ρ.IntertwiningMap ρ := ∑ β, v β • b β
    have hCmat : LinearMap.toMatrix' C.toLinearMap = ∑ β, v β • e β := by
      rw [toLinearMap_sum_smul, map_sum]
      exact Finset.sum_congr rfl fun β _ => map_smul _ _ _
    have hC0 : LinearMap.toMatrix' C.toLinearMap = 0 := by
      refine trace_intertwiner_nondegenerate hcard ρ
        ((toMatrix'_intertwine_iff ρ ρ _).mpr ⟨C, rfl⟩) fun B hB => ?_
      obtain ⟨T, rfl⟩ := (toMatrix'_intertwine_iff ρ ρ B).mp hB
      rw [Matrix.trace_mul_comm, toMatrix'_eq_sum_repr b T, hCmat, Matrix.sum_mul,
        Matrix.trace_sum]
      refine Finset.sum_eq_zero fun α _ => ?_
      simp only [Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_sum, smul_eq_mul]
      have hsum : (∑ β, v β * (b.repr T α * (e α * e β).trace)) =
          b.repr T α * (Gmat *ᵥ v) α := by
        simp only [Matrix.mulVec, dotProduct, Gmat, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      rw [hsum, congrFun hv α, Pi.zero_apply, mul_zero]
    have hCz : C = 0 := Representation.IntertwiningMap.ext
      (LinearMap.toMatrix'.injective (hC0.trans (map_zero _).symm))
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent v hCz)
  intro v₁ v₂ h
  exact sub_eq_zero.mp (hker (v₁ - v₂) (by rw [Matrix.mulVec_sub, h, sub_self]))

/-- Existence of a trace-dual basis `DualIntertwinerBasis ρ k` of `End_G(ρ)` over any field `K`
with `(|G| : K) ≠ 0`, where `k = finrank K (End_G(ρ))`. -/
theorem exists_dualIntertwinerBasis {K : Type u} {G : Type v} {d : ℕ} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) (ρ : Representation K G (Fin d → K)) :
    Nonempty (DualIntertwinerBasis ρ (Module.finrank K (ρ.IntertwiningMap ρ))) := by
  let b := Module.finBasis K (ρ.IntertwiningMap ρ)
  let e := fun α => LinearMap.toMatrix' (b α).toLinearMap
  have he_comm : ∀ α g, e α * matrixRepStd ρ g = matrixRepStd ρ g * e α := fun α =>
    (toMatrix'_intertwine_iff ρ ρ (e α)).mpr ⟨b α, rfl⟩
  let Gmat : Matrix (Fin _) (Fin _) K := Matrix.of fun α β => (e α * e β).trace
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp
    (gramIntertwiner_mulVec_injective hcard ρ b)
  let Ginv : Matrix (Fin _) (Fin _) K := u⁻¹.val
  have hGR : Gmat * Ginv = 1 := by rw [← show u.val = Gmat from hu]; exact u.mul_inv
  let e' : Fin _ → Matrix (Fin d) (Fin d) K := fun β => ∑ γ, Ginv γ β • e γ
  have he'_comm : ∀ β g, e' β * matrixRepStd ρ g = matrixRepStd ρ g * e' β := fun β g => by
    simp only [e', Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_congr rfl fun γ _ => congrArg (Ginv γ β • ·) (he_comm γ g)
  have hbiorth : ∀ α β, (e α * e' β).trace = if α = β then 1 else 0 := fun α β => by
    simp only [e', Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    have hmul : (∑ γ, Ginv γ β * (e α * e γ).trace) = (Gmat * Ginv) α β := by
      simp only [Matrix.mul_apply, Gmat, Matrix.of_apply, mul_comm]
    rw [hmul, hGR, Matrix.one_apply]
  refine ⟨⟨e, e', he_comm, he'_comm, hbiorth, fun M hM => ?_⟩⟩
  obtain ⟨T, rfl⟩ := (toMatrix'_intertwine_iff ρ ρ M).mp hM
  have hexp : LinearMap.toMatrix' T.toLinearMap = ∑ α, (b.repr T α) • e α :=
    toMatrix'_eq_sum_repr b T
  conv_lhs => rw [hexp]
  refine Finset.sum_congr rfl fun β _ => congrArg (· • e β) ?_
  rw [hexp, Matrix.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hbiorth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Cross Schur matrix-coefficient orthogonality** over an arbitrary field `K` (no
`[IsAlgClosed K]` needed): for non-isomorphic irreps `ρ₁, ρ₂`,
`∑ g : G, matrixRepStd ρ₁ g a b * matrixRepStd ρ₂ g⁻¹ c d = 0`. -/
theorem schur_matrixCoeff_cross_eq_zero {K : Type u} {G : Type v} {d₁ d₂ : ℕ} [Field K]
    [Group G] [Fintype G] {ρ₁ : Representation K G (Fin d₁ → K)}
    {ρ₂ : Representation K G (Fin d₂ → K)} (h₁ : ρ₁.IsIrreducible) (h₂ : ρ₂.IsIrreducible)
    (hnon : ¬ Nonempty (ρ₁.Equiv ρ₂)) (a b : Fin d₁) (c d : Fin d₂) :
    ∑ g : G, matrixRepStd ρ₁ g a b * matrixRepStd ρ₂ g⁻¹ c d = 0 := by
  let M : Matrix (Fin d₁) (Fin d₂) K :=
    ∑ g : G, matrixRepStd ρ₁ g * Matrix.single b c (1 : K) * matrixRepStd ρ₂ g⁻¹
  have hM : ∀ h : G, M * matrixRepStd ρ₂ h = matrixRepStd ρ₁ h * M := fun h => by
    simp only [M, Matrix.sum_mul, Matrix.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, Matrix.mul_assoc, ← map_mul]
    rw [← Matrix.mul_assoc (matrixRepStd ρ₁ h), ← map_mul, show h * (h⁻¹ * g) = g by group,
      show (h⁻¹ * g)⁻¹ = g⁻¹ * h by group]
  obtain ⟨T, hT⟩ := (toMatrix'_intertwine_iff ρ₁ ρ₂ M).mp hM
  have := h₁
  have := h₂
  have : IsEmpty (ρ₂.Equiv ρ₁) := ⟨fun e => hnon ⟨e.symm⟩⟩
  have hT0 : T = 0 := Subsingleton.elim T 0
  have hM0 : M = 0 := by
    rw [← hT, hT0]; exact map_zero LinearMap.toMatrix'
  have hent := congrFun (congrFun hM0 a) d
  simp only [M, Matrix.sum_apply, mul_single_mul_entry] at hent
  exact hent

/-- **Non-split self Schur matrix-coefficient orthogonality:** for any representation `ρ` over a
field `K` with `(|G| : K) ≠ 0` and any trace-dual basis `B` of `End_G(ρ)`,
`(|G| : K)⁻¹ * ∑ g : G, matrixRepStd ρ g a b * matrixRepStd ρ g⁻¹ c d' =`
`∑ α, B.basis α a d' * B.dual α c b`. -/
theorem schur_matrixCoeff_self_nonsplit {K : Type u} {G : Type v} {d k : ℕ} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {ρ : Representation K G (Fin d → K)}
    (B : DualIntertwinerBasis ρ k) (a b c d' : Fin d) :
    (Fintype.card G : K)⁻¹ * ∑ g : G, matrixRepStd ρ g a b * matrixRepStd ρ g⁻¹ c d' =
      ∑ α : Fin k, B.basis α a d' * B.dual α c b := by
  have hexp := B.span_eq (avgMat ρ ρ (Matrix.single b c 1)) (avgMat_intertwine ρ ρ _)
  have hent := congrFun (congrFun hexp a) d'
  rw [show (avgMat ρ ρ (Matrix.single b c 1)) a d' =
      (Fintype.card G : K)⁻¹ * ∑ g : G, matrixRepStd ρ g a b * matrixRepStd ρ g⁻¹ c d' by
    simp only [avgMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_single_mul_entry]]
    at hent
  rw [hent]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.trace_mul_comm, trace_mul_avgMat hcard ρ (B.dual_comm α), Matrix.trace_mul_comm,
    trace_single_mul, mul_comm]

/-! ### 3. General Peter–Weyl inversion, Plancherel, central idempotents, and Wedderburn–Artin -/

/-- **Finite-group Peter–Weyl / Non-Abelian Fourier Inversion Theorem** (arbitrary field `K` with
`(|G| : K) ≠ 0`, split or non-split): every function `f : G → K` is reconstructed pointwise from
its matrix Fourier coefficients at a complete irrep system `S` weighted by `irrepWeight`. -/
theorem peterWeyl_inversion {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (f : G → K) (g : G) :
    f g = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
      (irrepWeight (S.rep i) : K) *
        (fourierMat (matrixRepStd (S.rep i)) f * matrixRepStd (S.rep i) g⁻¹).trace := by
  classical
  have hstep : ∀ i : Fin r,
      (fourierMat (matrixRepStd (S.rep i)) f * matrixRepStd (S.rep i) g⁻¹).trace =
        ∑ x : G, f x * (S.rep i).character (x * g⁻¹) := fun i => by
    simp only [fourierMat, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, ← map_mul, trace_matrixRepOfBasis]
  simp_rw [hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : G,
      ∑ i : Fin r, (irrepWeight (S.rep i) : K) * (f x * (S.rep i).character (x * g⁻¹)) =
        if x = g then (Fintype.card G : K) * f g else 0 := fun x => by
    have hfac : ∑ i : Fin r, (irrepWeight (S.rep i) : K) * (f x * (S.rep i).character (x * g⁻¹)) =
        f x * ∑ i : Fin r, (irrepWeight (S.rep i) : K) * (S.rep i).character (x * g⁻¹) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, regularChar_eq_sum_irrepWeight hcard S (x * g⁻¹)]
    by_cases hxg : x = g
    · subst hxg; simp only [mul_inv_cancel, ↓reduceIte, mul_comm]
    · have hne : x * g⁻¹ ≠ 1 := fun h => hxg (mul_inv_eq_one.mp h)
      simp only [hne, hxg, ↓reduceIte, mul_zero]
  simp_rw [← Finset.mul_sum, hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_mul_cancel_left₀ hcard]

/-- **Injectivity of the non-Abelian matrix Fourier transform** for any complete irrep system in
coprime characteristic. -/
theorem fourierMat_injective {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) {f h : G → K}
    (heq : ∀ i : Fin r,
      fourierMat (matrixRepStd (S.rep i)) f = fourierMat (matrixRepStd (S.rep i)) h) :
    f = h := by
  funext g
  rw [peterWeyl_inversion hcard S f g, peterWeyl_inversion hcard S h g]
  simp_rw [heq]

/-- **General Non-Abelian Plancherel Identity** (arbitrary coprime field `K`, split or non-split):
`∑ g, f g * h g = |G|⁻¹ ∑ i, w_i * Tr(f̂(ρ_i) * h̃̂(ρ_i))`, where `h̃(x) = h(x⁻¹)`. -/
theorem plancherel_inner {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (f h : G → K) :
    ∑ g : G, f g * h g = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
      (irrepWeight (S.rep i) : K) *
        (fourierMat (matrixRepStd (S.rep i)) f *
          fourierMat (matrixRepStd (S.rep i)) (fun x => h x⁻¹)).trace :=
  by
  conv_lhs =>
    arg 2; ext g
    rw [peterWeyl_inversion hcard S f g, mul_assoc]
  rw [← Finset.mul_sum]; congr 1
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  have hrev : fourierMat (matrixRepStd (S.rep i)) (fun x => h x⁻¹) =
      ∑ g : G, h g • matrixRepStd (S.rep i) g⁻¹ :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp only [Equiv.inv_apply, inv_inv]
  rw [hrev, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_comm]

/-- The `i`-th central primitive idempotent `e_i(g) = |G|⁻¹ * w_i * χ_i(g⁻¹)` in the group
convolution algebra `G → K`. Using `irrepWeight` (rather than `d i`) ensures `e_i` is an exact
idempotent even for non-split irreps and in positive coprime characteristic where `(d i : K) = 0`.
-/
@[expose] noncomputable def centralIdempotent {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d) (i : Fin r) (g : G) :
    K :=
  (Fintype.card G : K)⁻¹ * (irrepWeight (S.rep i) : K) * (S.rep i).character g⁻¹

/-- `centralIdempotent S i` is a class function (`e_i(x g x⁻¹) = e_i(g)`). -/
theorem centralIdempotent_conj {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d) (i : Fin r) (x g : G) :
    centralIdempotent S i (x * g * x⁻¹) = centralIdempotent S i g := by
  simp only [centralIdempotent]
  rw [show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group, Representation.char_conj]

/-- **Resolution of unity:** the central primitive idempotents sum to `Pi.single 1 1`. -/
theorem sum_centralIdempotent_eq_single_one {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] [DecidableEq G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) :
    ∑ i : Fin r, centralIdempotent S i = Pi.single (1 : G) (1 : K) := by
  funext g
  simp only [Finset.sum_apply, centralIdempotent, mul_assoc, ← Finset.mul_sum,
    regularChar_eq_sum_irrepWeight hcard S g⁻¹, Pi.single_apply]
  by_cases hg : g = 1
  · subst hg; simp only [inv_one, ↓reduceIte, inv_mul_cancel₀ hcard]
  · simp only [inv_eq_one, hg, ↓reduceIte, mul_zero]

/-- **Fourier action of central primitive idempotents:** `ê_i(ρ_j) = δ_{j, i} · I`. -/
theorem fourierMat_centralIdempotent {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (i j : Fin r) :
    fourierMat (matrixRepStd (S.rep j)) (centralIdempotent S i) = if j = i then 1 else 0 := by
  classical
  have hne_zero : ∀ k : Fin r, j ≠ k →
      fourierMat (matrixRepStd (S.rep j)) (centralIdempotent S k) = 0 := fun k hjk => by
    ext a b
    simp only [fourierMat, centralIdempotent, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, ← trace_matrixRepOfBasis (Pi.basisFun K _), Matrix.trace,
      Matrix.diag_apply]
    have hre : ∑ g : G,
        ((Fintype.card G : K)⁻¹ * (irrepWeight (S.rep k) : K) *
          ∑ c : Fin (d k), matrixRepStd (S.rep k) g⁻¹ c c) * matrixRepStd (S.rep j) g a b =
        (Fintype.card G : K)⁻¹ * (irrepWeight (S.rep k) : K) *
          ∑ c : Fin (d k), ∑ g : G,
            matrixRepStd (S.rep j) g a b * matrixRepStd (S.rep k) g⁻¹ c c := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hre]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ =>
      schur_matrixCoeff_cross_eq_zero (S.irred j) (S.irred k)
        (S.pairwise_noniso j k hjk) a b c c)
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl]
    have hsum : ∑ k : Fin r, fourierMat (matrixRepStd (S.rep j)) (centralIdempotent S k) = 1 := by
      have hlin : ∑ k : Fin r, fourierMat (matrixRepStd (S.rep j)) (centralIdempotent S k) =
          fourierMat (matrixRepStd (S.rep j)) (∑ k : Fin r, centralIdempotent S k) := by
        simp only [fourierMat, Finset.sum_apply, Finset.sum_smul]; rw [Finset.sum_comm]
      rw [hlin, sum_centralIdempotent_eq_single_one hcard S, fourierMat_single, one_smul, map_one]
    rwa [Finset.sum_eq_single j (fun k _ hkj => hne_zero k (Ne.symm hkj))
      (fun h => absurd (Finset.mem_univ j) h)] at hsum
  · rw [ite_eq_right hji]; exact hne_zero i hji

/-- **Unconditional non-vanishing of Schur weights:** `(irrepWeight (S.rep i) : K) ≠ 0` over every
field `K` with `(|G| : K) ≠ 0` (even when `(d i : K) = 0` in characteristic `p > 0`). -/
theorem irrepWeight_cast_ne_zero {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (i : Fin r) :
    (irrepWeight (S.rep i) : K) ≠ 0 := by
  intro hw0
  have he0 : centralIdempotent S i = 0 := by
    funext g; simp only [centralIdempotent, hw0, mul_zero, zero_mul, Pi.zero_apply]
  have h1 := fourierMat_centralIdempotent hcard S i i
  rw [ite_eq_left rfl, he0, fourierMat_zero] at h1
  have := ((isIrreducible_iff _).mp (S.irred i)).1
  have hpos : 0 < d i := by
    have := Module.finrank_pos (R := K) (M := Fin (d i) → K)
    rwa [Module.finrank_pi, Fintype.card_fin] at this
  have h01 := congrFun (congrFun h1 ⟨0, hpos⟩) ⟨0, hpos⟩
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h01
  exact zero_ne_one h01

private theorem completeIrrepSystemOfSumEqCard_complete {K : Type u} {G : Type v} [Field K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (rep : ∀ i : Fin r, Representation K G (Fin (d i) → K))
    (hirred : ∀ i : Fin r, (rep i).IsIrreducible)
    (hnoniso : ∀ i j : Fin r, i ≠ j → ¬ Nonempty ((rep i).Equiv (rep j)))
    (hsum : ∑ i : Fin r, irrepWeight (rep i) * d i = Fintype.card G)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (hρ : ρ.IsIrreducible) :
    ∃ i : Fin r, Nonempty (ρ.Equiv (rep i)) := by
  classical
  have hex := exists_completeIrrepSystem K G hcard
  let r₀ := hex.choose
  let d₀ := hex.choose_spec.choose
  let S₀ : CompleteIrrepSystem K G r₀ d₀ := Classical.choice hex.choose_spec.choose_spec
  let φ : Fin r → Fin r₀ := fun i => (S₀.complete (rep i) (hirred i)).choose
  have hφ_iso : ∀ i : Fin r, Nonempty ((rep i).Equiv (S₀.rep (φ i))) :=
    fun i => (S₀.complete (rep i) (hirred i)).choose_spec
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h => by
    by_contra hne
    obtain ⟨e₁⟩ := hφ_iso i₁
    obtain ⟨e₂⟩ := hφ_iso i₂
    exact hnoniso i₁ i₂ hne ⟨e₁.trans (h ▸ e₂.symm)⟩
  have hterm : ∀ i : Fin r, irrepWeight (rep i) * d i = irrepWeight (S₀.rep (φ i)) * d₀ (φ i) :=
    fun i => by
      obtain ⟨e⟩ := hφ_iso i
      have hd : d i = d₀ (φ i) := by
        have := e.toLinearEquiv.finrank_eq
        simpa only [Module.finrank_pi, Fintype.card_fin] using this
      have hend := (intertwinerCongrEquiv e e).finrank_eq
      simp only [irrepWeight, Module.finrank_pi, Fintype.card_fin, hd, hend]
  have himg : Finset.univ.image φ = Finset.univ := by
    have hsum_img : ∑ j ∈ Finset.univ.image φ, irrepWeight (S₀.rep j) * d₀ j =
        ∑ j : Fin r₀, irrepWeight (S₀.rep j) * d₀ j := by
      rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
      exact (Finset.sum_congr rfl fun i _ => (hterm i).symm).trans
        (hsum.trans (sum_irrepWeight_mul_dim hcard S₀).symm)
    have hdiff : ∑ j ∈ Finset.univ \ Finset.univ.image φ, irrepWeight (S₀.rep j) * d₀ j = 0 := by
      have hsplit := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image φ))
        (f := fun j => irrepWeight (S₀.rep j) * d₀ j)
      omega
    ext j; simp only [Finset.mem_univ, iff_true]
    by_contra hnot
    have hmem : j ∈ Finset.univ \ Finset.univ.image φ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
      hnot⟩
    have h0 := (Finset.sum_eq_zero_iff.mp hdiff) j hmem
    have hw_pos : 0 < irrepWeight (S₀.rep j) := Nat.pos_of_ne_zero fun hz =>
      irrepWeight_cast_ne_zero hcard S₀ j (by rw [hz, Nat.cast_zero])
    have := ((isIrreducible_iff _).mp (S₀.irred j)).1
    have hd_pos : 0 < d₀ j := by
      have := Module.finrank_pos (R := K) (M := Fin (d₀ j) → K)
      rwa [Module.finrank_pi, Fintype.card_fin] at this
    exact Nat.ne_of_gt (Nat.mul_pos hw_pos hd_pos) h0
  obtain ⟨j, ⟨ej⟩⟩ := S₀.complete ρ hρ
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ j)
  obtain ⟨ei⟩ := hφ_iso i
  exact ⟨i, ⟨ej.trans (hi ▸ ei.symm)⟩⟩

/-- **Completeness criterion by Wedderburn dimension saturation:** any finite family of pairwise
non-isomorphic irreducible representations satisfying `∑ i, irrepWeight (rep i) * d i = |G|` over
a coprime field `K` (`(|G| : K) ≠ 0`) forms a `CompleteIrrepSystem K G r d`. -/
noncomputable def completeIrrepSystemOfSumEqCard {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (rep : ∀ i : Fin r, Representation K G (Fin (d i) → K))
    (hirred : ∀ i : Fin r, (rep i).IsIrreducible)
    (hnoniso : ∀ i j : Fin r, i ≠ j → ¬ Nonempty ((rep i).Equiv (rep j)))
    (hsum : ∑ i : Fin r, irrepWeight (rep i) * d i = Fintype.card G) :
    CompleteIrrepSystem K G r d :=
  ⟨rep, hirred, hnoniso, completeIrrepSystemOfSumEqCard_complete hcard rep hirred hnoniso hsum⟩

/-- The `i`-th representation of `completeIrrepSystemOfSumEqCard` is `rep i`. -/
@[simp] theorem completeIrrepSystemOfSumEqCard_rep {K : Type u} {G : Type v} [Field K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (rep : ∀ i : Fin r, Representation K G (Fin (d i) → K))
    (hirred : ∀ i : Fin r, (rep i).IsIrreducible)
    (hnoniso : ∀ i j : Fin r, i ≠ j → ¬ Nonempty ((rep i).Equiv (rep j)))
    (hsum : ∑ i : Fin r, irrepWeight (rep i) * d i = Fintype.card G) (i : Fin r) :
    (completeIrrepSystemOfSumEqCard hcard rep hirred hnoniso hsum).rep i = rep i := by
  rfl

/-- Every `centralIdempotent S i` is central in the convolution algebra `G → K`. -/
theorem groupConv_centralIdempotent_comm {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d) (i : Fin r) (f : G → K) :
    groupConv (centralIdempotent S i) f = groupConv f (centralIdempotent S i) :=
  groupConv_comm_of_isConjInvariant (centralIdempotent S i) f (centralIdempotent_conj S i)

/-- **Mutual orthogonality and idempotence:** `e_i * e_j = δ_{i, j} e_i` under `groupConv`. -/
theorem groupConv_centralIdempotent_mul {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (i j : Fin r) :
    groupConv (centralIdempotent S i) (centralIdempotent S j) =
      if i = j then centralIdempotent S i else 0 := by
  refine fourierMat_injective hcard S fun m => ?_
  rw [fourierMat_groupConv, fourierMat_centralIdempotent hcard S i m,
    fourierMat_centralIdempotent hcard S j m]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, fourierMat_centralIdempotent hcard S i m]
    split_ifs <;> simp only [mul_one, mul_zero]
  · rw [ite_eq_right hij, fourierMat_zero]
    by_cases hmi : m = i
    · subst hmi; simp only [↓reduceIte, hij, mul_zero]
    · simp only [hmi, ↓reduceIte, zero_mul]

/-- **Isotypic projection:** convolving `f` with `e_i` isolates the `i`-th matrix Fourier block. -/
theorem fourierMat_groupConv_centralIdempotent {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (i j : Fin r) (f : G → K) :
    fourierMat (matrixRepStd (S.rep j)) (groupConv (centralIdempotent S i) f) =
      if h : j = i then h ▸ fourierMat (matrixRepStd (S.rep i)) f else 0 := by
  rw [fourierMat_groupConv, fourierMat_centralIdempotent hcard S i j]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, ↓reduceDIte, one_mul]
  · simp only [hji, ↓reduceIte, ↓reduceDIte, zero_mul]

/-- The centralizer `K`-subalgebra of `End_G(ρ)` inside `Matrix (Fin d) (Fin d) K`. In the split
case (`finrank K (End_G(ρ)) = 1`), this equals the full matrix algebra `⊤`. -/
@[expose] noncomputable def intertwinerCentralizer {K : Type u} {G : Type v} {d : ℕ} [Field K]
    [Group G] (ρ : Representation K G (Fin d → K)) : Subalgebra K (Matrix (Fin d) (Fin d) K) :=
  Subalgebra.centralizer K
    {T : Matrix (Fin d) (Fin d) K | ∀ g : G, T * matrixRepStd ρ g = matrixRepStd ρ g * T}

private theorem dualBasis_sum_mul_eq_one {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (i : Fin r) {k : ℕ}
    (B : DualIntertwinerBasis (S.rep i) k) :
    (irrepWeight (S.rep i) : K) • ∑ α : Fin k, B.basis α * B.dual α = 1 := by
  have he := fourierMat_centralIdempotent hcard S i i
  rw [ite_eq_left rfl] at he; rw [← he]
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul, fourierMat,
    centralIdempotent, ← trace_matrixRepOfBasis (Pi.basisFun K _), Matrix.trace,
    Matrix.diag_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ c : Fin (d i),
      ∑ α : Fin k, B.basis α a c * B.dual α c b =
        (Fintype.card G : K)⁻¹ *
          ∑ g : G, matrixRepStd (S.rep i) g a b * matrixRepStd (S.rep i) g⁻¹ c c :=
    fun c => (schur_matrixCoeff_self_nonsplit hcard B a b c c).symm
  simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

section WedderburnHelpers

private theorem eq_groupAlgebraOfFun_coeff {K : Type u} {G : Type v} [Field K] [Fintype G]
    (x : MonoidAlgebra K G) : x = groupAlgebraOfFun K G (fun g => x.coeff g) := by
  apply MonoidAlgebra.coeff_injective; ext w
  exact (coeff_groupAlgebraOfFun (fun g => x.coeff g) w).symm

private theorem monoidAlgebra_coeff_mul_eq_groupConv {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (x y : MonoidAlgebra K G) :
    (fun g => (x * y).coeff g) = groupConv (fun g => x.coeff g) (fun g => y.coeff g) := by
  funext w
  conv_lhs =>
    rw [eq_groupAlgebraOfFun_coeff x, eq_groupAlgebraOfFun_coeff y,
      ← groupAlgebraOfFun_groupConv, coeff_groupAlgebraOfFun]

private noncomputable def wedderburnInvFun {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d)
    (M : ∀ i : Fin r, intertwinerCentralizer (S.rep i)) : G → K := fun g =>
  (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
    (irrepWeight (S.rep i) : K) * ((M i).val * matrixRepStd (S.rep i) g⁻¹).trace

private theorem fourierMat_wedderburnInvFun {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (M : ∀ i : Fin r, intertwinerCentralizer (S.rep i))
    (j : Fin r) :
    fourierMat (matrixRepStd (S.rep j)) (wedderburnInvFun S M) = (M j).val := by
  obtain ⟨B⟩ := exists_dualIntertwinerBasis hcard (S.rep j)
  ext a b
  simp only [fourierMat, wedderburnInvFun, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    have hre : ∑ g : G, ∑ e₁ : Fin (d j), ∑ e₂ : Fin (d j),
        (Fintype.card G : K)⁻¹ * ((irrepWeight (S.rep j) : K) *
          ((M j).val e₁ e₂ * matrixRepStd (S.rep j) g⁻¹ e₂ e₁)) * matrixRepStd (S.rep j) g a b =
        (irrepWeight (S.rep j) : K) * ∑ e₁ : Fin (d j), ∑ e₂ : Fin (d j), (M j).val e₁ e₂ *
          ((Fintype.card G : K)⁻¹ *
            ∑ g : G, matrixRepStd (S.rep j) g a b * matrixRepStd (S.rep j) g⁻¹ e₂ e₁) := by
      sum_ring
    rw [hre]; simp_rw [schur_matrixCoeff_self_nonsplit hcard B a b]
    have hcomm : ∀ α, B.basis α * (M j).val = (M j).val * B.basis α := fun α =>
      (M j).property (B.basis α) (B.basis_comm α)
    have hmat : ((irrepWeight (S.rep j) : K) • ∑ α, B.basis α * (M j).val * B.dual α) a b =
        (M j).val a b := by
      have heq : (irrepWeight (S.rep j) : K) • ∑ α, B.basis α * (M j).val * B.dual α =
          (M j).val * ((irrepWeight (S.rep j) : K) • ∑ α, B.basis α * B.dual α) := by
        rw [Matrix.mul_smul, Matrix.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun α _ => by rw [hcomm α, Matrix.mul_assoc]
      rw [heq, dualBasis_sum_mul_eq_one hcard S j B, Matrix.mul_one]
    rw [← hmat]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul]
    sum_ring
  · intro i _ hij
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun e₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun e₂ _ => ?_
    have hfac : ∑ g : G, (Fintype.card G : K)⁻¹ * ((irrepWeight (S.rep i) : K) *
          ((M i).val e₁ e₂ * matrixRepStd (S.rep i) g⁻¹ e₂ e₁)) * matrixRepStd (S.rep j) g a b =
        ((Fintype.card G : K)⁻¹ * (irrepWeight (S.rep i) : K) * (M i).val e₁ e₂) *
          ∑ g : G, matrixRepStd (S.rep j) g a b * matrixRepStd (S.rep i) g⁻¹ e₂ e₁ := by
      sum_ring
    rw [hfac, schur_matrixCoeff_cross_eq_zero (S.irred j) (S.irred i)
      (S.pairwise_noniso j i (Ne.symm hij)) a b e₂ e₁, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem fourierMat_coeff_one {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    {d : ℕ} (ρ : Representation K G (Fin d → K)) :
    fourierMat (matrixRepStd ρ) (fun g => (1 : MonoidAlgebra K G).coeff g) = 1 := by
  classical
  have h1 : (fun g : G => (1 : MonoidAlgebra K G).coeff g) = Pi.single 1 1 := by
    funext g
    simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Pi.single_apply]
  rw [h1, fourierMat_single, one_smul, map_one]

private theorem fourierMat_coeff_algebraMap {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] {d : ℕ} (ρ : Representation K G (Fin d → K)) (c : K) :
    fourierMat (matrixRepStd ρ)
      (fun g => (algebraMap K (MonoidAlgebra K G) c).coeff g) = c • 1 := by
  classical
  have hc : (fun g : G => (algebraMap K (MonoidAlgebra K G) c).coeff g) = Pi.single 1 c := by
    funext g
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply, Pi.single_apply]
  rw [hc, fourierMat_single, map_one]

private noncomputable def wedderburnFwdHom {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d) :
    MonoidAlgebra K G →ₐ[K] ∀ i : Fin r, intertwinerCentralizer (S.rep i) where
  toFun x i := ⟨fourierMat (matrixRepStd (S.rep i)) (fun g => x.coeff g), fun T hT => by
      simp only [fourierMat, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      exact Finset.sum_congr rfl fun g _ => congrArg (x.coeff g • ·) (hT g)⟩
  map_one' := funext fun i => Subtype.ext (fourierMat_coeff_one (S.rep i))
  map_mul' x y := funext fun i => Subtype.ext <| by
    change fourierMat (matrixRepStd (S.rep i)) (fun g => (x * y).coeff g) =
      fourierMat (matrixRepStd (S.rep i)) (fun g => x.coeff g) *
        fourierMat (matrixRepStd (S.rep i)) (fun g => y.coeff g)
    rw [monoidAlgebra_coeff_mul_eq_groupConv, fourierMat_groupConv]
  map_zero' := funext fun i => Subtype.ext <| by
    change fourierMat (matrixRepStd (S.rep i)) (fun g => (0 : MonoidAlgebra K G).coeff g) = 0
    simp only [MonoidAlgebra.coeff_zero]; exact fourierMat_zero _
  map_add' x y := funext fun i => Subtype.ext <| by
    change fourierMat (matrixRepStd (S.rep i)) (fun g => (x + y).coeff g) = _
    simp only [MonoidAlgebra.coeff_add]; exact fourierMat_add _ _ _
  commutes' c := funext fun i => Subtype.ext <| by
    rw [show (algebraMap K (∀ j : Fin r, intertwinerCentralizer (S.rep j)) c i).val =
        c • (1 : Matrix (Fin (d i)) (Fin (d i)) K) from by
      simp only [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
        Subalgebra.coe_one]]
    exact fourierMat_coeff_algebraMap (S.rep i) c

private theorem wedderburnFwdHom_bijective {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) :
    Function.Bijective (wedderburnFwdHom S) := by
  classical
  let invM (M : ∀ i : Fin r, intertwinerCentralizer (S.rep i)) : MonoidAlgebra K G :=
    groupAlgebraOfFun K G (wedderburnInvFun S M)
  have hinvC : ∀ M g, (invM M).coeff g = wedderburnInvFun S M g := fun M g =>
    coeff_groupAlgebraOfFun (wedderburnInvFun S M) g
  refine ⟨fun x y hxy => ?_, fun M => ⟨invM M, ?_⟩⟩
  · apply MonoidAlgebra.coeff_injective; ext g
    exact congrFun (fourierMat_injective hcard S fun i =>
      congrArg Subtype.val (congrFun hxy i)) g
  · funext j; apply Subtype.ext
    change fourierMat (matrixRepStd (S.rep j)) (fun g => (invM M).coeff g) = (M j).val
    simp_rw [hinvC]
    exact fourierMat_wedderburnInvFun hcard S M j

end WedderburnHelpers

/-- **Full Non-Split Wedderburn–Artin `K`-Algebra Equivalence** (arbitrary field `K` with
`(|G| : K) ≠ 0`): the non-Abelian matrix Fourier transform defines an explicit `K`-algebra
isomorphism `MonoidAlgebra K G ≃ₐ[K] ∀ i, intertwinerCentralizer (S.rep i)` whose inverse is given
explicitly by `peterWeyl_inversion`. -/
noncomputable def wedderburnArtinEquiv {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) :
    MonoidAlgebra K G ≃ₐ[K] ∀ i : Fin r, intertwinerCentralizer (S.rep i) :=
  AlgEquiv.ofBijective (wedderburnFwdHom S) (wedderburnFwdHom_bijective hcard S)

/-- Forward action of `wedderburnArtinEquiv` is the matrix Fourier transform. -/
@[simp] theorem wedderburnArtinEquiv_apply {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (x : MonoidAlgebra K G) (i : Fin r) :
    (wedderburnArtinEquiv hcard S x i).val =
      fourierMat (matrixRepStd (S.rep i)) (fun g => x.coeff g) := by
  rfl

/-- Inverse coefficient formula for `wedderburnArtinEquiv`. -/
theorem wedderburnArtinEquiv_symm_coeff {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (M : ∀ i : Fin r, intertwinerCentralizer (S.rep i))
    (g : G) :
    ((wedderburnArtinEquiv hcard S).symm M).coeff g =
      (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
        (irrepWeight (S.rep i) : K) * ((M i).val * matrixRepStd (S.rep i) g⁻¹).trace := by
  have h := peterWeyl_inversion hcard S (fun x => ((wedderburnArtinEquiv hcard S).symm M).coeff x) g
  have hfw : ∀ i : Fin r,
      fourierMat (matrixRepStd (S.rep i))
        (fun x => ((wedderburnArtinEquiv hcard S).symm M).coeff x) =
        (M i).val := fun i => by
    rw [← wedderburnArtinEquiv_apply hcard S ((wedderburnArtinEquiv hcard S).symm M) i,
      AlgEquiv.apply_symm_apply]
  simpa only [hfw] using h

/-! ### 4. Split systems (`finrank End_G = 1`, no `[IsAlgClosed K]`) and `IsAlgClosed` corollary -/

private noncomputable def complProjIntertwiner {K : Type u} {G : Type v} {V : Type*} [Field K]
    [Group G] [AddCommGroup V] [Module K V] (ρ : Representation K G V) {W W' : Submodule K V}
    (hW : ∀ g w, w ∈ W → ρ g w ∈ W) (hW' : ∀ g w, w ∈ W' → ρ g w ∈ W') (hc : IsCompl W W') :
    ρ.IntertwiningMap ρ :=
  (W.subtype.comp (Submodule.projectionOnto W W' hc)).intertwiningMap_of_isIntertwiningMap ρ ρ
    fun g v => by
      let q := (Submodule.prodEquivOfIsCompl W W' hc).symm v
      have hq : q.1.val + q.2.val = v := (Submodule.prodEquivOfIsCompl W W' hc).apply_symm_apply v
      have hact : ∀ (u : W) (u' : W'),
          Submodule.projectionOnto W W' hc (u.val + u'.val) = u := fun u u' => by
        rw [map_add, Submodule.projectionOnto_apply_left hc u,
          Submodule.projectionOnto_apply_right hc u', add_zero]
      change (Submodule.projectionOnto W W' hc (ρ g v)).val =
        ρ g (Submodule.projectionOnto W W' hc v).val
      conv_lhs => rw [← hq, map_add]
      conv_rhs => rw [← hq]
      rw [hact ⟨ρ g q.fst.val, hW g _ q.fst.property⟩ ⟨ρ g q.snd.val, hW' g _ q.snd.property⟩,
        hact q.fst q.snd]

/-- **Maschke irreducibility criterion:** in coprime characteristic `(|G| : K) ≠ 0`, any
representation `ρ` with `finrank K (End_G(ρ)) = 1` is irreducible. (Fails in modular
characteristic, e.g. the 2D standard representation of `S₃` over `𝔽₃`.) -/
theorem isIrreducible_of_finrank_intertwiner_eq_one {K : Type u} {G : Type v} {V : Type*}
    [Field K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V] [Module K V] {ρ : Representation K G V}
    (h1 : Module.finrank K (ρ.IntertwiningMap ρ) = 1) :
    ρ.IsIrreducible := by
  have hnt : Nontrivial V := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have : Subsingleton (ρ.IntertwiningMap ρ) := ⟨fun _ _ =>
      Representation.IntertwiningMap.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  rw [isIrreducible_iff]
  refine ⟨hnt, fun W hW => ?_⟩
  by_contra hboth
  push Not at hboth
  let S : Subrepresentation ρ := ⟨W, fun g _ hw => hW g _ hw⟩
  obtain ⟨S', hcomplS⟩ := subrep_exists_isCompl hcard S
  have hcompl : IsCompl W S'.toSubmodule := toSubmodule_isCompl hcomplS
  have hW_ne : W ≠ ⊥ := hboth.1
  have hW'_ne : S'.toSubmodule ≠ ⊥ := fun h =>
    hboth.2 (by rw [← hcompl.sup_eq_top, h, sup_bot_eq])
  let p₁ := complProjIntertwiner ρ hW
    (fun g _ hw => S'.apply_mem_toSubmodule g hw) hcompl
  let p₂ := Representation.IntertwiningMap.id ρ - p₁
  have hli : LinearIndependent K ![p₁, p₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨w, hw, hwn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    obtain ⟨w', hw', hw'n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
    have hp1w : p₁ w = w :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨w, hw⟩)
    have hp1w' : p₁ w' = 0 := congrArg Subtype.val
      (Submodule.projectionOnto_apply_right hcompl ⟨w', hw'⟩)
    have hev : ∀ u : V, c 0 • p₁ u + c 1 • (u - p₁ u) = 0 := fun u => by
      have h := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hc) u
      rw [Fin.sum_univ_two] at h
      exact h
    have hc0 : c 0 • w = 0 := by
      have := hev w
      rw [hp1w, sub_self, smul_zero, add_zero] at this
      exact this
    have hc1 : c 1 • w' = 0 := by
      have := hev w'
      rw [hp1w', smul_zero, zero_add, sub_zero] at this
      exact this
    intro i
    fin_cases i
    · exact (smul_eq_zero.mp hc0).resolve_right hwn
    · exact (smul_eq_zero.mp hc1).resolve_right hw'n
  have : Module.Finite K (ρ.IntertwiningMap ρ) := Module.finite_of_finrank_eq_succ h1
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, h1] at hle
  omega

private theorem pos_dim_of_finrank_intertwiner_eq_one {K : Type u} {G : Type v} {d : ℕ} [Field K]
    [Group G] {ρ : Representation K G (Fin d → K)}
    (h1 : Module.finrank K (ρ.IntertwiningMap ρ) = 1) : 0 < d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  have : Subsingleton (ρ.IntertwiningMap ρ) := ⟨fun _ _ =>
    Representation.IntertwiningMap.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
  rw [Module.finrank_zero_of_subsingleton] at h1; exact zero_ne_one h1

private theorem end_eq_smul_one_of_finrank_eq_one {K : Type u} {G : Type v} {d : ℕ} [Field K]
    [Group G] {ρ : Representation K G (Fin d → K)}
    (h1 : Module.finrank K (ρ.IntertwiningMap ρ) = 1)
    {M : Matrix (Fin d) (Fin d) K} (hM : ∀ g : G, M * matrixRepStd ρ g = matrixRepStd ρ g * M) :
    ∃ c : K, M = c • (1 : Matrix (Fin d) (Fin d) K) := by
  have hd_pos : 0 < d := pos_dim_of_finrank_intertwiner_eq_one h1
  have hid_ne : Representation.IntertwiningMap.id ρ ≠ 0 := fun h => by
    have hv := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h)
      (Pi.single ⟨0, hd_pos⟩ (1 : K))
    have h0 := congrFun hv ⟨0, hd_pos⟩
    change (Pi.single ⟨0, hd_pos⟩ (1 : K) : Fin d → K) ⟨0, hd_pos⟩ = 0 at h0
    rw [Pi.single_eq_same] at h0; exact one_ne_zero h0
  have hspan : Submodule.span K ({Representation.IntertwiningMap.id ρ} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hid_ne, h1])
  obtain ⟨T, rfl⟩ := (toMatrix'_intertwine_iff ρ ρ M).mp hM
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := T))
  refine ⟨c, ?_⟩
  rw [← hc]; change LinearMap.toMatrix' (c • LinearMap.id) = c • 1
  rw [map_smul, LinearMap.toMatrix'_id]

/-- In a split representation (`finrank End_G = 1`), `irrepWeight ρ = d`. -/
theorem irrepWeight_eq_dim_of_split {K : Type u} {G : Type v} {d : ℕ} [Field K] [Monoid G]
    {ρ : Representation K G (Fin d → K)}
    (h1 : Module.finrank K (ρ.IntertwiningMap ρ) = 1) :
    irrepWeight ρ = d := by
  rw [irrepWeight, h1, Nat.div_one, Module.finrank_pi, Fintype.card_fin]

/-- **Split sum-of-squares identity** (no `[IsAlgClosed K]`): `∑ i, d i ^ 2 = |G|`. -/
theorem sum_dim_sq_eq_card_of_split {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1) :
    ∑ i : Fin r, d i ^ 2 = Fintype.card G := by
  have h := sum_irrepWeight_mul_dim hcard S
  simp_rw [irrepWeight_eq_dim_of_split (hsplit _), ← sq] at h
  exact h

/-- **Split self Schur matrix-coefficient orthogonality** (no `[IsAlgClosed K]`):
`(|G| : K)⁻¹ * ∑ g, matrixRepStd ρ g a b * matrixRepStd ρ g⁻¹ c d' =`
`if a = d' ∧ b = c then (d : K)⁻¹ else 0`.
Also proves `(d : K) ≠ 0`. -/
theorem schur_matrixCoeff_self_split {K : Type u} {G : Type v} {d : ℕ} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {ρ : Representation K G (Fin d → K)}
    (h1 : Module.finrank K (ρ.IntertwiningMap ρ) = 1) :
    (d : K) ≠ 0 ∧ ∀ a b c d' : Fin d,
      (Fintype.card G : K)⁻¹ * ∑ g : G, matrixRepStd ρ g a b * matrixRepStd ρ g⁻¹ c d' =
        if a = d' ∧ b = c then (d : K)⁻¹ else 0 := by
  have hmul : ∀ a b c d' : Fin d,
      (d : K) * ((Fintype.card G : K)⁻¹ * ∑ g : G, matrixRepStd ρ g a b * matrixRepStd ρ g⁻¹ c d') =
        if a = d' ∧ b = c then 1 else 0 := fun a b c d' => by
    obtain ⟨s, hs⟩ := end_eq_smul_one_of_finrank_eq_one h1
      (avgMat_intertwine ρ ρ (Matrix.single b c 1))
    have htr : (d : K) * s = if b = c then 1 else 0 := by
      have h0 := congrArg Matrix.trace hs
      have hl : (avgMat ρ ρ (Matrix.single b c 1)).trace = if b = c then 1 else 0 := by
        rw [← Matrix.one_mul (avgMat _ _ _),
          trace_mul_avgMat hcard ρ (fun _ => by rw [Matrix.one_mul, Matrix.mul_one]),
          Matrix.one_mul, ← Matrix.mul_one (Matrix.single b c (1 : K)), trace_single_mul,
          Matrix.one_apply]
        by_cases hbc : b = c
        · subst hbc; simp only [↓reduceIte]
        · simp only [hbc, Ne.symm hbc, ↓reduceIte]
      rw [hl, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at h0
      exact h0.symm
    have hent := congrFun (congrFun hs a) d'
    have havg : (avgMat ρ ρ (Matrix.single b c 1)) a d' =
        (Fintype.card G : K)⁻¹ * ∑ g : G, matrixRepStd ρ g a b * matrixRepStd ρ g⁻¹ c d' := by
      simp only [avgMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_single_mul_entry]
    rw [havg, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hent
    rw [hent]
    by_cases had : a = d'
    · subst had; simp only [↓reduceIte, mul_one, true_and, htr]
    · simp only [had, ↓reduceIte, mul_zero, false_and]
  have hd_pos : 0 < d := pos_dim_of_finrank_intertwiner_eq_one h1
  have hd_ne : (d : K) ≠ 0 := fun h0 => by
    have := hmul ⟨0, hd_pos⟩ ⟨0, hd_pos⟩ ⟨0, hd_pos⟩ ⟨0, hd_pos⟩
    rw [h0, zero_mul, ite_eq_left ⟨rfl, rfl⟩] at this; exact zero_ne_one this
  refine ⟨hd_ne, fun a b c d' => mul_left_cancel₀ hd_ne ?_⟩
  rw [hmul a b c d']
  split_ifs <;> simp only [mul_inv_cancel₀ hd_ne, mul_zero]

/-- **Split Peter–Weyl Fourier inversion** (no `[IsAlgClosed K]`): weights simplify to `(d i : K)`.
-/
theorem peterWeyl_inversion_split {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1)
    (f : G → K) (g : G) :
    f g = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
      (d i : K) * (fourierMat (matrixRepStd (S.rep i)) f * matrixRepStd (S.rep i) g⁻¹).trace := by
  simpa only [irrepWeight_eq_dim_of_split (hsplit _)] using peterWeyl_inversion hcard S f g

/-- **Split Plancherel identity** (no `[IsAlgClosed K]`): weights simplify to `(d i : K)`. -/
theorem plancherel_split {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1)
    (f h : G → K) :
    ∑ g : G, f g * h g = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
      (d i : K) *
        (fourierMat (matrixRepStd (S.rep i)) f *
          fourierMat (matrixRepStd (S.rep i)) (fun x => h x⁻¹)).trace :=
  by
  simpa only [irrepWeight_eq_dim_of_split (hsplit _)] using plancherel_inner hcard S f h

private theorem fourierMat_classFun_eq_smul_one {K : Type u} {G : Type v} {d : ℕ} [Field K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {ρ : Representation K G (Fin d → K)}
    (h1 : Module.finrank K (ρ.IntertwiningMap ρ) = 1) {f : G → K}
    (hf : ∀ x g : G, f (x * g * x⁻¹) = f g) :
    fourierMat (matrixRepStd ρ) f =
      ((Fintype.card G : K) * (d : K)⁻¹ * charInner f (fun x => ρ.character x⁻¹)) •
        (1 : Matrix (Fin d) (Fin d) K) := by
  have hd_ne : (Module.finrank K (Fin d → K) : K) ≠ 0 := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact (schur_matrixCoeff_self_split hcard h1).1
  rw [matrixRepStd, fourierMat_matrixRepOfBasis,
    fourierEnd_classFunction_eq_smul_id ρ hd_ne h1 f hf, map_smul, map_one, Module.finrank_pi,
    Fintype.card_fin]
  congr 1
  simp only [charInner, inv_inv]
  rw [mul_assoc, mul_left_comm (d : K)⁻¹, mul_inv_cancel_left₀ hcard, mul_comm]

/-- **Split class-function Fourier expansion** (no `[IsAlgClosed K]`):
`f g = ∑ i, charInner f χ_i * χ_i g`. -/
theorem classFun_fourier_inversion_split {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1)
    {f : G → K} (hf : ∀ x g : G, f (x * g * x⁻¹) = f g) (g : G) :
    f g = ∑ i : Fin r, charInner f (S.rep i).character * (S.rep i).character g := by
  have hf_inv : ∀ x y : G, f (x * y * x⁻¹)⁻¹ = f y⁻¹ := fun x y => by
    rw [show (x * y * x⁻¹)⁻¹ = x * y⁻¹ * x⁻¹ by group, hf x y⁻¹]
  have hinv' := peterWeyl_inversion_split hcard S hsplit (fun x => f x⁻¹) g⁻¹
  simp only [inv_inv] at hinv'
  rw [hinv']
  have hterm' : ∀ i : Fin r,
      (d i : K) * (fourierMat (matrixRepStd (S.rep i)) (fun x => f x⁻¹) *
        matrixRepStd (S.rep i) g).trace =
        (Fintype.card G : K) * (charInner f (S.rep i).character * (S.rep i).character g) :=
    fun i => by
      have hd_ne := (schur_matrixCoeff_self_split hcard (hsplit i)).1
      rw [fourierMat_classFun_eq_smul_one hcard (hsplit i) hf_inv, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, trace_matrixRepOfBasis]
      have hci : charInner (fun x => f x⁻¹) (fun x => (S.rep i).character x⁻¹) =
          charInner f (S.rep i).character := by
        simp only [charInner, inv_inv]; congr 1
        exact Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp only [Equiv.inv_apply, inv_inv]
      rw [hci]
      calc (d i : K) * ((Fintype.card G : K) * (d i : K)⁻¹ *
              charInner f (S.rep i).character * (S.rep i).character g)
          = (Fintype.card G : K) * ((d i : K) * (d i : K)⁻¹) *
              (charInner f (S.rep i).character * (S.rep i).character g) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hd_ne, mul_one]
  simp_rw [hterm', ← Finset.mul_sum, inv_mul_cancel_left₀ hcard]

private theorem matrixCoeffBasis_linearIndependent {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1) :
    LinearIndependent K (fun (⟨i, a, b⟩ : Σ i : Fin r, Fin (d i) × Fin (d i)) (g : G) =>
      matrixRepStd (S.rep i) g a b) := by
  rw [Fintype.linearIndependent_iff]; rintro c hc ⟨i, a, b⟩
  have hd_ne := (schur_matrixCoeff_self_split hcard (hsplit i)).1
  have h0 : (Fintype.card G : K)⁻¹ *
      ∑ g : G, (∑ q : Σ i : Fin r, Fin (d i) × Fin (d i),
        c q • (fun (⟨j, a', b'⟩ : Σ i : Fin r, Fin (d i) × Fin (d i)) (g : G) =>
          matrixRepStd (S.rep j) g a' b') q) g *
        matrixRepStd (S.rep i) g⁻¹ b a = 0 := by
    rw [hc]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at h0
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single ⟨i, a, b⟩] at h0
  · have hself := (schur_matrixCoeff_self_split hcard (hsplit i)).2 a b b a
    rw [ite_eq_left ⟨rfl, rfl⟩] at hself
    have hfac : (Fintype.card G : K)⁻¹ *
          ∑ g : G, c ⟨i, a, b⟩ * matrixRepStd (S.rep i) g a b * matrixRepStd (S.rep i) g⁻¹ b a =
        c ⟨i, a, b⟩ * ((Fintype.card G : K)⁻¹ *
          ∑ g : G, matrixRepStd (S.rep i) g a b * matrixRepStd (S.rep i) g⁻¹ b a) := by
      simp only [mul_assoc, ← Finset.mul_sum]; ring
    rw [hfac, hself] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd_ne)
  · rintro ⟨j, a', b'⟩ _ hne
    have hfac : (Fintype.card G : K)⁻¹ *
          ∑ g : G, c ⟨j, a', b'⟩ * matrixRepStd (S.rep j) g a' b' * matrixRepStd (S.rep i) g⁻¹ b a =
        c ⟨j, a', b'⟩ * ((Fintype.card G : K)⁻¹ *
          ∑ g : G, matrixRepStd (S.rep j) g a' b' * matrixRepStd (S.rep i) g⁻¹ b a) := by
      simp only [mul_assoc, ← Finset.mul_sum]; ring
    rw [hfac]
    by_cases hji : j = i
    · subst hji
      have hself := (schur_matrixCoeff_self_split hcard (hsplit j)).2 a' b' b a
      rw [ite_eq_right (fun ⟨ha, hb⟩ => hne (by subst ha hb; rfl))] at hself
      rw [hself, mul_zero]
    · rw [schur_matrixCoeff_cross_eq_zero (S.irred j) (S.irred i)
        (S.pairwise_noniso j i hji) a' b' b a, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem matrixCoeffBasis_span_ge {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1) :
    ⊤ ≤ Submodule.span K (Set.range
      (fun (⟨i, a, b⟩ : Σ i : Fin r, Fin (d i) × Fin (d i)) (g : G) =>
        matrixRepStd (S.rep i) g a b)) := by
  refine (Submodule.eq_top_of_finrank_eq ?_).ge
  rw [finrank_span_eq_card (matrixCoeffBasis_linearIndependent hcard S hsplit), Fintype.card_sigma,
    Module.finrank_pi, ← sum_dim_sq_eq_card_of_split hcard S hsplit]
  exact Finset.sum_congr rfl fun i _ => by rw [Fintype.card_prod, Fintype.card_fin, sq]

/-- **Peter–Weyl matrix-coefficient basis of `G → K`** for any split complete irrep system in
coprime characteristic (no `[IsAlgClosed K]`): the `∑ i, d i ^ 2 = |G|` matrix entries
`g ↦ matrixRepStd (S.rep i) g a b` form a `K`-basis of `G → K`. -/
noncomputable def matrixCoeffBasis {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1) :
    Module.Basis (Σ i : Fin r, Fin (d i) × Fin (d i)) K (G → K) :=
  Module.Basis.mk
    (matrixCoeffBasis_linearIndependent hcard S hsplit)
    (matrixCoeffBasis_span_ge hcard S hsplit)

/-- The `⟨i, a, b⟩`-th element of `matrixCoeffBasis` is `g ↦ matrixRepStd (S.rep i) g a b`. -/
@[simp] theorem matrixCoeffBasis_apply {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1)
    (i : Fin r) (a b : Fin (d i)) (g : G) :
    matrixCoeffBasis hcard S hsplit ⟨i, a, b⟩ g = matrixRepStd (S.rep i) g a b := by
  unfold matrixCoeffBasis
  simp only [Module.Basis.coe_mk]

/-- **Split Wedderburn–Artin Matrix-Block `K`-Algebra Isomorphism** (no `[IsAlgClosed K]`):
`MonoidAlgebra K G ≃ₐ[K] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K`, giving an explicit
matrix-block decomposition of the group algebra `K[G]`. -/
noncomputable def splitWedderburnArtinEquiv {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1) :
    MonoidAlgebra K G ≃ₐ[K] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K :=
  (wedderburnArtinEquiv hcard S).trans
    { toFun := fun M i => (M i).val
      invFun := fun M i => ⟨M i, fun T hT => by
        obtain ⟨c, rfl⟩ := end_eq_smul_one_of_finrank_eq_one (hsplit i) hT
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Forward action of `splitWedderburnArtinEquiv` is the matrix Fourier transform. -/
@[simp] theorem splitWedderburnArtinEquiv_apply {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1)
    (x : MonoidAlgebra K G) (i : Fin r) :
    splitWedderburnArtinEquiv hcard S hsplit x i =
      fourierMat (matrixRepStd (S.rep i)) (fun g => x.coeff g) := by
  rfl

/-- **Unconditional algebraically closed Peter–Weyl existence:** for every finite group `G` and
every algebraically closed field `K` with `(|G| : K) ≠ 0`, there exists a finite complete split
irrep system `S` with `∑ d i ^ 2 = |G|` and a matrix-block algebra isomorphism
`MonoidAlgebra K G ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K`. -/
theorem exists_splitPeterWeyl_of_isAlgClosed (K : Type u) (G : Type v) [Field K] [IsAlgClosed K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (S : CompleteIrrepSystem K G r d),
      (∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1) ∧
      (∑ i : Fin r, d i ^ 2 = Fintype.card G) ∧
      Nonempty (MonoidAlgebra K G ≃ₐ[K] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K) := by
  obtain ⟨r, d, ⟨S⟩⟩ := exists_completeIrrepSystem K G hcard
  have hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1 :=
    fun i => by
      have := S.irred i
      exact Representation.IsIrreducible.finrank_intertwiningMap_self (S.rep i)
  exact ⟨r, d, S, hsplit, sum_dim_sq_eq_card_of_split hcard S hsplit,
    ⟨splitWedderburnArtinEquiv hcard S hsplit⟩⟩

/-! ### 5. Star-Hermitian, weighted-invariant, unitary, and orthogonal Parseval -/

/-- A matrix `H` is a `ρ`-invariant sesquilinear/bilinear form when
`(matrixRepStd ρ g)ᴴ * H * matrixRepStd ρ g = H` for every `g : G`. -/
@[expose] def IsInvariantForm {K : Type u} {G : Type v} {d : ℕ} [CommSemiring K] [StarRing K]
    [Monoid G] (ρ : Representation K G (Fin d → K)) (H : Matrix (Fin d) (Fin d) K) : Prop :=
  ∀ g : G, (matrixRepStd ρ g)ᴴ * H * matrixRepStd ρ g = H

/-- **Non-split conjugate Schur orthogonality for invertible invariant forms** (`[StarRing K]`):
`(|G| : K)⁻¹ * ∑ g, matrixRepStd ρ g a b * star (matrixRepStd ρ g c d') =
  ∑ α, (B.basis α * Hinv) a c * (H * B.dual α) d' b`.
Note the non-commuting factor order `(e_α H⁻¹)_{a,c} (H e^α)_{d',b}` when `[e_α, H] ≠ 0`. -/
theorem schur_matrixCoeff_conj_self_nonsplit {K : Type u} {G : Type v} {d k : ℕ} [Field K]
    [StarRing K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    {ρ : Representation K G (Fin d → K)} (B : DualIntertwinerBasis ρ k)
    {H Hinv : Matrix (Fin d) (Fin d) K} (hinvR : H * Hinv = 1)
    (hH : IsInvariantForm ρ H) (a b c d' : Fin d) :
    (Fintype.card G : K)⁻¹ * ∑ g : G, matrixRepStd ρ g a b * star (matrixRepStd ρ g c d') =
      ∑ α : Fin k, (B.basis α * Hinv) a c * (H * B.dual α) d' b := by
  have hconj : ∀ g : G, (matrixRepStd ρ g)ᴴ = H * matrixRepStd ρ g⁻¹ * Hinv := fun g => by
    have h1 := congrArg (· * matrixRepStd ρ g⁻¹) (hH g)
    simp only [Matrix.mul_assoc, matrixRepOfBasis_mul_inv, Matrix.mul_one] at h1
    have h2 := congrArg (· * Hinv) h1
    simp only [Matrix.mul_assoc, hinvR, Matrix.mul_one] at h2
    rw [Matrix.mul_assoc]; exact h2
  have hstar : ∀ g : G, star (matrixRepStd ρ g c d') =
      ∑ p : Fin d, ∑ q : Fin d, H d' p * matrixRepStd ρ g⁻¹ p q * Hinv q c := fun g => by
    have := congrFun (congrFun (hconj g) d') c
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Finset.sum_mul] at this
    rw [this, Finset.sum_comm]
  have hre : (Fintype.card G : K)⁻¹ * ∑ g : G, matrixRepStd ρ g a b * star (matrixRepStd ρ g c d') =
      ∑ p : Fin d, ∑ q : Fin d, H d' p *
        ((Fintype.card G : K)⁻¹ *
          ∑ g : G, matrixRepStd ρ g a b * matrixRepStd ρ g⁻¹ p q) * Hinv q c := by
    simp_rw [hstar]; sum_ring
  rw [hre]
  simp_rw [schur_matrixCoeff_self_nonsplit hcard B a b, Matrix.mul_apply]
  sum_ring

/-- **Weighted Hermitian Plancherel identity** (`[StarRing K]`, split or non-split):
given invertible `ρ_i`-invariant forms `H i` (`Hinv i * H i = 1`),
`∑ g, f g * star (h g) = |G|⁻¹ ∑ i, w_i * Tr(f̂(ρ_i) * Hinv_i * ĥ(ρ_i)ᴴ * H_i)`. -/
theorem plancherel_star_weighted {K : Type u} {G : Type v} [Field K] [StarRing K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (H Hinv : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K)
    (hinvL : ∀ i : Fin r, Hinv i * H i = 1)
    (hH : ∀ i : Fin r, IsInvariantForm (S.rep i) (H i)) (f h : G → K) :
    ∑ g : G, f g * star (h g) = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
      (irrepWeight (S.rep i) : K) *
        (fourierMat (matrixRepStd (S.rep i)) f * Hinv i *
          (fourierMat (matrixRepStd (S.rep i)) h)ᴴ * H i).trace := by
  rw [plancherel_inner hcard S f (fun x => star (h x))]
  congr 1; refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg Matrix.trace ?_)
  have hrev : fourierMat (matrixRepStd (S.rep i)) (fun x => star (h x⁻¹)) =
      Hinv i * (fourierMat (matrixRepStd (S.rep i)) h)ᴴ * H i := by
    calc fourierMat (matrixRepStd (S.rep i)) (fun x => star (h x⁻¹))
        = Hinv i * (H i * fourierMat (matrixRepStd (S.rep i)) (fun x => star (h x⁻¹))) := by
            rw [← Matrix.mul_assoc, hinvL i, Matrix.one_mul]
      _ = Hinv i * ((fourierMat (matrixRepStd (S.rep i)) h)ᴴ * H i) := by
            rw [mul_fourierMat_starRev_of_hermitian_inv (matrixRepStd (S.rep i)) (H i) (hH i) h]
      _ = Hinv i * (fourierMat (matrixRepStd (S.rep i)) h)ᴴ * H i := by
            rw [Matrix.mul_assoc]
  rw [hrev]; simp only [Matrix.mul_assoc]

/-- **Unitary Plancherel identity** (`H_i = 1`, i.e.
`(matrixRepStd ρ_i g)ᴴ * matrixRepStd ρ_i g = 1`):
`∑ g, f g * star (h g) = |G|⁻¹ ∑ i, w_i * Tr(f̂(ρ_i) * ĥ(ρ_i)ᴴ)`. -/
theorem plancherel_unitary {K : Type u} {G : Type v} [Field K] [StarRing K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hunit : ∀ (i : Fin r) (g : G), (matrixRepStd (S.rep i) g)ᴴ * matrixRepStd (S.rep i) g = 1)
    (f h : G → K) :
    ∑ g : G, f g * star (h g) = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
      (irrepWeight (S.rep i) : K) *
        (fourierMat (matrixRepStd (S.rep i)) f *
          (fourierMat (matrixRepStd (S.rep i)) h)ᴴ).trace := by
  simpa only [Matrix.mul_one] using plancherel_star_weighted hcard S (fun _ => 1) (fun _ => 1)
    (fun _ => Matrix.one_mul 1) (fun i g => by rw [Matrix.mul_one, hunit i g]) f h

/-- **Unitary Frobenius Parseval identity:**
`∑ g, f g * star (f g) = |G|⁻¹ ∑ i, w_i * ∑ a, ∑ b, f̂(ρ_i)_{a,b} * star (f̂(ρ_i)_{a,b})`. -/
theorem parseval_unitary {K : Type u} {G : Type v} [Field K] [StarRing K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (hunit : ∀ (i : Fin r) (g : G), (matrixRepStd (S.rep i) g)ᴴ * matrixRepStd (S.rep i) g = 1)
    (f : G → K) :
    ∑ g : G, f g * star (f g) = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
      (irrepWeight (S.rep i) : K) *
        ∑ a : Fin (d i), ∑ b : Fin (d i),
          fourierMat (matrixRepStd (S.rep i)) f a b *
            star (fourierMat (matrixRepStd (S.rep i)) f a b) := by
  rw [plancherel_unitary hcard S hunit f f]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **Orthogonal Frobenius Parseval identity** (no `[StarRing K]` needed): if every
`matrixRepStd ρ_i g` is orthogonal (`(matrixRepStd ρ_i g)ᵀ * matrixRepStd ρ_i g = 1`), then
`∑ g, f g * f g = |G|⁻¹ ∑ i, w_i * frobNormSq (f̂(ρ_i))`. -/
theorem parseval_orthogonal {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d)
    (horth : ∀ (i : Fin r) (g : G), (matrixRepStd (S.rep i) g)ᵀ * matrixRepStd (S.rep i) g = 1)
    (f : G → K) :
    ∑ g : G, f g * f g = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
      (irrepWeight (S.rep i) : K) * frobNormSq (fourierMat (matrixRepStd (S.rep i)) f) := by
  let : StarRing K := starRingOfComm
  have : TrivialStar K := ⟨fun _ => rfl⟩
  have h := parseval_unitary hcard S (fun i g => by
    have hct : (matrixRepStd (S.rep i) g)ᴴ = (matrixRepStd (S.rep i) g)ᵀ := by ext a b; rfl
    rw [hct]; exact horth i g) f
  simpa only [frobNormSq, star_trivial] using h

/-! ### 6. Zero-`Real` Weyl averaging and SPD Hilbert–Schmidt positivity over ordered fields -/

/-- Weyl's averaged Gram matrix `H_ρ = ∑ g : G, (matrixRepStd ρ g)ᵀ * matrixRepStd ρ g`. Over any
linearly ordered field `K` (e.g. `ℚ`), `gramAvg ρ` is symmetric, `ρ`-invariant, positive-definite,
and invertible, giving a canonical rational weighted Parseval identity without square roots. -/
@[expose] noncomputable def gramAvg {K : Type u} {G : Type v} {d : ℕ} [CommSemiring K] [Monoid G]
    [Fintype G] (ρ : Representation K G (Fin d → K)) : Matrix (Fin d) (Fin d) K :=
  ∑ g : G, (matrixRepStd ρ g)ᵀ * matrixRepStd ρ g

/-- `gramAvg ρ` is symmetric: `(gramAvg ρ)ᵀ = gramAvg ρ`. -/
theorem gramAvg_transpose {K : Type u} {G : Type v} {d : ℕ} [CommSemiring K] [Monoid G] [Fintype G]
    (ρ : Representation K G (Fin d → K)) :
    (gramAvg ρ)ᵀ = gramAvg ρ := by
  simp only [gramAvg, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `gramAvg ρ` is `ρ`-invariant:
`(matrixRepStd ρ h)ᵀ * gramAvg ρ * matrixRepStd ρ h = gramAvg ρ`. -/
theorem gramAvg_invariant {K : Type u} {G : Type v} {d : ℕ} [CommSemiring K] [Group G] [Fintype G]
    (ρ : Representation K G (Fin d → K)) (h : G) :
    (matrixRepStd ρ h)ᵀ * gramAvg ρ * matrixRepStd ρ h = gramAvg ρ := by
  simp only [gramAvg, Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  simp only [Equiv.coe_mulRight, map_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Over any linearly ordered commutative ring `K` with `IsStrictOrderedRing K`, `gramAvg ρ` is
strictly positive-definite. -/
theorem gramAvg_posDef {K : Type u} {G : Type v} {d : ℕ} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Monoid G] [Fintype G] (ρ : Representation K G (Fin d → K))
    {v : Fin d → K} (hv : v ≠ 0) :
    0 < dotProduct v (gramAvg ρ *ᵥ v) := by
  have hsum : dotProduct v (gramAvg ρ *ᵥ v) =
      ∑ g : G, ∑ i : Fin d, (matrixRepStd ρ g *ᵥ v) i ^ 2 := by
    simp only [gramAvg, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have h1 : 0 < ∑ i : Fin d, (matrixRepStd ρ 1 *ᵥ v) i ^ 2 := by
    rw [map_one, Matrix.one_mulVec]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨1, Finset.mem_univ _, h1⟩

/-- **Canonical zero-`Real` weighted Parseval over linearly ordered fields:** for every finite
group `G`, linearly ordered field `K` (e.g. `ℚ`), and complete irrep system `S`, the Weyl Gram
matrices `H_i = gramAvg (S.rep i)` admit inverses `Hinv_i` (`Hinv_i * H_i = 1`) giving an exact
Parseval decomposition with every summand nonnegative and vanishing iff `f̂(S.rep i) = 0`. -/
theorem parseval_gramAvg {K : Type u} {G : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Group G] [Fintype G] {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d) :
    ∃ Hinv : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K,
      (∀ i : Fin r, Hinv i * gramAvg (S.rep i) = 1) ∧
      (∀ f : G → K,
        ∑ g : G, f g * f g = (Fintype.card G : K)⁻¹ * ∑ i : Fin r,
          (irrepWeight (S.rep i) : K) *
            (fourierMat (matrixRepStd (S.rep i)) f * Hinv i *
              (fourierMat (matrixRepStd (S.rep i)) f)ᵀ * gramAvg (S.rep i)).trace) ∧
      (∀ (f : G → K) (i : Fin r),
        0 ≤ (fourierMat (matrixRepStd (S.rep i)) f * Hinv i *
              (fourierMat (matrixRepStd (S.rep i)) f)ᵀ * gramAvg (S.rep i)).trace ∧
        ((fourierMat (matrixRepStd (S.rep i)) f * Hinv i *
              (fourierMat (matrixRepStd (S.rep i)) f)ᵀ * gramAvg (S.rep i)).trace = 0 ↔
          fourierMat (matrixRepStd (S.rep i)) f = 0)) := by
  let : StarRing K := starRingOfComm
  have : TrivialStar K := ⟨fun _ => rfl⟩
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  choose u hu using fun i : Fin r =>
    Matrix.isUnit_of_posDef (fun v hv => gramAvg_posDef (S.rep i) hv)
  let Hinv : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K := fun i => ↑(u i)⁻¹
  have hinvL : ∀ i : Fin r, Hinv i * gramAvg (S.rep i) = 1 := fun i => hu i ▸ (u i).inv_mul
  refine ⟨Hinv, hinvL, fun f => ?_, fun f i => ?_⟩
  · have h := plancherel_star_weighted hcard S (fun i => gramAvg (S.rep i)) Hinv hinvL
      (fun i g => by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        exact gramAvg_invariant (S.rep i) g) f f
    simpa only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · exact Matrix.weightedHS_nonneg_and_eq_zero_iff (gramAvg_transpose (S.rep i))
      (fun v hv => gramAvg_posDef (S.rep i) hv) (hinvL i) (fourierMat (matrixRepStd (S.rep i)) f)

end Cslib.RepresentationTheory.PeterWeyl
