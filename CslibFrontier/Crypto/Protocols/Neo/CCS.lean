/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Crypto.Protocols.SpartanSumcheck
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Algebra.Negacyclic.Map
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.AdjoinRoot

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-!
# Customizable Constraint Systems, Cyclotomic Embeddings, and Evaluation Homomorphism

Formalizes the algebraic core of Neo and SuperNeo ([NguyenSetty2026], IACR ePrint 2026/242,
Sections 2.2–2.3, 4, 5, and 7.1): Customizable Constraint Systems (`CCS`), the zero-check
equivalence (Lemma 3), coefficient and constant-term maps on monic quotient rings
`R_B = B[X] / (Φ(X))` (Definitions 2 and 13), invertibility of the constant-term matrix `T`
(Lemma 5 and Corollary 1), the block and extension-field inner-product tricks (Lemma 6 and
Theorem 8), matrix-vector product transforms and multilinear evaluations (Theorems 9 and 10),
the SuperNeo evaluation homomorphism (Theorem 11), the Neo SIMD embedding (Section 2.2), and
norm-bounded `CCS` and `CE` relations (Definitions 19–21).

## Scope

This module formalizes:

1. **Customizable Constraint Systems (`CCSStructure`, `CCSStructure.Sat`, `CCSStructure.ofR1CS`)**:
   hypercube-indexed CCS structures (`2^s` constraints, `nL` variables, `t` matrices, and
   constraint polynomial `f` of total degree `< u`), exact equivalence between hypercube
   vanishing and `f(M₁ z̃, …, M_t z̃) ∈ ZS_s` (Definition 20), Lemma 3 (`eq`-weighted zero-check
   characterization), individual-degree bounds, Schwartz–Zippel zero-check soundness via
   `Sumcheck.toOuterMeasure_eval_eq_zero_le`, and an exact embedding of `Spartan.SpartanR1CS`.
2. **Monic quotient rings `AdjoinRoot Φ` and SuperNeo evaluation homomorphism (Section 5)**:
   for any monic `Φ : F[X]` of positive degree `d` with unit constant term (covering both
   power-of-two `X^d + 1` and trinomial cyclotomics such as `X^54 + X^27 + 1` in Section 8),
   defines `quotCf`, `quotCt`, `quotEmb`, `constTermMatrix`, proves `isUnit_det_constTermMatrix`
   (Lemma 5) and base-change invertibility (Corollary 1), proves the block inner-product trick
   (Lemma 6), extension-field flattening `flatB`, packed embedding `packB`, inner-product
   transform `transB` (Definitions 13–15), and Theorems 8–11 (`ct_inner_emb_transB_packB`,
   `ct_mulVec_emb_transB_packB`, `cf_ringEvalMLEWith_eq`, `ct_ringEvalMLEWith_eq`,
   `evaluation_homomorphism`).
3. **Computable `Negacyclic` specialization and Neo SIMD embedding (Section 2.2)**:
   specializes the SuperNeo transform directly to `Cslib.Negacyclic` (`negacyclicTrans`,
   `packNegacyclic`, `transNegacyclic`) where `T = T⁻¹` is an explicit involution, bridges to
   `AdjoinRoot (X^d + 1)` via `Cslib.Crypto.negacyclicEquiv`, and formalizes the Neo SIMD
   embedding `neoEmbed` with its parallel evaluation homomorphism.
4. **Norm-bounded CCS and CCS evaluation relations (`CCSRel`, `CERel`)**:
   Definitions 20 and 21 over `Negacyclic (ZMod q) d` reusing `Cslib.Crypto.SIS.inInfNormBound`,
   together with Theorem 11 instantiated on `CERel` linear combinations.

## Main definitions

* `Cslib.Crypto.Protocols.Neo.CCSStructure`, `Cslib.Crypto.Protocols.Neo.ccsMatVec`,
  `Cslib.Crypto.Protocols.Neo.CCSStructure.Sat`,
  `Cslib.Crypto.Protocols.Neo.CCSStructure.evalPoly`,
  `Cslib.Crypto.Protocols.Neo.CCSStructure.ofR1CS`: hypercube-indexed CCS structures and R1CS
  bridge.
* `Cslib.Crypto.Protocols.Neo.quotCf`, `Cslib.Crypto.Protocols.Neo.quotEmb`,
  `Cslib.Crypto.Protocols.Neo.quotCt`, `Cslib.Crypto.Protocols.Neo.constTermMatrix`,
  `Cslib.Crypto.Protocols.Neo.flatB`, `Cslib.Crypto.Protocols.Neo.packB`,
  `Cslib.Crypto.Protocols.Neo.transB`, `Cslib.Crypto.Protocols.Neo.ringEvalMLEWith`: general monic
  quotient-ring coefficient/packing maps and ring multilinear evaluation.
* `Cslib.Crypto.Protocols.Neo.negacyclicTrans`, `Cslib.Crypto.Protocols.Neo.packNegacyclic`,
  `Cslib.Crypto.Protocols.Neo.unpackNegacyclic`, `Cslib.Crypto.Protocols.Neo.neoEmbed`:
  computable negacyclic SuperNeo and Neo embeddings.
* `Cslib.Crypto.Protocols.Neo.CCSInstance`, `Cslib.Crypto.Protocols.Neo.CEInstance`,
  `Cslib.Crypto.Protocols.Neo.CCSRel`, `Cslib.Crypto.Protocols.Neo.CERel`: norm-bounded CCS and
  CCS evaluation relations.

## Main results

* `Cslib.Crypto.Protocols.Neo.zeroCheck_poly_eq_zero_iff`,
  `Cslib.Crypto.Protocols.Neo.ccs_zeroCheck_schwartzZippel_le`: Lemma 3 zero-check equivalence
  and Schwartz–Zippel soundness bound.
* `Cslib.Crypto.Protocols.Neo.isSymm_constTermMatrix`,
  `Cslib.Crypto.Protocols.Neo.isUnit_det_constTermMatrix`,
  `Cslib.Crypto.Protocols.Neo.isUnit_det_constTermMatrix_map`: Lemma 5 and Corollary 1.
* `Cslib.Crypto.Protocols.Neo.ct_emb_inv_mul_emb`,
  `Cslib.Crypto.Protocols.Neo.ct_inner_emb_transB_packB`,
  `Cslib.Crypto.Protocols.Neo.ct_mulVec_emb_transB_packB`,
  `Cslib.Crypto.Protocols.Neo.cf_ringEvalMLEWith_eq`,
  `Cslib.Crypto.Protocols.Neo.ct_ringEvalMLEWith_eq`,
  `Cslib.Crypto.Protocols.Neo.evaluation_homomorphism`: Lemma 6 and Theorems 8–11.
* `Cslib.Crypto.Protocols.Neo.negacyclicMul_trans_zero`,
  `Cslib.Crypto.Protocols.Neo.neoEmbed_evalMLE_coeff`: computable negacyclic inner-product trick
  and Neo SIMD evaluation homomorphism.
* `Cslib.Crypto.Protocols.Neo.ceRel_linearCombo`: Theorem 11 instantiated on `CERel` claims.

## References

* [W. Nguyen and S. Setty, *Neo and SuperNeo: Post-quantum folding with pay-per-bit costs over
  small fields*][NguyenSetty2026], CRYPTO 2026 (IACR ePrint 2026/242), Sections 2.2–2.3, 4, 5, 7.1.
* [S. Setty, J. Thaler, and R. Wahby, *Customizable constraint systems for succinct
  arguments*][SettyThalerWahby2023CCS], IACR ePrint 2023/552 (locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Neo

open Cslib Cslib.BitString Cslib.Crypto Cslib.Interactive Cslib.Probability
open scoped BigOperators ENNReal Polynomial _root_.Matrix

/-! ### Section 1: Customizable Constraint Systems (`CCS`) and Zero-Check (Lemma 3) -/

section CCSDefs

/-- A hypercube-indexed Customizable Constraint System structure over a ring `L`
([NguyenSetty2026], Definition 19, p. 28): `t` matrices `M : Fin t → ({0,1}^s → Fin nL → L)`
defining `2^s` constraints over `nL` variables, together with a multivariate constraint polynomial
`f ∈ L[X₁, …, X_t]`. -/
structure CCSStructure (L : Type*) [CommRing L] (s nL t : ℕ) where
  /-- The `t` constraint matrices `M_j ∈ L^{2^s × nL}` indexed by the Boolean hypercube. -/
  M : Fin t → (Fin s → Bool) → (Fin nL → L)
  /-- The multivariate CCS constraint polynomial `f ∈ L[X₁, …, X_t]`. -/
  f : MvPolynomial (Fin t) L

variable {L : Type*} [CommRing L] {s nL t : ℕ}

/-- Matrix-vector product `(M · z)(x) = ∑ j, M x j * z j` for a hypercube-indexed matrix `M`. -/
def ccsMatVec (M : (Fin s → Bool) → (Fin nL → L)) (z : Fin nL → L) (x : Fin s → Bool) : L :=
  ∑ j : Fin nL, M x j * z j

/-- Satisfiability of a CCS structure ([NguyenSetty2026], Definition 20, p. 29):
`f((M₁ z)(x), …, (M_t z)(x)) = 0` for every hypercube row `x ∈ {0, 1}^s`. -/
def CCSStructure.Sat (S : CCSStructure L s nL t) (z : Fin nL → L) : Prop :=
  ∀ x : Fin s → Bool, MvPolynomial.eval (fun j => ccsMatVec (S.M j) z x) S.f = 0

/-- The composed hypercube polynomial `f(M₁ z̃, …, M_t z̃) ∈ L[X₁, …, X_s]`
([NguyenSetty2026], Definition 20, p. 29). -/
noncomputable def CCSStructure.evalPoly (S : CCSStructure L s nL t) (z : Fin nL → L) :
    MvPolynomial (Fin s) L :=
  MvPolynomial.aeval (fun j => multilinearExtension (ccsMatVec (S.M j) z)) S.f

/-- Evaluating `S.evalPoly z` at a Boolean point `x` evaluates `S.f` at `(M_j z)(x)`. -/
@[simp]
theorem CCSStructure.eval_evalPoly_bitPoint (S : CCSStructure L s nL t) (z : Fin nL → L)
    (x : Fin s → Bool) :
    MvPolynomial.eval (bitPoint (R := L) x) (S.evalPoly z) =
      MvPolynomial.eval (fun j => ccsMatVec (S.M j) z x) S.f := by
  rw [CCSStructure.evalPoly, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have hc : (MvPolynomial.eval (bitPoint (R := L) x)).comp (algebraMap L (MvPolynomial (Fin s) L)) =
      RingHom.id L := by
    ext a
    simp
  rw [hc, MvPolynomial.eval₂_id]
  congr 2
  funext j
  exact eval_multilinearExtension _ _

/-- Exact vanishing characterization: `S.Sat z` holds iff `S.evalPoly z ∈ ZS_s(L)`
([NguyenSetty2026], Section 4 & Definition 20, pp. 18, 29). -/
theorem CCSStructure.sat_iff_evalPoly_vanishes (S : CCSStructure L s nL t) (z : Fin nL → L) :
    S.Sat z ↔
      ∀ x : Fin s → Bool, MvPolynomial.eval (bitPoint (R := L) x) (S.evalPoly z) = 0 := by
  simp only [CCSStructure.Sat, CCSStructure.eval_evalPoly_bitPoint]

/-- Individual-degree bound for composing a polynomial `f` with multilinear polynomials:
`(aeval g f).degreeOf i ≤ f.totalDegree` whenever each `g j` has `degreeOf i ≤ 1`. -/
theorem degreeOf_aeval_le_totalDegree_of_degreeOf_le_one {ι κ R : Type*} [CommRing R]
    (g : ι → MvPolynomial κ R) (hg : ∀ j i, (g j).degreeOf i ≤ 1)
    (f : MvPolynomial ι R) (i : κ) :
    (MvPolynomial.aeval g f).degreeOf i ≤ f.totalDegree :=
  MvPolynomial.degreeOf_aeval_le_of_support fun _ hm =>
    (Finset.sum_le_sum fun j _ =>
      (Nat.mul_le_mul_left _ (hg j i)).trans_eq (mul_one _)).trans
      (MvPolynomial.le_totalDegree hm)

/-- Every variable in `S.evalPoly z` has individual degree at most `S.f.totalDegree`. -/
theorem CCSStructure.degreeOf_evalPoly_le (S : CCSStructure L s nL t) (z : Fin nL → L)
    (i : Fin s) :
    (S.evalPoly z).degreeOf i ≤ S.f.totalDegree :=
  degreeOf_aeval_le_totalDegree_of_degreeOf_le_one
    (fun j => multilinearExtension (ccsMatVec (S.M j) z))
    (fun _ v => degreeOf_multilinearExtension_le_one _ v) S.f i

/-- Every variable in `eqPoly α * S.evalPoly z` has individual degree at most
`S.f.totalDegree + 1`. -/
theorem CCSStructure.degreeOf_eqPoly_mul_evalPoly_le (S : CCSStructure L s nL t)
    (z : Fin nL → L) (α : Fin s → L) (i : Fin s) :
    (eqPoly α * S.evalPoly z).degreeOf i ≤ S.f.totalDegree + 1 := by
  have h1 := degreeOf_eqPoly_le_one α i
  have h2 := S.degreeOf_evalPoly_le z i
  exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)

/-- **Zero-check equivalence (Lemma 3)** ([NguyenSetty2026], Section 4, p. 18):
the polynomial `∑_{x ∈ {0,1}^s} indicatorPoly x · Q(x)` in the challenge variables vanishes
identically if and only if `Q` vanishes on `{0, 1}^s`. -/
theorem zeroCheck_poly_eq_zero_iff {B : Type*} [CommRing B] (Q : MvPolynomial (Fin s) B) :
    (∑ x : Fin s → Bool,
        MvPolynomial.C (MvPolynomial.eval (bitPoint (R := B) x) Q) * indicatorPoly x) = 0 ↔
      ∀ x : Fin s → Bool, MvPolynomial.eval (bitPoint (R := B) x) Q = 0 :=
  multilinearExtension_eq_zero_iff _

/-- Evaluating the `eq`-weighted sum of `Q` over `{0, 1}^s` at `α` equals evaluating the
multilinear extension of `Q`'s hypercube values at `α`. -/
theorem sum_eval_eqPoly_mul_eq_eval_mle {B : Type*} [CommRing B] (Q : MvPolynomial (Fin s) B)
    (α : Fin s → B) :
    ∑ x : Fin s → Bool, MvPolynomial.eval (bitPoint (R := B) x) (eqPoly α * Q) =
      MvPolynomial.eval α
        (multilinearExtension fun x => MvPolynomial.eval (bitPoint (R := B) x) Q) := by
  rw [eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul, eval_eqPoly_bitPoint, mul_comm]

/-- **Schwartz–Zippel zero-check soundness for CCS** ([NguyenSetty2026], Lemma 2 & Lemma 3, p. 18):
if `¬ S.Sat z`, then over a uniform challenge `α ← F^s`, the `eq(α, ·)`-weighted hypercube sum
of `S.evalPoly z` vanishes with probability at most `s / |F|`. -/
theorem ccs_zeroCheck_schwartzZippel_le {F : Type} [Field F] [Fintype F]
    (S : CCSStructure F s nL t) (z : Fin nL → F) (hunsat : ¬ S.Sat z) :
    (ProbComp.eval (ProbComp.uniform (Fin s → F))).toOuterMeasure
        {α | ∑ x : Fin s → Bool,
          MvPolynomial.eval (bitPoint (R := F) x) (eqPoly α * S.evalPoly z) = 0} ≤
      (s : ℝ≥0∞) / Fintype.card F := by
  let g : MvPolynomial (Fin s) F :=
    multilinearExtension fun x => MvPolynomial.eval (bitPoint (R := F) x) (S.evalPoly z)
  have hne : g ≠ 0 := by
    intro h0
    exact hunsat ((S.sat_iff_evalPoly_vanishes z).mpr ((zeroCheck_poly_eq_zero_iff _).mp h0))
  have hset : {α : Fin s → F | ∑ x : Fin s → Bool,
      MvPolynomial.eval (bitPoint (R := F) x) (eqPoly α * S.evalPoly z) = 0} =
      {α : Fin s → F | MvPolynomial.eval α g = 0} := by
    ext α
    simp only [Set.mem_ofPred_eq, sum_eval_eqPoly_mul_eq_eval_mle, g]
  rw [hset]
  exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
    ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin s))

/-- Embed a canonical `Spartan.SpartanR1CS` instance into a `CCSStructure` with `t = 3` matrices
and constraint polynomial `X₀ * X₁ - X₂` (total degree `2 < 3`). -/
noncomputable def CCSStructure.ofR1CS {F : Type} [CommRing F] {s : ℕ}
    (inst : Spartan.SpartanR1CS F s) : CCSStructure F s (2 ^ s) 3 where
  M j x i :=
    let y : Fin s → Bool := (BitString.equivFin s).symm i
    match j with
    | ⟨0, _⟩ => inst.A x y
    | ⟨1, _⟩ => inst.B x y
    | ⟨2, _⟩ => inst.C x y
  f := MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2

/-- `CCSStructure.ofR1CS` faithfully preserves `Spartan.SpartanR1CS.Sat`. -/
theorem CCSStructure.sat_ofR1CS_iff {F : Type} [CommRing F] {s : ℕ}
    (inst : Spartan.SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (CCSStructure.ofR1CS inst).Sat (Z ∘ (BitString.equivFin s).symm) ↔ inst.Sat Z := by
  have hmv (M : (Fin s → Bool) → (Fin s → Bool) → F) (x : Fin s → Bool) :
      (∑ i : Fin (2 ^ s), M x ((BitString.equivFin s).symm i) * Z ((BitString.equivFin s).symm i)) =
        Spartan.matVec M Z x := by
    simpa only [Spartan.matVec] using
      Fintype.sum_equiv (BitString.equivFin s).symm
        (fun i => M x ((BitString.equivFin s).symm i) * Z ((BitString.equivFin s).symm i))
        (fun y => M x y * Z y) (fun _ => rfl)
  simp only [CCSStructure.Sat, CCSStructure.ofR1CS, Spartan.SpartanR1CS.Sat, ccsMatVec,
    map_sub, map_mul, MvPolynomial.eval_X, Function.comp_apply, sub_eq_zero]
  refine forall_congr' fun x => ?_
  change (∑ i, inst.A x ((BitString.equivFin s).symm i) * Z ((BitString.equivFin s).symm i)) *
      (∑ i, inst.B x ((BitString.equivFin s).symm i) * Z ((BitString.equivFin s).symm i)) =
      (∑ i, inst.C x ((BitString.equivFin s).symm i) * Z ((BitString.equivFin s).symm i)) ↔ _
  rw [hmv inst.A x, hmv inst.B x, hmv inst.C x]

end CCSDefs

/-! ### Section 2: General Monic Quotient Rings and Evaluation Homomorphism (Section 5) -/

section MonicQuotient

variable {F : Type*} [CommRing F]

/-- Coefficient extraction `cf : AdjoinRoot Φ ≃ₗ[F] (Fin Φ.natDegree → F)`
([NguyenSetty2026], Definition 2, p. 19), defined via Mathlib's canonical power basis. -/
noncomputable def quotCf {Φ : F[X]} (hΦ : Φ.Monic) :
    AdjoinRoot Φ ≃ₗ[F] (Fin Φ.natDegree → F) :=
  (AdjoinRoot.powerBasisAux' hΦ).equivFun

/-- Coefficient embedding `Emb : (Fin Φ.natDegree → F) ≃ₗ[F] AdjoinRoot Φ`
([NguyenSetty2026], Definition 13, p. 22), the inverse of `quotCf`. -/
noncomputable def quotEmb {Φ : F[X]} (hΦ : Φ.Monic) :
    (Fin Φ.natDegree → F) ≃ₗ[F] AdjoinRoot Φ :=
  (quotCf hΦ).symm

/-- Constant-term linear map `ct : AdjoinRoot Φ →ₗ[F] F`
([NguyenSetty2026], Definition 2, p. 19). -/
noncomputable def quotCt {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) :
    AdjoinRoot Φ →ₗ[F] F :=
  (LinearMap.proj ⟨0, hd⟩).comp (quotCf hΦ).toLinearMap

@[simp, scoped grind =]
theorem quotCf_quotEmb {Φ : F[X]} (hΦ : Φ.Monic) (v : Fin Φ.natDegree → F) :
    quotCf hΦ (quotEmb hΦ v) = v :=
  (quotCf hΦ).apply_symm_apply v

@[simp, scoped grind =]
theorem quotEmb_quotCf {Φ : F[X]} (hΦ : Φ.Monic) (a : AdjoinRoot Φ) :
    quotEmb hΦ (quotCf hΦ a) = a :=
  (quotCf hΦ).symm_apply_apply a

/-- Expanding `quotEmb hΦ v` in the power basis `1, X, …, X^{d-1}`. -/
theorem quotEmb_apply {Φ : F[X]} (hΦ : Φ.Monic) (v : Fin Φ.natDegree → F) :
    quotEmb hΦ v = ∑ i : Fin Φ.natDegree, algebraMap F (AdjoinRoot Φ) (v i) *
      (AdjoinRoot.root Φ) ^ (i : ℕ) := by
  rw [quotEmb, quotCf, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpow : (AdjoinRoot.powerBasisAux' hΦ) i = (AdjoinRoot.root Φ) ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hΦ).basis_eq_pow i
  rw [hpow, Algebra.smul_def]

/-- `quotCf` on a power `root^k` with `k < d` is the `k`-th standard basis vector. -/
theorem quotCf_root_pow_of_lt {Φ : F[X]} (hΦ : Φ.Monic) {k : ℕ} (hk : k < Φ.natDegree)
    (i : Fin Φ.natDegree) :
    quotCf hΦ (AdjoinRoot.root Φ ^ k) i = if i.val = k then 1 else 0 := by
  have hpow : AdjoinRoot.root Φ ^ k = (AdjoinRoot.powerBasisAux' hΦ) ⟨k, hk⟩ :=
    ((AdjoinRoot.powerBasis' hΦ).basis_eq_pow ⟨k, hk⟩).symm
  rw [hpow, quotCf, Module.Basis.equivFun_self]
  simp only [Fin.ext_iff, eq_comm]

/-- `quotCt` on `root^0 = 1` is `1`. -/
@[simp, scoped grind =]
theorem quotCt_one {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) :
    quotCt hΦ hd 1 = 1 := by
  simpa only [quotCt, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap, pow_zero, ↓reduceIte] using
    quotCf_root_pow_of_lt hΦ hd ⟨0, hd⟩

/-- `quotCt` on `root^k` vanishes for `0 < k < Φ.natDegree`. -/
theorem quotCt_root_pow_of_pos_lt {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Φ.natDegree) :
    quotCt hΦ hd (AdjoinRoot.root Φ ^ k) = 0 := by
  have hne : ¬ (0 = k) := by omega
  simpa only [quotCt, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap, hne, ↓reduceIte] using quotCf_root_pow_of_lt hΦ hk ⟨0, hd⟩

/-- `quotCt` on `root^d` equals `-Φ.coeff 0`, since `Φ` is monic of degree `d`. -/
theorem quotCt_root_pow_natDegree {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) :
    quotCt hΦ hd (AdjoinRoot.root Φ ^ Φ.natDegree) = -Φ.coeff 0 := by
  have hroot : Polynomial.aeval (AdjoinRoot.root Φ) Φ = 0 := by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root Φ
  have hexp : AdjoinRoot.root Φ ^ Φ.natDegree =
      - ∑ i : Fin Φ.natDegree, algebraMap F (AdjoinRoot Φ) (Φ.coeff i) *
        AdjoinRoot.root Φ ^ (i : ℕ) := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow Φ
    have hsplit : Φ = ∑ i ∈ Finset.range Φ.natDegree, Polynomial.C (Φ.coeff i) * Polynomial.X ^ i +
        Polynomial.X ^ Φ.natDegree := by
      conv_lhs => rw [hsum, Finset.sum_range_succ, hΦ.coeff_natDegree, map_one, one_mul]
    have h0 := congrArg (Polynomial.aeval (AdjoinRoot.root Φ)) hsplit
    rw [hroot, map_add, map_sum, map_pow, Polynomial.aeval_X] at h0
    have hfin : ∑ i ∈ Finset.range Φ.natDegree,
        Polynomial.aeval (AdjoinRoot.root Φ) (Polynomial.C (Φ.coeff i) * Polynomial.X ^ i) =
        ∑ i : Fin Φ.natDegree, algebraMap F (AdjoinRoot Φ) (Φ.coeff i) *
          AdjoinRoot.root Φ ^ (i : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hfin] at h0
    exact eq_neg_of_add_eq_zero_right h0.symm
  rw [hexp, ← quotEmb_apply hΦ (fun i => Φ.coeff i), map_neg, quotCt]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap, quotCf_quotEmb]

/-- The `d × d` symmetric constant-term matrix `T_{i,j} = ct(X^{i+j})`
([NguyenSetty2026], Lemma 5, p. 23). -/
noncomputable def constTermMatrix {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) :
    Matrix (Fin Φ.natDegree) (Fin Φ.natDegree) F :=
  Matrix.of fun i j => quotCt hΦ hd (AdjoinRoot.root Φ ^ (i.val + j.val))

/-- `constTermMatrix` is symmetric ([NguyenSetty2026], Lemma 5, p. 23). -/
theorem isSymm_constTermMatrix {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) :
    (constTermMatrix hΦ hd).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, constTermMatrix, Matrix.of_apply, Nat.add_comm]

/-- Column-reversal involution on `Fin d` fixing `0` and sending `j > 0` to `d - j`. -/
private def revTailPerm (d : ℕ) : Equiv.Perm (Fin d) where
  toFun j := if h : j.val = 0 then j else ⟨d - j.val, by omega⟩
  invFun j := if h : j.val = 0 then j else ⟨d - j.val, by omega⟩
  left_inv j := by
    ext
    dsimp only
    split_ifs <;> simp_all <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> simp_all <;> omega

private theorem constTermMatrix_submatrix_lowerTriangular {Φ : F[X]} (hΦ : Φ.Monic)
    (hd : 0 < Φ.natDegree) :
    ((constTermMatrix hΦ hd).submatrix id (revTailPerm Φ.natDegree)).IsLowerTriangular := by
  intro i j hij
  simp only [Matrix.submatrix_apply, id_eq, constTermMatrix, Matrix.of_apply, revTailPerm,
    Equiv.coe_fn_mk]
  have hlt : i.val < j.val := hij
  have hjne : j.val ≠ 0 := by omega
  rw [dite_eq_right hjne]
  exact quotCt_root_pow_of_pos_lt hΦ hd (by dsimp only; omega) (by dsimp only; omega)

/-- **Constant-Term Matrix Invertibility (Lemma 5)** ([NguyenSetty2026], Section 5, p. 23):
for any monic polynomial `Φ ∈ F[X]` of positive degree `d` whose constant term `Φ.coeff 0` is a
unit (in particular `Φ.coeff 0 ∈ {+1, -1}` for all cyclotomics), `constTermMatrix hΦ hd` has unit
determinant and is therefore invertible over `F`. -/
theorem isUnit_det_constTermMatrix {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree)
    (h0 : IsUnit (Φ.coeff 0)) :
    IsUnit (constTermMatrix hΦ hd).det := by
  let M := (constTermMatrix hΦ hd).submatrix id (revTailPerm Φ.natDegree)
  have hMdet : M.det = ∏ i : Fin Φ.natDegree, M i i :=
    Matrix.det_of_isLowerTriangular M (constTermMatrix_submatrix_lowerTriangular hΦ hd)
  have hunitM : IsUnit M.det := by
    rw [hMdet]
    refine Finset.prod_induction _ (fun a => IsUnit a) (fun _ _ ha hb => ha.mul hb) isUnit_one ?_
    intro i _
    simp only [M, Matrix.submatrix_apply, id_eq, constTermMatrix, Matrix.of_apply, revTailPerm,
      Equiv.coe_fn_mk]
    by_cases hi : i.val = 0
    · rw [dite_eq_left hi, hi, zero_add, pow_zero, quotCt_one]
      exact isUnit_one
    · rw [dite_eq_right hi]
      have hdeg : i.val + (Φ.natDegree - i.val) = Φ.natDegree := by omega
      change IsUnit (quotCt hΦ hd (AdjoinRoot.root Φ ^ (i.val + (Φ.natDegree - i.val))))
      rw [hdeg, quotCt_root_pow_natDegree]
      exact h0.neg
  have hperm : M.det = (Equiv.Perm.sign (revTailPerm Φ.natDegree) : F) *
      (constTermMatrix hΦ hd).det :=
    Matrix.det_permute' (revTailPerm Φ.natDegree) (constTermMatrix hΦ hd)
  rw [hperm] at hunitM
  exact isUnit_of_mul_isUnit_right hunitM

/-- **Block Inner-Product Trick (Lemma 6)** ([NguyenSetty2026], Section 5, p. 24):
for `T := constTermMatrix hΦ hd` with unit constant term,
`ct(Emb(T⁻¹ x) · Emb(y)) = ⟨x, y⟩` for all `x, y ∈ F^d`. -/
theorem ct_emb_inv_mul_emb {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree)
    (h0 : IsUnit (Φ.coeff 0)) (x y : Fin Φ.natDegree → F) :
    quotCt hΦ hd (quotEmb hΦ ((constTermMatrix hΦ hd)⁻¹ *ᵥ x) * quotEmb hΦ y) = x ⬝ᵥ y := by
  let T := constTermMatrix hΦ hd
  have hdet : IsUnit T.det := isUnit_det_constTermMatrix hΦ hd h0
  have hmul : quotCt hΦ hd (quotEmb hΦ (T⁻¹ *ᵥ x) * quotEmb hΦ y) =
      (T⁻¹ *ᵥ x) ⬝ᵥ (T *ᵥ y) := by
    let w : Fin Φ.natDegree → F := T⁻¹ *ᵥ x
    change quotCt hΦ hd (quotEmb hΦ w * quotEmb hΦ y) = w ⬝ᵥ (T *ᵥ y)
    rw [quotEmb_apply, quotEmb_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have halg : algebraMap F (AdjoinRoot Φ) (w i) * AdjoinRoot.root Φ ^ (i : ℕ) *
        (algebraMap F (AdjoinRoot Φ) (y j) * AdjoinRoot.root Φ ^ (j : ℕ)) =
        (w i * y j) • AdjoinRoot.root Φ ^ (i.val + j.val) := by
      rw [Algebra.smul_def, map_mul, pow_add]
      ring
    rw [halg, map_smul, smul_eq_mul]
    simp only [T, constTermMatrix, Matrix.of_apply]
    ring
  rw [hmul, Matrix.dotProduct_mulVec]
  have hTsymm : Tᵀ = T := isSymm_constTermMatrix hΦ hd
  have hvec : (T⁻¹ *ᵥ x) ᵥ* T = x := by
    calc (T⁻¹ *ᵥ x) ᵥ* T = Tᵀ *ᵥ (T⁻¹ *ᵥ x) := (Matrix.mulVec_transpose T _).symm
      _ = (T * T⁻¹) *ᵥ x := by rw [hTsymm, Matrix.mulVec_mulVec]
      _ = x := by rw [Matrix.mul_nonsing_inv T hdet, Matrix.one_mulVec]
  rw [hvec]

/-- Base-change ring homomorphism `AdjoinRoot Φ →+* AdjoinRoot (Φ.map φ)` along any ring
homomorphism `φ : F →+* B`. -/
noncomputable def liftQuotRing {B : Type*} [CommRing B] (Φ : F[X]) (φ : F →+* B) :
    AdjoinRoot Φ →+* AdjoinRoot (Φ.map φ) :=
  AdjoinRoot.lift ((AdjoinRoot.of (Φ.map φ)).comp φ) (AdjoinRoot.root (Φ.map φ)) (by
    rw [← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root (Φ.map φ))

/-- `liftQuotRing` acts on `quotEmb` by mapping coefficients entrywise along `φ`. -/
theorem liftQuotRing_quotEmb {B : Type*} [CommRing B] [Nontrivial B] {Φ : F[X]} (hΦ : Φ.Monic)
    (φ : F →+* B) (v : Fin Φ.natDegree → F) :
    liftQuotRing Φ φ (quotEmb hΦ v) =
      quotEmb (hΦ.map φ) (fun i => φ (v (finCongr (hΦ.natDegree_map φ) i))) := by
  rw [quotEmb_apply, quotEmb_apply, map_sum]
  refine Fintype.sum_equiv (finCongr (hΦ.natDegree_map φ).symm) _ _ fun i => ?_
  simp only [map_mul, map_pow, liftQuotRing, AdjoinRoot.lift_of, RingHom.comp_apply,
    AdjoinRoot.lift_root, AdjoinRoot.algebraMap_eq, finCongr_apply, Fin.cast_cast,
    Fin.cast_eq_self, Fin.val_cast]

/-- `quotCf` commutes with `liftQuotRing`. -/
theorem quotCf_liftQuotRing {B : Type*} [CommRing B] [Nontrivial B] {Φ : F[X]} (hΦ : Φ.Monic)
    (φ : F →+* B) (a : AdjoinRoot Φ) (i : Fin (Φ.map φ).natDegree) :
    quotCf (hΦ.map φ) (liftQuotRing Φ φ a) i =
      φ (quotCf hΦ a (finCongr (hΦ.natDegree_map φ) i)) := by
  have ha := quotEmb_quotCf hΦ a
  conv_lhs => rw [← ha, liftQuotRing_quotEmb hΦ φ, quotCf_quotEmb]

/-- `quotCt` commutes with `liftQuotRing`. -/
theorem quotCt_liftQuotRing {B : Type*} [CommRing B] [Nontrivial B] {Φ : F[X]} (hΦ : Φ.Monic)
    (hd : 0 < Φ.natDegree) (φ : F →+* B) (a : AdjoinRoot Φ) :
    quotCt (hΦ.map φ) (by rwa [hΦ.natDegree_map]) (liftQuotRing Φ φ a) =
      φ (quotCt hΦ hd a) :=
  quotCf_liftQuotRing hΦ φ a ⟨0, by rwa [hΦ.natDegree_map]⟩

/-- **Corollary 1** ([NguyenSetty2026], Section 5, p. 24): base-changing `Φ` along any ring
homomorphism `φ : F →+* B` (with `[Nontrivial B]`) preserves symmetry and invertibility of
`constTermMatrix`. -/
theorem isUnit_det_constTermMatrix_map {B : Type*} [CommRing B] [Nontrivial B] {Φ : F[X]}
    (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) (h0 : IsUnit (Φ.coeff 0)) (φ : F →+* B) :
    (constTermMatrix (hΦ.map φ) (by rwa [hΦ.natDegree_map])).IsSymm ∧
      IsUnit (constTermMatrix (hΦ.map φ) (by rwa [hΦ.natDegree_map])).det :=
  ⟨isSymm_constTermMatrix (hΦ.map φ) _,
   isUnit_det_constTermMatrix (hΦ.map φ) _ (by simpa only [Polynomial.coeff_map] using h0.map φ)⟩

/-- Flattening map `Flat_B : B^n ≃ₗ[F] F^{n·δ}` with respect to an ordered `F`-basis `β`
([NguyenSetty2026], Definition 14, p. 23). -/
noncomputable def flatB {B : Type*} [CommRing B] [Algebra F B] {δ n : ℕ}
    (β : Module.Basis (Fin δ) F B) : (Fin n → B) ≃ₗ[F] (Fin (n * δ) → F) where
  toFun z p := β.repr (z (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
  invFun v i := ∑ k : Fin δ, v (finProdFinEquiv (i, k)) • β k
  map_add' z₁ z₂ := by funext p; simp
  map_smul' c z := by funext p; simp
  left_inv z := by
    funext i
    simp only [Equiv.symm_apply_apply]
    exact β.sum_repr (z i)
  right_inv v := by
    funext p
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp [map_sum, map_smul, β.repr_self, Finsupp.single_apply]

/-- Packed embedding `Pack_B : B^n ≃ₗ[F] R_F^s` when `n * δ = s * d`
([NguyenSetty2026], Definition 14, p. 23). -/
noncomputable def packB {B : Type*} [CommRing B] [Algebra F B] {Φ : F[X]} (hΦ : Φ.Monic)
    {δ n s : ℕ} (β : Module.Basis (Fin δ) F B) (hdim : n * δ = s * Φ.natDegree) :
    (Fin n → B) ≃ₗ[F] (Fin s → AdjoinRoot Φ) :=
  (flatB β).trans
    { toFun := fun v j => quotEmb hΦ fun ℓ => v (finCongr hdim.symm (finProdFinEquiv (j, ℓ)))
      invFun := fun u p =>
        let jl := finProdFinEquiv.symm (finCongr hdim p)
        quotCf hΦ (u jl.1) jl.2
      map_add' := fun _ _ => by funext j; exact map_add (quotEmb hΦ) _ _
      map_smul' := fun c _ => by funext j; exact map_smul (quotEmb hΦ) c _
      left_inv := fun v => by
        funext p
        simp only [quotCf_quotEmb, Prod.mk.eta, Equiv.apply_symm_apply, finCongr_apply,
          Fin.cast_cast, Fin.cast_eq_self]
      right_inv := fun u => by
        funext j
        have h : (fun ℓ => quotCf hΦ (u j) ℓ) = quotCf hΦ (u j) := rfl
        have hstep : (fun ℓ => quotCf hΦ
            (u (finProdFinEquiv.symm (finCongr hdim (finCongr hdim.symm
              (finProdFinEquiv (j, ℓ))))).1)
            (finProdFinEquiv.symm (finCongr hdim (finCongr hdim.symm
              (finProdFinEquiv (j, ℓ))))).2) = quotCf hΦ (u j) := by
          funext ℓ
          simp [finCongr]
        change quotEmb hΦ _ = u j
        rw [hstep, quotEmb_quotCf] }

/-- Inner-product vector transform `Trans_B : B^n →ₗ[B] (Fin s → Fin d → B)`
([NguyenSetty2026], Definition 15, p. 24), returning the `s` transformed `d`-blocks. -/
noncomputable def transB {B : Type*} [CommRing B] [Nontrivial B] [Algebra F B] {Φ : F[X]}
    (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) {δ n s : ℕ} (β : Module.Basis (Fin δ) F B)
    (hdim : n * δ = s * Φ.natDegree) :
    (Fin n → B) →ₗ[B] (Fin s → Fin (Φ.map (algebraMap F B)).natDegree → B) where
  toFun a j :=
    (constTermMatrix (hΦ.map (algebraMap F B)) (by rwa [hΦ.natDegree_map]))⁻¹ *ᵥ
      fun ℓ =>
        let p := finCongr hdim.symm (finProdFinEquiv (j, finCongr (hΦ.natDegree_map _) ℓ))
        let ik := finProdFinEquiv.symm p
        a ik.1 * β ik.2
  map_add' a₁ a₂ := by
    funext j
    dsimp only
    rw [Pi.add_apply, ← Matrix.mulVec_add]
    congr 1; funext ℓ; simp [add_mul]
  map_smul' c a := by
    funext j
    dsimp only
    rw [Pi.smul_apply, RingHom.id_apply, ← Matrix.mulVec_smul]
    congr 1; funext ℓ; simp [mul_assoc]

/-- Entrywise evaluation formula for `transB`. -/
@[simp]
theorem transB_apply {B : Type*} [CommRing B] [Nontrivial B] [Algebra F B] {Φ : F[X]}
    (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) {δ n s : ℕ} (β : Module.Basis (Fin δ) F B)
    (hdim : n * δ = s * Φ.natDegree) (a : Fin n → B) (j : Fin s) :
    transB hΦ hd β hdim a j =
      (constTermMatrix (hΦ.map (algebraMap F B)) (by rwa [hΦ.natDegree_map]))⁻¹ *ᵥ
        fun ℓ =>
          let p := finCongr hdim.symm (finProdFinEquiv (j, finCongr (hΦ.natDegree_map _) ℓ))
          let ik := finProdFinEquiv.symm p
          a ik.1 * β ik.2 := rfl

/-- Block-embedded inner-product transform `Emb_B(Trans_B(a)) ∈ R_B^s`
([NguyenSetty2026], Theorem 8, p. 24). -/
noncomputable def embTransB {B : Type*} [CommRing B] [Nontrivial B] [Algebra F B] {Φ : F[X]}
    (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) {δ n s : ℕ} (β : Module.Basis (Fin δ) F B)
    (hdim : n * δ = s * Φ.natDegree) (a : Fin n → B) :
    Fin s → AdjoinRoot (Φ.map (algebraMap F B)) :=
  fun j => quotEmb (hΦ.map (algebraMap F B)) (transB hΦ hd β hdim a j)

/-- **Theorem 8 (Inner Product Trick)** ([NguyenSetty2026], Section 5, p. 24):
for any extension algebra `B` of `F` with basis `β`, monic `Φ` with unit constant term, and
`a, b ∈ B^n`, `ct(⟨Emb_B(Trans_B(a)), Pack_B(b)⟩) = ⟨a, b⟩`. -/
theorem ct_inner_emb_transB_packB {B : Type*} [CommRing B] [Nontrivial B] [Algebra F B]
    {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) (h0 : IsUnit (Φ.coeff 0))
    {δ n s : ℕ} (β : Module.Basis (Fin δ) F B) (hdim : n * δ = s * Φ.natDegree)
    (a b : Fin n → B) :
    quotCt (hΦ.map (algebraMap F B)) (by rwa [hΦ.natDegree_map])
        (∑ j : Fin s, embTransB hΦ hd β hdim a j *
          liftQuotRing Φ (algebraMap F B) (packB hΦ β hdim b j)) = a ⬝ᵥ b := by
  let φ := algebraMap F B
  have h0' : IsUnit ((Φ.map φ).coeff 0) := by simpa only [Polynomial.coeff_map] using h0.map φ
  rw [map_sum]
  have hterm (j : Fin s) :
      quotCt (hΦ.map φ) (by rwa [hΦ.natDegree_map])
          (embTransB hΦ hd β hdim a j * liftQuotRing Φ φ (packB hΦ β hdim b j)) =
        ∑ ℓ : Fin Φ.natDegree,
          (let p := finCongr hdim.symm (finProdFinEquiv (j, ℓ))
           let ik := finProdFinEquiv.symm p
           (a ik.1 * β ik.2) * φ (flatB β b p)) := by
    have hpack : liftQuotRing Φ φ (packB hΦ β hdim b j) =
        quotEmb (hΦ.map φ) fun ℓ =>
          φ (flatB β b
            (finCongr hdim.symm (finProdFinEquiv (j, finCongr (hΦ.natDegree_map φ) ℓ)))) :=
      liftQuotRing_quotEmb hΦ φ _
    rw [embTransB, hpack, transB_apply, ct_emb_inv_mul_emb (hΦ.map φ) _ h0']
    simp only [dotProduct]
    exact Fintype.sum_equiv (finCongr (hΦ.natDegree_map φ)) _ _ fun _ => rfl
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Fintype.sum_prod_type']
  have hreidx : (∑ x : Fin s × Fin Φ.natDegree,
      let p := finCongr hdim.symm (finProdFinEquiv (x.1, x.2))
      let ik := finProdFinEquiv.symm p
      a ik.1 * β ik.2 * φ (flatB β b p)) =
      ∑ p : Fin (n * δ),
        let ik := finProdFinEquiv.symm p
        a ik.1 * β ik.2 * φ (flatB β b p) :=
    Fintype.sum_equiv (finProdFinEquiv.trans (finCongr hdim.symm)) _ _ fun _ => rfl
  rw [hreidx, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [dotProduct, flatB, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ k : Fin δ, (a i * β k) * φ (β.repr (b i) k)
      = a i * ∑ k : Fin δ, (β.repr (b i) k) • β k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.smul_def]
        ring
    _ = a i * b i := by rw [β.sum_repr (b i)]

/-- **Theorem 9 (Matrix-Vector Product Transform)** ([NguyenSetty2026], Section 5, p. 25):
applying `embTransB` to each row of a matrix `M : ι → Fin n → B` and taking the ring
matrix-vector product with `packB z` has constant-term vector equal to `M · z`. -/
theorem ct_mulVec_emb_transB_packB {ι B : Type*} [CommRing B] [Nontrivial B] [Algebra F B]
    {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) (h0 : IsUnit (Φ.coeff 0))
    {δ n s : ℕ} (β : Module.Basis (Fin δ) F B) (hdim : n * δ = s * Φ.natDegree)
    (M : ι → Fin n → B) (z : Fin n → B) (row : ι) :
    quotCt (hΦ.map (algebraMap F B)) (by rwa [hΦ.natDegree_map])
        (∑ j : Fin s, embTransB hΦ hd β hdim (M row) j *
          liftQuotRing Φ (algebraMap F B) (packB hΦ β hdim z j)) = M row ⬝ᵥ z :=
  ct_inner_emb_transB_packB hΦ hd h0 β hdim (M row) z

/-- Ring multilinear evaluation `h~(r) ∈ R_A` of a hypercube-indexed ring vector
`h : (Fin mLog → Bool) → R_B` at a point `r : Fin mLog → K` inside a common ambient algebra `A`
([NguyenSetty2026], Section 4 & Theorem 10, pp. 18, 25), using an explicit ring map
`ιBA : R_B →+* R_A`. -/
def ringEvalMLEWith {R_B K A R_A : Type*} [CommRing R_B] [CommRing K] [CommRing A]
    [CommRing R_A] [Algebra A R_A] [Algebra K A]
    {mLog : ℕ} (ιBA : R_B →+* R_A) (h : (Fin mLog → Bool) → R_B) (r : Fin mLog → K) : R_A :=
  ∑ x : Fin mLog → Bool,
    algebraMap A R_A (algebraMap K A (indicatorWeight r x)) * ιBA (h x)

/-- `ringEvalMLEWith` is linear over `R_A`-module combinations of ring vectors. -/
theorem ringEvalMLEWith_linearCombo {R_B K A R_A : Type*} [CommRing R_B] [CommRing K] [CommRing A]
    [CommRing R_A] [Algebra A R_A] [Algebra K A] {mLog ℓ : ℕ}
    (ιBA : R_B →+* R_A) (ρ : Fin ℓ → R_B) (h : Fin ℓ → (Fin mLog → Bool) → R_B)
    (r : Fin mLog → K) :
    ringEvalMLEWith (A := A) ιBA (fun x => ∑ i : Fin ℓ, ρ i * h i x) r =
      ∑ i : Fin ℓ, ιBA (ρ i) * ringEvalMLEWith (A := A) ιBA (h i) r := by
  simp only [ringEvalMLEWith, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- **Theorem 10 (Matrix-Vector Product Evaluation, coefficient form)**
([NguyenSetty2026], Section 5, p. 25): for every coordinate `ℓ`, `cf(h~(r))_ℓ = (cf(h)_ℓ)~(r)`. -/
theorem cf_ringEvalMLEWith_eq {B K A : Type*} [CommRing B] [CommRing K]
    [CommRing A] [Nontrivial A] [Algebra F B] [Algebra B A]
    [Algebra K A] {Φ : F[X]} (hΦ : Φ.Monic) {mLog : ℕ}
    (h : (Fin mLog → Bool) → AdjoinRoot (Φ.map (algebraMap F B))) (r : Fin mLog → K)
    (ℓ : Fin ((Φ.map (algebraMap F B)).map (algebraMap B A)).natDegree) :
    quotCf ((hΦ.map (algebraMap F B)).map (algebraMap B A))
        (ringEvalMLEWith (A := A) (liftQuotRing (Φ.map (algebraMap F B)) (algebraMap B A)) h r) ℓ =
      MvPolynomial.eval (algebraMap K A ∘ r)
        (multilinearExtension fun x =>
          algebraMap B A (quotCf (hΦ.map (algebraMap F B)) (h x)
            (finCongr ((hΦ.map (algebraMap F B)).natDegree_map (algebraMap B A)) ℓ))) := by
  rw [ringEvalMLEWith, map_sum, eval_multilinearExtension_eq_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsmul : algebraMap A _ (algebraMap K A (indicatorWeight r x)) *
      liftQuotRing (Φ.map (algebraMap F B)) (algebraMap B A) (h x) =
      algebraMap K A (indicatorWeight r x) •
        liftQuotRing (Φ.map (algebraMap F B)) (algebraMap B A) (h x) :=
    (Algebra.smul_def _ _).symm
  rw [hsmul, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
    quotCf_liftQuotRing (hΦ.map (algebraMap F B)) (algebraMap B A)]
  have hind : MvPolynomial.eval (algebraMap K A ∘ r) (indicatorPoly x : MvPolynomial (Fin mLog) A) =
      algebraMap K A (indicatorWeight r x) := by
    simp only [eval_indicatorPoly_apply, indicatorWeight, map_prod]
    refine Finset.prod_congr rfl fun i _ => by cases x i <;> simp
  rw [hind, mul_comm]

/-- **Theorem 10 (Matrix-Vector Product Evaluation, constant-term form)**
([NguyenSetty2026], Section 5, p. 25): for `h = Emb_B(Trans_B(M)) · Pack_B(z)`,
`ct(h~(r)) = (M z)~(r) ∈ A`. -/
theorem ct_ringEvalMLEWith_eq {B K A : Type*} [CommRing B] [Nontrivial B] [CommRing K]
    [CommRing A] [Nontrivial A] [Algebra F B] [Algebra B A]
    [Algebra K A] {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree)
    (h0 : IsUnit (Φ.coeff 0)) {δ n s mLog : ℕ}
    (β : Module.Basis (Fin δ) F B) (hdim : n * δ = s * Φ.natDegree)
    (M : (Fin mLog → Bool) → Fin n → B) (z : Fin n → B) (r : Fin mLog → K) :
    let h : (Fin mLog → Bool) → AdjoinRoot (Φ.map (algebraMap F B)) := fun x =>
      ∑ j : Fin s, embTransB hΦ hd β hdim (M x) j *
        liftQuotRing Φ (algebraMap F B) (packB hΦ β hdim z j)
    quotCt ((hΦ.map (algebraMap F B)).map (algebraMap B A))
        (by rw [(hΦ.map _).natDegree_map, hΦ.natDegree_map]; exact hd)
        (ringEvalMLEWith (A := A)
          (liftQuotRing (Φ.map (algebraMap F B)) (algebraMap B A)) h r) =
      MvPolynomial.eval (algebraMap K A ∘ r)
        (multilinearExtension fun x => algebraMap B A (M x ⬝ᵥ z)) := by
  intro h
  have hdeg : 0 < ((Φ.map (algebraMap F B)).map (algebraMap B A)).natDegree := by
    rw [(hΦ.map _).natDegree_map, hΦ.natDegree_map]; exact hd
  have hcf := cf_ringEvalMLEWith_eq hΦ h r ⟨0, hdeg⟩
  have hct (x : Fin mLog → Bool) :
      quotCf (hΦ.map (algebraMap F B)) (h x)
        (finCongr ((hΦ.map (algebraMap F B)).natDegree_map (algebraMap B A)) ⟨0, hdeg⟩) =
        M x ⬝ᵥ z :=
    ct_mulVec_emb_transB_packB hΦ hd h0 β hdim M z x
  change quotCf ((hΦ.map (algebraMap F B)).map (algebraMap B A)) _ ⟨0, hdeg⟩ = _
  rw [hcf]
  simp only [hct]

/-- **Theorem 11 (Evaluation Homomorphism)** ([NguyenSetty2026], Section 5, p. 26):
taking an `R_F`-linear combination of `ℓ` packed vectors `z̄_i = Pack_B(z_i)`, commitments
`c_i = L(z̄_i)`, input projections `x_i = L_in(z̄_i)`, and ring evaluations `y_i = h_i~(r)`
preserves all four linear equations and satisfies `ct(y) = (M · Pack_B⁻¹(z̄))~(r) ∈ A`. -/
theorem evaluation_homomorphism {B K A C : Type*} [CommRing B] [Nontrivial B] [CommRing K]
    [CommRing A] [Nontrivial A] [Algebra F B] [Algebra B A]
    [Algebra K A] {Φ : F[X]} (hΦ : Φ.Monic) (hd : 0 < Φ.natDegree) (h0 : IsUnit (Φ.coeff 0))
    [AddCommGroup C] [Module (AdjoinRoot Φ) C]
    {δ n s sIn mLog ℓ : ℕ} (β : Module.Basis (Fin δ) F B) (hdim : n * δ = s * Φ.natDegree)
    (L : (Fin s → AdjoinRoot Φ) →ₗ[AdjoinRoot Φ] C)
    (Lin : (Fin s → AdjoinRoot Φ) →ₗ[AdjoinRoot Φ] (Fin sIn → AdjoinRoot Φ))
    (M : (Fin mLog → Bool) → Fin n → B) (zs : Fin ℓ → Fin n → B)
    (ρ : Fin ℓ → AdjoinRoot Φ) (r : Fin mLog → K) :
    let ιFB := liftQuotRing Φ (algebraMap F B)
    let ιBA := liftQuotRing (Φ.map (algebraMap F B)) (algebraMap B A)
    let zbar : Fin ℓ → Fin s → AdjoinRoot Φ := fun i => packB hΦ β hdim (zs i)
    let cs : Fin ℓ → C := fun i => L (zbar i)
    let xs : Fin ℓ → Fin sIn → AdjoinRoot Φ := fun i => Lin (zbar i)
    let hs : Fin ℓ → (Fin mLog → Bool) → AdjoinRoot (Φ.map (algebraMap F B)) := fun i x =>
      ∑ j : Fin s, embTransB hΦ hd β hdim (M x) j * ιFB (zbar i j)
    let ys : Fin ℓ → AdjoinRoot ((Φ.map (algebraMap F B)).map (algebraMap B A)) :=
      fun i => ringEvalMLEWith (A := A) ιBA (hs i) r
    let zbarFold : Fin s → AdjoinRoot Φ := ∑ i : Fin ℓ, ρ i • zbar i
    let cFold : C := ∑ i : Fin ℓ, ρ i • cs i
    let xFold : Fin sIn → AdjoinRoot Φ := ∑ i : Fin ℓ, ρ i • xs i
    let hFold : (Fin mLog → Bool) → AdjoinRoot (Φ.map (algebraMap F B)) :=
      fun x => ∑ i : Fin ℓ, ιFB (ρ i) * hs i x
    let yFold : AdjoinRoot ((Φ.map (algebraMap F B)).map (algebraMap B A)) :=
      ∑ i : Fin ℓ, ιBA (ιFB (ρ i)) * ys i
    let zFold : Fin n → B := (packB hΦ β hdim).symm zbarFold
    cFold = L zbarFold ∧
    xFold = Lin zbarFold ∧
    (∀ x, hFold x = ∑ j : Fin s, embTransB hΦ hd β hdim (M x) j * ιFB (zbarFold j)) ∧
    yFold = ringEvalMLEWith (A := A) ιBA hFold r ∧
    (∀ i, quotCt ((hΦ.map (algebraMap F B)).map (algebraMap B A))
        (by rw [(hΦ.map _).natDegree_map, hΦ.natDegree_map]; exact hd) (ys i) =
      MvPolynomial.eval (algebraMap K A ∘ r)
        (multilinearExtension fun x => algebraMap B A (M x ⬝ᵥ zs i))) ∧
    quotCt ((hΦ.map (algebraMap F B)).map (algebraMap B A))
        (by rw [(hΦ.map _).natDegree_map, hΦ.natDegree_map]; exact hd) yFold =
      MvPolynomial.eval (algebraMap K A ∘ r)
        (multilinearExtension fun x => algebraMap B A (M x ⬝ᵥ zFold)) := by
  intro ιFB ιBA zbar cs xs hs ys zbarFold cFold xFold hFold yFold zFold
  have hhFold : ∀ x, hFold x =
      ∑ j : Fin s, embTransB hΦ hd β hdim (M x) j * ιFB (zbarFold j) := by
    intro x
    simp only [hFold, hs, zbarFold, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hyFold : yFold = ringEvalMLEWith (A := A) ιBA hFold r :=
    (ringEvalMLEWith_linearCombo (A := A) ιBA (fun i => ιFB (ρ i)) hs r).symm
  refine ⟨by simp [cFold, cs, zbarFold, map_sum, map_smul],
    by simp [xFold, xs, zbarFold, map_sum, map_smul], hhFold, hyFold,
    fun i => ct_ringEvalMLEWith_eq hΦ hd h0 β hdim M (zs i) r, ?_⟩
  have hpackFold : packB hΦ β hdim zFold = zbarFold := (packB hΦ β hdim).apply_symm_apply zbarFold
  have hhFold' : hFold = fun x =>
      ∑ j : Fin s, embTransB hΦ hd β hdim (M x) j * ιFB (packB hΦ β hdim zFold j) := by
    funext x
    rw [hpackFold]
    exact hhFold x
  rw [hyFold, hhFold']
  exact ct_ringEvalMLEWith_eq hΦ hd h0 β hdim M zFold r

end MonicQuotient

/-! ### Section 3: Computable `Negacyclic` Specialization and Neo SIMD Embedding -/

section NegacyclicSpecialization

/-- Constant term of a `Negacyclic R d` element (`coeffs 0`). -/
def negacyclicCt {R : Type*} {d : ℕ} (hd : 0 < d) (a : Negacyclic R d) : R :=
  a.coeffs ⟨0, hd⟩

/-- Explicit SuperNeo inner-product transform `T⁻¹ = T` for `R[X] / (X^d + 1)`:
fixes coordinate `0` and maps `i > 0` to `-a (d - i)` ([NguyenSetty2026], Remark 3, p. 24). -/
def negacyclicTrans {R : Type*} [Neg R] {d : ℕ} (a : Fin d → R) : Fin d → R := fun i =>
  if h : i.val = 0 then a i else -a ⟨d - i.val, by omega⟩

@[simp, scoped grind =]
theorem negacyclicTrans_involutive {R : Type*} [InvolutiveNeg R] {d : ℕ} (a : Fin d → R) :
    negacyclicTrans (negacyclicTrans a) = a := by
  funext i
  simp only [negacyclicTrans]
  by_cases h : i.val = 0
  · simp [h]
  · have h' : ¬ (d - i.val = 0) := by omega
    have hi : (⟨d - (d - i.val), by omega⟩ : Fin d) = i := by ext; dsimp; omega
    simp [h, h', hi]

/-- `negacyclicTrans` is additive. -/
theorem negacyclicTrans_add {R : Type*} [AddCommGroup R] {d : ℕ} (a b : Fin d → R) :
    negacyclicTrans (a + b) = negacyclicTrans a + negacyclicTrans b := by
  funext i
  simp only [negacyclicTrans, Pi.add_apply]
  split_ifs with h
  · rfl
  · exact neg_add_rev _ _ |>.trans (add_comm _ _)

/-- `negacyclicTrans` commutes with scalar multiplication. -/
theorem negacyclicTrans_smul {R : Type*} [Ring R] {d : ℕ} (c : R) (a : Fin d → R) :
    negacyclicTrans (c • a) = c • negacyclicTrans a := by
  funext i
  simp only [negacyclicTrans, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **Computable negacyclic block inner-product trick**: in `Negacyclic R d`, the constant term of
`negacyclicMul (negacyclicTrans a) b` equals the dot product `a ⬝ᵥ b`. -/
@[simp, scoped grind =]
theorem negacyclicMul_trans_zero {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d)
    (a b : Fin d → R) :
    negacyclicMul (negacyclicTrans a) b ⟨0, hd⟩ = a ⬝ᵥ b := by
  simp only [negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val = 0
  · have hsub : (⟨0 - j.val, by omega⟩ : Fin d) = j := by ext; dsimp; omega
    rw [dite_eq_left (by omega : j.val ≤ 0), hsub]
    simp [negacyclicTrans, hj]
  · have hle : ¬ (j.val ≤ 0) := by omega
    have hdj : ¬ (d - j.val = 0) := by omega
    have h1 : (⟨d + 0 - j.val, by omega⟩ : Fin d) = ⟨d - j.val, by omega⟩ := by ext; simp
    have h2 : (⟨d - (d - j.val), by omega⟩ : Fin d) = j := by ext; dsimp; omega
    rw [dite_eq_right hle, h1]
    simp [negacyclicTrans, hdj, h2]

/-- SuperNeo packed embedding into `Negacyclic R d` (`Pack_F : R^{nR · d} → (Negacyclic R d)^{nR}`),
reusing `Cslib.Crypto.unflattenPolyVec`. -/
def packNegacyclic {R : Type*} {nR d : ℕ} (z : Fin (nR * d) → R) : Fin nR → Negacyclic R d :=
  fun j => Negacyclic.ofCoeffs (unflattenPolyVec z j)

/-- Inverse of `packNegacyclic`, reusing `Cslib.Crypto.flattenPolyVec`. -/
def unpackNegacyclic {R : Type*} {nR d : ℕ} (z : Fin nR → Negacyclic R d) : Fin (nR * d) → R :=
  flattenPolyVec (fun j => (z j).coeffs)

@[simp, scoped grind =]
theorem unpackNegacyclic_packNegacyclic {R : Type*} {nR d : ℕ} (z : Fin (nR * d) → R) :
    unpackNegacyclic (packNegacyclic z) = z := by
  simp [unpackNegacyclic, packNegacyclic]

@[simp, scoped grind =]
theorem packNegacyclic_unpackNegacyclic {R : Type*} {nR d : ℕ} (z : Fin nR → Negacyclic R d) :
    packNegacyclic (unpackNegacyclic z) = z := by
  funext j
  ext ℓ
  simp [packNegacyclic, unpackNegacyclic]

/-- `packNegacyclic` is additive. -/
theorem packNegacyclic_add {R : Type*} [Add R] {nR d : ℕ} (x y : Fin (nR * d) → R) :
    packNegacyclic (x + y) = packNegacyclic x + packNegacyclic y := by
  funext j; ext ℓ; rfl

/-- `packNegacyclic` commutes with scalar multiplication. -/
theorem packNegacyclic_smul {R : Type*} [SMul R R] {nR d : ℕ} (c : R) (x : Fin (nR * d) → R) :
    packNegacyclic (c • x) = c • packNegacyclic x := by
  funext j; ext ℓ; rfl

/-- Blockwise SuperNeo transform into `Negacyclic R d` vectors. -/
def transNegacyclic {R : Type*} [Neg R] {nR d : ℕ} (a : Fin (nR * d) → R) :
    Fin nR → Negacyclic R d :=
  fun j => Negacyclic.ofCoeffs (negacyclicTrans (unflattenPolyVec a j))

/-- **Computable negacyclic Theorem 8 (Inner Product Trick)**:
`ct(transNegacyclic a ⬝ᵥ packNegacyclic b) = a ⬝ᵥ b`. -/
@[simp, scoped grind =]
theorem negacyclicCt_trans_dot_pack {R : Type*} [CommRing R] {nR d : ℕ} (hd : 0 < d)
    (a b : Fin (nR * d) → R) :
    negacyclicCt hd (transNegacyclic a ⬝ᵥ packNegacyclic b) = a ⬝ᵥ b := by
  simp only [negacyclicCt, dotProduct, Negacyclic.coeffs_sum, Finset.sum_apply,
    Negacyclic.coeffs_mul, transNegacyclic, packNegacyclic, negacyclicMul_trans_zero hd]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  rfl

/-- Bridge to Mathlib's `AdjoinRoot (X^d + 1)` via canonical `Cslib.Crypto.negacyclicEquiv`:
`quotCt` after `negacyclicEquiv` equals `negacyclicCt`. -/
theorem quotCt_negacyclicEquiv {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 0 < d)
    (a : Negacyclic R d) :
    have hmonic : ((Polynomial.X : R[X]) ^ d + 1).Monic := by
      simpa using Polynomial.monic_X_pow_add_C (1 : R) (Nat.ne_of_gt hd)
    have hdeg : ((Polynomial.X : R[X]) ^ d + 1).natDegree = d := by
      simp
    quotCt hmonic (by rw [hdeg]; exact hd) (negacyclicEquiv (Nat.ne_of_gt hd) a) =
      negacyclicCt hd a := by
  intro hmonic hdeg
  rw [negacyclicEquiv_apply, map_sum]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · have h0 : algebraMap R (AdjoinRoot ((Polynomial.X : R[X]) ^ d + 1)) (a.coeffs ⟨0, hd⟩) *
        AdjoinRoot.root ((Polynomial.X : R[X]) ^ d + 1) ^ 0 =
        a.coeffs ⟨0, hd⟩ • (1 : AdjoinRoot ((Polynomial.X : R[X]) ^ d + 1)) := by
      rw [pow_zero, mul_one, Algebra.smul_def, mul_one]
    rw [Fin.val_mk, h0, map_smul, quotCt_one, smul_eq_mul, mul_one]
    rfl
  · intro i _ hi
    have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have halt : algebraMap R _ (a.coeffs i) *
        AdjoinRoot.root ((Polynomial.X : R[X]) ^ d + 1) ^ (i : ℕ) =
        a.coeffs i • AdjoinRoot.root ((Polynomial.X : R[X]) ^ d + 1) ^ (i : ℕ) :=
      (Algebra.smul_def _ _).symm
    rw [halt, map_smul, quotCt_root_pow_of_pos_lt hmonic _ hi0 (by rw [hdeg]; exact i.isLt),
      smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Neo SIMD embedding** ([NguyenSetty2026], Section 2.2, p. 14): packs `d` parallel field vectors
`z^(0), …, z^(d-1) ∈ R^n` into the `d` coefficient slots of a single ring vector
`Fin n → Negacyclic R d`. -/
def neoEmbed {R : Type*} {d n : ℕ} (zs : Fin d → Fin n → R) : Fin n → Negacyclic R d :=
  fun i => Negacyclic.ofCoeffs fun ℓ => zs ℓ i

@[simp, scoped grind =]
theorem neoEmbed_coeffs {R : Type*} {d n : ℕ} (zs : Fin d → Fin n → R) (i : Fin n) (ℓ : Fin d) :
    (neoEmbed zs i).coeffs ℓ = zs ℓ i := rfl

/-- Constant-polynomial ring action on `Negacyclic R d` acts entrywise on coefficients. -/
theorem algebraMap_mul_negacyclic_coeffs {R : Type*} [CommRing R] {d : ℕ} (c : R)
    (a : Negacyclic R d) (ℓ : Fin d) :
    (algebraMap R (Negacyclic R d) c * a).coeffs ℓ = c * a.coeffs ℓ := by
  rw [← Algebra.smul_def, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]

/-- **Neo parallel evaluation homomorphism** ([NguyenSetty2026], Section 2.2, p. 14):
evaluating the multilinear extension of `M · neoEmbed zs` at `r` over `Negacyclic R d` yields a
ring element whose `ℓ`-th coefficient is `(M · zs ℓ)~(r)`. -/
theorem neoEmbed_evalMLE_coeff {R : Type*} [CommRing R] {d n mLog : ℕ}
    (M : (Fin mLog → Bool) → Fin n → R) (zs : Fin d → Fin n → R) (r : Fin mLog → R) (ℓ : Fin d) :
    (∑ x : Fin mLog → Bool,
        algebraMap R (Negacyclic R d) (indicatorWeight r x) *
          (∑ j : Fin n, algebraMap R (Negacyclic R d) (M x j) * neoEmbed zs j)).coeffs ℓ =
      MvPolynomial.eval r (multilinearExtension (ccsMatVec M (zs ℓ))) := by
  rw [eval_multilinearExtension_eq_sum]
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, algebraMap_mul_negacyclic_coeffs,
    neoEmbed_coeffs, ccsMatVec, indicatorWeight_eq_eval_indicatorPoly]
  refine Finset.sum_congr rfl fun x _ => by ring

end NegacyclicSpecialization

/-! ### Section 4: Norm-Bounded CCS and CCS Evaluation Relations (Definitions 20 & 21) -/

section NormBoundedRelations

/-- Zero-padding vector `Pad · v` ([NguyenSetty2026], Definition 21, p. 29) extending a length-`nF`
vector to the Boolean hypercube `{0, 1}^s` via `BitString.equivFin`. -/
def padToCube {R : Type*} [Zero R] {s nF : ℕ}
    (v : Fin nF → R) : (Fin s → Bool) → R := fun x =>
  if h : (BitString.equivFin s x).val < nF then v ⟨(BitString.equivFin s x).val, h⟩ else 0

/-- Matrix rows of `Pad` (`I_{nF}` on the first `nF` cube rows, `0` on the remaining rows). -/
def padMatrix {R : Type*} [Zero R] [One R] {s nF : ℕ} :
    (Fin s → Bool) → Fin nF → R := fun x j =>
  if (BitString.equivFin s x).val = j.val then 1 else 0

/-- `padMatrix` times `v` equals `padToCube v`. -/
@[simp, scoped grind =]
theorem ccsMatVec_padMatrix {R : Type*} [CommRing R] {s nF : ℕ}
    (v : Fin nF → R) :
    ccsMatVec (padMatrix (R := R) (s := s) (nF := nF)) v = padToCube v := by
  funext x
  change (∑ j : Fin nF, (if (BitString.equivFin s x).val = j.val then (1 : R) else 0) * v j) =
    if h : (BitString.equivFin s x).val < nF then v ⟨(BitString.equivFin s x).val, h⟩ else 0
  by_cases h : (BitString.equivFin s x).val < nF
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨(BitString.equivFin s x).val, h⟩]
    · simp
    · intro j _ hj
      have hne : (BitString.equivFin s x).val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (BitString.equivFin s x).val ≠ j.val := by omega
    simp [hne]

/-- Padding with zeros preserves the `ℓ_∞` bound `SIS.inInfNormBound` whenever `nF ≤ 2 ^ s`. -/
@[simp, scoped grind =]
theorem inInfNormBound_padToCube_iff {q s nF β : ℕ} (hnF : nF ≤ 2 ^ s) (v : Fin nF → ZMod q) :
    SIS.inInfNormBound β (padToCube (s := s) v) ↔ SIS.inInfNormBound β v := by
  constructor
  · intro h i
    have hi := h ((BitString.equivFin s).symm ⟨i.val, lt_of_lt_of_le i.isLt hnF⟩)
    simpa only [padToCube, Equiv.apply_symm_apply, i.isLt, ↓reduceDIte, Fin.eta] using hi
  · intro h x
    simp only [padToCube]
    split_ifs with hx
    · exact h ⟨(BitString.equivFin s x).val, hx⟩
    · simp [ZMod.valMinAbs_zero]

/-- Prefix projection `L_in : R^{nR_in + nR_wit} →ₗ[R] R^{nR_in}`
([NguyenSetty2026], Definition 21 & Definition 22, p. 29). -/
def projInLin (R : Type*) [CommRing R] (nR_in nR_wit : ℕ) :
    (Fin (nR_in + nR_wit) → R) →ₗ[R] (Fin nR_in → R) where
  toFun z i := z (Fin.castAdd nR_wit i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Public instance for the norm-bounded CCS relation `CCS(b, L)` over `ZMod q`
([NguyenSetty2026], Definition 20, p. 29, specialized to base field `L = F = ZMod q`). -/
structure CCSInstance (q : ℕ) (C : Type*) (nR_in d : ℕ) where
  /-- Commitment `c ∈ C` to the packed witness-instance vector `z̄`. -/
  comm : C
  /-- Public input vector `x ∈ F^{nR_in · d}`. -/
  pubIn : Fin (nR_in * d) → ZMod q

/-- Public instance for the norm-bounded CCS evaluation relation `CE(b, L)` over `ZMod q` with
challenge extension `K` ([NguyenSetty2026], Definition 21, p. 29). -/
structure CEInstance (q : ℕ) (C K : Type*) [CommRing K] (s nR_in d t : ℕ) where
  /-- Commitment `c ∈ C` to the packed vector `z̄`. -/
  comm : C
  /-- Public input vector `x ∈ F^{nR_in · d}`. -/
  pubIn : Fin (nR_in * d) → ZMod q
  /-- Multilinear evaluation point `r ∈ K^s`. -/
  point : Fin s → K
  /-- Claimed ring evaluation `y ∈ R_K` of `h = Emb(Trans(Pad)) · z̄`. -/
  evalFlat : Negacyclic K d
  /-- Claimed ring evaluations `y_j ∈ R_K` of `h_j = Emb(Trans(M_j)) · z̄` for `j ∈ Fin t`. -/
  evalMat : Fin t → Negacyclic K d

/-- Helper computing the `Negacyclic (ZMod q) d` vector `h = Emb(Trans(M)) · z̄`. -/
def negacyclicMatEval {q s nR d : ℕ} (M : (Fin s → Bool) → Fin (nR * d) → ZMod q)
    (zbar : Fin nR → Negacyclic (ZMod q) d) (x : Fin s → Bool) : Negacyclic (ZMod q) d :=
  transNegacyclic (M x) ⬝ᵥ zbar

/-- Helper computing the ring multilinear evaluation `h~(r) ∈ Negacyclic K d`. -/
def negacyclicEvalMLE {q s d : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (h : (Fin s → Bool) → Negacyclic (ZMod q) d) (r : Fin s → K) : Negacyclic K d :=
  ringEvalMLEWith (A := K) (Negacyclic.mapPoly (algebraMap (ZMod q) K)) h r

/-- Constant term of `negacyclicEvalMLE (negacyclicMatEval M (packNegacyclic z)) r` equals the
multilinear evaluation of `M · z` at `r` (Theorem 10 specialized to `Negacyclic`). -/
theorem negacyclicCt_evalMLE_matEval {q s nR d : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (hd : 0 < d) (M : (Fin s → Bool) → Fin (nR * d) → ZMod q) (z : Fin (nR * d) → ZMod q)
    (r : Fin s → K) :
    negacyclicCt hd (negacyclicEvalMLE (negacyclicMatEval M (packNegacyclic z)) r) =
      MvPolynomial.eval r
        (multilinearExtension fun x => algebraMap (ZMod q) K (ccsMatVec M z x)) := by
  simp only [negacyclicCt, negacyclicEvalMLE, ringEvalMLEWith, eval_multilinearExtension_eq_sum,
    Negacyclic.coeffs_sum, Finset.sum_apply, algebraMap_mul_negacyclic_coeffs,
    indicatorWeight_eq_eval_indicatorPoly, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hct := negacyclicCt_trans_dot_pack hd (M x) z
  simp only [Negacyclic.coeffs_mapPoly, negacyclicMatEval]
  have hdot : (transNegacyclic (M x) ⬝ᵥ packNegacyclic z).coeffs ⟨0, hd⟩ = ccsMatVec M z x := by
    simpa only [negacyclicCt, ccsMatVec, dotProduct] using hct
  rw [hdot, mul_comm]

/-- Assemble full vector `z = [x, w]` of length `(nR_in + nR_wit) * d` from public input `x` and
witness `w`. -/
def assembleWitness {R : Type*} {nR_in nR_wit d : ℕ}
    (x : Fin (nR_in * d) → R) (w : Fin (nR_wit * d) → R) : Fin ((nR_in + nR_wit) * d) → R :=
  fun p =>
    Fin.append x w (finCongr (Nat.add_mul nR_in nR_wit d) p)

/-- Packing `assembleWitness x w` projects via `projInLin` to `packNegacyclic x`. -/
@[simp, scoped grind =]
theorem projInLin_packNegacyclic_assembleWitness {R : Type*} [CommRing R] {nR_in nR_wit d : ℕ}
    (x : Fin (nR_in * d) → R) (w : Fin (nR_wit * d) → R) :
    projInLin (Negacyclic R d) nR_in nR_wit (packNegacyclic (assembleWitness x w)) =
      packNegacyclic x := by
  funext j
  ext ℓ
  have hval : (finCongr (Nat.add_mul nR_in nR_wit d)
      (finProdFinEquiv (Fin.castAdd nR_wit j, ℓ))).val =
      (finProdFinEquiv (j, ℓ)).val := by
    simp [finProdFinEquiv]
  simp only [projInLin, LinearMap.coe_mk, AddHom.coe_mk, packNegacyclic, Negacyclic.coeffs_ofCoeffs,
    unflattenPolyVec, assembleWitness, Fin.append]
  have hlt : (finCongr (Nat.add_mul nR_in nR_wit d)
      (finProdFinEquiv (Fin.castAdd nR_wit j, ℓ))).val < nR_in * d := by
    rw [hval]; exact (finProdFinEquiv (j, ℓ)).isLt
  simp only [Fin.addCases, dite_eq_left hlt]
  exact congrArg x (Fin.ext hval)

/-- **Norm-bounded CCS relation `CCS(b, L)`** ([NguyenSetty2026], Definition 20, p. 29):
`z = [x, w]` satisfies commitment `c = L(pack(z))`, strict `ℓ_∞` norm bound `‖z‖_∞ < b`,
and CCS satisfiability `S.Sat z`. -/
structure CCSRel {q s nR_in nR_wit d t : ℕ} {C : Type*} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (b : ℕ) (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (u : CCSInstance q C nR_in d) (w : Fin (nR_wit * d) → ZMod q) : Prop where
  /-- Commitment opening: `c = L(pack([x, w]))`. -/
  comm_eq : u.comm = L (packNegacyclic (assembleWitness u.pubIn w))
  /-- Strict infinity-norm bound: every centered coordinate has `|z_i| < b`. -/
  norm_lt : ∀ i, |(assembleWitness u.pubIn w i).valMinAbs| < b
  /-- CCS constraint satisfaction on `{0, 1}^s`. -/
  ccs_sat : S.Sat (assembleWitness u.pubIn w)

/-- **Norm-bounded CCS evaluation relation `CE(b, L)`** ([NguyenSetty2026], Definition 21, p. 29):
a witness `z ∈ F^{(nR_in + nR_wit) · d}` satisfies `c = L(pack(z))`, `pack(x) = L_in(pack(z))`,
`‖z‖_∞ < b`, `y = (Emb(Trans(Pad)) · pack(z))~(r)`, and `y_j = (Emb(Trans(M_j)) · pack(z))~(r)`. -/
structure CERel {q s nR_in nR_wit d t : ℕ} {C K : Type*} [AddCommGroup C] [CommRing K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (b : ℕ) (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (u : CEInstance q C K s nR_in d t) (z : Fin ((nR_in + nR_wit) * d) → ZMod q) : Prop where
  /-- Commitment opening: `c = L(pack(z))`. -/
  comm_eq : u.comm = L (packNegacyclic z)
  /-- Public-input prefix consistency: `pack(x) = L_in(pack(z))`. -/
  pubIn_eq :
    packNegacyclic u.pubIn = projInLin (Negacyclic (ZMod q) d) nR_in nR_wit (packNegacyclic z)
  /-- Strict infinity-norm bound: every centered coordinate has `|z_i| < b`. -/
  norm_lt : ∀ i, |(z i).valMinAbs| < b
  /-- Padded flattened-witness ring evaluation `y = h~(r)`. -/
  evalFlat_eq :
    u.evalFlat = negacyclicEvalMLE (negacyclicMatEval padMatrix (packNegacyclic z)) u.point
  /-- Matrix-vector ring evaluations `y_j = h_j~(r)` for each `j ∈ Fin t`. -/
  evalMat_eq : ∀ j : Fin t,
    u.evalMat j = negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic z)) u.point

/-- Monotonicity of `CERel` in the norm bound `b`. -/
theorem CERel.mono_bound {q s nR_in nR_wit d t : ℕ} {C K : Type*} [AddCommGroup C] [CommRing K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t} {b₁ b₂ : ℕ}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C}
    {u : CEInstance q C K s nR_in d t} {z : Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hb : b₁ ≤ b₂) (h : CERel S b₁ L u z) : CERel S b₂ L u z where
  comm_eq := h.comm_eq
  pubIn_eq := h.pubIn_eq
  norm_lt i := lt_of_lt_of_le (h.norm_lt i) (Nat.cast_le.mpr hb)
  evalFlat_eq := h.evalFlat_eq
  evalMat_eq := h.evalMat_eq

/-- Combine `ℓ` `CEInstance`s sharing a common evaluation point `r` with ring scalars
`ρ : Fin ℓ → Negacyclic (ZMod q) d` ([NguyenSetty2026], Section 7.4, p. 32). -/
def combineCEInstance {q s nR_in d t ℓ : ℕ} {C K : Type*} [AddCommGroup C] [CommRing K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (ρ : Fin ℓ → Negacyclic (ZMod q) d) (r : Fin s → K)
    (us : Fin ℓ → CEInstance q C K s nR_in d t) : CEInstance q C K s nR_in d t where
  comm := ∑ i : Fin ℓ, ρ i • (us i).comm
  pubIn := unpackNegacyclic (∑ i : Fin ℓ, ρ i • packNegacyclic (us i).pubIn)
  point := r
  evalFlat := ∑ i : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (ρ i) * (us i).evalFlat
  evalMat j := ∑ i : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (ρ i) * (us i).evalMat j

/-- Combine `ℓ` witness vectors via `unpack(∑ ρ_i • pack(z_i))`. -/
def combineCEWitness {q nR d ℓ : ℕ} (ρ : Fin ℓ → Negacyclic (ZMod q) d)
    (zs : Fin ℓ → Fin (nR * d) → ZMod q) : Fin (nR * d) → ZMod q :=
  unpackNegacyclic (∑ i : Fin ℓ, ρ i • packNegacyclic (zs i))

/-- Linearity of `negacyclicEvalMLE ∘ negacyclicMatEval` across `combineCEWitness`. -/
theorem negacyclicEvalMLE_matEval_combineCEWitness {q s nR d ℓ : ℕ} {K : Type*} [CommRing K]
    [Algebra (ZMod q) K] (M : (Fin s → Bool) → Fin (nR * d) → ZMod q)
    (ρ : Fin ℓ → Negacyclic (ZMod q) d) (zs : Fin ℓ → Fin (nR * d) → ZMod q) (r : Fin s → K) :
    negacyclicEvalMLE (negacyclicMatEval M (packNegacyclic (combineCEWitness ρ zs))) r =
      ∑ i : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (ρ i) *
        negacyclicEvalMLE (negacyclicMatEval M (packNegacyclic (zs i))) r := by
  have hlin : negacyclicMatEval M (packNegacyclic (combineCEWitness ρ zs)) =
      fun x => ∑ i : Fin ℓ, ρ i * negacyclicMatEval M (packNegacyclic (zs i)) x := by
    funext x
    simp only [negacyclicMatEval, combineCEWitness, packNegacyclic_unpackNegacyclic, dotProduct,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, negacyclicEvalMLE, ringEvalMLEWith_linearCombo (A := K)]
  rfl

/-- **Linear combination preservation for `CERel` (Theorem 11 / Lemma 11 algebraic core)**
([NguyenSetty2026], Theorem 11, p. 26 & Lemma 11, p. 48):
combining `ℓ` valid `CERel` claims sharing evaluation point `r` with ring challenges `ρ_i` yields
a valid `CERel` claim for `combineCEWitness ρ zs` whenever the combined witness satisfies the
target norm bound `B`. -/
theorem ceRel_linearCombo {q s nR_in nR_wit d t ℓ : ℕ} {C K : Type*} [AddCommGroup C] [CommRing K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t} {b B : ℕ}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C}
    (ρ : Fin ℓ → Negacyclic (ZMod q) d) (r : Fin s → K)
    (us : Fin ℓ → CEInstance q C K s nR_in d t)
    (zs : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (hpt : ∀ i, (us i).point = r)
    (hsat : ∀ i, CERel S b L (us i) (zs i))
    (hnorm : ∀ p, |(combineCEWitness ρ zs p).valMinAbs| < B) :
    CERel S B L (combineCEInstance ρ r us) (combineCEWitness ρ zs) where
  comm_eq := by
    simp only [combineCEInstance, combineCEWitness, packNegacyclic_unpackNegacyclic, map_sum,
      map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (ρ i • ·) (hsat i).comm_eq
  pubIn_eq := by
    simp only [combineCEInstance, combineCEWitness, packNegacyclic_unpackNegacyclic, map_sum,
      map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (ρ i • ·) (hsat i).pubIn_eq
  norm_lt := hnorm
  evalFlat_eq := by
    simp only [combineCEInstance, negacyclicEvalMLE_matEval_combineCEWitness]
    exact Finset.sum_congr rfl fun i _ => by rw [(hsat i).evalFlat_eq, hpt i]
  evalMat_eq j := by
    simp only [combineCEInstance, negacyclicEvalMLE_matEval_combineCEWitness]
    exact Finset.sum_congr rfl fun i _ => by rw [(hsat i).evalMat_eq j, hpt i]

end NormBoundedRelations

/-! ### Section 5: Concrete Small-Field Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- `CCSStructure.ofR1CS` preserves satisfiability on a concrete `ZMod 7` R1CS witness. -/
private example :
    let toyR1CS : Spartan.SpartanR1CS (ZMod 7) 1 :=
      { A := fun x y =>
          if x 0 = false ∧ y 0 = false then 1 else if x 0 = true ∧ y 0 = true then 1 else 0
        B := fun x y =>
          if x 0 = false ∧ y 0 = true then 1 else if x 0 = true ∧ y 0 = false then 1 else 0
        C := fun _ y => if y 0 = true then 1 else 0 }
    let toyZ : (Fin 1 → Bool) → ZMod 7 := fun b => if b 0 then 2 else 1
    (CCSStructure.ofR1CS toyR1CS).Sat (toyZ ∘ (BitString.equivFin 1).symm) := by
  intro toyR1CS toyZ
  refine (CCSStructure.sat_ofR1CS_iff toyR1CS toyZ).mpr fun x => ?_
  have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
  rw [hx]
  cases x 0 <;> decide

/-- Concrete Plonkish CCS over `ZMod 7` (`z₀² = z₁`) separates satisfying and unsatisfying
witnesses, and witnesses both positive and negative `CCSRel` instances with a non-trivial linear
commitment `L(z̄) = z̄₀ + 2 • z̄₁`. -/
private example :
    let toyCCS : CCSStructure (ZMod 7) 1 ((1 + 1) * 2) 2 :=
      { M := fun j _ i =>
          match j with
          | ⟨0, _⟩ => if i.val = 0 then 1 else 0
          | ⟨1, _⟩ => if i.val = 2 then 1 else 0
        f := MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 1 }
    let L : (Fin (1 + 1) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2] Negacyclic (ZMod 7) 2 :=
      { toFun := fun v => v 0 + (2 : Negacyclic (ZMod 7) 2) * v 1
        map_add' := fun a b => by simp [mul_add]; ring
        map_smul' := fun r a => by simp [mul_add, mul_left_comm] }
    let pubIn : Fin (1 * 2) → ZMod 7 := ![2, 0]
    let witGood : Fin (1 * 2) → ZMod 7 := ![4, 0]
    let witBadSat : Fin (1 * 2) → ZMod 7 := ![3, 0]
    let u : CCSInstance 7 (Negacyclic (ZMod 7) 2) 1 2 :=
      { comm := L (packNegacyclic (assembleWitness pubIn witGood)), pubIn := pubIn }
    CCSRel toyCCS 4 L u witGood ∧ ¬ CCSRel toyCCS 4 L u witBadSat ∧
      ¬ CCSRel toyCCS 3 L u witGood := by
  intro toyCCS L pubIn witGood witBadSat u
  refine ⟨⟨rfl, fun i => by fin_cases i <;> decide, fun _ => by
      simp only [toyCCS, ccsMatVec, map_sub, map_mul, MvPolynomial.eval_X]
      decide⟩,
    fun h => ?_, fun h => ?_⟩
  · have hsat := h.ccs_sat (fun _ => false)
    simp only [toyCCS, ccsMatVec, map_sub, map_mul, MvPolynomial.eval_X] at hsat
    revert hsat; decide
  · have hnorm := h.norm_lt ⟨2, by omega⟩
    revert hnorm; decide

/-- Lemma 5 on the trinomial cyclotomic `Φ₃(X) = X^2 + X + 1` over `ZMod 7`. -/
private example :
    ∃ (hΦ : (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 7)[X]).Monic)
      (hd : 0 < (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 7)[X]).natDegree),
      IsUnit (constTermMatrix hΦ hd).det := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let Φ : (ZMod 7)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hsplit : Φ = Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
  have hdeg1 : (Polynomial.X + (1 : (ZMod 7)[X])).degree < 2 :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (by rw [Polynomial.degree_X]; decide) (by rw [Polynomial.degree_one]; decide))
  have hΦ : Φ.Monic := by
    rw [hsplit]
    exact Polynomial.monic_X_pow_add hdeg1
  have hd : 0 < Φ.natDegree := by
    have hlt : (Polynomial.X + (1 : (ZMod 7)[X])).natDegree <
        ((Polynomial.X : (ZMod 7)[X]) ^ 2).natDegree := by
      have h1 : (Polynomial.X + (1 : (ZMod 7)[X])).natDegree ≤ 1 := by
        simp
      rw [Polynomial.natDegree_X_pow]
      omega
    rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    omega
  refine ⟨hΦ, hd, isUnit_det_constTermMatrix hΦ hd ?_⟩
  have h0 : Φ.coeff 0 = 1 := by simp [Φ]
  rw [h0]
  exact isUnit_one

end ConcreteWitnesses

end Cslib.Crypto.Protocols.Neo
