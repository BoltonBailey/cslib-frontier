/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Neo.PiCCS
public import CslibFrontier.Crypto.Protocols.ZK.Folding

import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# SuperNeo Folding Scheme, End-to-End Composition, and Constant-Norm Accumulation

Formalizes the composed SuperNeo interactive reduction `Π_SuperNeo = Π_DEC ∘ Π_RLC ∘ Π_CCS` as
formalization steps toward Nguyen & Setty (CRYPTO 2026), *Neo and SuperNeo: Post-Quantum Folding
with Pay-per-Bit Costs over Small Fields* ([NguyenSetty2026], IACR ePrint 2026/242, Sections 2.2,
2.4, 7.2–7.5, and 8), together with canonical `Cslib.Crypto.Protocols.ZK.FoldingScheme`
instantiations for both unconstrained-norm SuperNeo evaluation folding and base-field Neo SIMD
folding and constant-norm `N`-step accumulator folding. Throughout this file, Section 7's general
`η`-th cyclotomic ring `R_B = B[X]/(Φ(X))` and four-field tower `F ⊆ L = F_{q^τ} ⊆ A` are
specialized to the negacyclic ring `Φ(X) = X^d + 1` (`Negacyclic (ZMod q) d`, matching Section 8.1
rather than the trinomial cyclotomic rings of Sections 8.2–8.3) and `τ = 1` (`L = F = ZMod q`,
`A = K`).

## Scope

1. **Composed SuperNeo interactive reduction & explicit-extractor bounds (steps toward Section 2.4
   Lemma 1 & Theorem 3, p. 17; global reduction parameters Section 7.2 Definition 22, p. 29)**:
   - `superNeoInteractiveReduction` composes `piCCSReduction`, `piRLCReduction`, and
     `piDECReduction` directly on `Cslib.Interactive.Reduction` and proves perfect completeness
     (`superNeoInteractiveReduction_complete`, `0` error, for every `1 ≤ b`).
   - `piRLC_comp_piCCS_extract_bound` (step toward Section 2.4 Lemma 1, p. 17) composes
     `piCCS_strongExtract_bound`, `piRLC_extract_bound`, and `piRLC_uniqueness_le_collisionFinder`
     via `strong_weak_composition_fin`, yielding an explicit extractor `piRLCCompPiCCSExtractor`
     and an explicit `(N + 1)`-query Module-SIS collision finder `piRLCCompPiCCSCollisionFinder`
     (using computable `piRLCCollisionVec`, no `Classical.choose`, and no vacuous
     unbounded-adversary hypothesis) at norm `4 * T * (2 * B - 1) ≤ 8 * T * B`.
   - `superNeo_verifier_extract_bound` (step toward Section 2.4 Theorem 3, p. 17) bridges an
     arbitrary interactive prover `P` directly against
     `superNeoInteractiveReduction.verifier.execute` (the exact same verifier proved complete by
     `superNeoInteractiveReduction_complete`), yielding an explicit extractor `superNeoExtractor`
     and explicit `(N + 1)`-query collision finder `superNeoCollisionFinder` with error
     `piCCSError + (K + k) / |C_set| + 1 / N + Pr[superNeoCollisionFinder outputs ModuleSIS sol]`,
     where the `+ 1 / N` tail comes from the finite-`N` truncation (`retryUniquenessTree N`) of
     Appendix B.2's unbounded-until-success EPT loop `S_uniq` (pp. 46–48).
     Note that `piRLCWitExtractor` uses noncomputable `PMF.filter` via `coordWiseExtractor`;
     upgrading to an expected-PPT extractor against `Cslib.Crypto.ModuleSIS` and registering cited
     results remain open on `#18398`.
2. **Canonical `Cslib.Crypto.Protocols.ZK.FoldingScheme` instantiations**:
   - `superNeoEvalFoldingScheme`: two-to-one public-coin RLC folding over `StrongSamplingSet`
     challenges for `CERel S (q / 2 + 1) L` (using the trivial unconstrained norm bound `q / 2 + 1`
     rather than norm-bounded folding), proving unconditional `FoldingComplete`,
     `FoldingKSpecialSoundness 2`, and `FoldingSoundness (1 / |C_set|)` in `ℝ≥0`.
   - `neoSIMDFoldingScheme`: two-to-one Neo SIMD folding over `Negacyclic (ZMod q) d` specialized
     to base-field evaluation points `r : Fin s → ZMod q` without a norm bound (whereas Section 2.2,
     p. 14 evaluates over extension-field points `r ∈ K^{log m}` with small witness norm; bridging
     `neoEmbed` via `neoEmbed_evalMLE_coeff`), proving unconditional `FoldingComplete`,
     `FoldingKSpecialSoundness 2`, and `FoldingSoundness (1 / |C_set|)` in `ℝ≥0`.
3. **Constant-norm `N`-step SuperNeo accumulator folding**:
   - `SuperNeoAccum`, `SuperNeoAccumStep`, `superNeoAccumStep`, `superNeoAccumFold`,
     `superNeoAccumVerifierFold`, `superNeoAccumVerifierAccepts`, `superNeoAccumResidualsZero`:
     models iterated `Π_DEC ∘ Π_RLC ∘ Π_CCS` accumulation across an arbitrary list of `N` folding
     steps, proving that all `k_dec` accumulated `CE` instances preserve strict constant norm `< b`
     together with step-by-step `Π_DEC` verifier acceptance (`piDECAccepts`) and `Π_CCS`
     symbolic-residual vanishing (`piCCSSymbolicResidual = 0`) (`superNeoAccumStep_invariant`,
     `superNeoAccumFold_invariant`, for `1 ≤ b`) and exact honest verifier transcript replay
     (`superNeoAccumFold_verifierReplay`).
4. **Concrete small-field witnesses**:
   - Inline `private example`s over `ZMod 7`, `d = 2`, `nR_in = 1`, `nR_wit = 1` with nonzero
     constraint matrix and nonzero Ajtai commitment `A = [1, 1]` directly witnessing
     `piCCSSymbolicResidual_eq_zero_iff` (positive and both negative modes),
     `superNeoInteractiveReduction_complete`, `superNeo_verifier_extract_bound`,
     `superNeoEvalFoldingScheme`, `neoSIMDFoldingScheme`, `superNeoAccumFold_invariant`,
     `superNeoAccumVerifierAccepts`, `superNeoAccumResidualsZero`, and
     `superNeoAccumFold_verifierReplay`.

## References

* [W. Nguyen and S. Setty, *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over
  Small Fields*][NguyenSetty2026], IACR ePrint 2026/242 (CRYPTO 2026), Sections 2.2, 2.4, 7.2–7.5,
  and 8.
-/

public section

namespace Cslib.Crypto.Protocols.Neo

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.ZK Cslib.Interactive
open Cslib.Interactive.Spec Cslib.Probability
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Section 1: Full SuperNeo Reduction `Π_SuperNeo` (Steps toward Lemma 1 & Theorem 3) -/

section SuperNeoComposition

/-- Protocol specification of the full composed SuperNeo reduction `Π_SuperNeo = Π_DEC ∘ Π_RLC ∘
Π_CCS` ([NguyenSetty2026], Section 2.4, p. 17; global reduction parameters in Section 7.2
Definition 22, p. 29). -/
abbrev superNeoSpec (q : ℕ) (C K : Type) [CommRing K] (s d t K_inst k_inst k_dec : ℕ)
    (C_set : Finset (Negacyclic (ZMod q) d)) : Spec :=
  piCCSSpec K s d t K_inst k_inst ++
    (piRLCSpec q d C_set (K_inst + k_inst) ++ piDECSpec C K d t k_dec)

/-- **Full SuperNeo interactive reduction `Π_SuperNeo = Π_DEC ∘ Π_RLC ∘ Π_CCS`**
([NguyenSetty2026], Section 2.4, p. 17; global reduction parameters in Section 7.2 Definition 22,
p. 29) on `Cslib.Interactive.Reduction`, reducing `CCS(b, L)^K × CE(b, L)^k` to `CE(b, L)^{k_dec}`
(specialized to `Φ(X) = X^d + 1` and `τ = 1`). -/
@[expose] noncomputable def superNeoInteractiveReduction
    {q s nR_in nR_wit d t K_inst k_inst k_dec : ℕ}
    {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (C_set : Finset (Negacyclic (ZMod q) d)) [Nonempty {x // x ∈ C_set}] :
    Reduction OracleSpec.empty OracleSpec.empty
      (superNeoSpec q C K s d t K_inst k_inst k_dec C_set)
      (PiCCSInput q C K s nR_in d t K_inst k_inst)
      (PiCCSWit q nR_in nR_wit d K_inst k_inst)
      (Fin k_dec → CEInstance q C K s nR_in d t)
      (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q) :=
  (piCCSReduction (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst) S b hd).append
    ((piRLCReduction (C := C) (K := K) (s := s) (nR_in := nR_in) (nR_wit := nR_wit) (t := t)
        (ℓ := K_inst + k_inst) C_set).append
      (piDECReduction (K := K) (k_dec := k_dec) S b L))

/-- **Perfect completeness of `Π_SuperNeo`** (step toward [NguyenSetty2026], Section 2.4 Theorem 3,
p. 17; global parameters Section 7.2 Definition 22, p. 29): for any modulus `q`, finite field `K`,
base `b ≥ 1`, `d > 0`, and `StrongSamplingSet q d C_set T` satisfying
`(K + k) * T * (b - 1) < b ^ k_dec`, `superNeoInteractiveReduction` is perfectly complete (`0`
error) from `CCS(b, L)^K × CE(b, L)^k` to `CE(b, L)^{k_dec}`. -/
theorem superNeoInteractiveReduction_complete
    {q s nR_in nR_wit d t K_inst k_inst k_dec T b : ℕ}
    {C K : Type} [AddCommGroup C] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (hb : 1 ≤ b) (hd : 0 < d)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (hB : (K_inst + k_inst) * T * (b - 1) < b ^ k_dec) :
    (superNeoInteractiveReduction (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst)
        (k_dec := k_dec) S b hd L C_set).Complete World.plain
      (piCCSInputRel (K := K) S b L)
      (fun us zs => ∀ i : Fin k_dec, CERel S b L (us i) (zs i)) 0 := by
  have h1 := piCCS_complete (C := C) (K := K) (K_inst := K_inst) (k_inst := k_inst)
    S (by omega : 0 < b) hd L
  have h2 := piRLC_complete (C := C) (K := K) (S := S) (L := L)
    (ℓ := K_inst + k_inst) (b := b) (B := b ^ k_dec) hC hB
  have h3 := piDEC_complete (C := C) (K := K) (S := S) (L := L) (k_dec := k_dec) hb
  have hcomp := h1.append (h2.append h3)
  simpa only [add_zero, superNeoInteractiveReduction] using hcomp

/-- Explicit extractor for `Π_RLC ∘ Π_CCS` composing `piCCSExtractor` with `piRLCWitExtractor`. -/
@[expose] noncomputable def piRLCCompPiCCSExtractor
    {In St₂ : Type} {q s κ nR_in nR_wit d t K_inst k_inst T b B : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      St₂ → (Fin (K_inst + k_inst) → {x // x ∈ C_set}) →
      PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    In → PMF (Option (PiCCSWit q nR_in nR_wit d K_inst k_inst)) :=
  piCCSExtractor (B' := q / 2 + 1) S (ajtaiCommitLin A)
    (extractOracle (piCCSStageRun S b hd u P₁)
      (fun x u₂ st => piRLCWitExtractor (B := B) S A hC u₂ (P₂_wit x u₂ st)))

/-- Explicit `(N + 1)`-query Module-SIS collision finder for `Π_RLC ∘ Π_CCS`. -/
@[expose] noncomputable def piRLCCompPiCCSCollisionFinder
    {In St₂ : Type} {q s κ nR_in nR_wit d t K_inst k_inst T b B : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T) (inDist : PMF In)
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      St₂ → (Fin (K_inst + k_inst) → {x // x ∈ C_set}) →
      PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) (N : ℕ) :
    PMF (Fin (nR_in + nR_wit) → Fin d → ℤ) :=
  piRLCCollisionFinder (B := B) S A hC inDist (piCCSStageRun S b hd u P₁) P₂_wit
    (piCCSRetryAdv (B' := q / 2 + 1) S b (ajtaiCommitLin A) u N)

/-- **Explicit-extractor and collision-finder bound for `Π_RLC ∘ Π_CCS`** (step toward
[NguyenSetty2026], Section 2.4 Lemma 1, p. 17): composes `piCCS_strongExtract_bound`,
`piRLC_extract_bound`, and `piRLC_uniqueness_le_collisionFinder` via `strong_weak_composition_fin`
for any fixed matrix `A` and finite retry budget `N ≥ 1` (with `+ 1 / N` tail from the finite-`N`
truncation of Appendix B.2's unbounded EPT uniqueness loop). -/
theorem piRLC_comp_piCCS_extract_bound
    {In St₂ : Type} {q s κ nR_in nR_wit d t K_inst k_inst T B : ℕ} [Fact (Nat.Prime q)]
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (b : ℕ) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (inDist : PMF In)
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (hpt : ∀ x ∈ inDist.support, ∀ i : Fin k_inst, ((u x).ceInsts i).point = (u x).cePoint)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      St₂ → (Fin (K_inst + k_inst) → {x // x ∈ C_set}) →
      PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)))
    {N : ℕ} (hN : 1 ≤ N) :
    validProb inDist
        (seqRun (piCCSStageRun S b hd u P₁) (fun x u₂ st => piRLCStageRun u₂ (P₂_wit x u₂ st)))
        (fun _ u₃ w₃ => CERel S B (ajtaiCommitLin A) u₃ w₃) ≤
      extractProb inDist (piRLCCompPiCCSExtractor (b := b) (B := B) S hd A hC u P₁ P₂_wit)
        (fun x w => piCCSInputRel S b (ajtaiCommitLin A) (u x) w) +
        piCCSError K S d K_inst k_inst b +
        ((K_inst + k_inst : ℕ) : ℝ≥0∞) / (C_set.card : ℝ≥0∞) +
        (N : ℝ≥0∞)⁻¹ +
        (piRLCCompPiCCSCollisionFinder (b := b) (B := B) S hd A hC inDist u P₁
            P₂_wit N).toOuterMeasure
          {v | ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (4 * T * (2 * B - 1)) v} := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  have hpt₂ : ∀ x ∈ inDist.support, ∀ u₂ st₂,
      (some u₂, st₂) ∈ (piCCSStageRun S b hd u P₁ x).support →
      ∀ i, (u₂.insts i).point = u₂.point := fun _ _ _ _ hm =>
    (piCCSStageRun_mem_support_props S b hd u P₁ hm).2.2
  have hcomm : ∀ x ∈ inDist.support, ∀ u₁ st₁ u₂ st₂,
      (some u₁, st₁) ∈ (piCCSStageRun S b hd u P₁ x).support →
      (some u₂, st₂) ∈ (piCCSStageRun S b hd u P₁ x).support →
      piRLCCommProj u₁ = piRLCCommProj u₂ := fun _ _ _ _ _ _ h1 h2 =>
    (piCCSStageRun_mem_support_props S b hd u P₁ h1).1.trans
      (piCCSStageRun_mem_support_props S b hd u P₁ h2).1.symm
  exact strong_weak_composition_fin inDist _ _ _
    (piCCSStageRun S b hd u P₁) (fun x u₂ st => piRLCStageRun u₂ (P₂_wit x u₂ st))
    (fun x u₂ st => piRLCWitExtractor (B := B) S A hC u₂ (P₂_wit x u₂ st))
    (piRLCCompPiCCSExtractor (b := b) (B := B) S hd A hC u P₁ P₂_wit)
    (piCCSRetryAdv (B' := q / 2 + 1) S b (ajtaiCommitLin A) u N)
    _ _ _ _
    (piRLC_extract_bound (B := B) S A hC inDist (piCCSStageRun S b hd u P₁) hpt₂ P₂_wit)
    (piCCS_strongExtract_bound (B' := q / 2 + 1) S hnF hd (ajtaiCommitLin A) inDist u hpt P₁
      (extractOracle (piCCSStageRun S b hd u P₁)
        (fun x u₂ st => piRLCWitExtractor (B := B) S A hC u₂ (P₂_wit x u₂ st)))
      (fun x _ => extractOracle_map_fst _ _ x) hN)
    (piRLC_uniqueness_le_collisionFinder (B := B) S A hC inDist (piCCSStageRun S b hd u P₁)
      hcomm P₂_wit (piCCSRetryAdv (B' := q / 2 + 1) S b (ajtaiCommitLin A) u N))

/-! #### Bridging `superNeoInteractiveReduction.verifier` to `Π_DEC ∘ Π_RLC ∘ Π_CCS` Extraction -/

private noncomputable def superNeoStage12Run
    {In St₂ St₃ : Type} {q s κ nR_in nR_wit d t K_inst k_inst : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (P₁ : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst) St₂))
    (P₂_st : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      St₂ → (Fin (K_inst + k_inst) → {x // x ∈ C_set}) → PMF St₃) :
    In → PMF (Option (CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t) × Option St₃) :=
  fun x =>
    (piCCSStageRun S b hd u P₁ x).bind fun o₁ =>
      match o₁.1 with
      | none => PMF.pure (none, none)
      | some u₂ =>
        (PMF.uniformOfFintype (Fin (K_inst + k_inst) → {x // x ∈ C_set})).bind fun ρ =>
          (P₂_st x u₂ o₁.2 ρ).map fun st₃ =>
            (some (combineCEInstance (fun i => (ρ i).val) u₂.point u₂.insts), some st₃)

open Classical in
private noncomputable def piDECStageRun
    {q s nR_in nR_wit d t k_dec : ℕ} {C K : Type} [AddCommGroup C] [CommRing K]
    [Module (Negacyclic (ZMod q) d) C] (b : ℕ)
    (u₃ : CEInstance q C K s nR_in d t)
    (P₃ : PMF (PiDECMsg C K d t k_dec ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    PMF (Option (Fin k_dec → CEInstance q C K s nR_in d t) ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  P₃.map fun p =>
    if piDECAccepts (q := q) (d := d) b u₃ p.1 then (some (piDECOutputInsts b u₃ p.1), p.2)
    else (none, none)

open Classical in
private noncomputable def piDECStageExtractor
    {q s nR_in nR_wit d t k_dec : ℕ} {C K : Type} [AddCommGroup C] [CommRing K]
    [Module (Negacyclic (ZMod q) d) C] (b : ℕ)
    (u₃ : CEInstance q C K s nR_in d t)
    (P₃ : PMF (PiDECMsg C K d t k_dec ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  P₃.map fun p =>
    match p.2 with
    | some zs =>
      if piDECAccepts (q := q) (d := d) b u₃ p.1 then
        some (piDECExtract (q := q) (nR := nR_in + nR_wit) (d := d)
          (C := C) (K := K) (s := s) (nR_in := nR_in) (t := t) b u₃ (p.1, ()) zs)
      else none
    | none => none

private theorem piDECStageRun_extract_le
    {q s nR_in nR_wit d t k_dec b : ℕ} (hb : 1 ≤ b)
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C}
    (u₃ : CEInstance q C K s nR_in d t)
    (P₃ : PMF (PiDECMsg C K d t k_dec ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    (piDECStageRun (nR_wit := nR_wit) b u₃ P₃).toOuterMeasure
        {o | ∃ us zs, o = (some us, some zs) ∧ ∀ i, CERel S b L (us i) (zs i)} ≤
      ((piDECStageExtractor (nR_wit := nR_wit) b u₃ P₃).map fun ow => (some u₃, ow)).toOuterMeasure
        {o | ∃ u w, o = (some u, some w) ∧ CERel S (b ^ k_dec) L u w} := by
  classical
  rcases piDEC_rbrKnowledgeSound (C := C) (K := K) (S := S) (L := L) (k_dec := k_dec) hb with
    ⟨St, hInit, hStep⟩
  simp only [piDECStageRun, piDECStageExtractor, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  refine MeasureTheory.measure_mono ?_
  rintro ⟨msg, ozs⟩ ⟨us, zs, hEq, hzs⟩
  dsimp only at hEq
  by_cases hacc : piDECAccepts (q := q) (d := d) b u₃ msg
  · rw [ite_eq_left hacc] at hEq
    simp only [Prod.mk.injEq, Option.some.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    refine ⟨u₃, piDECExtract (q := q) (nR := nR_in + nR_wit) (d := d)
      (C := C) (K := K) (s := s) (nR_in := nR_in) (t := t) b u₃ (msg, ()) zs,
      by simp [hacc], ?_⟩
    by_contra hnot
    exact (hStep u₃).2 msg ((hStep u₃).1 (hInit u₃) msg)
      ⟨piDECOutputInsts b u₃ msg, zs,
        by change (if piDECAccepts (q := q) (d := d) b u₃ msg then some (piDECOutputInsts b u₃ msg)
            else none) = some (piDECOutputInsts b u₃ msg); exact ite_eq_left hacc,
        hzs, hnot⟩
  · rw [ite_eq_right hacc] at hEq; simp at hEq

/-- Stage-1 `Π_CCS` prover strategy extracted from a full `superNeoSpec` prover `P`. -/
@[expose] noncomputable def superNeoStage1Prover
    {In : Type} {q s κ nR_in nR_wit d t K_inst k_inst k_dec : ℕ}
    {K : Type} [CommRing K] {C_set : Finset (Negacyclic (ZMod q) d)}
    (P : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (superNeoSpec q (Fin κ → Negacyclic (ZMod q) d) K s d t K_inst k_inst k_dec C_set)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (piCCSSpec K s d t K_inst k_inst)
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          (piRLCSpec q d C_set (K_inst + k_inst) ++
            piDECSpec (Fin κ → Negacyclic (ZMod q) d) K d t k_dec)
          (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :=
  fun x => (ProverStrategy.split (piCCSSpec K s d t K_inst k_inst)
    (piRLCSpec q d C_set (K_inst + k_inst) ++
      piDECSpec (Fin κ → Negacyclic (ZMod q) d) K d t k_dec) ·) <$> P x

private noncomputable def superNeoPiDECEval
    {q κ nR_in nR_wit d t k_dec : ℕ} {K : Type} [CommRing K]
    (st₃ : ProverStrategy (ProbOracleComp OracleSpec.empty)
      (piDECSpec (Fin κ → Negacyclic (ZMod q) d) K d t k_dec)
      (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)) :
    PMF (PiDECMsg (Fin κ → Negacyclic (ZMod q) d) K d t k_dec ×
      Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  (plainLaw (st₃ : ProbOracleComp OracleSpec.empty
    (PiDECMsg (Fin κ → Negacyclic (ZMod q) d) K d t k_dec ×
      (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)))).map fun p => (p.1, some p.2)

private noncomputable def superNeoSplitP2St
    {In : Type} {q s κ nR_in nR_wit d t K_inst k_inst k_dec : ℕ}
    {K : Type} [CommRing K] {C_set : Finset (Negacyclic (ZMod q) d)} :
    In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      ProverStrategy (ProbOracleComp OracleSpec.empty)
        (piRLCSpec q d C_set (K_inst + k_inst) ++
          piDECSpec (Fin κ → Negacyclic (ZMod q) d) K d t k_dec)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q) →
      (Fin (K_inst + k_inst) → {x // x ∈ C_set}) →
      PMF (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (piDECSpec (Fin κ → Negacyclic (ZMod q) d) K d t k_dec)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  fun _ _ st₂ ρ => plainLaw (st₂ ρ)

open Classical in
/-- Stage-2/3 witness-extraction oracle induced by a `superNeoSpec` prover's `Π_RLC ++ Π_DEC`
continuation: runs `Π_DEC` and applies `piDECExtract` whenever `piDECAccepts` holds. -/
@[expose] noncomputable def superNeoStage2Wit
    {In : Type} {q s κ nR_in nR_wit d t K_inst k_inst k_dec : ℕ}
    {K : Type} [CommRing K] [Algebra (ZMod q) K] {C_set : Finset (Negacyclic (ZMod q) d)}
    (b : ℕ) :
    In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t (K_inst + k_inst) →
      ProverStrategy (ProbOracleComp OracleSpec.empty)
        (piRLCSpec q d C_set (K_inst + k_inst) ++
          piDECSpec (Fin κ → Negacyclic (ZMod q) d) K d t k_dec)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q) →
      (Fin (K_inst + k_inst) → {x // x ∈ C_set}) →
      PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  fun _ u₂ st₂ ρ =>
    (plainLaw (st₂ ρ)).bind fun st₃ =>
      (plainLaw (st₃ : ProbOracleComp OracleSpec.empty
        (PiDECMsg (Fin κ → Negacyclic (ZMod q) d) K d t k_dec ×
          (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)))).map fun p =>
        let u₃ := combineCEInstance (fun i => (ρ i).val) u₂.point u₂.insts
        if piDECAccepts (q := q) (d := d) b u₃ p.1 then
          some (piDECExtract (q := q) (nR := nR_in + nR_wit) (d := d)
            (C := Fin κ → Negacyclic (ZMod q) d) (K := K) (s := s) (nR_in := nR_in) (t := t)
            b u₃ (p.1, ()) p.2)
        else none

private noncomputable def superNeoSplitP3
    {In : Type} {q s κ nR_in nR_wit d t k_dec : ℕ} {K : Type} [CommRing K] (b : ℕ) :
    In → CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t →
      Option (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (piDECSpec (Fin κ → Negacyclic (ZMod q) d) K d t k_dec)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)) →
      PMF (Option (Fin k_dec → CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t) ×
        Option (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  fun _ u₃ ost₃ => match ost₃ with
    | none => PMF.pure (none, none)
    | some st₃ => piDECStageRun (nR_wit := nR_wit) b u₃ (superNeoPiDECEval st₃)

private noncomputable def superNeoSplitE3
    {In : Type} {q s κ nR_in nR_wit d t k_dec : ℕ} {K : Type} [CommRing K] (b : ℕ) :
    In → CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t →
      Option (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (piDECSpec (Fin κ → Negacyclic (ZMod q) d) K d t k_dec)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)) →
      PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  fun _ u₃ ost₃ => match ost₃ with
    | none => PMF.pure none
    | some st₃ => piDECStageExtractor (nR_wit := nR_wit) b u₃ (superNeoPiDECEval st₃)

/-- **Explicit witness extractor for `superNeoInteractiveReduction.verifier`** given any interactive
prover `P` on `superNeoSpec` (step toward [NguyenSetty2026], Section 2.4 Theorem 3, p. 17). -/
@[expose] noncomputable def superNeoExtractor
    {In : Type} {q s κ nR_in nR_wit d t K_inst k_inst k_dec T : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (P : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (superNeoSpec q (Fin κ → Negacyclic (ZMod q) d) K s d t K_inst k_inst k_dec C_set)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    In → PMF (Option (PiCCSWit q nR_in nR_wit d K_inst k_inst)) :=
  piRLCCompPiCCSExtractor (b := b) (B := b ^ k_dec) S hd A hC u
    (superNeoStage1Prover P) (superNeoStage2Wit (In := In) b)

/-- **Explicit `(N + 1)`-query Module-SIS collision finder for `superNeoInteractiveReduction`**
given any interactive prover `P` on `superNeoSpec` and retry budget `N`. -/
@[expose] noncomputable def superNeoCollisionFinder
    {In : Type} {q s κ nR_in nR_wit d t K_inst k_inst k_dec T : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T) (inDist : PMF In)
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (P : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (superNeoSpec q (Fin κ → Negacyclic (ZMod q) d) K s d t K_inst k_inst k_dec C_set)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) (N : ℕ) :
    PMF (Fin (nR_in + nR_wit) → Fin d → ℤ) :=
  piRLCCompPiCCSCollisionFinder (b := b) (B := b ^ k_dec) S hd A hC inDist u
    (superNeoStage1Prover P) (superNeoStage2Wit (In := In) b) N

private theorem superNeoVerifier_execute_prob_eq_seqRun
    {In : Type} {q s κ nR_in nR_wit d t K_inst k_inst k_dec : ℕ}
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (P : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (superNeoSpec q (Fin κ → Negacyclic (ZMod q) d) K s d t K_inst k_inst k_dec C_set)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q))) (x : In) :
    (World.plain.eval ((superNeoInteractiveReduction (C := Fin κ → Negacyclic (ZMod q) d) (K := K)
        (K_inst := K_inst) (k_inst := k_inst) (k_dec := k_dec) S b hd (ajtaiCommitLin A)
        C_set).verifier.execute (u x) (P x))).toOuterMeasure
        {e | ∃ us, e.output = some us ∧ ∀ i, CERel S b (ajtaiCommitLin A) (us i) (e.result i)} =
      (seqRun (superNeoStage12Run S b hd (C_set := C_set) u (superNeoStage1Prover P)
          superNeoSplitP2St)
        (superNeoSplitP3 (nR_wit := nR_wit) b) x).toOuterMeasure
        {o | ∃ us zs, o = (some us, some zs) ∧
          ∀ i, CERel S b (ajtaiCommitLin A) (us i) (zs i)} := by
  classical
  let V₁ := piCCSVerifier (C := Fin κ → Negacyclic (ZMod q) d) (K := K)
    (K_inst := K_inst) (k_inst := k_inst) S b hd
  let V₂ := (piRLCReduction (C := Fin κ → Negacyclic (ZMod q) d) (K := K) (s := s)
    (nR_in := nR_in) (nR_wit := nR_wit) (t := t) (ℓ := K_inst + k_inst) C_set).verifier
  let V₃ := (piDECReduction (C := Fin κ → Negacyclic (ZMod q) d) (K := K)
    (k_dec := k_dec) S b (ajtaiCommitLin A)).verifier
  have hV : (superNeoInteractiveReduction (C := Fin κ → Negacyclic (ZMod q) d) (K := K)
      (K_inst := K_inst) (k_inst := k_inst) (k_dec := k_dec) S b hd (ajtaiCommitLin A)
      C_set).verifier = V₁.append (V₂.append V₃) := by
    simp only [superNeoInteractiveReduction, Reduction.append, piCCSReduction_verifier_eq,
      V₁, V₂, V₃]
  rw [hV, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    Verifier.plainLaw_run_append V₁ (V₂.append V₃) (P x)]
  simp only [seqRun, superNeoStage12Run, piCCSStageRun, superNeoStage1Prover, superNeoSplitP2St,
    superNeoSplitP3, World.plain_eval_execute, pmf_norm]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun ⟨τ₁, st₂⟩ => congrArg (_ * ·) ?_
  cases h1 : V₁.outputOn (u x) τ₁ with
  | none =>
    simp [PMF.toOuterMeasure_map_apply, outputOn_append, Spec.Transcript.split_append, h1]
  | some u₂ =>
    rw [show (V₂.append V₃).samplers = PerChallenge.append _ _ V₂.samplers V₃.samplers from rfl]
    simp only [PerChallenge.append, piRLCSpec, piDECSpec, List.cons_append, List.nil_append,
      runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample, ProbComp.eval_uniform,
      pmf_norm, V₂, piRLCReduction]
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun ρ => congrArg (_ * ·) ?_
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun st₃ => congrArg (_ * ·) ?_
    simp only [piDECStageRun, superNeoPiDECEval, PMF.map, pmf_norm,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
    refine tsum_congr fun ⟨msg, zs⟩ => congrArg (_ * ·) (if_congr ?_ rfl rfl)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, outputOn_append,
      Spec.Transcript.split_append, h1, Option.bind_some]
    let u₃ := combineCEInstance (fun i => (ρ i).val) u₂.point u₂.insts
    change (∃ us, ((V₂.outputOn u₂ (ρ, ())).bind fun a => V₃.outputOn a (msg, ())) = some us ∧
        ∀ i, CERel S b (ajtaiCommitLin A) (us i) (zs i)) ↔ _
    rw [show V₂.outputOn u₂ (ρ, ()) = some u₃ from rfl, Option.bind_some,
      show V₃.outputOn u₃ (msg, ()) =
        if piDECAccepts (q := q) (d := d) b u₃ msg then some (piDECOutputInsts b u₃ msg) else none
        from rfl]
    by_cases hacc : piDECAccepts (q := q) (d := d) b u₃ msg <;> simp [u₃, hacc]

/-- **End-to-end explicit-extractor and collision-finder bound for `superNeoInteractiveReduction`**
(step toward [NguyenSetty2026], Section 2.4 Theorem 3, p. 17): for any interactive prover `P`
interacting directly with `superNeoInteractiveReduction.verifier`, any fixed Ajtai matrix `A`, any
`b ≥ 1`, and any finite retry budget `N ≥ 1`, the probability that the verifier outputs valid
`CE(b, L)^{k_dec}` instances is bounded by the extraction probability of `superNeoExtractor` plus
`piCCSError + (K + k) / |C_set| + 1 / N` (where `+ 1 / N` comes from truncating Appendix B.2's
unbounded EPT loop to `N` retries) plus the probability that the `(N + 1)`-query
`superNeoCollisionFinder` outputs a `ModuleSIS.IsSolution` at norm `4 * T * (2 * b ^ k_dec - 1)`. -/
theorem superNeo_verifier_extract_bound
    {In : Type} {q s κ nR_in nR_wit d t K_inst k_inst k_dec T b : ℕ} [Fact (Nat.Prime q)]
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (hnF : (nR_in + nR_wit) * d ≤ 2 ^ s) (hb : 1 ≤ b) (hd : 0 < d)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (inDist : PMF In)
    (u : In → PiCCSInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t K_inst k_inst)
    (hpt : ∀ x ∈ inDist.support, ∀ i : Fin k_inst, ((u x).ceInsts i).point = (u x).cePoint)
    (P : In → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (superNeoSpec q (Fin κ → Negacyclic (ZMod q) d) K s d t K_inst k_inst k_dec C_set)
        (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q)))
    {N : ℕ} (hN : 1 ≤ N) :
    (inDist.bind fun x =>
      (World.plain.eval ((superNeoInteractiveReduction (C := Fin κ → Negacyclic (ZMod q) d)
          (K := K) (K_inst := K_inst) (k_inst := k_inst) (k_dec := k_dec) S b hd
          (ajtaiCommitLin A) C_set).verifier.execute (u x) (P x))).map
        fun e => (x, e)).toOuterMeasure
        {p | ∃ us, p.2.output = some us ∧
          ∀ i, CERel S b (ajtaiCommitLin A) (us i) (p.2.result i)} ≤
      extractProb inDist (superNeoExtractor S b hd A hC u P)
        (fun x w => piCCSInputRel S b (ajtaiCommitLin A) (u x) w) +
        piCCSError K S d K_inst k_inst b +
        ((K_inst + k_inst : ℕ) : ℝ≥0∞) / (C_set.card : ℝ≥0∞) +
        (N : ℝ≥0∞)⁻¹ +
        (superNeoCollisionFinder S b hd A hC inDist u P N).toOuterMeasure
          {v | ModuleSIS.IsSolution (A.map Negacyclic.coeffs)
            (4 * T * (2 * b ^ k_dec - 1)) v} := by
  let stage12 := superNeoStage12Run S b hd (C_set := C_set) u (superNeoStage1Prover P)
    superNeoSplitP2St
  have hStage₂ : validProb inDist (seqRun stage12 (superNeoSplitP3 (nR_wit := nR_wit) b))
      (fun _ us zs => ∀ i : Fin k_dec, CERel S b (ajtaiCommitLin A) (us i) (zs i)) ≤
      validProb inDist (extractOracle stage12 (superNeoSplitE3 (nR_wit := nR_wit) b))
        (fun _ u₃ w₃ => CERel S (b ^ k_dec) (ajtaiCommitLin A) u₃ w₃) + 0 :=
    validProb_seqRun_le_extractOracle inDist _ _ _ _ _ 0 fun _ _ u₃ ost₃ _ => by
      cases ost₃ with
      | none => simp [superNeoSplitP3]
      | some st₃ =>
        exact (piDECStageRun_extract_le (S := S) (L := ajtaiCommitLin A) hb u₃ _).trans
          (by simp [superNeoSplitE3])
  have hrunEq : extractOracle stage12 (superNeoSplitE3 (nR_wit := nR_wit) b) =
      seqRun (piCCSStageRun S b hd u (superNeoStage1Prover P))
        (fun x u₂ st₂ => piRLCStageRun u₂ (superNeoStage2Wit (In := In) b x u₂ st₂)) := by
    funext x
    simp only [stage12, extractOracle, superNeoStage12Run, seqRun, piRLCStageRun,
      superNeoStage2Wit, superNeoSplitP2St, superNeoSplitE3, piDECStageExtractor, superNeoPiDECEval,
      PMF.bind_bind]
    refine congrArg _ (funext fun ⟨ou₁, st₂⟩ => ?_)
    cases ou₁ <;> simp [pmf_norm, Function.comp_def]
  have hStage₁ := piRLC_comp_piCCS_extract_bound (B := b ^ k_dec) S hnF b hd A hC
    inDist u hpt (superNeoStage1Prover P) (superNeoStage2Wit (In := In) b) hN
  rw [← hrunEq] at hStage₁
  calc _ = validProb inDist (seqRun stage12 (superNeoSplitP3 (nR_wit := nR_wit) b))
          (fun _ us zs => ∀ i : Fin k_dec, CERel S b (ajtaiCommitLin A) (us i) (zs i)) := by
        simp only [validProb, PMF.toOuterMeasure_bind_apply]
        refine tsum_congr fun x => congrArg (inDist x * ·) ?_
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        exact superNeoVerifier_execute_prob_eq_seqRun S b hd A u P x
    _ ≤ _ := by
        simpa only [add_zero, add_assoc] using
          extract_seq_comp inDist _ _ _ _ _ (superNeoSplitE3 (nR_wit := nR_wit) b)
            (superNeoExtractor S b hd A hC u P) _ 0 hStage₂
            (by simpa only [superNeoExtractor, superNeoCollisionFinder, add_assoc] using hStage₁)

end SuperNeoComposition

/-! ### Section 2: Canonical `ZK.FoldingScheme` Instantiations (SuperNeo & Neo SIMD) -/

section ZKFoldingSchemes

/-- A `CEInstance` pinned to a shared multilinear evaluation point `r : Fin s → K`. -/
abbrev CEInstanceAt (q : ℕ) (C K : Type*) [CommRing K] (s nR_in d t : ℕ) (r : Fin s → K) :=
  {u : CEInstance q C K s nR_in d t // u.point = r}

/-- **SuperNeo two-to-one evaluation folding scheme** on canonical
`Cslib.Crypto.Protocols.ZK.FoldingScheme`: folds two `CEInstanceAt`s sharing point `r` with
public-coin challenge `c ∈ C_set` into `u₁ + c • u₂` over `CERel S (q / 2 + 1) L` (using the
unconstrained norm bound `q / 2 + 1`, weaker than norm-bounded folding). -/
@[expose] def superNeoEvalFoldingScheme {q s nR_in nR_wit d t : ℕ} {C K : Type} [AddCommGroup C]
    [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) (C_set : Finset (Negacyclic (ZMod q) d)) :
    FoldingScheme (CEInstanceAt q C K s nR_in d t r) (Fin ((nR_in + nR_wit) * d) → ZMod q)
      Unit {c : Negacyclic (ZMod q) d // c ∈ C_set} Unit where
  Rel u z := CERel S (q / 2 + 1) L u.val z
  proverMsg _ _ _ _ _ := ()
  foldInstance u₁ u₂ _ c := ⟨combineCEInstance ![1, c.val] r ![u₁.val, u₂.val], rfl⟩
  foldWitness _ _ z₁ z₂ _ c := combineCEWitness ![1, c.val] ![z₁, z₂]
  foldVerify u₁ u₂ _ c u' := u' = ⟨combineCEInstance ![1, c.val] r ![u₁.val, u₂.val], rfl⟩

private theorem abs_valMinAbs_lt_half_succ {q : ℕ} [NeZero q] (a : ZMod q) :
    |a.valMinAbs| < ((q / 2 + 1 : ℕ) : ℤ) := by
  have hle := ZMod.natAbs_valMinAbs_le a
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.lt_succ_of_le hle

/-- **Completeness of `superNeoEvalFoldingScheme`**: folding any two valid `CE(q / 2 + 1, L)`
instances produces a valid folded instance for every challenge `c ∈ C_set`. -/
theorem superNeoEvalFoldingScheme_complete {q s nR_in nR_wit d t : ℕ} [NeZero q]
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) (C_set : Finset (Negacyclic (ZMod q) d)) :
    (superNeoEvalFoldingScheme S L r C_set).FoldingComplete := by
  intro u₁ u₂ z₁ z₂ h₁ h₂ _ c
  refine ⟨rfl, ceRel_linearCombo (b := q / 2 + 1) ![1, c.val] r ![u₁.val, u₂.val] ![z₁, z₂] ?_ ?_
    (fun p => abs_valMinAbs_lt_half_succ _)⟩
  · intro i; fin_cases i <;> [exact u₁.property; exact u₂.property]
  · intro i; fin_cases i <;> [exact h₁; exact h₂]

open Classical in
/-- Deterministic 2-challenge extractor for `superNeoEvalFoldingScheme`: from two transcripts at
distinct `c₀ ≠ c₁ ∈ C_set`, recovers `w₂ = (c₀ - c₁)⁻¹ • (z₀ - z₁)` and `w₁ = z₀ - c₀ • w₂`. -/
@[expose] noncomputable def superNeoEvalExtract {q s nR_in nR_wit d t T : ℕ}
    {C K : Type} [CommRing K] {r : Fin s → K} {C_set : Finset (Negacyclic (ZMod q) d)}
    (hC : StrongSamplingSet q d C_set T)
    (_u₁ _u₂ : CEInstanceAt q C K s nR_in d t r) (_msg : Unit)
    (chals : Fin 2 → {c : Negacyclic (ZMod q) d // c ∈ C_set})
    (resps : Fin 2 → FoldedPair (CEInstanceAt q C K s nR_in d t r)
      (Fin ((nR_in + nR_wit) * d) → ZMod q)) :
    WitnessPair (Fin ((nR_in + nR_wit) * d) → ZMod q) :=
  if hne : (chals 0).val ≠ (chals 1).val then
    let hu := hC.diff_isUnit (chals 0).val (chals 0).property (chals 1).val (chals 1).property hne
    let invΔ : Negacyclic (ZMod q) d := ((hu.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) : _)
    let w₂Pack := invΔ • (packNegacyclic (resps 0).wit - packNegacyclic (resps 1).wit)
    let w₁Pack := packNegacyclic (resps 0).wit - (chals 0).val • w₂Pack
    ⟨unpackNegacyclic w₁Pack, unpackNegacyclic w₂Pack⟩
  else ⟨0, 0⟩

private theorem combineCEInstance_recover_snd {q s nR_in d t : ℕ} {C K : Type*}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    {r : Fin s → K} {c₀ c₁ invΔ : Negacyclic (ZMod q) d}
    (hinvΔ : invΔ * (c₀ - c₁) = 1)
    (u₁ u₂ : CEInstance q C K s nR_in d t) (hu₂ : u₂.point = r) :
    combineCEInstance ![invΔ, -invΔ] r
      ![combineCEInstance ![1, c₀] r ![u₁, u₂], combineCEInstance ![1, c₁] r ![u₁, u₂]] = u₂ := by
  rcases u₂ with ⟨c₂, x₂, pt₂, yf₂, ym₂⟩
  dsimp only at hu₂; subst hu₂
  simp only [combineCEInstance, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_smul, map_one, one_mul, map_neg, neg_smul, smul_add, smul_smul]
  have hΔK : Negacyclic.mapPoly (algebraMap (ZMod q) K) invΔ *
      (Negacyclic.mapPoly (algebraMap (ZMod q) K) c₀ -
        Negacyclic.mapPoly (algebraMap (ZMod q) K) c₁) = 1 := by
    rw [← map_sub, ← map_mul, hinvΔ, map_one]
  congr 1
  · rw [neg_mul, neg_smul, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg,
      ← sub_smul, ← mul_sub, hinvΔ, one_smul]
  · rw [← unpackNegacyclic_packNegacyclic x₂]
    refine congrArg unpackNegacyclic ?_
    simp only [packNegacyclic_unpackNegacyclic, smul_add, smul_smul]
    rw [← sub_eq_add_neg, add_sub_add_left_eq_sub, ← sub_smul, ← mul_sub, hinvΔ, one_smul]
  · calc Negacyclic.mapPoly (algebraMap (ZMod q) K) invΔ *
            (u₁.evalFlat + Negacyclic.mapPoly (algebraMap (ZMod q) K) c₀ * yf₂) +
          -Negacyclic.mapPoly (algebraMap (ZMod q) K) invΔ *
            (u₁.evalFlat + Negacyclic.mapPoly (algebraMap (ZMod q) K) c₁ * yf₂)
        = Negacyclic.mapPoly (algebraMap (ZMod q) K) invΔ *
            (Negacyclic.mapPoly (algebraMap (ZMod q) K) c₀ -
              Negacyclic.mapPoly (algebraMap (ZMod q) K) c₁) * yf₂ := by ring
      _ = yf₂ := by rw [hΔK, one_mul]
  · funext j
    calc Negacyclic.mapPoly (algebraMap (ZMod q) K) invΔ *
            (u₁.evalMat j + Negacyclic.mapPoly (algebraMap (ZMod q) K) c₀ * ym₂ j) +
          -Negacyclic.mapPoly (algebraMap (ZMod q) K) invΔ *
            (u₁.evalMat j + Negacyclic.mapPoly (algebraMap (ZMod q) K) c₁ * ym₂ j)
        = Negacyclic.mapPoly (algebraMap (ZMod q) K) invΔ *
            (Negacyclic.mapPoly (algebraMap (ZMod q) K) c₀ -
              Negacyclic.mapPoly (algebraMap (ZMod q) K) c₁) * ym₂ j := by ring
      _ = ym₂ j := by rw [hΔK, one_mul]

private theorem combineCEInstance_recover_fst {q s nR_in d t : ℕ} {C K : Type*}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    {r : Fin s → K} (c₀ : Negacyclic (ZMod q) d)
    (u₁ u₂ : CEInstance q C K s nR_in d t) (hu₁ : u₁.point = r) :
    combineCEInstance ![1, -c₀] r ![combineCEInstance ![1, c₀] r ![u₁, u₂], u₂] = u₁ := by
  rcases u₁ with ⟨c₁, x₁, pt₁, yf₁, ym₁⟩
  dsimp only at hu₁; subst hu₁
  simp only [combineCEInstance, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_smul, map_one, one_mul, map_neg, neg_smul]
  congr 1
  · rw [add_neg_cancel_right]
  · rw [← unpackNegacyclic_packNegacyclic x₁]
    refine congrArg unpackNegacyclic ?_
    simp only [packNegacyclic_unpackNegacyclic, add_neg_cancel_right]
  · ring
  · funext j; ring

/-- **Unconditional 2-special soundness of `superNeoEvalFoldingScheme`**: over any
`StrongSamplingSet`, `superNeoEvalExtract` recovers valid `CE(q / 2 + 1, L)` witnesses for both
input instances `(u₁, u₂)` from any two accepting transcripts with distinct challenges. -/
theorem superNeoEvalFoldingScheme_specialSoundness {q s nR_in nR_wit d t T : ℕ} [NeZero q]
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) {C_set : Finset (Negacyclic (ZMod q) d)}
    (hC : StrongSamplingSet q d C_set T) :
    (superNeoEvalFoldingScheme S L r C_set).FoldingKSpecialSoundness 2
      (superNeoEvalExtract (nR_wit := nR_wit) hC) := by
  intro u₁ u₂ _ chals resps hinj hacc
  have hne : (chals 0).val ≠ (chals 1).val := fun h => by
    have := hinj (Subtype.ext h); simp at this
  have h0 : CERel S (q / 2 + 1) L
      (combineCEInstance ![1, (chals 0).val] r ![u₁.val, u₂.val]) (resps 0).wit := by
    have ⟨hv, hr⟩ := hacc 0; rw [hv] at hr; exact hr
  have h1 : CERel S (q / 2 + 1) L
      (combineCEInstance ![1, (chals 1).val] r ![u₁.val, u₂.val]) (resps 1).wit := by
    have ⟨hv, hr⟩ := hacc 1; rw [hv] at hr; exact hr
  let hu := hC.diff_isUnit (chals 0).val (chals 0).property (chals 1).val (chals 1).property hne
  let invΔ : Negacyclic (ZMod q) d := ((hu.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) : _)
  have hinvΔ : invΔ * ((chals 0).val - (chals 1).val) = 1 := by simp [invΔ]
  let w₂Pack := invΔ • (packNegacyclic (resps 0).wit - packNegacyclic (resps 1).wit)
  have hw₂ : CERel S (q / 2 + 1) L u₂.val (unpackNegacyclic w₂Pack) := by
    have hlin := ceRel_linearCombo (b := q / 2 + 1) ![invΔ, -invΔ] r
      ![combineCEInstance ![1, (chals 0).val] r ![u₁.val, u₂.val],
        combineCEInstance ![1, (chals 1).val] r ![u₁.val, u₂.val]]
      ![(resps 0).wit, (resps 1).wit]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> [exact h0; exact h1])
      (fun p => abs_valMinAbs_lt_half_succ _)
    rw [combineCEInstance_recover_snd hinvΔ u₁.val u₂.val u₂.property] at hlin
    have hweq : combineCEWitness ![invΔ, -invΔ] ![(resps 0).wit, (resps 1).wit] =
        unpackNegacyclic w₂Pack := by
      simp [combineCEWitness, w₂Pack, Fin.sum_univ_two, sub_eq_add_neg]
    rwa [hweq] at hlin
  have hw₁ : CERel S (q / 2 + 1) L u₁.val
      (unpackNegacyclic (packNegacyclic (resps 0).wit - (chals 0).val • w₂Pack)) := by
    have hlin := ceRel_linearCombo (b := q / 2 + 1) ![1, -(chals 0).val] r
      ![combineCEInstance ![1, (chals 0).val] r ![u₁.val, u₂.val], u₂.val]
      ![(resps 0).wit, unpackNegacyclic w₂Pack]
      (fun i => by fin_cases i <;> [rfl; exact u₂.property])
      (fun i => by fin_cases i <;> [exact h0; exact hw₂])
      (fun p => abs_valMinAbs_lt_half_succ _)
    rw [combineCEInstance_recover_fst (chals 0).val u₁.val u₂.val u₁.property] at hlin
    have hweq : combineCEWitness ![1, -(chals 0).val] ![(resps 0).wit, unpackNegacyclic w₂Pack] =
        unpackNegacyclic (packNegacyclic (resps 0).wit - (chals 0).val • w₂Pack) := by
      simp only [combineCEWitness, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, packNegacyclic_unpackNegacyclic, neg_smul, sub_eq_add_neg]
    rwa [hweq] at hlin
  dsimp only [superNeoEvalExtract, superNeoEvalFoldingScheme]
  rw [dite_eq_left hne]
  exact ⟨hw₁, hw₂⟩

/-- **Folding soundness of `superNeoEvalFoldingScheme` in `ℝ≥0`**: unconditional error at most
`1 / |C_set|` via `ZK.FoldingScheme.kSpecialSoundness_implies_soundness`. -/
theorem superNeoEvalFoldingScheme_soundness {q s nR_in nR_wit d t T : ℕ} [NeZero q]
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r : Fin s → K) {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T) :
    (superNeoEvalFoldingScheme S L r C_set).FoldingSoundness
      ((1 : ℝ≥0) / (C_set.card : ℝ≥0)) := by
  have hs := FoldingScheme.kSpecialSoundness_implies_soundness
    (superNeoEvalFoldingScheme_specialSoundness S L r hC)
  simpa [Fintype.card_coe] using hs

/-- Neo SIMD linear evaluation map `w ↦ ∑_x eq(r, x) · (M_x · w)` over `Negacyclic (ZMod q) d`
specialized to base-field evaluation points `r : Fin s → ZMod q` (whereas [NguyenSetty2026],
Section 2.2, p. 14 evaluates over extension-field points `r ∈ K^{log m}` into `R_K`). -/
@[expose] def neoSIMDEval {q s n d : ℕ} (M : (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (w : Fin n → Negacyclic (ZMod q) d) : Negacyclic (ZMod q) d :=
  ∑ x : Fin s → Bool,
    algebraMap (ZMod q) (Negacyclic (ZMod q) d) (indicatorWeight r x) *
      ∑ j : Fin n, algebraMap (ZMod q) (Negacyclic (ZMod q) d) (M x j) * w j

/-- Additivity of `neoSIMDEval`. -/
@[simp, scoped grind =]
theorem neoSIMDEval_add {q s n d : ℕ} (M : (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (w₁ w₂ : Fin n → Negacyclic (ZMod q) d) :
    neoSIMDEval M r (w₁ + w₂) = neoSIMDEval M r w₁ + neoSIMDEval M r w₂ := by
  simp only [neoSIMDEval, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_add _ _ _)

/-- Scalar-linearity of `neoSIMDEval` over `Negacyclic (ZMod q) d`. -/
@[simp, scoped grind =]
theorem neoSIMDEval_smul {q s n d : ℕ} (M : (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (c : Negacyclic (ZMod q) d) (w : Fin n → Negacyclic (ZMod q) d) :
    neoSIMDEval M r (c • w) = c * neoSIMDEval M r w := by
  simp only [neoSIMDEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Committed Neo SIMD evaluation instance at base-field point `r : Fin s → ZMod q` without a norm
bound (specialized from [NguyenSetty2026], Section 2.2, p. 14). -/
@[ext] structure NeoSIMDInstance (q d t : ℕ) (C : Type*) where
  /-- Ring-module commitment `L(w)`. -/
  comm : C
  /-- Claimed matrix-vector multilinear evaluations over `Negacyclic (ZMod q) d`. -/
  eval : Fin t → Negacyclic (ZMod q) d

/-- Neo SIMD committed evaluation relation (specialized to base-field `r : Fin s → ZMod q` with no
witness norm bound): `u.comm = L w` and `u.eval j = neoSIMDEval (M j) r w`. -/
@[expose] def NeoSIMDRel {q s n d t : ℕ} {C : Type*} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (u : NeoSIMDInstance q d t C) (w : Fin n → Negacyclic (ZMod q) d) : Prop :=
  u.comm = L w ∧ ∀ j : Fin t, u.eval j = neoSIMDEval (M j) r w

/-- **Neo parallel witness embedding into `NeoSIMDRel`** ([NguyenSetty2026], Section 2.2, p. 14):
packing `d` field witness vectors `zs : Fin d → Fin n → ZMod q` via `neoEmbed` produces a valid
`NeoSIMDRel` witness whose `ℓ`-th evaluation coefficient equals `(M_j · zs ℓ)~(r)`. -/
theorem neoSIMDRel_neoEmbed {q s n d t : ℕ} {C : Type*} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (zs : Fin d → Fin n → ZMod q) :
    let u : NeoSIMDInstance q d t C :=
      ⟨L (neoEmbed zs), fun j => neoSIMDEval (M j) r (neoEmbed zs)⟩
    NeoSIMDRel M r L u (neoEmbed zs) ∧
      ∀ j ℓ, (u.eval j).coeffs ℓ =
        MvPolynomial.eval r (multilinearExtension (ccsMatVec (M j) (zs ℓ))) :=
  ⟨⟨rfl, fun _ => rfl⟩, fun j ℓ => neoEmbed_evalMLE_coeff (M j) zs r ℓ⟩

/-- **Neo SIMD two-to-one folding scheme** on canonical `Cslib.Crypto.Protocols.ZK.FoldingScheme`,
specialized from [NguyenSetty2026], Section 2.2 (p. 14) to base-field evaluation points
`r : Fin s → ZMod q` over `Negacyclic (ZMod q) d` with no witness norm bound. -/
@[expose] def neoSIMDFoldingScheme {q s n d t : ℕ} {C : Type} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (C_set : Finset (Negacyclic (ZMod q) d)) :
    FoldingScheme (NeoSIMDInstance q d t C) (Fin n → Negacyclic (ZMod q) d)
      Unit {c : Negacyclic (ZMod q) d // c ∈ C_set} Unit where
  Rel := NeoSIMDRel M r L
  proverMsg _ _ _ _ _ := ()
  foldInstance u₁ u₂ _ c := ⟨u₁.comm + c.val • u₂.comm, fun j => u₁.eval j + c.val * u₂.eval j⟩
  foldWitness _ _ w₁ w₂ _ c := w₁ + c.val • w₂
  foldVerify u₁ u₂ _ c u' :=
    u' = ⟨u₁.comm + c.val • u₂.comm, fun j => u₁.eval j + c.val * u₂.eval j⟩

/-- **Completeness of `neoSIMDFoldingScheme`**. -/
theorem neoSIMDFoldingScheme_complete {q s n d t : ℕ} {C : Type} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (C_set : Finset (Negacyclic (ZMod q) d)) :
    (neoSIMDFoldingScheme M r L C_set).FoldingComplete := by
  intro u₁ u₂ w₁ w₂ ⟨hc₁, he₁⟩ ⟨hc₂, he₂⟩ _ c
  refine ⟨rfl, ?_, fun j => ?_⟩
  · simp only [neoSIMDFoldingScheme, map_add, map_smul, hc₁, hc₂]
  · simp only [neoSIMDFoldingScheme, neoSIMDEval_add, neoSIMDEval_smul, he₁ j, he₂ j]

open Classical in
/-- Deterministic 2-challenge extractor for `neoSIMDFoldingScheme`. -/
@[expose] noncomputable def neoSIMDExtract {q n d t T : ℕ} {C : Type}
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    (_u₁ _u₂ : NeoSIMDInstance q d t C) (_msg : Unit)
    (chals : Fin 2 → {c : Negacyclic (ZMod q) d // c ∈ C_set})
    (resps : Fin 2 → FoldedPair (NeoSIMDInstance q d t C) (Fin n → Negacyclic (ZMod q) d)) :
    WitnessPair (Fin n → Negacyclic (ZMod q) d) :=
  if hne : (chals 0).val ≠ (chals 1).val then
    let hu := hC.diff_isUnit (chals 0).val (chals 0).property (chals 1).val (chals 1).property hne
    let invΔ : Negacyclic (ZMod q) d := ((hu.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) : _)
    let w₂ := invΔ • ((resps 0).wit - (resps 1).wit)
    ⟨(resps 0).wit - (chals 0).val • w₂, w₂⟩
  else ⟨0, 0⟩

/-- **Unconditional 2-special soundness of `neoSIMDFoldingScheme`**. -/
theorem neoSIMDFoldingScheme_specialSoundness {q s n d t T : ℕ} {C : Type} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T) :
    (neoSIMDFoldingScheme M r L C_set).FoldingKSpecialSoundness 2
      (neoSIMDExtract (n := n) hC) := by
  intro u₁ u₂ _ chals resps hinj hacc
  have hne : (chals 0).val ≠ (chals 1).val := fun h => by
    have := hinj (Subtype.ext h); simp at this
  have h0 : NeoSIMDRel M r L ⟨u₁.comm + (chals 0).val • u₂.comm,
      fun j => u₁.eval j + (chals 0).val * u₂.eval j⟩ (resps 0).wit := by
    have ⟨hv, hr⟩ := hacc 0; rw [hv] at hr; exact hr
  have h1 : NeoSIMDRel M r L ⟨u₁.comm + (chals 1).val • u₂.comm,
      fun j => u₁.eval j + (chals 1).val * u₂.eval j⟩ (resps 1).wit := by
    have ⟨hv, hr⟩ := hacc 1; rw [hv] at hr; exact hr
  let hu := hC.diff_isUnit (chals 0).val (chals 0).property (chals 1).val (chals 1).property hne
  let invΔ : Negacyclic (ZMod q) d := ((hu.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) : _)
  have hinvΔ : invΔ * ((chals 0).val - (chals 1).val) = 1 := by simp [invΔ]
  let w₂ := invΔ • ((resps 0).wit - (resps 1).wit)
  have hw₂ : NeoSIMDRel M r L u₂ w₂ := by
    refine ⟨?_, fun j => ?_⟩
    · simp only [w₂, map_smul, map_sub, ← h0.1, ← h1.1, add_sub_add_left_eq_sub, ← sub_smul,
        smul_smul, hinvΔ, one_smul]
    · simp only [w₂, neoSIMDEval_smul, sub_eq_add_neg, neoSIMDEval_add]
      have hneg : neoSIMDEval (M j) r (-(resps 1).wit) = -neoSIMDEval (M j) r (resps 1).wit := by
        simpa using neoSIMDEval_smul (M j) r (-1) (resps 1).wit
      rw [hneg, ← h0.2 j, ← h1.2 j]
      calc u₂.eval j = (invΔ * ((chals 0).val - (chals 1).val)) * u₂.eval j := by
            rw [hinvΔ, one_mul]
        _ = invΔ * (u₁.eval j + (chals 0).val * u₂.eval j +
              -(u₁.eval j + (chals 1).val * u₂.eval j)) := by ring
  have hw₁ : NeoSIMDRel M r L u₁ ((resps 0).wit - (chals 0).val • w₂) := by
    refine ⟨?_, fun j => ?_⟩
    · simp only [map_sub, map_smul, ← h0.1, ← hw₂.1, add_sub_cancel_right]
    · rw [sub_eq_add_neg, neoSIMDEval_add]
      have hneg : neoSIMDEval (M j) r (-((chals 0).val • w₂)) =
          -((chals 0).val * neoSIMDEval (M j) r w₂) := by
        simpa [neg_smul] using neoSIMDEval_smul (M j) r (-(chals 0).val) w₂
      rw [hneg, ← h0.2 j, ← hw₂.2 j]
      ring
  dsimp only [neoSIMDExtract, neoSIMDFoldingScheme]
  rw [dite_eq_left hne]
  exact ⟨hw₁, hw₂⟩

/-- **Folding soundness of `neoSIMDFoldingScheme` in `ℝ≥0`**: unconditional error `1 / |C_set|`. -/
theorem neoSIMDFoldingScheme_soundness {q s n d t T : ℕ} {C : Type} [AddCommGroup C]
    [Module (Negacyclic (ZMod q) d) C]
    (M : Fin t → (Fin s → Bool) → Fin n → ZMod q) (r : Fin s → ZMod q)
    (L : (Fin n → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T) :
    (neoSIMDFoldingScheme M r L C_set).FoldingSoundness ((1 : ℝ≥0) / (C_set.card : ℝ≥0)) := by
  have hs := FoldingScheme.kSpecialSoundness_implies_soundness
    (neoSIMDFoldingScheme_specialSoundness M r L hC)
  simpa [Fintype.card_coe] using hs

end ZKFoldingSchemes

/-! ### Section 3: Constant-Norm `N`-Step SuperNeo Accumulator Folding -/

section ConstantNormAccumulator

/-- Running SuperNeo accumulator holding `k_dec` `CE` instances sharing evaluation point `point`
together with their norm-bounded witnesses (`< b`). -/
structure SuperNeoAccum (q : ℕ) (C K : Type) [CommRing K] (s nR_in nR_wit d t k_dec : ℕ) where
  /-- Shared multilinear evaluation point `r ∈ K^s`. -/
  point : Fin s → K
  /-- Accumulated `CE` instances `u_1, …, u_{k_dec}`. -/
  insts : Fin k_dec → CEInstance q C K s nR_in d t
  /-- Corresponding witness vectors `z_1, …, z_{k_dec}`. -/
  wits : Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q

/-- One prover step in iterated constant-norm SuperNeo accumulation (`Π_DEC ∘ Π_RLC ∘ Π_CCS`):
folds `K_inst` fresh `CCS` instances/witnesses into the running `k_dec`-slot accumulator. -/
structure SuperNeoAccumStep (q : ℕ) (C K : Type) [CommRing K]
    (s nR_in nR_wit d t K_inst k_dec : ℕ) (C_set : Finset (Negacyclic (ZMod q) d)) where
  /-- Fresh CCS instances folded in this step. -/
  ccsInsts : Fin K_inst → CCSInstance q C nR_in d
  /-- Fresh CCS witness suffixes. -/
  ccsWits : Fin K_inst → Fin (nR_wit * d) → ZMod q
  /-- Sumcheck evaluation point `r' ∈ K^s` sampled by `Π_CCS`. -/
  evalPoint : Fin s → K
  /-- RLC challenge vector `ρ ∈ C_set^{K_inst + k_dec}` sampled by `Π_RLC`. -/
  rlcChal : Fin (K_inst + k_dec) → {c : Negacyclic (ZMod q) d // c ∈ C_set}

/-- Verifier-visible transcript of one SuperNeo accumulation step. -/
structure SuperNeoVerifierStep (q : ℕ) (C K : Type) [CommRing K]
    (s nR_in d t K_inst k_dec : ℕ) (C_set : Finset (Negacyclic (ZMod q) d)) where
  /-- Fresh CCS instances folded in this step. -/
  ccsInsts : Fin K_inst → CCSInstance q C nR_in d
  /-- Sumcheck evaluation point `r' ∈ K^s`. -/
  evalPoint : Fin s → K
  /-- Step-3 `Π_CCS` evaluation claims at `r'`. -/
  evalMsg : PiCCSEvalMsg K d t (K_inst + k_dec)
  /-- RLC challenge vector `ρ`. -/
  rlcChal : Fin (K_inst + k_dec) → {c : Negacyclic (ZMod q) d // c ∈ C_set}
  /-- `Π_DEC` digit commitment and evaluation message. -/
  decMsg : PiDECMsg C K d t k_dec

/-- Single constant-norm SuperNeo accumulator step (`Π_DEC ∘ Π_RLC ∘ Π_CCS`). -/
@[expose] noncomputable def superNeoAccumStep {q s nR_in nR_wit d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)}
    (acc : SuperNeoAccum q C K s nR_in nR_wit d t k_dec)
    (st : SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set) :
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec :=
  let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨st.ccsInsts, acc.point, acc.insts⟩
  let wIn : PiCCSWit q nR_in nR_wit d K_inst k_dec := ⟨st.ccsWits, acc.wits⟩
  let zsFull := piCCSFullWits uIn wIn
  let uMid := piCCSOutputInst uIn st.evalPoint (piCCSHonestEvalMsg S zsFull st.evalPoint)
  let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (st.rlcChal i).val
  let uComb := combineCEInstance ρ st.evalPoint uMid.insts
  let zComb := combineCEWitness ρ zsFull
  let decMsg := piDECHonestMsg (k_dec := k_dec) S b L st.evalPoint zComb
  ⟨st.evalPoint, piDECOutputInsts b uComb decMsg, splitZModVec b k_dec zComb⟩

/-- Iterated `N`-step constant-norm SuperNeo accumulator folding. -/
@[expose] noncomputable def superNeoAccumFold {q s nR_in nR_wit d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} :
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec →
    List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set) →
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec
  | acc, [] => acc
  | acc, st :: rest =>
    superNeoAccumFold S b L (superNeoAccumStep S b L acc st) rest

/-- Verifier-visible transcript produced by `superNeoAccumFold`. -/
@[expose] noncomputable def superNeoAccumTranscript {q s nR_in nR_wit d t K_inst k_dec : ℕ}
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} :
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec →
    List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set) →
    List (SuperNeoVerifierStep q C K s nR_in d t K_inst k_dec C_set)
  | _, [] => []
  | acc, st :: rest =>
    let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨st.ccsInsts, acc.point, acc.insts⟩
    let wIn : PiCCSWit q nR_in nR_wit d K_inst k_dec := ⟨st.ccsWits, acc.wits⟩
    let zsFull := piCCSFullWits uIn wIn
    let evalMsg := piCCSHonestEvalMsg S zsFull st.evalPoint
    let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (st.rlcChal i).val
    let zComb := combineCEWitness ρ zsFull
    let decMsg := piDECHonestMsg (k_dec := k_dec) S b L st.evalPoint zComb
    ⟨st.ccsInsts, st.evalPoint, evalMsg, st.rlcChal, decMsg⟩ ::
      superNeoAccumTranscript S b L (superNeoAccumStep S b L acc st) rest

/-- Verifier-only `N`-step SuperNeo accumulator replay over a transcript list (recomputes folded
instances deterministically from transcripts; step-by-step `Π_DEC` acceptance is checked by
`superNeoAccumVerifierAccepts`). -/
@[expose] def superNeoAccumVerifierFold {q s nR_in d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (b : ℕ) {C_set : Finset (Negacyclic (ZMod q) d)} :
    (Fin s → K) → (Fin k_dec → CEInstance q C K s nR_in d t) →
    List (SuperNeoVerifierStep q C K s nR_in d t K_inst k_dec C_set) →
    (Fin s → K) × (Fin k_dec → CEInstance q C K s nR_in d t)
  | pt, insts, [] => (pt, insts)
  | pt, insts, vt :: rest =>
    let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨vt.ccsInsts, pt, insts⟩
    let uMid := piCCSOutputInst uIn vt.evalPoint vt.evalMsg
    let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (vt.rlcChal i).val
    let uComb := combineCEInstance ρ vt.evalPoint uMid.insts
    superNeoAccumVerifierFold b vt.evalPoint (piDECOutputInsts b uComb vt.decMsg) rest

/-- Verifier-only step-by-step `Π_DEC` acceptance predicate across an `N`-step SuperNeo
accumulator transcript (analogous to `ZK.FoldingScheme.accumVerifierAccepts`). -/
@[expose] def superNeoAccumVerifierAccepts {q s nR_in d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (b : ℕ) {C_set : Finset (Negacyclic (ZMod q) d)} :
    (Fin s → K) → (Fin k_dec → CEInstance q C K s nR_in d t) →
    List (SuperNeoVerifierStep q C K s nR_in d t K_inst k_dec C_set) → Prop
  | _, _, [] => True
  | pt, insts, vt :: rest =>
    let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨vt.ccsInsts, pt, insts⟩
    let uMid := piCCSOutputInst uIn vt.evalPoint vt.evalMsg
    let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (vt.rlcChal i).val
    let uComb := combineCEInstance ρ vt.evalPoint uMid.insts
    piDECAccepts (q := q) (d := d) b uComb vt.decMsg ∧
      superNeoAccumVerifierAccepts b vt.evalPoint (piDECOutputInsts b uComb vt.decMsg) rest

/-- Step-by-step `Π_CCS` symbolic-residual satisfaction (`piCCSSymbolicResidual = 0`) across an
`N`-step SuperNeo accumulator fold. -/
@[expose] def superNeoAccumResidualsZero {q s nR_in nR_wit d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} :
    SuperNeoAccum q C K s nR_in nR_wit d t k_dec →
    List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set) → Prop
  | _, [] => True
  | acc, st :: rest =>
    let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨st.ccsInsts, acc.point, acc.insts⟩
    let wIn : PiCCSWit q nR_in nR_wit d K_inst k_dec := ⟨st.ccsWits, acc.wits⟩
    piCCSSymbolicResidual S b uIn (piCCSFullWits uIn wIn) = 0 ∧
      superNeoAccumResidualsZero S b L (superNeoAccumStep S b L acc st) rest

/-- **Single-step constant-norm and verifier-acceptance invariant**: one step of
`Π_DEC ∘ Π_RLC ∘ Π_CCS` preserves strict norm `< b` on all `k_dec` accumulated `CE(b, L)`
instances, satisfies `Π_DEC` verifier acceptance (`piDECAccepts`), and vanishes on the `Π_CCS`
symbolic residual (`piCCSSymbolicResidual = 0`) whenever
`(K_inst + k_dec) * T * (b - 1) < b ^ k_dec` and `1 ≤ b`. -/
theorem superNeoAccumStep_invariant {q s nR_in nR_wit d t K_inst k_dec T b : ℕ}
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (hb : 1 ≤ b)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    (hB : (K_inst + k_dec) * T * (b - 1) < b ^ k_dec)
    (acc : SuperNeoAccum q C K s nR_in nR_wit d t k_dec)
    (st : SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set)
    (hpt : ∀ i, (acc.insts i).point = acc.point)
    (hacc : ∀ i, CERel S b L (acc.insts i) (acc.wits i))
    (hst : ∀ i, CCSRel S b L (st.ccsInsts i) (st.ccsWits i)) :
    let acc' := superNeoAccumStep S b L acc st
    let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨st.ccsInsts, acc.point, acc.insts⟩
    let wIn : PiCCSWit q nR_in nR_wit d K_inst k_dec := ⟨st.ccsWits, acc.wits⟩
    let zsFull := piCCSFullWits uIn wIn
    let uMid := piCCSOutputInst uIn st.evalPoint (piCCSHonestEvalMsg S zsFull st.evalPoint)
    let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (st.rlcChal i).val
    let uComb := combineCEInstance ρ st.evalPoint uMid.insts
    let decMsg := piDECHonestMsg (k_dec := k_dec) S b L st.evalPoint (combineCEWitness ρ zsFull)
    (∀ i, (acc'.insts i).point = acc'.point) ∧
      (∀ i, CERel S b L (acc'.insts i) (acc'.wits i)) ∧
      piDECAccepts (q := q) (d := d) b uComb decMsg ∧
      piCCSSymbolicResidual S b uIn zsFull = 0 := by
  let uIn : PiCCSInput q C K s nR_in d t K_inst k_dec := ⟨st.ccsInsts, acc.point, acc.insts⟩
  let wIn : PiCCSWit q nR_in nR_wit d K_inst k_dec := ⟨st.ccsWits, acc.wits⟩
  let zsFull := piCCSFullWits uIn wIn
  have hmid := piCCSOutputInst_rel_of_inputRel (S := S) (b := b) (L := L)
    (u := uIn) (w := wIn) ⟨hpt, hst, hacc⟩ st.evalPoint
  let ρ : Fin (K_inst + k_dec) → Negacyclic (ZMod q) d := fun i => (st.rlcChal i).val
  have hcomb : CERel S (b ^ k_dec) L
      (combineCEInstance ρ st.evalPoint
        (piCCSOutputInst uIn st.evalPoint (piCCSHonestEvalMsg S zsFull st.evalPoint)).insts)
      (combineCEWitness ρ zsFull) :=
    ceRel_linearCombo ρ st.evalPoint _ _ hmid.1 hmid.2
      (combineCEWitness_norm_lt_of_strongSamplingSet hC ρ (fun i => (st.rlcChal i).property)
        zsFull (fun i p => (hmid.2 i).norm_lt p) hB)
  obtain ⟨hdecAcc, hdecRel⟩ := piDECHonest_accepts_and_rel (S := S) (L := L) hb hcomb
  have hres : piCCSSymbolicResidual S b uIn zsFull = 0 :=
    piCCSSymbolicResidual_eq_zero_of_sat S (by omega : 0 < b) uIn zsFull
      (fun i => by simpa [zsFull, piCCSFullWits] using (hst i).ccs_sat)
      (fun i => Fin.addCases (fun a => by simpa [zsFull, piCCSFullWits] using (hst a).norm_lt)
        (fun a => by simpa [zsFull, piCCSFullWits] using (hacc a).norm_lt) i)
      (fun i => by simpa [zsFull, piCCSFullWits, hpt i] using (hacc i).evalFlat_eq)
      (fun i j => by simpa [zsFull, piCCSFullWits, hpt i] using (hacc i).evalMat_eq j)
  exact ⟨fun _ => rfl, hdecRel, hdecAcc, hres⟩

/-- **Constant-norm `N`-step SuperNeo accumulator invariant**: starting from any valid `CE(b, L)`
accumulator and folding an arbitrary finite list of `N = steps.length` valid `CCS(b, L)` steps
preserves strict constant norm `< b` across all `k_dec` accumulated slots while satisfying
step-by-step `Π_DEC` verifier acceptance (`superNeoAccumVerifierAccepts`) and `Π_CCS`
symbolic-residual vanishing (`superNeoAccumResidualsZero`). -/
theorem superNeoAccumFold_invariant {q s nR_in nR_wit d t K_inst k_dec T b : ℕ}
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (hb : 1 ≤ b)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    (hB : (K_inst + k_dec) * T * (b - 1) < b ^ k_dec)
    (acc : SuperNeoAccum q C K s nR_in nR_wit d t k_dec)
    (steps : List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set))
    (hpt : ∀ i, (acc.insts i).point = acc.point)
    (hacc : ∀ i, CERel S b L (acc.insts i) (acc.wits i))
    (hsteps : ∀ st ∈ steps, ∀ i, CCSRel S b L (st.ccsInsts i) (st.ccsWits i)) :
    let acc' := superNeoAccumFold S b L acc steps
    (∀ i, (acc'.insts i).point = acc'.point) ∧
      (∀ i, CERel S b L (acc'.insts i) (acc'.wits i)) ∧
      superNeoAccumVerifierAccepts b acc.point acc.insts
        (superNeoAccumTranscript S b L acc steps) ∧
      superNeoAccumResidualsZero S b L acc steps := by
  induction steps generalizing acc with
  | nil => exact ⟨hpt, hacc, trivial, trivial⟩
  | cons st rest ih =>
    obtain ⟨hpt₁, hacc₁, hdec₁, hres₁⟩ := superNeoAccumStep_invariant S hb L hC hB acc st hpt hacc
      (hsteps st List.mem_cons_self)
    obtain ⟨hpt₂, hacc₂, hdec₂, hres₂⟩ := ih (superNeoAccumStep S b L acc st) hpt₁ hacc₁
      (fun s hs => hsteps s (List.mem_cons_of_mem st hs))
    exact ⟨hpt₂, hacc₂, ⟨hdec₁, hdec₂⟩, ⟨hres₁, hres₂⟩⟩

/-- **Verifier transcript replay equivalence for `superNeoAccumFold`**: the prover's final
`(point, insts)` equals `superNeoAccumVerifierFold` replayed over `superNeoAccumTranscript`. -/
theorem superNeoAccumFold_verifierReplay {q s nR_in nR_wit d t K_inst k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    {C_set : Finset (Negacyclic (ZMod q) d)}
    (acc : SuperNeoAccum q C K s nR_in nR_wit d t k_dec)
    (steps : List (SuperNeoAccumStep q C K s nR_in nR_wit d t K_inst k_dec C_set)) :
    let acc' := superNeoAccumFold S b L acc steps
    (acc'.point, acc'.insts) =
      superNeoAccumVerifierFold b acc.point acc.insts
        (superNeoAccumTranscript S b L acc steps) := by
  induction steps generalizing acc with
  | nil => rfl
  | cons st rest ih =>
    simpa only [superNeoAccumFold, superNeoAccumTranscript, superNeoAccumVerifierFold,
      superNeoAccumStep] using ih (superNeoAccumStep S b L acc st)

end ConstantNormAccumulator

/-! ### Section 4: Concrete Small-Field Non-Vacuity Witnesses -/

section ConcreteWitnesses

private def toyStrongSet : Finset (Negacyclic (ZMod 7) 2) := {0, 1}

private theorem toyStrongSet_valid : StrongSamplingSet 7 2 toyStrongSet 1 := by
  refine ⟨fun c₁ hc₁ c₂ hc₂ hne => ?_, fun c hc v β hv i => ?_⟩
  · simp only [toyStrongSet, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;> simp_all
  · simp only [toyStrongSet, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · simp
    · simpa using hv i

private noncomputable def toySuperNeoCCS : CCSStructure (ZMod 7) 2 ((1 + 1) * 2) 1 where
  M _ _ j := if j.val = 0 then 1 else if j.val = 2 then -1 else 0
  f := MvPolynomial.X 0

private def toyAjtaiMat : Matrix (Fin 1) (Fin (1 + 1)) (Negacyclic (ZMod 7) 2) :=
  !![1, 1]

private def toyXGood : Fin (1 * 2) → ZMod 7 := ![1, 0]

private def toyWGood : Fin (1 * 2) → ZMod 7 := ![1, 0]

private def toyZGood : Fin ((1 + 1) * 2) → ZMod 7 := assembleWitness toyXGood toyWGood

private def toyR : Fin 2 → ZMod 7 := fun _ => 0

private def toyCGood : Fin 1 → Negacyclic (ZMod 7) 2 :=
  ajtaiCommitLin toyAjtaiMat (packNegacyclic toyZGood)

private def toyUCCS : CCSInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) 1 2 :=
  ⟨toyCGood, toyXGood⟩

private noncomputable def toyUCE : CEInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 1 2 1 :=
  ⟨toyCGood, toyXGood, toyR,
    negacyclicEvalMLE (negacyclicMatEval padMatrix (packNegacyclic toyZGood)) toyR,
    fun j =>
      negacyclicEvalMLE (negacyclicMatEval (toySuperNeoCCS.M j) (packNegacyclic toyZGood)) toyR⟩

private noncomputable def toyUIn :
    PiCCSInput 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 1 2 1 1 2 :=
  ⟨fun _ => toyUCCS, toyR, fun _ => toyUCE⟩

-- Non-degenerate small-field witness over `ZMod 7`, `d = 2`, `s = 2`, `nR_in = 1`, `nR_wit = 1`:
-- nonzero commitment `cGood ≠ 0`, positive + both negative modes of
-- `piCCSSymbolicResidual_eq_zero_iff`, plus `superNeoEvalFoldingScheme` and `neoSIMDFoldingScheme`.
private example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    letI : Nonempty {x // x ∈ toyStrongSet} := ⟨⟨0, by simp [toyStrongSet]⟩⟩
    let L := ajtaiCommitLin toyAjtaiMat
    let L_simd : (Fin ((1 + 1) * 2) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2]
        (Fin 4 → Negacyclic (ZMod 7) 2) := LinearMap.id
    let zBadNorm : Fin ((1 + 1) * 2) → ZMod 7 := ![2, 0, 2, 0]
    let zBadSat : Fin ((1 + 1) * 2) → ZMod 7 := ![1, 0, 0, 0]
    toyCGood ≠ 0 ∧
      piCCSSymbolicResidual toySuperNeoCCS 2 toyUIn (fun _ => toyZGood) = 0 ∧
      piCCSSymbolicResidual toySuperNeoCCS 2 toyUIn (fun _ => zBadNorm) ≠ 0 ∧
      piCCSSymbolicResidual toySuperNeoCCS 2 toyUIn (fun _ => zBadSat) ≠ 0 ∧
      (superNeoEvalFoldingScheme toySuperNeoCCS L toyR toyStrongSet).FoldingComplete ∧
      (superNeoEvalFoldingScheme toySuperNeoCCS L toyR toyStrongSet).FoldingSoundness
        ((1 : ℝ≥0) / (toyStrongSet.card : ℝ≥0)) ∧
      (neoSIMDFoldingScheme toySuperNeoCCS.M toyR L_simd toyStrongSet).FoldingComplete ∧
      (neoSIMDFoldingScheme toySuperNeoCCS.M toyR L_simd toyStrongSet).FoldingSoundness
        ((1 : ℝ≥0) / (toyStrongSet.card : ℝ≥0)) := by
  have hcNe' : (toyCGood 0).coeffs 0 ≠ 0 := by decide
  have hsat' : ∑ j : Fin ((1 + 1) * 2),
      (if j.val = 0 then (1 : ZMod 7) else if j.val = 2 then -1 else 0) * toyZGood j = 0 := by
    decide
  have hnorm' : ∀ p : Fin ((1 + 1) * 2), |(toyZGood p).valMinAbs| < (2 : ℕ) := by decide
  have hbadSat' : ∑ j : Fin ((1 + 1) * 2),
      (if j.val = 0 then (1 : ZMod 7) else if j.val = 2 then -1 else 0) *
        (![1, 0, 0, 0] : Fin ((1 + 1) * 2) → ZMod 7) j ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Nonempty {x // x ∈ toyStrongSet} := ⟨⟨0, by simp [toyStrongSet]⟩⟩
  let L := ajtaiCommitLin toyAjtaiMat
  let L_simd : (Fin ((1 + 1) * 2) → Negacyclic (ZMod 7) 2) →ₗ[Negacyclic (ZMod 7) 2]
      (Fin 4 → Negacyclic (ZMod 7) 2) := LinearMap.id
  refine ⟨fun h0 => hcNe' (congrArg (fun v => (v 0).coeffs 0) h0), ?_, ?_, ?_,
    superNeoEvalFoldingScheme_complete toySuperNeoCCS L toyR toyStrongSet,
    superNeoEvalFoldingScheme_soundness toySuperNeoCCS L toyR toyStrongSet_valid,
    neoSIMDFoldingScheme_complete toySuperNeoCCS.M toyR L_simd toyStrongSet,
    neoSIMDFoldingScheme_soundness toySuperNeoCCS.M toyR L_simd toyStrongSet_valid⟩
  · exact piCCSSymbolicResidual_eq_zero_of_sat toySuperNeoCCS (by omega : 0 < 2) toyUIn
      (fun _ => toyZGood) (fun _ _ => by simpa only [toySuperNeoCCS, MvPolynomial.eval_X, ccsMatVec]
        using hsat') (fun _ => hnorm') (fun _ => rfl) (fun _ _ => rfl)
  · intro h0
    have hnorm := ((piCCSSymbolicResidual_eq_zero_iff toySuperNeoCCS (by decide)
      (by omega : 0 < 2) toyUIn (fun _ => ![2, 0, 2, 0])).mp h0).2.1 0 0
    have hval : (2 : ZMod 7).valMinAbs = 2 := rfl
    norm_num [hval] at hnorm
  · intro h0
    have hs := ((piCCSSymbolicResidual_eq_zero_iff toySuperNeoCCS (by decide)
      (by omega : 0 < 2) toyUIn (fun _ => ![1, 0, 0, 0])).mp h0).1 0 (fun _ => false)
    simp only [toySuperNeoCCS, MvPolynomial.eval_X, ccsMatVec] at hs
    exact hbadSat' hs

-- Direct concrete witness of `superNeoInteractiveReduction_complete`,
-- `superNeo_verifier_extract_bound` (on the honest prover), `superNeoAccumFold_invariant`, and
-- `superNeoAccumFold_verifierReplay` over `ZMod 7`, `d = 2`, `b = 2`, `k_dec = 2`, `K_inst = 1`.
private example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    letI : Nonempty {x // x ∈ toyStrongSet} := ⟨⟨0, by simp [toyStrongSet]⟩⟩
    let L := ajtaiCommitLin toyAjtaiMat
    let acc : SuperNeoAccum 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 1 1 2 1 2 :=
      ⟨toyR, fun _ => toyUCE, fun _ => toyZGood⟩
    let c1 : {c : Negacyclic (ZMod 7) 2 // c ∈ toyStrongSet} := ⟨1, by simp [toyStrongSet]⟩
    let st : SuperNeoAccumStep 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 1 1 2 1 1 2
        toyStrongSet := ⟨fun _ => toyUCCS, fun _ => toyWGood, toyR, fun _ => c1⟩
    let acc2 := superNeoAccumFold toySuperNeoCCS 2 L acc [st, st]
    let R := superNeoInteractiveReduction (C := Fin 1 → Negacyclic (ZMod 7) 2) (K := ZMod 7)
      (K_inst := 1) (k_inst := 2) (k_dec := 2) toySuperNeoCCS 2 (by decide) L toyStrongSet
    let P_hon : Unit → ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          (superNeoSpec 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 2 1 1 2 2 toyStrongSet)
          (Fin 2 → Fin ((1 + 1) * 2) → ZMod 7)) :=
      fun _ => do
        let st ← R.prover toyUIn ⟨fun _ => toyWGood, fun _ => toyZGood⟩
        ProverStrategy.bindLeaf _ st fun _ p => pure p.2
    R.Complete World.plain (piCCSInputRel toySuperNeoCCS 2 L)
        (fun us zs => ∀ i : Fin 2, CERel toySuperNeoCCS 2 L (us i) (zs i)) 0 ∧
      ((PMF.pure ()).bind fun x =>
        (World.plain.eval (R.verifier.execute toyUIn (P_hon x))).map fun e => (x, e)).toOuterMeasure
        {p | ∃ us, p.2.output = some us ∧
          ∀ i, CERel toySuperNeoCCS 2 L (us i) (p.2.result i)} ≤
        extractProb (PMF.pure ()) (superNeoExtractor toySuperNeoCCS 2 (by decide) toyAjtaiMat
            toyStrongSet_valid (fun _ => toyUIn) P_hon)
          (fun _ w => piCCSInputRel toySuperNeoCCS 2 L toyUIn w) +
          piCCSError (ZMod 7) toySuperNeoCCS 2 1 2 2 +
          ((1 + 2 : ℕ) : ℝ≥0∞) / (toyStrongSet.card : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞)⁻¹ +
          (superNeoCollisionFinder toySuperNeoCCS 2 (by decide) toyAjtaiMat toyStrongSet_valid
            (PMF.pure ()) (fun _ => toyUIn) P_hon 1).toOuterMeasure
            {v | ModuleSIS.IsSolution (toyAjtaiMat.map Negacyclic.coeffs)
              (4 * 1 * (2 * 2 ^ 2 - 1)) v} ∧
      (∀ i, CERel toySuperNeoCCS 2 L (acc2.insts i) (acc2.wits i)) ∧
      superNeoAccumVerifierAccepts 2 acc.point acc.insts
        (superNeoAccumTranscript toySuperNeoCCS 2 L acc [st, st]) ∧
      superNeoAccumResidualsZero toySuperNeoCCS 2 L acc [st, st] ∧
      (acc2.point, acc2.insts) =
        superNeoAccumVerifierFold 2 acc.point acc.insts
          (superNeoAccumTranscript toySuperNeoCCS 2 L acc [st, st]) := by
  have hnorm : ∀ p : Fin ((1 + 1) * 2), |(toyZGood p).valMinAbs| < (2 : ℕ) := by decide
  have hsat' : ∑ j : Fin ((1 + 1) * 2),
      (if j.val = 0 then (1 : ZMod 7) else if j.val = 2 then -1 else 0) * toyZGood j = 0 := by
    decide
  have hB : (1 + 2) * 1 * (2 - 1) < 2 ^ 2 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Nonempty {x // x ∈ toyStrongSet} := ⟨⟨0, by simp [toyStrongSet]⟩⟩
  let L := ajtaiCommitLin toyAjtaiMat
  let acc : SuperNeoAccum 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 1 1 2 1 2 :=
    ⟨toyR, fun _ => toyUCE, fun _ => toyZGood⟩
  let c1 : {c : Negacyclic (ZMod 7) 2 // c ∈ toyStrongSet} := ⟨1, by simp [toyStrongSet]⟩
  let st : SuperNeoAccumStep 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 1 1 2 1 1 2
      toyStrongSet := ⟨fun _ => toyUCCS, fun _ => toyWGood, toyR, fun _ => c1⟩
  have hacc : ∀ i, CERel toySuperNeoCCS 2 L (acc.insts i) (acc.wits i) := fun _ =>
    ⟨rfl, (projInLin_packNegacyclic_assembleWitness toyXGood toyWGood).symm, hnorm, rfl,
      fun _ => rfl⟩
  have hccs : CCSRel toySuperNeoCCS 2 L toyUCCS toyWGood :=
    ⟨rfl, hnorm, fun _ => by
      simpa only [toySuperNeoCCS, MvPolynomial.eval_X, ccsMatVec, toyUCCS, toyZGood] using hsat'⟩
  have hinv := superNeoAccumFold_invariant toySuperNeoCCS (by omega : 1 ≤ 2) L toyStrongSet_valid
    hB acc [st, st] (fun _ => rfl) hacc (fun s hs _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact hccs)
  exact ⟨superNeoInteractiveReduction_complete toySuperNeoCCS (by omega : 1 ≤ 2) (by decide) L
      toyStrongSet_valid hB,
    superNeo_verifier_extract_bound toySuperNeoCCS (by decide) (by omega : 1 ≤ 2) (by decide)
      toyAjtaiMat toyStrongSet_valid (PMF.pure ()) (fun _ => toyUIn) (fun _ _ _ => rfl) _
      (by omega : 1 ≤ 1),
    hinv.2.1, hinv.2.2.1, hinv.2.2.2,
    superNeoAccumFold_verifierReplay toySuperNeoCCS 2 L acc [st, st]⟩

end ConcreteWitnesses

end Cslib.Crypto.Protocols.Neo
