/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.RbrKnowledge
public import CslibFrontier.Crypto.Protocols.Neo.InteractiveReductions
public import CslibFrontier.Crypto.Protocols.Neo.PayPerBitAjtai

import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Ring

/-!
# SuperNeo Folding Reductions: `Π_RLC` and `Π_DEC`

Formalizes the random linear combination reduction `Π_RLC` and base-`b` decomposition reduction
`Π_DEC` as formalization steps toward Nguyen & Setty (CRYPTO 2026), *Neo and SuperNeo:
Post-Quantum Folding with Pay-per-Bit Costs over Small Fields* ([NguyenSetty2026], IACR ePrint
2026/242, Sections 7.4–7.5 and Appendices B.3–B.4). Throughout this file, Section 7's general
`η`-th cyclotomic ring `R_B = B[X]/(Φ(X))` and four-field tower `F ⊆ L = F_{q^τ} ⊆ A` are
specialized to the negacyclic ring `Φ(X) = X^d + 1` (`Negacyclic (ZMod q) d`, matching Section 8.1
rather than the trinomial cyclotomic rings of Sections 8.2–8.3) and `τ = 1` (`L = F = ZMod q`,
`A = K`).

## Scope

1. **Random linear combination reduction `Π_RLC` (Section 7.4 & Appendix B.3, pp. 32, 48–54)**:
   - Builds `piRLCReduction` on `Cslib.Interactive.Reduction` and proves perfect completeness
     (`piRLC_complete`, `0` error; step toward Lemma 11).
   - Proves deterministic special-set witness extraction (`piRLC_extract_of_specialSet`, Eqs.
     (19)–(33)) and explicit relaxed-binding / `ModuleSIS.IsSolution` collision extraction at norm
     `4 * T * (2 * B - 1) ≤ 8 * T * B` (`piRLC_collision_to_relaxedBinding`,
     `piRLC_collision_to_moduleSIS`, computable `piRLCCollisionVec`, Eqs. (35)–(38)).
   - Proves the two explicit-extractor weak-reduction steps toward Lemma 8:
     `piRLC_extract_bound` (explicit idealized `PMF.filter` extractor `piRLCWitExtractor` with
     additive loss `ℓ / |C_set|`) and `piRLC_uniqueness_le_collisionFinder` (for any fixed matrix
     `A` and uniqueness adversary `adv`, uniqueness failure is bounded by the explicit
     `piRLCCollisionFinder` finding a `ModuleSIS.IsSolution` via `piRLCCollisionVec`, with no
     `Classical.choose` and no vacuous unbounded-adversary hypothesis). Note that
     `piRLCWitExtractor` uses noncomputable `PMF.filter` via `coordWiseExtractor`; replacing it
     with an expected-PPT extractor and proving `Solver.IsPPT` against `Cslib.Crypto.ModuleSIS`
     remains open on `#18398`.
2. **Decomposition reduction `Π_DEC` (Section 7.5 & Appendix B.4, pp. 33, 54–56)**:
   - Builds `piDECReduction` on `Cslib.Interactive.Reduction` and proves perfect completeness
     (`piDEC_complete`), zero-error `Verifier.RbrKnowledgeSound` (`piDEC_rbrKnowledgeSound`), and
     zero-error straight-line `Verifier.KnowledgeSound` (`piDEC_knowledgeSound`) for every `1 ≤ b`
     (steps toward Theorem 13).

## References

* [W. Nguyen and S. Setty, *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over
  Small Fields*][NguyenSetty2026], IACR ePrint 2026/242 (CRYPTO 2026), Sections 7.4–7.5 and
  Appendices B.3–B.4.
-/

public section

namespace Cslib.Crypto.Protocols.Neo

open Cslib Cslib.BitString Cslib.Crypto Cslib.Interactive Cslib.Interactive.Spec Cslib.Probability
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Section 1: Random Linear Combination Reduction `Π_RLC` (Section 7.4, Lemmas 8 & 11) -/

section PiRLC

/-- Input instance bundle for `Π_RLC` ([NguyenSetty2026], Section 7.4, p. 32): `ℓ` evaluation
instances `CEInstance` sharing a common evaluation point `point : Fin s → K`. -/
structure PiRLCInput (q : ℕ) (C K : Type*) [CommRing K] (s nR_in d t ℓ : ℕ) where
  /-- Common multilinear evaluation point `r ∈ K^s`. -/
  point : Fin s → K
  /-- Component `CEInstance`s `u_1, ..., u_ℓ`. -/
  insts : Fin ℓ → CEInstance q C K s nR_in d t

/-- Input relation `CE(b, L)^ℓ` for `Π_RLC` ([NguyenSetty2026], Section 4 & Section 7.4,
pp. 21, 32): all `ℓ` instances share `u.point` and satisfy `CERel S b L`. -/
@[expose] def piRLCInputRel {q s nR_in nR_wit d t ℓ : ℕ} {C K : Type*} [AddCommGroup C]
    [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (u : PiRLCInput q C K s nR_in d t ℓ)
    (zs : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q) : Prop :=
  (∀ i : Fin ℓ, (u.insts i).point = u.point) ∧
    ∀ i : Fin ℓ, CERel S b L (u.insts i) (zs i)

/-- Commitment projection `ϕ : PiRLCInput → (Fin ℓ → C)` used in Strong–Weak Composition
([NguyenSetty2026], Lemmas 7–8, pp. 31–32). -/
@[expose] def piRLCCommProj {q s nR_in d t ℓ : ℕ} {C K : Type*} [CommRing K]
    (u : PiRLCInput q C K s nR_in d t ℓ) : Fin ℓ → C :=
  fun i => (u.insts i).comm

/-- Protocol specification for `Π_RLC`: a single verifier challenge vector `ρ : Fin ℓ → C_set`. -/
abbrev piRLCSpec (q d : ℕ) (C_set : Finset (Negacyclic (ZMod q) d)) (ℓ : ℕ) : Spec :=
  [.verifier (Fin ℓ → {x // x ∈ C_set})]

/-- **Random linear combination interactive reduction `Π_RLC`** ([NguyenSetty2026], Section 7.4,
p. 32) on `Cslib.Interactive.Reduction`: verifier samples uniform `ρ ← C_set^ℓ` and combines
instances via `combineCEInstance`; prover combines witnesses via `combineCEWitness`. -/
@[expose] noncomputable def piRLCReduction {q s nR_in nR_wit d t ℓ : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (C_set : Finset (Negacyclic (ZMod q) d)) [Nonempty {x // x ∈ C_set}] :
    Reduction OracleSpec.empty OracleSpec.empty (piRLCSpec q d C_set ℓ)
      (PiRLCInput q C K s nR_in d t ℓ) (Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q)
      (CEInstance q C K s nR_in d t) (Fin ((nR_in + nR_wit) * d) → ZMod q) where
  prover u zs := pure (fun ρ =>
    let ρ' : Fin ℓ → Negacyclic (ZMod q) d := fun i => (ρ i).val
    pure (combineCEInstance ρ' u.point u.insts, combineCEWitness ρ' zs))
  verifier :=
    { samplers := (ProbComp.uniform (Fin ℓ → {x // x ∈ C_set}), ())
      decide := fun u c =>
        pure (some (combineCEInstance (fun i => (c.1 i).val) u.point u.insts)) }

/-- **Completeness of `Π_RLC`** (step toward [NguyenSetty2026], Section 7.4 & Appendix B.3 Lemma 11,
pp. 32, 48–49): when `C_set` is a `StrongSamplingSet` with expansion factor `T` satisfying
`ℓ * T * (b - 1) < B`, `piRLCReduction` is perfectly complete (`0` error) from `CE(b, L)^ℓ` to
`CE(B, L)`. -/
theorem piRLC_complete {q s nR_in nR_wit d t ℓ T b B : ℕ} {C K : Type} [AddCommGroup C]
    [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C}
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T) (hB : ℓ * T * (b - 1) < B) :
    (piRLCReduction (C := C) (K := K) (s := s) (nR_in := nR_in) (nR_wit := nR_wit) (t := t)
      (ℓ := ℓ) C_set).Complete World.plain
      (piRLCInputRel S b L) (CERel S B L) 0 := by
  intro u zs ⟨hpt, hsat⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [piRLCReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun ρ => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨rfl, ceRel_linearCombo _ u.point u.insts zs hpt hsat
        (combineCEWitness_norm_lt_of_strongSamplingSet hC _ (fun i => (ρ i).property)
          zs (fun i p => (hsat i).norm_lt p) hB)⟩

private noncomputable def piRLCExtractPack {q nR d ℓ T : ℕ}
    {C_set : Finset (Negacyclic (ZMod q) d)}
    (hC : StrongSamplingSet q d C_set T)
    (ρ : Fin ℓ → {x // x ∈ C_set}) (ρs : Fin ℓ → Fin ℓ → {x // x ∈ C_set})
    (hSS : IsSpecialSet ρ ρs)
    (z : Fin (nR * d) → ZMod q) (zs : Fin ℓ → Fin (nR * d) → ZMod q) :
    Fin ℓ → Fin nR → Negacyclic (ZMod q) d := fun i =>
  let hu := hC.diff_isUnit (ρ i).val (ρ i).property (ρs i i).val (ρs i i).property
    (fun h => (hSS i).1 (Subtype.ext h))
  ((hu.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) : Negacyclic (ZMod q) d) •
    (packNegacyclic z - packNegacyclic (zs i))

/-- Extract unpacked witnesses `z_i = unpack((ρ_i - ρ_i^{(i)})⁻¹ • (pack(z) - pack(z^{(i)})))`
from a special-set tuple of `Π_RLC` transcripts ([NguyenSetty2026], Appendix B.3, p. 49). -/
noncomputable def piRLCExtractWitness {q nR d ℓ T : ℕ} {C_set : Finset (Negacyclic (ZMod q) d)}
    (hC : StrongSamplingSet q d C_set T)
    (ρ : Fin ℓ → {x // x ∈ C_set}) (ρs : Fin ℓ → Fin ℓ → {x // x ∈ C_set})
    (hSS : IsSpecialSet ρ ρs)
    (z : Fin (nR * d) → ZMod q) (zs : Fin ℓ → Fin (nR * d) → ZMod q) :
    Fin ℓ → Fin (nR * d) → ZMod q := fun i =>
  unpackNegacyclic (piRLCExtractPack hC ρ ρs hSS z zs i)

private theorem sum_sub_of_differsAt {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {ℓ : ℕ} {i : Fin ℓ} {a b : Fin ℓ → R} (h : DiffersAt i a b) (v : Fin ℓ → M) :
    (∑ j : Fin ℓ, a j • v j) - (∑ j : Fin ℓ, b j • v j) = (a i - b i) • v i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [sub_smul]
  · intro j _ hj; rw [h.2 j hj, sub_self]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem sum_mapPoly_sub_of_differsAt {q d ℓ : ℕ} {K : Type*} [CommRing K]
    [Algebra (ZMod q) K] {i : Fin ℓ} {a b : Fin ℓ → Negacyclic (ZMod q) d}
    (h : DiffersAt i a b) (v : Fin ℓ → Negacyclic K d) :
    (∑ j : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (a j) * v j) -
        (∑ j : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (b j) * v j) =
      Negacyclic.mapPoly (algebraMap (ZMod q) K) (a i - b i) * v i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [map_sub, sub_mul]
  · intro j _ hj; rw [h.2 j hj, sub_self]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem negacyclicEvalMLE_matEval_sub_smul {q s nR d : ℕ} {K : Type*} [CommRing K]
    [Algebra (ZMod q) K] (M : (Fin s → Bool) → Fin (nR * d) → ZMod q)
    (c : Negacyclic (ZMod q) d) (u v : Fin nR → Negacyclic (ZMod q) d) (r : Fin s → K) :
    negacyclicEvalMLE (negacyclicMatEval M (c • (u - v))) r =
      Negacyclic.mapPoly (algebraMap (ZMod q) K) c *
        (negacyclicEvalMLE (negacyclicMatEval M u) r -
          negacyclicEvalMLE (negacyclicMatEval M v) r) := by
  have hmat : negacyclicMatEval M (c • (u - v)) =
      fun x => c * negacyclicMatEval M u x + (-c) * negacyclicMatEval M v x := by
    funext x
    simp only [negacyclicMatEval, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 := ringEvalMLEWith_linearCombo (A := K) (Negacyclic.mapPoly (algebraMap (ZMod q) K))
    ![c, -c] ![negacyclicMatEval M u, negacyclicMatEval M v] r
  have hmat' :
      (fun x => ∑ i : Fin 2, (![c, -c] i) *
        (![negacyclicMatEval M u, negacyclicMatEval M v] i) x) =
        negacyclicMatEval M (c • (u - v)) := by
    rw [hmat]; funext x; simp [Fin.sum_univ_two]
  rw [negacyclicEvalMLE, ← hmat', h2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
    negacyclicEvalMLE]
  ring

private theorem packNegacyclic_sub_norm_lt {q nR d B : ℕ} {z z' : Fin (nR * d) → ZMod q}
    (hz : ∀ p, |(z p).valMinAbs| < B) (hz' : ∀ p, |(z' p).valMinAbs| < B)
    (j : Fin nR) (r : Fin d) :
    |(((packNegacyclic z - packNegacyclic z') j).coeffs r).valMinAbs| < (2 * B : ℕ) := by
  have hsub : ((packNegacyclic z - packNegacyclic z') j).coeffs r =
      (packNegacyclic z j).coeffs r - (packNegacyclic z' j).coeffs r := by simp
  rw [hsub]
  have h1 := hz (finProdFinEquiv (j, r))
  have h2 := hz' (finProdFinEquiv (j, r))
  have hle := Cslib.ForMathlib.ZMod.abs_valMinAbs_sub_le ((packNegacyclic z j).coeffs r)
    ((packNegacyclic z' j).coeffs r)
  simp only [packNegacyclic, Negacyclic.coeffs_ofCoeffs, unflattenPolyVec] at hle ⊢
  have htwo : ((2 * B : ℕ) : ℤ) = (B : ℤ) + (B : ℤ) := by push_cast; ring
  linarith

/-- **Special-set witness extraction for `Π_RLC`** ([NguyenSetty2026], Appendix B.3, Eqs. (19)–(33),
pp. 50–52): from `ℓ + 1` accepting `CE(B, L)` transcripts on a special set `(ρ, ρ_1, ..., ρ_ℓ) ∈
SS(C_set, ℓ)`, `piRLCExtractWitness` recovers valid witnesses in `CE(q / 2 + 1, L)^ℓ`. -/
theorem piRLC_extract_of_specialSet {q s nR_in nR_wit d t ℓ T B : ℕ} [NeZero q]
    {C K : Type*} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C}
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    {u : PiRLCInput q C K s nR_in d t ℓ} (hpt : ∀ i, (u.insts i).point = u.point)
    {ρ : Fin ℓ → {x // x ∈ C_set}} {ρs : Fin ℓ → Fin ℓ → {x // x ∈ C_set}}
    (hSS : IsSpecialSet ρ ρs)
    {z : Fin ((nR_in + nR_wit) * d) → ZMod q}
    {zs : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hbase : CERel S B L (combineCEInstance (fun i => (ρ i).val) u.point u.insts) z)
    (hfork : ∀ i : Fin ℓ,
      CERel S B L (combineCEInstance (fun j => (ρs i j).val) u.point u.insts) (zs i)) :
    piRLCInputRel S (q / 2 + 1) L u (piRLCExtractWitness hC ρ ρs hSS z zs) := by
  refine ⟨hpt, fun i => ?_⟩
  have hdiff : DiffersAt i (fun j => (ρ j).val) (fun j => (ρs i j).val) :=
    ⟨fun h => (hSS i).1 (Subtype.ext h), fun j hj => congrArg Subtype.val ((hSS i).2 j hj)⟩
  let hu := hC.diff_isUnit (ρ i).val (ρ i).property (ρs i i).val (ρs i i).property hdiff.1
  let invΔ : Negacyclic (ZMod q) d := ((hu.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) : _)
  have hinvΔ : invΔ * ((ρ i).val - (ρs i i).val) = 1 := by
    simp [invΔ]
  have hpack : packNegacyclic (piRLCExtractWitness hC ρ ρs hSS z zs i) =
      invΔ • (packNegacyclic z - packNegacyclic (zs i)) := by
    simp [piRLCExtractWitness, piRLCExtractPack, invΔ]
  refine
    { comm_eq := ?_
      pubIn_eq := ?_
      norm_lt := fun p => by
        have hle := ZMod.natAbs_valMinAbs_le (piRLCExtractWitness hC ρ ρs hSS z zs i p)
        rw [← Int.natCast_natAbs]; exact_mod_cast (Nat.lt_succ_of_le hle)
      evalFlat_eq := ?_
      evalMat_eq := fun j => ?_ }
  · rw [hpack, map_smul, map_sub, ← hbase.comm_eq, ← (hfork i).comm_eq]
    dsimp only [combineCEInstance]
    rw [sum_sub_of_differsAt hdiff, smul_smul, hinvΔ, one_smul]
  · rw [hpack, map_smul, map_sub, ← hbase.pubIn_eq, ← (hfork i).pubIn_eq]
    dsimp only [combineCEInstance]
    simp only [packNegacyclic_unpackNegacyclic]
    rw [sum_sub_of_differsAt hdiff, smul_smul, hinvΔ, one_smul]
  · have hbF : negacyclicEvalMLE (negacyclicMatEval padMatrix (packNegacyclic z)) u.point =
        ∑ a : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (ρ a).val *
          (u.insts a).evalFlat := hbase.evalFlat_eq.symm
    have hfF :
        negacyclicEvalMLE (negacyclicMatEval padMatrix (packNegacyclic (zs i))) u.point =
          ∑ a : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (ρs i a).val *
            (u.insts a).evalFlat := (hfork i).evalFlat_eq.symm
    rw [hpack, hpt i, negacyclicEvalMLE_matEval_sub_smul, hbF, hfF]
    rw [sum_mapPoly_sub_of_differsAt hdiff, ← mul_assoc, ← map_mul, hinvΔ, map_one, one_mul]
  · have hbM : negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic z)) u.point =
        ∑ a : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (ρ a).val *
          (u.insts a).evalMat j := (hbase.evalMat_eq j).symm
    have hfM : negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic (zs i))) u.point =
        ∑ a : Fin ℓ, Negacyclic.mapPoly (algebraMap (ZMod q) K) (ρs i a).val *
          (u.insts a).evalMat j := ((hfork i).evalMat_eq j).symm
    rw [hpack, hpt i, negacyclicEvalMLE_matEval_sub_smul, hbM, hfM]
    rw [sum_mapPoly_sub_of_differsAt hdiff, ← mul_assoc, ← map_mul, hinvΔ, map_one, one_mul]

private theorem piRLC_collision_to_relaxedBinding_at {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    {u₁ u₂ : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ}
    (hcomm : piRLCCommProj u₁ = piRLCCommProj u₂)
    {ρ₁ ρ₂ : Fin ℓ → {x // x ∈ C_set}} {ρs₁ ρs₂ : Fin ℓ → Fin ℓ → {x // x ∈ C_set}}
    (hSS₁ : IsSpecialSet ρ₁ ρs₁) (hSS₂ : IsSpecialSet ρ₂ ρs₂)
    {z₁ z₂ : Fin ((nR_in + nR_wit) * d) → ZMod q}
    {zs₁ zs₂ : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hbase₁ : CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun i => (ρ₁ i).val) u₁.point u₁.insts) z₁)
    (hfork₁ : ∀ i, CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun j => (ρs₁ i j).val) u₁.point u₁.insts) (zs₁ i))
    (hbase₂ : CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun i => (ρ₂ i).val) u₂.point u₂.insts) z₂)
    (hfork₂ : ∀ i, CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun j => (ρs₂ i j).val) u₂.point u₂.insts) (zs₂ i))
    {i : Fin ℓ}
    (hi : piRLCExtractWitness hC ρ₁ ρs₁ hSS₁ z₁ zs₁ i ≠
      piRLCExtractWitness hC ρ₂ ρs₂ hSS₂ z₂ zs₂ i) :
    let Δ₁ := (ρ₁ i).val - (ρs₁ i i).val
    let Δ₂ := (ρ₂ i).val - (ρs₂ i i).val
    let v₁ := packNegacyclic z₁ - packNegacyclic (zs₁ i)
    let v₂ := packNegacyclic z₂ - packNegacyclic (zs₂ i)
    IsRelaxedBindingCollision A (2 * B) C_set (u₁.insts i).comm Δ₁ Δ₂ v₁ v₂ := by
  have hd₁ : DiffersAt i (fun j => (ρ₁ j).val) (fun j => (ρs₁ i j).val) :=
    ⟨fun h => (hSS₁ i).1 (Subtype.ext h), fun j hj => congrArg Subtype.val ((hSS₁ i).2 j hj)⟩
  have hd₂ : DiffersAt i (fun j => (ρ₂ j).val) (fun j => (ρs₂ i j).val) :=
    ⟨fun h => (hSS₂ i).1 (Subtype.ext h), fun j hj => congrArg Subtype.val ((hSS₂ i).2 j hj)⟩
  have hdiffComm : ∀ {u : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ}
      {ρ : Fin ℓ → {x // x ∈ C_set}} {ρs : Fin ℓ → Fin ℓ → {x // x ∈ C_set}}
      {z : Fin ((nR_in + nR_wit) * d) → ZMod q} {zs : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q},
      DiffersAt i (fun j => (ρ j).val) (fun j => (ρs i j).val) →
      CERel S B (ajtaiCommitLin A) (combineCEInstance (fun j => (ρ j).val) u.point u.insts) z →
      CERel S B (ajtaiCommitLin A)
        (combineCEInstance (fun j => (ρs i j).val) u.point u.insts) (zs i) →
      ((ρ i).val - (ρs i i).val) • (u.insts i).comm =
        ajtaiCommit A (packNegacyclic z - packNegacyclic (zs i)) := by
    intro u ρ ρs z zs hd hb hf
    rw [← sum_sub_of_differsAt hd (fun j => (u.insts j).comm)]
    change (combineCEInstance (fun j => (ρ j).val) u.point u.insts).comm -
        (combineCEInstance (fun j => (ρs i j).val) u.point u.insts).comm =
      ajtaiCommitLin A (packNegacyclic z - packNegacyclic (zs i))
    rw [hb.comm_eq, hf.comm_eq, map_sub]
  have hc₁ : ((ρ₁ i).val - (ρs₁ i i).val) • (u₁.insts i).comm =
      ajtaiCommit A (packNegacyclic z₁ - packNegacyclic (zs₁ i)) :=
    hdiffComm hd₁ hbase₁ (hfork₁ i)
  have hc₂ : ((ρ₂ i).val - (ρs₂ i i).val) • (u₁.insts i).comm =
      ajtaiCommit A (packNegacyclic z₂ - packNegacyclic (zs₂ i)) := by
    have hcEq : (u₁.insts i).comm = (u₂.insts i).comm := congrFun hcomm i
    rw [hcEq]
    exact hdiffComm hd₂ hbase₂ (hfork₂ i)
  have hcross : ((ρ₁ i).val - (ρs₁ i i).val) • (packNegacyclic z₂ - packNegacyclic (zs₂ i)) ≠
      ((ρ₂ i).val - (ρs₂ i i).val) • (packNegacyclic z₁ - packNegacyclic (zs₁ i)) := by
    intro heq
    apply hi
    have hu₁ := hC.diff_isUnit (ρ₁ i).val (ρ₁ i).property (ρs₁ i i).val (ρs₁ i i).property hd₁.1
    have hu₂ := hC.diff_isUnit (ρ₂ i).val (ρ₂ i).property (ρs₂ i i).val (ρs₂ i i).property hd₂.1
    let inv₁ : Negacyclic (ZMod q) d := ((hu₁.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) : _)
    let inv₂ : Negacyclic (ZMod q) d := ((hu₂.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) : _)
    have hinv₁ : inv₁ * ((ρ₁ i).val - (ρs₁ i i).val) = 1 := by
      simp [inv₁]
    have hinv₂ : inv₂ * ((ρ₂ i).val - (ρs₂ i i).val) = 1 := by
      simp [inv₂]
    have hpackEq : piRLCExtractPack hC ρ₁ ρs₁ hSS₁ z₁ zs₁ i =
        piRLCExtractPack hC ρ₂ ρs₂ hSS₂ z₂ zs₂ i := by
      simp only [piRLCExtractPack]
      have hscale := congrArg (fun v => (inv₁ * inv₂) • v) heq
      have hL : (inv₁ * inv₂) •
          (((ρ₁ i).val - (ρs₁ i i).val) • (packNegacyclic z₂ - packNegacyclic (zs₂ i))) =
          inv₂ • (packNegacyclic z₂ - packNegacyclic (zs₂ i)) := by
        rw [smul_smul, mul_assoc, mul_comm inv₂, ← mul_assoc, hinv₁, one_mul]
      have hR : (inv₁ * inv₂) •
          (((ρ₂ i).val - (ρs₂ i i).val) • (packNegacyclic z₁ - packNegacyclic (zs₁ i))) =
          inv₁ • (packNegacyclic z₁ - packNegacyclic (zs₁ i)) := by
        rw [smul_smul, mul_assoc, hinv₂, mul_one]
      rw [hL, hR] at hscale
      exact hscale.symm
    exact congrArg unpackNegacyclic hpackEq
  exact ⟨⟨(ρ₁ i).val, (ρ₁ i).property, (ρs₁ i i).val, (ρs₁ i i).property, rfl⟩,
    ⟨(ρ₂ i).val, (ρ₂ i).property, (ρs₂ i i).val, (ρs₂ i i).property, rfl⟩,
    hc₁, hc₂, packNegacyclic_sub_norm_lt hbase₁.norm_lt (hfork₁ i).norm_lt,
    packNegacyclic_sub_norm_lt hbase₂.norm_lt (hfork₂ i).norm_lt, hcross⟩

/-- **Appendix B.3 Collision-to-Relaxed-Binding Reduction** ([NguyenSetty2026], Appendix B.3,
Eqs. (35)–(38), pp. 52–54): if two valid special-set extractions on instances sharing commitments
produce distinct witnesses `w₁ ≠ w₂`, then at some coordinate `i` the differences
`(c_i, Δ₁, Δ₂, v₁, v₂)` form a `(2 * B, C_set)`-relaxed binding collision for `ajtaiCommit A`. -/
theorem piRLC_collision_to_relaxedBinding {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    {u₁ u₂ : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ}
    (hcomm : piRLCCommProj u₁ = piRLCCommProj u₂)
    {ρ₁ ρ₂ : Fin ℓ → {x // x ∈ C_set}} {ρs₁ ρs₂ : Fin ℓ → Fin ℓ → {x // x ∈ C_set}}
    (hSS₁ : IsSpecialSet ρ₁ ρs₁) (hSS₂ : IsSpecialSet ρ₂ ρs₂)
    {z₁ z₂ : Fin ((nR_in + nR_wit) * d) → ZMod q}
    {zs₁ zs₂ : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hbase₁ : CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun i => (ρ₁ i).val) u₁.point u₁.insts) z₁)
    (hfork₁ : ∀ i, CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun j => (ρs₁ i j).val) u₁.point u₁.insts) (zs₁ i))
    (hbase₂ : CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun i => (ρ₂ i).val) u₂.point u₂.insts) z₂)
    (hfork₂ : ∀ i, CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun j => (ρs₂ i j).val) u₂.point u₂.insts) (zs₂ i))
    (hne : piRLCExtractWitness hC ρ₁ ρs₁ hSS₁ z₁ zs₁ ≠
      piRLCExtractWitness hC ρ₂ ρs₂ hSS₂ z₂ zs₂) :
    ∃ i : Fin ℓ,
      let Δ₁ := (ρ₁ i).val - (ρs₁ i i).val
      let Δ₂ := (ρ₂ i).val - (ρs₂ i i).val
      let v₁ := packNegacyclic z₁ - packNegacyclic (zs₁ i)
      let v₂ := packNegacyclic z₂ - packNegacyclic (zs₂ i)
      IsRelaxedBindingCollision A (2 * B) C_set (u₁.insts i).comm Δ₁ Δ₂ v₁ v₂ := by
  have hex : ∃ i : Fin ℓ, piRLCExtractWitness hC ρ₁ ρs₁ hSS₁ z₁ zs₁ i ≠
      piRLCExtractWitness hC ρ₂ ρs₂ hSS₂ z₂ zs₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i,
    piRLC_collision_to_relaxedBinding_at A hC hcomm hSS₁ hSS₂ hbase₁ hfork₁ hbase₂ hfork₂ hi⟩

/-- **Appendix B.3 Collision-to-Module-SIS Reduction** ([NguyenSetty2026], Appendix B.3 &
Section 8, pp. 34, 53–54): any two distinct `Π_RLC` special-set extractions on shared commitments
explicitly yield a canonical `ModuleSIS.IsSolution` with `ℓ_∞` norm bound
`4 * T * (2 * B - 1) ≤ 8 * T * B`. -/
theorem piRLC_collision_to_moduleSIS {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C_set T)
    {u₁ u₂ : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ}
    (hcomm : piRLCCommProj u₁ = piRLCCommProj u₂)
    {ρ₁ ρ₂ : Fin ℓ → {x // x ∈ C_set}} {ρs₁ ρs₂ : Fin ℓ → Fin ℓ → {x // x ∈ C_set}}
    (hSS₁ : IsSpecialSet ρ₁ ρs₁) (hSS₂ : IsSpecialSet ρ₂ ρs₂)
    {z₁ z₂ : Fin ((nR_in + nR_wit) * d) → ZMod q}
    {zs₁ zs₂ : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hbase₁ : CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun i => (ρ₁ i).val) u₁.point u₁.insts) z₁)
    (hfork₁ : ∀ i, CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun j => (ρs₁ i j).val) u₁.point u₁.insts) (zs₁ i))
    (hbase₂ : CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun i => (ρ₂ i).val) u₂.point u₂.insts) z₂)
    (hfork₂ : ∀ i, CERel S B (ajtaiCommitLin A)
      (combineCEInstance (fun j => (ρs₂ i j).val) u₂.point u₂.insts) (zs₂ i))
    (hne : piRLCExtractWitness hC ρ₁ ρs₁ hSS₁ z₁ zs₁ ≠
      piRLCExtractWitness hC ρ₂ ρs₂ hSS₂ z₂ zs₂) :
    ∃ i : Fin ℓ,
      let Δ₁ := (ρ₁ i).val - (ρs₁ i i).val
      let Δ₂ := (ρ₂ i).val - (ρs₂ i i).val
      let v₁ := packNegacyclic z₁ - packNegacyclic (zs₁ i)
      let v₂ := packNegacyclic z₂ - packNegacyclic (zs₂ i)
      ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (4 * T * (2 * B - 1))
        (liftRingVec (Δ₁ • v₂ - Δ₂ • v₁)) := by
  obtain ⟨i, hcoll⟩ := piRLC_collision_to_relaxedBinding A hC hcomm hSS₁ hSS₂ hbase₁ hfork₁
    hbase₂ hfork₂ hne
  exact ⟨i, isRelaxedBindingCollision_to_moduleSIS hC hcoll⟩

/-- **Computable `ModuleSIS` collision extractor** ([NguyenSetty2026], Appendix B.3, pp. 52–54):
scans `Fin ℓ` for the first coordinate `i` where `w₁ i ≠ w₂ i` and returns
`liftRingVec (Δ₁ • v₂ - Δ₂ • v₁)` directly from the two `CoordWiseOutput` certificates (without
`Classical.choose`). -/
@[expose] def piRLCCollisionVec {q nR_in nR_wit d ℓ : ℕ} {C_set : Finset (Negacyclic (ZMod q) d)}
    (w₁ w₂ : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q)
    (out₁ out₂ : CoordWiseOutput {x // x ∈ C_set}
      (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) ℓ) :
    Fin (nR_in + nR_wit) → Fin d → ℤ :=
  match (List.finRange ℓ).find? (fun i => decide (w₁ i ≠ w₂ i)) with
  | none => 0
  | some i =>
    match out₁.baseWit, out₁.forkWit i, out₂.baseWit, out₂.forkWit i with
    | some z₁, some z₁i, some z₂, some z₂i =>
      let Δ₁ := (out₁.baseChal i).val - (out₁.forkChal i i).val
      let Δ₂ := (out₂.baseChal i).val - (out₂.forkChal i i).val
      let v₁ := packNegacyclic z₁ - packNegacyclic z₁i
      let v₂ := packNegacyclic z₂ - packNegacyclic z₂i
      liftRingVec (Δ₁ • v₂ - Δ₂ • v₁)
    | _, _, _, _ => 0

open Classical in
private noncomputable def piRLCCertExtractor {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (u : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ)
    (P₂_wit : (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    PMF (Option (Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q) ×
      Option (CoordWiseOutput {x // x ∈ C_set}
        (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) ℓ)) :=
  let V : (Fin ℓ → {x // x ∈ C_set}) → Option (Fin ((nR_in + nR_wit) * d) → ZMod q) → Prop :=
    fun ρ oz => ∃ z, oz = some z ∧
      CERel S B (ajtaiCommitLin A) (combineCEInstance (fun i => (ρ i).val) u.point u.insts) z
  (coordWiseExtractor P₂_wit V).map fun o =>
    match o with
    | none => (none, none)
    | some out =>
      if h : IsSpecialSet out.baseChal out.forkChal ∧
          out.baseWit.isSome ∧ ∀ i, (out.forkWit i).isSome then
        let z := out.baseWit.get h.2.1
        let zs : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q :=
          fun i => (out.forkWit i).get (h.2.2 i)
        (some (piRLCExtractWitness hC out.baseChal out.forkChal h.1 z zs), some out)
      else (none, none)

/-- Idealized witness extractor `E₂` for `Π_RLC` obtained from `coordWiseExtractor` and
`piRLCExtractWitness` ([NguyenSetty2026], Appendix B.3, pp. 49–53). -/
noncomputable def piRLCWitExtractor {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (u : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ)
    (P₂_wit : (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    PMF (Option (Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  (piRLCCertExtractor (B := B) S A hC u P₂_wit).map Prod.fst

/-- Stage-2 prover execution `P₂` for `Π_RLC` from a challenge-to-witness strategy `P₂_wit`. -/
@[expose] noncomputable def piRLCStageRun {q s κ nR_in nR_wit d t ℓ : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (u : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ)
    (P₂_wit : (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    PMF (Option (CEInstance q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t) ×
      Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) :=
  (PMF.uniformOfFintype (Fin ℓ → {x // x ∈ C_set})).bind fun ρ =>
    (P₂_wit ρ).map fun oz => (some (combineCEInstance (fun i => (ρ i).val) u.point u.insts), oz)

private theorem piRLCCertExtractor_mem_support_spec {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (u : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ)
    (P₂_wit : (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)))
    {ow : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q}
    {oc : Option (CoordWiseOutput {x // x ∈ C_set}
      (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) ℓ)}
    (hmem : (some ow, oc) ∈ (piRLCCertExtractor (B := B) S A hC u P₂_wit).support) :
    ∃ out, oc = some out ∧
      ∃ (hSS : IsSpecialSet out.baseChal out.forkChal) (z : Fin ((nR_in + nR_wit) * d) → ZMod q)
        (zs : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q),
        out.baseWit = some z ∧ (∀ i, out.forkWit i = some (zs i)) ∧
        CERel S B (ajtaiCommitLin A)
          (combineCEInstance (fun i => (out.baseChal i).val) u.point u.insts) z ∧
        (∀ i, CERel S B (ajtaiCommitLin A)
          (combineCEInstance (fun j => (out.forkChal i j).val) u.point u.insts) (zs i)) ∧
        ow = piRLCExtractWitness hC out.baseChal out.forkChal hSS z zs := by
  classical
  simp only [piRLCCertExtractor, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨o', ho', hEq⟩
  cases o' with
  | none => simp at hEq
  | some out =>
    obtain ⟨⟨z, hzEq, hbase⟩, hfork, hSS⟩ := coordWiseExtractor_valid_of_mem_support _ _ ho'
    have hcond : IsSpecialSet out.baseChal out.forkChal ∧
        out.baseWit.isSome ∧ ∀ i, (out.forkWit i).isSome :=
      ⟨hSS, by simp [hzEq], fun i => by rcases hfork i with ⟨_, heq, _⟩; simp [heq]⟩
    dsimp only at hEq
    rw [dite_eq_left hcond] at hEq
    simp only [Prod.mk.injEq, Option.some.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    refine ⟨out, rfl, hSS, out.baseWit.get hcond.2.1,
      fun i => (out.forkWit i).get (hcond.2.2 i), (Option.some_get _).symm,
      fun i => (Option.some_get _).symm, ?_, fun i => ?_, rfl⟩
    · have : out.baseWit.get hcond.2.1 = z := by simp [hzEq]
      rwa [this]
    · rcases hfork i with ⟨z_i, heq, hrel⟩
      have : (out.forkWit i).get (hcond.2.2 i) = z_i := by simp [heq]
      dsimp only
      rwa [this]

private theorem piRLC_extract_pointwise {q s κ nR_in nR_wit d t ℓ T B : ℕ} [NeZero q]
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (u : PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ)
    (hpt : ∀ i, (u.insts i).point = u.point)
    (P₂_wit : (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    (piRLCStageRun u P₂_wit).toOuterMeasure
        {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ CERel S B (ajtaiCommitLin A) u₃ w₃} ≤
      ((piRLCWitExtractor (B := B) S A hC u P₂_wit).map fun ow => (some u, ow)).toOuterMeasure
        {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧
          piRLCInputRel S (q / 2 + 1) (ajtaiCommitLin A) u₂ w₂} +
        (ℓ : ℝ≥0∞) / (C_set.card : ℝ≥0∞) := by
  classical
  let V : (Fin ℓ → {y // y ∈ C_set}) → Option (Fin ((nR_in + nR_wit) * d) → ZMod q) → Prop :=
    fun ρ oz => ∃ z, oz = some z ∧
      CERel S B (ajtaiCommitLin A) (combineCEInstance (fun i => (ρ i).val) u.point u.insts) z
  have hL : (piRLCStageRun u P₂_wit).toOuterMeasure
      {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ CERel S B (ajtaiCommitLin A) u₃ w₃} =
      ((PMF.uniformOfFintype (Fin ℓ → {y // y ∈ C_set})).bind fun ρ =>
        (P₂_wit ρ).map fun oz => (ρ, oz)).toOuterMeasure {p | V p.1 p.2} := by
    simp only [piRLCStageRun, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun ρ => congrArg (_ * ·) ?_
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    congr 1; ext oz; simp [V]
  have hThm7 := coordWiseExtractor_sound P₂_wit V
  rw [show (Fintype.card {x // x ∈ C_set} : ℝ≥0∞) = (C_set.card : ℝ≥0∞) by simp [Fintype.card_coe]]
    at hThm7
  have hR : (coordWiseExtractor P₂_wit V).toOuterMeasure {o | o.isSome} ≤
      ((piRLCWitExtractor (B := B) S A hC u P₂_wit).map fun ow => (some u, ow)).toOuterMeasure
        {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧
          piRLCInputRel S (q / 2 + 1) (ajtaiCommitLin A) u₂ w₂} := by
    rw [piRLCWitExtractor, piRLCCertExtractor, PMF.map_comp, PMF.map_comp,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun o => ?_
    by_cases ho : o ∈ (coordWiseExtractor P₂_wit V).support
    · cases o with
      | none => simp [Set.indicator]
      | some out =>
        obtain ⟨⟨z, hzEq, hbaseRel⟩, hfork, hSS⟩ := coordWiseExtractor_valid_of_mem_support _ _ ho
        have hcond : IsSpecialSet out.baseChal out.forkChal ∧
            out.baseWit.isSome ∧ ∀ i, (out.forkWit i).isSome :=
          ⟨hSS, by simp [hzEq], fun i => by rcases hfork i with ⟨_, heq, _⟩; simp [heq]⟩
        have hgetBase : out.baseWit.get hcond.2.1 = z := by simp [hzEq]
        have hgetFork : ∀ i, CERel S B (ajtaiCommitLin A)
            (combineCEInstance (fun j => (out.forkChal i j).val) u.point u.insts)
            ((out.forkWit i).get (hcond.2.2 i)) := fun i => by
          rcases hfork i with ⟨z_i, heq, hrel⟩
          have : (out.forkWit i).get (hcond.2.2 i) = z_i := by simp [heq]
          rwa [this]
        have hrel := piRLC_extract_of_specialSet hC hpt hSS (hgetBase.symm ▸ hbaseRel) hgetFork
        rw [Set.indicator_of_mem (by simp), Set.indicator_of_mem]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_def, dite_eq_left hcond]
        exact ⟨u, _, rfl, hrel⟩
    · have h0 : coordWiseExtractor P₂_wit V o = 0 := by simpa [PMF.mem_support_iff] using ho
      simp [Set.indicator, h0]
  rw [hL]
  exact hThm7.trans (by gcongr)

/-- **Extraction bound for `Π_RLC`** (step toward [NguyenSetty2026], Lemma 8(i) & Appendix B.3
Eq. (16), pp. 32, 49–52): `piRLCWitExtractor` extracts valid `CE(q / 2 + 1, L)^ℓ` witnesses with
additive loss at most `ℓ / |C_set|`. -/
theorem piRLC_extract_bound {In St₂ : Type*} {q s κ nR_in nR_wit d t ℓ T B : ℕ} [NeZero q]
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (inDist : PMF In)
    (B' : In → PMF (Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) × St₂))
    (hpt : ∀ x ∈ inDist.support, ∀ u st, (some u, st) ∈ (B' x).support →
      ∀ i, (u.insts i).point = u.point)
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ → St₂ →
      (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) :
    validProb inDist (seqRun B' (fun x u st => piRLCStageRun u (P₂_wit x u st)))
        (fun _ u z => CERel S B (ajtaiCommitLin A) u z) ≤
      validProb inDist (extractOracle B' (fun x u st =>
          piRLCWitExtractor (B := B) S A hC u (P₂_wit x u st)))
        (fun _ u w => piRLCInputRel S (q / 2 + 1) (ajtaiCommitLin A) u w) +
        (ℓ : ℝ≥0∞) / (C_set.card : ℝ≥0∞) :=
  validProb_seqRun_le_extractOracle inDist B' (fun x u st => piRLCStageRun u (P₂_wit x u st))
    (fun x u st => piRLCWitExtractor (B := B) S A hC u (P₂_wit x u st))
    (fun _ u w => piRLCInputRel S (q / 2 + 1) (ajtaiCommitLin A) u w)
    (fun _ u z => CERel S B (ajtaiCommitLin A) u z)
    ((ℓ : ℝ≥0∞) / (C_set.card : ℝ≥0∞))
    fun x hx u st ho => piRLC_extract_pointwise S A hC u (hpt x hx u st ho) (P₂_wit x u st)

private noncomputable def piRLCCertOracle {In St₂ : Type*} {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (B' : In → PMF (Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) × St₂))
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ → St₂ →
      (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) (x : In) :
    PMF ((Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) ×
        Option (Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q)) ×
      Option (CoordWiseOutput {y // y ∈ C_set}
        (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) ℓ)) :=
  (B' x).bind fun o =>
    match o.1 with
    | none => PMF.pure ((none, none), none)
    | some u => (piRLCCertExtractor (B := B) S A hC u (P₂_wit x u o.2)).map
        fun ⟨ow, oc⟩ => ((some u, ow), oc)

private theorem piRLCCertOracle_map_fst {In St₂ : Type*} {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (B' : In → PMF (Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) × St₂))
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ → St₂ →
      (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q))) (x : In) :
    (piRLCCertOracle (B := B) S A hC B' P₂_wit x).map Prod.fst =
      extractOracle B' (fun x u st =>
        piRLCWitExtractor (B := B) S A hC u (P₂_wit x u st)) x := by
  simp only [piRLCCertOracle, extractOracle, piRLCWitExtractor, PMF.map_bind]
  congr 1; funext ⟨ou, st⟩
  cases ou with
  | none => simp
  | some u => simp [PMF.map_comp, Function.comp_def]

private theorem piRLCCertOracle_mem_support_spec {In St₂ : Type*}
    {q s κ nR_in nR_wit d t ℓ T B : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (B' : In → PMF (Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) × St₂))
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ → St₂ →
      (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)))
    {x : In} {ou : Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ)}
    {ow : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q}
    {oc : Option (CoordWiseOutput {y // y ∈ C_set}
      (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)) ℓ)}
    (hmem : ((ou, some ow), oc) ∈ (piRLCCertOracle (B := B) S A hC B' P₂_wit x).support) :
    ∃ u st out, ou = some u ∧ (some u, st) ∈ (B' x).support ∧ oc = some out ∧
      ∃ (hSS : IsSpecialSet out.baseChal out.forkChal) (z : Fin ((nR_in + nR_wit) * d) → ZMod q)
        (zs : Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q),
        out.baseWit = some z ∧ (∀ i, out.forkWit i = some (zs i)) ∧
        CERel S B (ajtaiCommitLin A)
          (combineCEInstance (fun i => (out.baseChal i).val) u.point u.insts) z ∧
        (∀ i, CERel S B (ajtaiCommitLin A)
          (combineCEInstance (fun j => (out.forkChal i j).val) u.point u.insts) (zs i)) ∧
        ow = piRLCExtractWitness hC out.baseChal out.forkChal hSS z zs := by
  simp only [piRLCCertOracle, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨ou', st⟩, hB', hinner⟩
  cases ou' with
  | none => simp at hinner
  | some u =>
    simp only [PMF.mem_support_map_iff] at hinner
    rcases hinner with ⟨⟨ow', oc'⟩, hcert, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    obtain ⟨out, rfl, hSS, z, zs, hbw, hfw, hbase, hfork, rfl⟩ :=
      piRLCCertExtractor_mem_support_spec S A hC u (P₂_wit x u st) hcert
    exact ⟨u, st, out, rfl, hB', rfl, hSS, z, zs, hbw, hfw, hbase, hfork, rfl⟩

/-- **Explicit `ModuleSIS` collision-finder distribution for `Π_RLC`** ([NguyenSetty2026],
Appendix B.3, pp. 52–54): evaluates the uniqueness adversary `adv` against `piRLCCertOracle` and
computes the explicit collision vector via `piRLCCollisionVec` (no `Classical.choose`). -/
noncomputable def piRLCCollisionFinder {In St₂ : Type*} {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (inDist : PMF In)
    (B' : In → PMF (Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) × St₂))
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ → St₂ →
      (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)))
    (adv : In → OracleTree
      (Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) ×
        Option (Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q))
      (Option (ℕ × ℕ))) :
    PMF (Fin (nR_in + nR_wit) → Fin d → ℤ) :=
  (inDist.bind fun x => (adv x).evalCert (piRLCCertOracle (B := B) S A hC B' P₂_wit x) []).map
    fun o =>
      match o with
      | some (((_, some w₁), some out₁), ((_, some w₂), some out₂)) =>
        piRLCCollisionVec w₁ w₂ out₁ out₂
      | _ => 0

/-- **Uniqueness-to-Collision-Finder Reduction for `Π_RLC`** (step toward [NguyenSetty2026],
Lemma 8(ii) & Appendix B.3 Eqs. (34)–(38), pp. 32, 52–54): whenever stage 1 preserves commitments
`piRLCCommProj`, the uniqueness-breaking probability of any adversary `adv` against `Π_RLC`'s
extractor is bounded by the probability that the explicit `piRLCCollisionFinder` outputs a
`ModuleSIS.IsSolution` at norm bound `4 * T * (2 * B - 1) ≤ 8 * T * B`. -/
theorem piRLC_uniqueness_le_collisionFinder {In St₂ : Type*} {q s κ nR_in nR_wit d t ℓ T B : ℕ}
    {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t)
    (A : Matrix (Fin κ) (Fin (nR_in + nR_wit)) (Negacyclic (ZMod q) d))
    {C_set : Finset (Negacyclic (ZMod q) d)} [Nonempty {x // x ∈ C_set}]
    (hC : StrongSamplingSet q d C_set T)
    (inDist : PMF In)
    (B' : In → PMF (Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) × St₂))
    (hcomm : ∀ x ∈ inDist.support, ∀ u₁ st₁ u₂ st₂,
      (some u₁, st₁) ∈ (B' x).support → (some u₂, st₂) ∈ (B' x).support →
      piRLCCommProj u₁ = piRLCCommProj u₂)
    (P₂_wit : In → PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ → St₂ →
      (Fin ℓ → {x // x ∈ C_set}) → PMF (Option (Fin ((nR_in + nR_wit) * d) → ZMod q)))
    (adv : In → OracleTree
      (Option (PiRLCInput q (Fin κ → Negacyclic (ZMod q) d) K s nR_in d t ℓ) ×
        Option (Fin ℓ → Fin ((nR_in + nR_wit) * d) → ZMod q))
      (Option (ℕ × ℕ))) :
    (inDist.bind fun x => (adv x).evalHist
      (extractOracle B' (fun x u st =>
        piRLCWitExtractor (B := B) S A hC u (P₂_wit x u st)) x) []).toOuterMeasure
      (UniquenessEvent _ _) ≤
    (piRLCCollisionFinder (B := B) S A hC inDist B' P₂_wit adv).toOuterMeasure
      {v | ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (4 * T * (2 * B - 1)) v} := by
  let O_cert := piRLCCertOracle (B := B) S A hC B' P₂_wit
  have hevalEq : (inDist.bind fun x => (adv x).evalHist
      (extractOracle B' (fun x u st =>
        piRLCWitExtractor (B := B) S A hC u (P₂_wit x u st)) x) []) =
      (inDist.bind fun x => (adv x).evalCert (O_cert x) []).map
        (Option.map (Prod.map Prod.fst Prod.fst)) := by
    rw [PMF.map_bind]
    congr 1; funext x
    simpa [O_cert, piRLCCertOracle_map_fst] using
      (OracleTree.map_evalCert_eq_evalHist (adv x) (O_cert x) []).symm
  rw [hevalEq, piRLCCollisionFinder, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun o => ?_
  by_cases ho : o ∈ (inDist.bind fun x => (adv x).evalCert (O_cert x) []).support
  · by_cases hU : Option.map (Prod.map Prod.fst Prod.fst) o ∈ UniquenessEvent _ _
    · rw [Set.indicator_of_mem (show o ∈ Option.map (Prod.map Prod.fst Prod.fst) ⁻¹'
        UniquenessEvent _ _ from hU)]
      simp only [PMF.mem_support_bind_iff] at ho
      rcases ho with ⟨x, hx, ho'⟩
      rcases hU with ⟨ou₁, w₁, ou₂, w₂, hmapEq, hne⟩
      cases o with
      | none => simp at hmapEq
      | some pair =>
        rcases pair with ⟨⟨⟨ou₁', ow₁'⟩, oc₁⟩, ⟨⟨ou₂', ow₂'⟩, oc₂⟩⟩
        simp only [Option.map_some, Prod.map_apply, Option.some.injEq, Prod.mk.injEq] at hmapEq
        rcases hmapEq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        obtain ⟨h1, h2⟩ := OracleTree.mem_support_evalCert (adv x) (O_cert x) [] (by simp) ho'
        obtain ⟨u₁, st₁, out₁, rfl, hB₁, rfl, hSS₁, z₁, zs₁, hbw₁, hfw₁, hbase₁, hfork₁, rfl⟩ :=
          piRLCCertOracle_mem_support_spec S A hC B' P₂_wit h1
        obtain ⟨u₂, st₂, out₂, rfl, hB₂, rfl, hSS₂, z₂, zs₂, hbw₂, hfw₂, hbase₂, hfork₂, rfl⟩ :=
          piRLCCertOracle_mem_support_spec S A hC B' P₂_wit h2
        have hex : ∃ i ∈ List.finRange ℓ,
            decide (piRLCExtractWitness hC out₁.baseChal out₁.forkChal hSS₁ z₁ zs₁ i ≠
              piRLCExtractWitness hC out₂.baseChal out₂.forkChal hSS₂ z₂ zs₂ i) = true := by
          have hne_i : ∃ i : Fin ℓ,
              piRLCExtractWitness hC out₁.baseChal out₁.forkChal hSS₁ z₁ zs₁ i ≠
              piRLCExtractWitness hC out₂.baseChal out₂.forkChal hSS₂ z₂ zs₂ i := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨i, hi⟩ := hne_i
          exact ⟨i, List.mem_finRange i, decide_eq_true hi⟩
        obtain ⟨i, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
        have hfind_p := List.find?_some hfind
        have hi : piRLCExtractWitness hC out₁.baseChal out₁.forkChal hSS₁ z₁ zs₁ i ≠
            piRLCExtractWitness hC out₂.baseChal out₂.forkChal hSS₂ z₂ zs₂ i :=
          of_decide_eq_true hfind_p
        have hsis := isRelaxedBindingCollision_to_moduleSIS hC
          (piRLC_collision_to_relaxedBinding_at A hC (hcomm x hx u₁ st₁ u₂ st₂ hB₁ hB₂)
            hSS₁ hSS₂ hbase₁ hfork₁ hbase₂ hfork₂ hi)
        rw [Set.indicator_of_mem]
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq, piRLCCollisionVec, hfind, hbw₁, hfw₁ i,
          hbw₂, hfw₂ i] using hsis
    · rw [Set.indicator_of_notMem (show o ∉ Option.map (Prod.map Prod.fst Prod.fst) ⁻¹'
        UniquenessEvent _ _ from hU)]
      exact bot_le
  · have h0 : (inDist.bind fun x => (adv x).evalCert (O_cert x) []) o = 0 :=
      not_not.mp fun hne => ho ((PMF.mem_support_iff _ _).mpr hne)
    simp [Set.indicator, h0]

end PiRLC

/-! ### Section 2: Decomposition Reduction `Π_DEC` (Section 7.5, Theorem 13) -/

section PiDEC

/-- Prover message for `Π_DEC` ([NguyenSetty2026], Section 7.5, p. 33): commitments `c_i`,
flattened-witness evaluations `y_i`, and matrix-vector evaluations `y_{i,j}` for each digit
`i ∈ Fin k_dec`. -/
structure PiDECMsg (C K : Type*) [CommRing K] (d t k_dec : ℕ) where
  /-- Digit commitments `c_i = L(pack(z_i))`. -/
  comm : Fin k_dec → C
  /-- Digit flattened-witness evaluations `y_i`. -/
  evalFlat : Fin k_dec → Negacyclic K d
  /-- Digit matrix-vector evaluations `y_{i,j}`. -/
  evalMat : Fin k_dec → Fin t → Negacyclic K d

/-- Verifier's acceptance predicate for `Π_DEC` ([NguyenSetty2026], Section 7.5 step 2, p. 33). -/
@[expose] def piDECAccepts {q s nR_in d t k_dec : ℕ} {C K : Type*} [AddCommGroup C] [CommRing K]
    [Module (Negacyclic (ZMod q) d) C] (b : ℕ)
    (u : CEInstance q C K s nR_in d t) (msg : PiDECMsg C K d t k_dec) : Prop :=
  (∀ p, |(u.pubIn p).valMinAbs| < (b ^ k_dec : ℕ)) ∧
    u.comm = ∑ i : Fin k_dec, ((b : Negacyclic (ZMod q) d) ^ i.val) • msg.comm i ∧
    u.evalFlat = ∑ i : Fin k_dec, ((b : Negacyclic K d) ^ i.val) * msg.evalFlat i ∧
    ∀ j : Fin t, u.evalMat j = ∑ i : Fin k_dec, ((b : Negacyclic K d) ^ i.val) * msg.evalMat i j

/-- Verifier's output instances `u_i` in `Π_DEC` ([NguyenSetty2026], Section 7.5 steps 2–3,
p. 33). -/
@[expose] def piDECOutputInsts {q s nR_in d t k_dec : ℕ} {C K : Type*} [CommRing K] (b : ℕ)
    (u : CEInstance q C K s nR_in d t) (msg : PiDECMsg C K d t k_dec) :
    Fin k_dec → CEInstance q C K s nR_in d t := fun i =>
  { comm := msg.comm i
    pubIn := splitZModVec b k_dec u.pubIn i
    point := u.point
    evalFlat := msg.evalFlat i
    evalMat := msg.evalMat i }

/-- Protocol specification for `Π_DEC`: one prover message and zero verifier challenges. -/
abbrev piDECSpec (C K : Type) [CommRing K] (d t k_dec : ℕ) : Spec :=
  [.prover (PiDECMsg C K d t k_dec) (OracleInterface.full _)]

/-- Honest `Π_DEC` prover message for a base-`b` decomposed witness vector `z`. -/
@[expose] noncomputable def piDECHonestMsg {q s nR_in nR_wit d t k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C)
    (r' : Fin s → K) (z : Fin ((nR_in + nR_wit) * d) → ZMod q) :
    PiDECMsg C K d t k_dec :=
  let zs := splitZModVec b k_dec z
  { comm := fun i => L (packNegacyclic (zs i))
    evalFlat := fun i =>
      negacyclicEvalMLE (negacyclicMatEval padMatrix (packNegacyclic (zs i))) r'
    evalMat := fun i j =>
      negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic (zs i))) r' }

/-- **Decomposition interactive reduction `Π_DEC`** ([NguyenSetty2026], Section 7.5, p. 33) on
`Cslib.Interactive.Reduction`: decomposes a `CE(b^k, L)` witness into `k` base-`b` digits via
`splitZModVec` and checks base-`b` recombination of commitments and evaluations. -/
@[expose] noncomputable def piDECReduction {q s nR_in nR_wit d t k_dec : ℕ} {C K : Type}
    [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K] [Module (Negacyclic (ZMod q) d) C]
    (S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t) (b : ℕ)
    (L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C) :
    Reduction OracleSpec.empty OracleSpec.empty (piDECSpec C K d t k_dec)
      (CEInstance q C K s nR_in d t) (Fin ((nR_in + nR_wit) * d) → ZMod q)
      (Fin k_dec → CEInstance q C K s nR_in d t)
      (Fin k_dec → Fin ((nR_in + nR_wit) * d) → ZMod q) where
  prover u z :=
    let msg := piDECHonestMsg (k_dec := k_dec) S b L u.point z
    pure (show ProbOracleComp OracleSpec.empty (PiDECMsg C K d t k_dec × _) from
      pure (msg, (piDECOutputInsts b u msg, splitZModVec b k_dec z)))
  verifier :=
    { samplers := ()
      decide := fun u _ => do
        let msg ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (piDECSpec C K d t k_dec))
          (.inr (.inl ()))
        return open Classical in
          if piDECAccepts (q := q) (d := d) b u msg then
            some (piDECOutputInsts b u msg)
          else none }

/-- Straight-line witness extractor for `Π_DEC`: recombines `w₁ = ∑ b^i • z_i`
([NguyenSetty2026], Appendix B.4, p. 55). -/
@[expose] def piDECExtract {q nR d k_dec : ℕ} {C K : Type} [CommRing K] {s nR_in t : ℕ} (b : ℕ) :
    CEInstance q C K s nR_in d t → Transcript (piDECSpec C K d t k_dec) →
      (Fin k_dec → Fin (nR * d) → ZMod q) → Fin (nR * d) → ZMod q :=
  fun _ _ zs => ∑ i : Fin k_dec, ((b : ZMod q) ^ i.val) • zs i

private theorem sum_pow_mul_pred_lt_pow (b : ℕ) (hb : 1 ≤ b) :
    ∀ k : ℕ, ∑ i : Fin k, b ^ i.val * (b - 1) < b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := sum_pow_mul_pred_lt_pow b hb k
    have hmul : b ^ k * (b - 1) + b ^ k = b ^ (k + 1) := by
      cases b with
      | zero => omega
      | succ b' =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    omega

private theorem projInLin_packNegacyclic_splitZModVec {q nR_in nR_wit d b k_dec : ℕ}
    {x : Fin (nR_in * d) → ZMod q} {z : Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hpub : packNegacyclic x = projInLin (Negacyclic (ZMod q) d) nR_in nR_wit (packNegacyclic z))
    (i : Fin k_dec) :
    packNegacyclic (splitZModVec b k_dec x i) =
      projInLin (Negacyclic (ZMod q) d) nR_in nR_wit
        (packNegacyclic (splitZModVec b k_dec z i)) := by
  funext j
  ext ℓ
  have hcoord : x (finProdFinEquiv (j, ℓ)) = z (finProdFinEquiv (Fin.castAdd nR_wit j, ℓ)) := by
    have hj := congrArg (fun f => (f j).coeffs ℓ) hpub
    simpa [packNegacyclic, projInLin, unflattenPolyVec] using hj
  simp [packNegacyclic, projInLin, unflattenPolyVec, splitZModVec, hcoord]

private theorem pubIn_norm_lt_of_projInLin {q nR_in nR_wit d B : ℕ}
    {x : Fin (nR_in * d) → ZMod q} {z : Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hpub : packNegacyclic x = projInLin (Negacyclic (ZMod q) d) nR_in nR_wit (packNegacyclic z))
    (hz : ∀ p, |(z p).valMinAbs| < B) (p : Fin (nR_in * d)) :
    |(x p).valMinAbs| < B := by
  let jℓ := finProdFinEquiv.symm p
  have hcoord : x p = z (finProdFinEquiv (Fin.castAdd nR_wit jℓ.1, jℓ.2)) := by
    have hj := congrArg (fun f => (f jℓ.1).coeffs jℓ.2) hpub
    have hp : finProdFinEquiv jℓ = p := finProdFinEquiv.apply_symm_apply p
    simp only [packNegacyclic, projInLin, LinearMap.coe_mk, AddHom.coe_mk,
      Negacyclic.coeffs_ofCoeffs, unflattenPolyVec] at hj
    rwa [show finProdFinEquiv (jℓ.1, jℓ.2) = p from hp] at hj
  rw [hcoord]
  exact hz _

private theorem packNegacyclic_finset_sum {R : Type*} [CommRing R] {ι : Type*}
    {nR d : ℕ} (s : Finset ι) (f : ι → Fin (nR * d) → R) :
    packNegacyclic (∑ i ∈ s, f i) = ∑ i ∈ s, packNegacyclic (f i) := by
  funext j; ext ℓ
  simp [packNegacyclic, unflattenPolyVec, Negacyclic.coeffs_sum]

private theorem combineCEWitness_pow_eq_sum {q nR d b k_dec : ℕ}
    (zs : Fin k_dec → Fin (nR * d) → ZMod q) :
    combineCEWitness (fun i : Fin k_dec => (b : Negacyclic (ZMod q) d) ^ i.val) zs =
      ∑ i : Fin k_dec, ((b : ZMod q) ^ i.val) • zs i := by
  have hcast : ∀ i : Fin k_dec,
      ((b : Negacyclic (ZMod q) d) ^ i.val) • packNegacyclic (zs i) =
        packNegacyclic (((b : ZMod q) ^ i.val) • zs i) := fun i => by
    have hsm : ((b : Negacyclic (ZMod q) d) ^ i.val) =
        algebraMap (ZMod q) (Negacyclic (ZMod q) d) ((b : ZMod q) ^ i.val) := by
      simp [map_pow, map_natCast]
    rw [hsm, algebraMap_smul, packNegacyclic_smul]
  simp only [combineCEWitness, hcast, ← packNegacyclic_finset_sum, unpackNegacyclic_packNegacyclic]

/-- Honest `Π_DEC` decomposition satisfies both verifier acceptance (`piDECAccepts`) and
`CERel S b L` on every decomposed digit witness ([NguyenSetty2026], Section 7.5 & Appendix B.4,
pp. 33, 54–55). -/
theorem piDECHonest_accepts_and_rel {q s nR_in nR_wit d t k_dec b : ℕ} (hb : 1 ≤ b)
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C}
    {u : CEInstance q C K s nR_in d t} {z : Fin ((nR_in + nR_wit) * d) → ZMod q}
    (hz : CERel S (b ^ k_dec) L u z) :
    let msg := piDECHonestMsg (k_dec := k_dec) S b L u.point z
    piDECAccepts (q := q) (d := d) b u msg ∧
      ∀ i : Fin k_dec, CERel S b L (piDECOutputInsts b u msg i) (splitZModVec b k_dec z i) := by
  let zs := splitZModVec b k_dec z
  let msg := piDECHonestMsg (k_dec := k_dec) S b L u.point z
  have hzs : ∀ i, CERel S b L (piDECOutputInsts b u msg i) (zs i) := fun i =>
    { comm_eq := rfl
      pubIn_eq := projInLin_packNegacyclic_splitZModVec hz.pubIn_eq i
      norm_lt := fun p => valMinAbs_splitZModVec_lt (by omega) z i p
      evalFlat_eq := rfl
      evalMat_eq := fun _ => rfl }
  have hrecomb : ∑ i : Fin k_dec, ((b : ZMod q) ^ i.val) • zs i = z :=
    sum_pow_smul_splitZModVec hz.norm_lt
  have hcomb : CERel S (b ^ k_dec) L
      (combineCEInstance (fun i : Fin k_dec => (b : Negacyclic (ZMod q) d) ^ i.val) u.point
        (piDECOutputInsts b u msg)) z := by
    have hce := ceRel_linearCombo (fun i : Fin k_dec => (b : Negacyclic (ZMod q) d) ^ i.val)
      u.point (piDECOutputInsts b u msg) zs (fun _ => rfl) hzs
      (by rw [combineCEWitness_pow_eq_sum, hrecomb]; exact hz.norm_lt)
    rwa [combineCEWitness_pow_eq_sum, hrecomb] at hce
  refine ⟨⟨pubIn_norm_lt_of_projInLin hz.pubIn_eq hz.norm_lt, ?_, ?_, fun j => ?_⟩, hzs⟩
  · rw [hz.comm_eq, ← hcomb.comm_eq]; rfl
  · have hF : negacyclicEvalMLE (negacyclicMatEval padMatrix (packNegacyclic z)) u.point =
        ∑ i : Fin k_dec, Negacyclic.mapPoly (algebraMap (ZMod q) K)
          ((b : Negacyclic (ZMod q) d) ^ i.val) * msg.evalFlat i := hcomb.evalFlat_eq.symm
    rw [hz.evalFlat_eq, hF]
    simp [map_pow, map_natCast, msg]
  · have hM : negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic z)) u.point =
        ∑ i : Fin k_dec, Negacyclic.mapPoly (algebraMap (ZMod q) K)
          ((b : Negacyclic (ZMod q) d) ^ i.val) * msg.evalMat i j := (hcomb.evalMat_eq j).symm
    rw [hz.evalMat_eq j, hM]
    simp [map_pow, map_natCast, msg]

/-- **Completeness of `Π_DEC`** (step toward [NguyenSetty2026], Section 7.5 & Appendix B.4
Theorem 13, pp. 33, 54–55): for any base `b ≥ 1` and digit count `k_dec`, `piDECReduction` is
perfectly complete (`0` error) from `CE(b^k, L)` to `CE(b, L)^k`. -/
theorem piDEC_complete {q s nR_in nR_wit d t k_dec b : ℕ} (hb : 1 ≤ b)
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C} :
    (piDECReduction (K := K) (k_dec := k_dec) S b L).Complete World.plain
      (CERel S (b ^ k_dec) L)
      (fun us zs => ∀ i : Fin k_dec, CERel S b L (us i) (zs i)) 0 := by
  intro u z hz
  obtain ⟨hacc, hzs⟩ := piDECHonest_accepts_and_rel (S := S) (L := L) hb hz
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [piDECReduction, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hacc, hzs⟩

/-- **Round-by-round knowledge soundness of `Π_DEC`** (step toward [NguyenSetty2026], Section 7.5
& Appendix B.4 Theorem 13, pp. 33, 55–56): `piDECReduction.verifier` is round-by-round knowledge
sound with zero knowledge error (`ε = ()`) and straight-line extractor `piDECExtract b`. -/
theorem piDEC_rbrKnowledgeSound {q s nR_in nR_wit d t k_dec b : ℕ} (hb : 1 ≤ b)
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C} :
    (piDECReduction (K := K) (k_dec := k_dec) S b L).verifier.RbrKnowledgeSound
      (CERel S (b ^ k_dec) L)
      (fun us zs => ∀ i : Fin k_dec, CERel S b L (us i) (zs i))
      (piDECExtract b) () := by
  refine ⟨fun _ _ => False, fun _ h => h, fun u => ⟨fun _ _ h => h, fun msg _ => ?_⟩⟩
  rintro ⟨us, zs, hout, hzs, hnot⟩
  apply hnot
  classical
  have hout' : piDECAccepts (q := q) (d := d) b u msg ∧ piDECOutputInsts b u msg = us := by
    change (if piDECAccepts (q := q) (d := d) b u msg then some (piDECOutputInsts b u msg)
      else none) = some us at hout
    split_ifs at hout with hacc
    exact ⟨hacc, Option.some.inj hout⟩
  rcases hout' with ⟨hacc, rfl⟩
  have hnorm : ∀ p, |(piDECExtract (q := q) (nR := nR_in + nR_wit) (d := d)
      (C := C) (K := K) (s := s) (nR_in := nR_in) (t := t) b u (msg, ()) zs p).valMinAbs| <
      (b ^ k_dec : ℕ) := fun p => by
    simp only [piDECExtract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have htri := Cslib.ForMathlib.ZMod.abs_valMinAbs_sum_le Finset.univ
      (fun i : Fin k_dec => ((b : ZMod q) ^ i.val) * zs i p)
    have hterm : ∀ i : Fin k_dec,
        |(((b : ZMod q) ^ i.val) * zs i p).valMinAbs| ≤ ((b ^ i.val * (b - 1) : ℕ) : ℤ) := by
      intro i
      have hzi : |(zs i p).valMinAbs| ≤ (b - 1 : ℕ) := by
        have := (hzs i).norm_lt p
        omega
      have hcast : ((b : ZMod q) ^ i.val) * zs i p =
          (((b : ℤ) ^ i.val * (zs i p).valMinAbs : ℤ) : ZMod q) := by
        simp [Int.cast_mul, Int.cast_pow, ZMod.coe_valMinAbs]
      rw [hcast]
      calc |((((b : ℤ) ^ i.val * (zs i p).valMinAbs : ℤ) : ZMod q)).valMinAbs|
          ≤ |(b : ℤ) ^ i.val * (zs i p).valMinAbs| := by
            cases q with
            | zero => exact le_rfl
            | succ _ => exact ZMod.abs_valMinAbs_intCast_le _
        _ = (b : ℤ) ^ i.val * |(zs i p).valMinAbs| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (b : ℤ) ^ i.val * (b - 1 : ℕ) := mul_le_mul_of_nonneg_left hzi (by positivity)
        _ = ((b ^ i.val * (b - 1) : ℕ) : ℤ) := by norm_cast
    exact lt_of_le_of_lt (htri.trans (by
      simpa only [Nat.cast_sum] using Finset.sum_le_sum fun i _ => hterm i))
      (Nat.cast_lt.mpr (sum_pow_mul_pred_lt_pow b hb k_dec))
  have hce := ceRel_linearCombo (fun i : Fin k_dec => (b : Negacyclic (ZMod q) d) ^ i.val)
    u.point (piDECOutputInsts b u msg) zs (fun _ => rfl) hzs
    (by rw [combineCEWitness_pow_eq_sum]; exact hnorm)
  rw [combineCEWitness_pow_eq_sum] at hce
  have hinstEq : combineCEInstance (fun i : Fin k_dec => (b : Negacyclic (ZMod q) d) ^ i.val)
      u.point (piDECOutputInsts b u msg) = u := by
    rcases hacc with ⟨hpubNorm, hcommEq, hflatEq, hmatEq⟩
    cases u with
    | mk c x r y ym =>
      simp only [combineCEInstance, piDECOutputInsts, map_pow, map_natCast] at *
      congr 1
      · exact hcommEq.symm
      · simpa [combineCEWitness, sum_pow_smul_splitZModVec (b := b) (k := k_dec) hpubNorm] using
          combineCEWitness_pow_eq_sum (b := b) (splitZModVec b k_dec x)
      · exact hflatEq.symm
      · exact funext fun j => (hmatEq j).symm
  rwa [hinstEq] at hce

/-- **Zero-error straight-line knowledge soundness of `Π_DEC`** (step toward [NguyenSetty2026],
Section 7.5 & Appendix B.4 Theorem 13, pp. 33, 55–56). -/
theorem piDEC_knowledgeSound {q s nR_in nR_wit d t k_dec b : ℕ} (hb : 1 ≤ b)
    {C K : Type} [AddCommGroup C] [CommRing K] [Algebra (ZMod q) K]
    [Module (Negacyclic (ZMod q) d) C]
    {S : CCSStructure (ZMod q) s ((nR_in + nR_wit) * d) t}
    {L : (Fin (nR_in + nR_wit) → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d] C} :
    (piDECReduction (K := K) (k_dec := k_dec) S b L).verifier.KnowledgeSound
      (CERel S (b ^ k_dec) L)
      (fun us zs => ∀ i : Fin k_dec, CERel S b L (us i) (zs i))
      (piDECExtract b) 0 :=
  (piDEC_rbrKnowledgeSound (C := C) (K := K) (S := S) (L := L) hb).toKnowledgeSound

end PiDEC

end Cslib.Crypto.Protocols.Neo
