/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Protocols.ZK.Folding

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nova Relaxed R1CS Folding and Iterated Accumulator Completeness

Formalization of the Nova folding scheme for committed relaxed R1CS and its iterated `N`-step
accumulator-folding completeness over arbitrary `ZMod q`-modules, motivated by Kothapalli, Setty,
and Tzialla ([KothapalliSettyTzialla2022]), using additively homomorphic vector Pedersen
commitments ([Pedersen1991], Section 3, Theorem 3.1) and accumulation ([Valiant2008]).

## Scope

This module formalizes:

1. Vector Pedersen commitments `vecPedersen`, linear/sum homomorphisms, discrete-log collision
   extraction, and bridges to `Cslib.Crypto.PrimeOrderGroupFamily`
   (`extractDL_of_dlRelation`, `extractDL_of_fin_one_dlRelation`, `vecPedersenLaw_perfectHiding`).
2. Standard R1CS (`R1CSInstance`), relaxed R1CS (`RelaxedR1CS`), committed relaxed R1CS
   (`CommittedRelaxedR1CS`), trivial accumulators, and Nova folding (`novaCrossTerm`,
   `novaFoldInstance`, `novaFoldWitness`), proving completeness for every challenge `r : ZMod q`
   (`nova_fold_complete`). Compared to `Cslib.Crypto.Protocols.Groth16.R1CS` (over `ZMod q` on
   `Fin (ℓ + n)` wires), `R1CSInstance` generalizes over `[CommRing F]` and isolates the
   relaxation scalar wire `u` in `Fin (1 + l + n)`.
3. Deterministic 3-challenge special soundness (`nova_fold_threeChallenge_extract`,
   `nova_fold_threeChallenge_extract_standard`) via `3 × 3` Vandermonde inversion directly on
   vectors, returning either valid witnesses or an explicit nontrivial `DLRelation` (with `aE = 0`
   and `aW ≠ 0` in the general extractor), plus the information-theoretic perfectly-binding-key
   soundness step `≤ 2 / q` assuming `ck.gW`-binding
   (`nova_fold_accepting_card_le_two_of_gW_binding`,
   `nova_fold_interactive_soundness_le_of_gW_binding`).
4. Iterated `N`-step accumulator-folding completeness and transcript replay equivalence
   (`nova_ivc_step_invariant`, `nova_ivc_from_trivial_invariant`,
   `novaIVCFold_fst_eq_verifierFold`).

Model boundaries and out-of-scope items:

* `nova_fold_accepting_card_le_two_of_gW_binding` and
  `nova_fold_interactive_soundness_le_of_gW_binding` are information-theoretic steps requiring
  `vecPedersen ck.gW ck.h` to be perfectly binding on witness vectors (`v₁ = v₂` whenever
  commitments collide). That hypothesis holds in free `ZMod q`-modules of rank `≥ n + 1`
  (witnessed in `CslibFrontierTests.Crypto.NovaFolding`), and fails in prime-order groups
  `F.Carrier d` whenever `n ≥ 1` with `h ≠ 0` (every hiding Pedersen key) or whenever `n ≥ 2`;
  over prime-order groups, use the deterministic extractor `nova_fold_threeChallenge_extract` /
  `nova_fold_threeChallenge_extract_standard`, which outputs either valid openings or an explicit
  `DLRelation`.
* Section 8 proves iterated accumulator-folding completeness and `O(N)` `novaIVCVerifierFold`
  transcript replay over lists of standard R1CS instances; it does **not** formalize
  state-transition chaining `z_{i+1} = F(z_i)`, recursive verifier arithmetization, cycle-of-curves
  instantiation, IVC knowledge soundness, Fiat–Shamir ROM compilation, or zero-knowledge
  blinding/simulation.
* [KothapalliSettyTzialla2022] and [Valiant2008] are cited from bibliographic metadata only without
  first-hand PDF inspection of internal section or theorem locators.

## Main definitions

* `Cslib.Crypto.Protocols.NovaFolding.vecPedersen`,
  `Cslib.Crypto.Protocols.NovaFolding.NovaCommitmentKey`,
  `Cslib.Crypto.Protocols.NovaFolding.DLRelation`,
  `Cslib.Crypto.Protocols.NovaFolding.IsNontrivialDLRelation`,
  `Cslib.Crypto.Protocols.NovaFolding.vecPedersenLaw`: vector Pedersen commitments, keys, and
  discrete-log relations.
* `Cslib.Crypto.Protocols.NovaFolding.assembleZ`,
  `Cslib.Crypto.Protocols.NovaFolding.R1CSInstance`,
  `Cslib.Crypto.Protocols.NovaFolding.RelaxedR1CS`,
  `Cslib.Crypto.Protocols.NovaFolding.CommittedRelaxedR1CS`,
  `Cslib.Crypto.Protocols.NovaFolding.RelaxedR1CSWitness`,
  `Cslib.Crypto.Protocols.NovaFolding.toCommittedRelaxed`,
  `Cslib.Crypto.Protocols.NovaFolding.toRelaxedWitness`,
  `Cslib.Crypto.Protocols.NovaFolding.novaTrivialInstance`,
  `Cslib.Crypto.Protocols.NovaFolding.novaTrivialWitness`: R1CS, relaxed/committed R1CS, and
  trivial accumulators.
* `Cslib.Crypto.Protocols.NovaFolding.novaCrossTerm`,
  `Cslib.Crypto.Protocols.NovaFolding.novaFoldInstance`,
  `Cslib.Crypto.Protocols.NovaFolding.novaFoldWitness`: Nova folding step.
* `Cslib.Crypto.Protocols.NovaFolding.novaExtractThreeChallenge`,
  `Cslib.Crypto.Protocols.NovaFolding.novaExtractThreeChallengeStandard`: deterministic 3-challenge
  extractors.
* `Cslib.Crypto.Protocols.NovaFolding.NovaIVCStep`,
  `Cslib.Crypto.Protocols.NovaFolding.NovaIVCVerifierStep`,
  `Cslib.Crypto.Protocols.NovaFolding.novaIVCFoldStep`,
  `Cslib.Crypto.Protocols.NovaFolding.novaIVCFold`,
  `Cslib.Crypto.Protocols.NovaFolding.novaIVCVerifierStep`,
  `Cslib.Crypto.Protocols.NovaFolding.novaIVCVerifierFold`,
  `Cslib.Crypto.Protocols.NovaFolding.novaIVCProverTranscript`,
  `Cslib.Crypto.Protocols.NovaFolding.novaFoldingScheme`,
  `Cslib.Crypto.Protocols.NovaFolding.novaStepToAccumStep`,
  `Cslib.Crypto.Protocols.NovaFolding.novaVerifierStepToAccumVerifierStep`: iterated
  accumulator-folding definitions and generic `ZK.FoldingScheme` instantiation.

## Main results

* `Cslib.Crypto.Protocols.NovaFolding.vecPedersenLaw_perfectHiding`,
  `Cslib.Crypto.Protocols.NovaFolding.extractDL_of_dlRelation`,
  `Cslib.Crypto.Protocols.NovaFolding.extractDL_of_fin_one_dlRelation`: perfect hiding and
  discrete-log extraction in `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.NovaFolding.nova_fold_complete`: Nova folding completeness for all
  `r : ZMod q`.
* `Cslib.Crypto.Protocols.NovaFolding.nova_fold_threeChallenge_extract`,
  `Cslib.Crypto.Protocols.NovaFolding.nova_fold_threeChallenge_extract_standard`,
  `Cslib.Crypto.Protocols.NovaFolding.novaExtractThreeChallenge_novaFoldWitness`,
  `Cslib.Crypto.Protocols.NovaFolding.novaExtractThreeChallenge_eq_inr_of_foldWitness_ne`:
  deterministic 3-special soundness with explicit witness or `DLRelation` extraction.
* `Cslib.Crypto.Protocols.NovaFolding.nova_fold_accepting_card_le_two_of_gW_binding`,
  `Cslib.Crypto.Protocols.NovaFolding.nova_fold_interactive_soundness_le_of_gW_binding`:
  information-theoretic `2 / q` soundness bound under perfectly `gW`-binding keys.
* `Cslib.Crypto.Protocols.NovaFolding.novaFoldingScheme_complete`,
  `Cslib.Crypto.Protocols.NovaFolding.novaFoldingScheme_specialSoundness_of_gW_binding`,
  `Cslib.Crypto.Protocols.NovaFolding.novaFoldingScheme_soundness_of_gW_binding`: generic
  `ZK.FoldingScheme` completeness, `3`-special soundness, and `2 / q` soundness in `ℝ≥0` under
  perfectly `gW`-binding keys.
* `Cslib.Crypto.Protocols.NovaFolding.novaFoldingScheme_accumFold_eq_novaIVCFold`,
  `Cslib.Crypto.Protocols.NovaFolding.novaFoldingScheme_accumProverTranscript_eq`,
  `Cslib.Crypto.Protocols.NovaFolding.novaFoldingScheme_accumVerifierFold_eq`,
  `Cslib.Crypto.Protocols.NovaFolding.nova_ivc_step_invariant`,
  `Cslib.Crypto.Protocols.NovaFolding.nova_ivc_from_trivial_invariant`,
  `Cslib.Crypto.Protocols.NovaFolding.novaIVCFold_fst_eq_verifierFold`: iterated `N`-step
  accumulator-folding completeness and verifier transcript replay equivalence via
  `ZK.FoldingScheme`.

## Implementation notes

* `CommittedRelaxedR1CS.IsSatisfied` and `IsNontrivialDLRelation` are modeled as `Prop`-valued
  structures with named fields (`commE_eq`, `commW_eq`, `relaxed_sat`; `sum_eq_zero`,
  `nontrivial`) rather than nested conjunctions.
* Relaxed R1CS satisfiability is manipulated algebraically through the internal residual
  `relaxedResidual`, which expands into degree-0, degree-1, and degree-2 terms in `r`
  (`relaxed_fold_residual_expand`) so completeness and 3-challenge Vandermonde extraction share
  one decomposition.
* Internal `2 × 2` witness extraction (`novaExtractW`) and `3 × 3` error-vector extraction
  (`novaExtractE`) return private named record structures (`ExtractedW`, `ExtractedE`) to keep
  the extraction lemmas free of nested product projections.

## References

* [A. Kothapalli, S. Setty, and I. Tzialla, *Nova: Recursive Zero-Knowledge Arguments from
  Folding Schemes*][KothapalliSettyTzialla2022].
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [P. Valiant, *Incrementally Verifiable Computation or Proofs of Knowledge Imply Time/Space
  Efficiency*][Valiant2008].
-/

public section

namespace Cslib.Crypto.Protocols.NovaFolding

open scoped BigOperators ENNReal NNReal
open Finset Matrix Cslib.Crypto Cslib.Probability

/-! ### Section 1: Vector Pedersen Commitments and Discrete-Log Relations -/

section VectorPedersen

variable {q k m n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Additively homomorphic vector Pedersen commitment over a `ZMod q`-module `G`:
`vecPedersen g h v r = (∑ i, v i • g i) + r • h`. -/
@[expose] def vecPedersen (g : Fin k → G) (h : G) (v : Fin k → ZMod q) (r : ZMod q) : G :=
  (∑ i, v i • g i) + r • h

@[simp]
theorem vecPedersen_zero (g : Fin k → G) (h : G) :
    vecPedersen g h (0 : Fin k → ZMod q) (0 : ZMod q) = 0 := by
  simp [vecPedersen]

/-- Additive homomorphism of vector Pedersen commitments. -/
theorem vecPedersen_add (g : Fin k → G) (h : G) (v₁ v₂ : Fin k → ZMod q) (r₁ r₂ : ZMod q) :
    vecPedersen g h (v₁ + v₂) (r₁ + r₂) = vecPedersen g h v₁ r₁ + vecPedersen g h v₂ r₂ := by
  simp only [vecPedersen, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- Subtraction homomorphism of vector Pedersen commitments. -/
theorem vecPedersen_sub (g : Fin k → G) (h : G) (v₁ v₂ : Fin k → ZMod q) (r₁ r₂ : ZMod q) :
    vecPedersen g h (v₁ - v₂) (r₁ - r₂) = vecPedersen g h v₁ r₁ - vecPedersen g h v₂ r₂ := by
  simp only [vecPedersen, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

/-- Scalar-multiplication homomorphism of vector Pedersen commitments. -/
theorem vecPedersen_smul (g : Fin k → G) (h : G) (c : ZMod q) (v : Fin k → ZMod q) (r : ZMod q) :
    vecPedersen g h (c • v) (c * r) = c • vecPedersen g h v r := by
  simp [vecPedersen, mul_smul, Finset.smul_sum]

/-- Linear combination homomorphism of vector Pedersen commitments. -/
theorem vecPedersen_linearCombo (g : Fin k → G) (h : G) (c : ZMod q)
    (v₁ v₂ : Fin k → ZMod q) (r₁ r₂ : ZMod q) :
    vecPedersen g h (v₁ + c • v₂) (r₁ + c * r₂) =
      vecPedersen g h v₁ r₁ + c • vecPedersen g h v₂ r₂ := by
  rw [vecPedersen_add, vecPedersen_smul]

/-- Finite-sum homomorphism of vector Pedersen commitments. -/
theorem vecPedersen_finset_sum {ι : Type*} (s : Finset ι) (g : Fin k → G) (h : G)
    (v : ι → Fin k → ZMod q) (r : ι → ZMod q) :
    vecPedersen g h (∑ a ∈ s, v a) (∑ a ∈ s, r a) = ∑ a ∈ s, vecPedersen g h (v a) (r a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, vecPedersen_add, ih]

/-- Public commitment key for Nova committed relaxed R1CS: witness generators `gW`, error-vector
generators `gE`, and blinding generator `h`. -/
structure NovaCommitmentKey (q : ℕ) (G : Type*) (m n : ℕ) where
  /-- Generators for committing to witness vectors `W : Fin n → ZMod q`. -/
  gW : Fin n → G
  /-- Generators for committing to error and cross-term vectors `E, T : Fin m → ZMod q`. -/
  gE : Fin m → G
  /-- Blinding generator. -/
  h : G

/-- Candidate linear relation `(aW, aE, b)` among the generators `(gW, gE, h)` of a
`NovaCommitmentKey`. -/
structure DLRelation (q m n : ℕ) where
  /-- Coefficients on the witness generators `gW`. -/
  aW : Fin n → ZMod q
  /-- Coefficients on the error generators `gE`. -/
  aE : Fin m → ZMod q
  /-- Coefficient on the blinding generator `h`. -/
  b : ZMod q

/-- A discrete-log relation `(aW, aE, b)` is nontrivial for `ck = (gW, gE, h)` when the linear
combination vanishes in `G` and at least one coefficient is nonzero. -/
structure IsNontrivialDLRelation (ck : NovaCommitmentKey q G m n)
    (rel : DLRelation q m n) : Prop where
  /-- The linear combination of generators vanishes in `G`. -/
  sum_eq_zero : (∑ i, rel.aW i • ck.gW i) + (∑ j, rel.aE j • ck.gE j) + rel.b • ck.h = 0
  /-- At least one coefficient is nonzero. -/
  nontrivial : rel.aW ≠ 0 ∨ rel.aE ≠ 0 ∨ rel.b ≠ 0

/-- Any witness-commitment collision `vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂`
with `v₁ ≠ v₂` yields a nontrivial discrete-log relation among `(gW, gE, h)`. -/
theorem isNontrivialDLRelation_of_gW_collision (ck : NovaCommitmentKey q G m n)
    {v₁ v₂ : Fin n → ZMod q} {r₁ r₂ : ZMod q} (hne : v₁ ≠ v₂)
    (heq : vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂) :
    IsNontrivialDLRelation ck ⟨v₁ - v₂, 0, r₁ - r₂⟩ where
  sum_eq_zero := by
    have hsub : vecPedersen ck.gW ck.h (v₁ - v₂) (r₁ - r₂) = 0 := by
      rw [vecPedersen_sub, heq, sub_self]
    simpa [vecPedersen] using hsub
  nontrivial := Or.inl (sub_ne_zero.mpr hne)

/-- Any error-commitment collision `vecPedersen ck.gE ck.h e₁ r₁ = vecPedersen ck.gE ck.h e₂ r₂`
with `e₁ ≠ e₂` yields a nontrivial discrete-log relation among `(gW, gE, h)`. -/
theorem isNontrivialDLRelation_of_gE_collision (ck : NovaCommitmentKey q G m n)
    {e₁ e₂ : Fin m → ZMod q} {r₁ r₂ : ZMod q} (hne : e₁ ≠ e₂)
    (heq : vecPedersen ck.gE ck.h e₁ r₁ = vecPedersen ck.gE ck.h e₂ r₂) :
    IsNontrivialDLRelation ck ⟨0, e₁ - e₂, r₁ - r₂⟩ where
  sum_eq_zero := by
    have hsub : vecPedersen ck.gE ck.h (e₁ - e₂) (r₁ - r₂) = 0 := by
      rw [vecPedersen_sub, heq, sub_self]
    simpa [vecPedersen] using hsub
  nontrivial := Or.inr (Or.inl (sub_ne_zero.mpr hne))

end VectorPedersen

/-! ### Section 2: Prime-Order Group Family Bridge (Pedersen Hiding & DLOG Extraction) -/

section PrimeOrderBridge

variable (F : PrimeOrderGroupFamily)

/-- Extracting the discrete logarithm `α` of `h = α • F.generator d` from a vanishing linear
relation with `rel.b ≠ 0` when `gW, gE` have known exponents `γW, γE`. -/
theorem extractDL_of_dlRelation {m n : ℕ} (d : F.Desc)
    (γW : Fin n → ZMod (F.order d)) (γE : Fin m → ZMod (F.order d)) (α : ZMod (F.order d))
    {rel : DLRelation (F.order d) m n}
    (hzero : (∑ i, rel.aW i • (γW i • F.generator d)) +
      (∑ j, rel.aE j • (γE j • F.generator d)) + rel.b • (α • F.generator d) = 0)
    (hb : rel.b ≠ 0) :
    (-rel.b)⁻¹ * ((∑ i, rel.aW i * γW i) + ∑ j, rel.aE j * γE j) = α := by
  have h0 : ((∑ i, rel.aW i * γW i) + (∑ j, rel.aE j * γE j) + rel.b * α) • F.generator d =
      (0 : ZMod (F.order d)) • F.generator d := by
    simpa only [smul_smul, add_smul, Finset.sum_smul, zero_smul] using hzero
  have hsum : (∑ i, rel.aW i * γW i) + (∑ j, rel.aE j * γE j) + rel.b * α = 0 :=
    F.smul_generator_injective d h0
  have hneg : (-rel.b) * α = (∑ i, rel.aW i * γW i) + ∑ j, rel.aE j * γE j := by
    linear_combination -hsum
  rw [← hneg, inv_mul_cancel_left₀ (neg_ne_zero.mpr hb)]

/-- For a length-1 witness generator `gW = fun _ => F.generator d` and key `h = α • F.generator d`,
any vanishing linear relation with `rel.aE = 0` and `rel.aW ≠ 0` (the form emitted by
`nova_fold_threeChallenge_extract`) automatically has `rel.b ≠ 0` and recovers `α` via
`PedersenCommitment`. -/
theorem extractDL_of_fin_one_dlRelation {m : ℕ} (d : F.Desc)
    (gE : Fin m → F.Carrier d) (α : ZMod (F.order d)) {rel : DLRelation (F.order d) m 1}
    (hzero : (∑ i, rel.aW i • (fun _ : Fin 1 => F.generator d) i) +
      (∑ j, rel.aE j • gE j) + rel.b • (α • F.generator d) = 0)
    (haE : rel.aE = 0) (haW : rel.aW ≠ 0) :
    rel.b ≠ 0 ∧ (-rel.b)⁻¹ * rel.aW 0 = α := by
  have haW0 : rel.aW 0 ≠ 0 :=
    fun h0 => haW (funext fun i => (Subsingleton.elim i 0).symm ▸ h0)
  have hcomm : F.pedersenCommit d (α • F.generator d) (rel.aW 0) rel.b =
      F.pedersenCommit d (α • F.generator d) 0 0 := by
    rw [haE] at hzero
    simpa [PrimeOrderGroupFamily.pedersenCommit] using hzero
  have hne : ((rel.aW 0 : ZMod (F.order d)), rel.b) ≠ (0, 0) :=
    fun h => haW0 (Prod.mk.inj h).1
  have hbne : (0 : ZMod (F.order d)) ≠ rel.b := F.ne_of_pedersenCommit_eq hne hcomm
  have hα := F.inv_mul_eq_of_pedersenCommit_eq hne hcomm
  refine ⟨hbne.symm, ?_⟩
  simpa only [zero_sub, sub_zero] using hα

/-- Distribution of `vecPedersen g h v r` under a uniform blinding scalar `r : ZMod (F.order d)`. -/
@[expose] noncomputable def vecPedersenLaw {k : ℕ} (d : F.Desc) (g : Fin k → F.Carrier d)
    (h : F.Carrier d) (v : Fin k → ZMod (F.order d)) : PMF (F.Carrier d) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).map (vecPedersen g h v)

/-- **Perfect hiding of vector Pedersen commitments**: for any non-identity blinding generator
`h ≠ 0`, `vecPedersenLaw d g h v` is uniform on `F.Carrier d`, independent of `v`. -/
theorem vecPedersenLaw_eq_uniform_of_ne_zero {k : ℕ} (d : F.Desc) (g : Fin k → F.Carrier d)
    {h : F.Carrier d} (hh : h ≠ 0) (v : Fin k → ZMod (F.order d)) :
    vecPedersenLaw F d g h v =
      (PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d) := by
  obtain ⟨m, hm⟩ := F.smul_generator_surjective d (∑ i, v i • g i)
  have hfun : vecPedersen g h v = F.pedersenCommit d h m := by
    funext r
    simp only [vecPedersen, PrimeOrderGroupFamily.pedersenCommit, hm]
  rw [vecPedersenLaw, hfun]
  exact F.pedersenCommitLaw_eq_uniform_of_ne_zero d hh m

/-- Perfect hiding: for `h ≠ 0`, any two vectors `v₁, v₂` induce identical commitment laws. -/
theorem vecPedersenLaw_perfectHiding {k : ℕ} (d : F.Desc) (g : Fin k → F.Carrier d)
    {h : F.Carrier d} (hh : h ≠ 0) (v₁ v₂ : Fin k → ZMod (F.order d)) :
    vecPedersenLaw F d g h v₁ = vecPedersenLaw F d g h v₂ := by
  rw [vecPedersenLaw_eq_uniform_of_ne_zero F d g hh v₁,
    vecPedersenLaw_eq_uniform_of_ne_zero F d g hh v₂]

end PrimeOrderBridge

/-! ### Section 3: R1CS, Relaxed R1CS, and Committed Relaxed R1CS -/

section R1CSDefs

/-- Assemble the witness-instance vector `Z = (u, x, W) : Fin (1 + l + n) → F` from scalar `u`,
public input `x : Fin l → F`, and private witness `W : Fin n → F`. -/
@[expose] def assembleZ {F : Type*} {l n : ℕ} (u : F) (x : Fin l → F) (W : Fin n → F) :
    Fin (1 + l + n) → F := fun i =>
  if _ : i.val = 0 then u
  else if h1 : i.val < 1 + l then x ⟨i.val - 1, by omega⟩
  else W ⟨i.val - (1 + l), by omega⟩

@[simp]
theorem assembleZ_zero {F : Type*} [Zero F] {l n : ℕ} :
    assembleZ (0 : F) (0 : Fin l → F) (0 : Fin n → F) = 0 := by
  funext i
  simp only [assembleZ, Pi.zero_apply]
  split_ifs <;> rfl

/-- `assembleZ` is additive in `(u, x, W)`. -/
theorem assembleZ_add {F : Type*} [Add F] {l n : ℕ} (u₁ u₂ : F) (x₁ x₂ : Fin l → F)
    (W₁ W₂ : Fin n → F) :
    assembleZ (u₁ + u₂) (x₁ + x₂) (W₁ + W₂) = assembleZ u₁ x₁ W₁ + assembleZ u₂ x₂ W₂ := by
  funext i
  simp only [assembleZ, Pi.add_apply]
  split_ifs <;> rfl

/-- `assembleZ` commutes with scalar multiplication. -/
theorem assembleZ_smul {F : Type*} [Mul F] {l n : ℕ} (r u : F) (x : Fin l → F) (W : Fin n → F) :
    assembleZ (r * u) (fun j => r * x j) (fun k => r * W k) = fun i => r * assembleZ u x W i := by
  funext i
  simp only [assembleZ]
  split_ifs <;> rfl

/-- Linear-combination formula for `assembleZ` over any semiring `F`. -/
theorem assembleZ_linearCombo {F : Type*} [Semiring F] {l n : ℕ} (r u₁ u₂ : F)
    (x₁ x₂ : Fin l → F) (W₁ W₂ : Fin n → F) :
    assembleZ (u₁ + r * u₂) (x₁ + r • x₂) (W₁ + r • W₂) =
      assembleZ u₁ x₁ W₁ + r • assembleZ u₂ x₂ W₂ := by
  funext i
  simp only [assembleZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- `assembleZ` is injective in `(u, x, W)`. -/
theorem assembleZ_injective {F : Type*} {l n : ℕ} {u₁ u₂ : F}
    {x₁ x₂ : Fin l → F} {W₁ W₂ : Fin n → F}
    (h : assembleZ u₁ x₁ W₁ = assembleZ u₂ x₂ W₂) :
    u₁ = u₂ ∧ x₁ = x₂ ∧ W₁ = W₂ := by
  refine ⟨?_, funext fun j => ?_, funext fun k => ?_⟩
  · have h0 := congrFun h ⟨0, by omega⟩
    simpa only [assembleZ, ↓reduceDIte] using h0
  · have hj := congrFun h ⟨1 + j.val, by omega⟩
    have hne : (1 + j.val) ≠ 0 := by omega
    have hlt : 1 + j.val < 1 + l := by omega
    simpa only [assembleZ, hne, ↓reduceDIte, hlt, Nat.add_sub_cancel_left] using hj
  · have hk := congrFun h ⟨1 + l + k.val, by omega⟩
    have hne : (1 + l + k.val) ≠ 0 := by omega
    have hge : ¬ (1 + l + k.val < 1 + l) := by omega
    simpa only [assembleZ, hne, ↓reduceDIte, hge, Nat.add_sub_cancel_left] using hk

/-- Rank-1 Constraint System (R1CS) structure `(A, B, C)` with `m` constraints, `l` public
inputs, and `n` private witness variables over a ring `F`. Unlike
`Cslib.Crypto.Protocols.Groth16.R1CS` (over `ZMod q` on `Fin (ℓ + n)` wires), `R1CSInstance`
generalizes over `[CommRing F]` and places the relaxation scalar wire `u` at coordinate `0` of
`Fin (1 + l + n)`. -/
structure R1CSInstance (F : Type*) (m l n : ℕ) where
  /-- Left constraint matrix `A ∈ F^{m × (1 + l + n)}`. -/
  A : Matrix (Fin m) (Fin (1 + l + n)) F
  /-- Right constraint matrix `B ∈ F^{m × (1 + l + n)}`. -/
  B : Matrix (Fin m) (Fin (1 + l + n)) F
  /-- Output constraint matrix `C ∈ F^{m × (1 + l + n)}`. -/
  C : Matrix (Fin m) (Fin (1 + l + n)) F

/-- Standard R1CS satisfiability: `(A *ᵥ Z) * (B *ᵥ Z) = C *ᵥ Z` where `Z = (1, x, W)`. -/
@[expose] def R1CSInstance.IsSatisfied {F : Type*} [CommRing F] {m l n : ℕ}
    (S : R1CSInstance F m l n) (x : Fin l → F) (W : Fin n → F) : Prop :=
  S.A.mulVec (assembleZ 1 x W) * S.B.mulVec (assembleZ 1 x W) = S.C.mulVec (assembleZ 1 x W)

/-- Uncommitted Relaxed R1CS instance `(E, u, x)`. -/
structure RelaxedR1CS (F : Type*) (m l : ℕ) where
  /-- Error (slack) vector `E ∈ F^m`. -/
  E : Fin m → F
  /-- Scalar relaxation factor `u ∈ F`. -/
  u : F
  /-- Public I/O vector `x ∈ F^l`. -/
  x : Fin l → F

/-- Relaxed R1CS satisfiability: `(A *ᵥ Z) * (B *ᵥ Z) = u • (C *ᵥ Z) + E` where
`Z = (u, x, W)`. -/
@[expose] def RelaxedR1CS.IsSatisfied {F : Type*} [CommRing F] {m l n : ℕ}
    (S : R1CSInstance F m l n) (U : RelaxedR1CS F m l) (W : Fin n → F) : Prop :=
  S.A.mulVec (assembleZ U.u U.x W) * S.B.mulVec (assembleZ U.u U.x W) =
    U.u • S.C.mulVec (assembleZ U.u U.x W) + U.E

/-- Committed Relaxed R1CS instance `U = (commE, u, commW, x)` over a `ZMod q`-module `G`. -/
@[ext] structure CommittedRelaxedR1CS (q : ℕ) (G : Type*) (m l : ℕ) where
  /-- Commitment to the error vector `E : Fin m → ZMod q`. -/
  commE : G
  /-- Scalar relaxation factor `u : ZMod q`. -/
  u : ZMod q
  /-- Commitment to the witness vector `W : Fin n → ZMod q`. -/
  commW : G
  /-- Public I/O vector `x : Fin l → ZMod q`. -/
  x : Fin l → ZMod q

/-- Decidable equality on `CommittedRelaxedR1CS` when `G` has decidable equality. -/
instance {q m l : ℕ} {G : Type*} [DecidableEq G] :
    DecidableEq (CommittedRelaxedR1CS q G m l) := fun _ _ =>
  decidable_of_iff _ CommittedRelaxedR1CS.ext_iff.symm

/-- Witness `(E, rE, W, rW)` for a committed relaxed R1CS instance. -/
@[ext] structure RelaxedR1CSWitness (q m n : ℕ) where
  /-- Error vector `E : Fin m → ZMod q`. -/
  E : Fin m → ZMod q
  /-- Blinding scalar `rE` for `commE`. -/
  rE : ZMod q
  /-- Private witness vector `W : Fin n → ZMod q`. -/
  W : Fin n → ZMod q
  /-- Blinding scalar `rW` for `commW`. -/
  rW : ZMod q

/-- Decidable equality on `RelaxedR1CSWitness`. -/
instance {q m n : ℕ} : DecidableEq (RelaxedR1CSWitness q m n) := fun _ _ =>
  decidable_of_iff _ RelaxedR1CSWitness.ext_iff.symm

/-- Satisfiability of a committed relaxed R1CS instance-witness pair `(U, W)` under R1CS
structure `S` and vector Pedersen commitment key `ck`. -/
structure CommittedRelaxedR1CS.IsSatisfied {q m l n : ℕ} {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (U : CommittedRelaxedR1CS q G m l) (W : RelaxedR1CSWitness q m n) : Prop where
  /-- The error vector `W.E` with blinding `W.rE` opens `U.commE`. -/
  commE_eq : vecPedersen ck.gE ck.h W.E W.rE = U.commE
  /-- The witness vector `W.W` with blinding `W.rW` opens `U.commW`. -/
  commW_eq : vecPedersen ck.gW ck.h W.W W.rW = U.commW
  /-- The uncommitted relaxed R1CS constraint holds. -/
  relaxed_sat : RelaxedR1CS.IsSatisfied S ⟨W.E, U.u, U.x⟩ W.W

/-- Decidability of `CommittedRelaxedR1CS.IsSatisfied` when `G` has decidable equality. -/
instance {q m l n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (U : CommittedRelaxedR1CS q G m l) (W : RelaxedR1CSWitness q m n) :
    Decidable (U.IsSatisfied S ck W) :=
  decidable_of_iff
    (vecPedersen ck.gE ck.h W.E W.rE = U.commE ∧
      vecPedersen ck.gW ck.h W.W W.rW = U.commW ∧
      S.A.mulVec (assembleZ U.u U.x W.W) * S.B.mulVec (assembleZ U.u U.x W.W) =
        U.u • S.C.mulVec (assembleZ U.u U.x W.W) + W.E)
    ⟨fun ⟨hE, hW, hR⟩ => ⟨hE, hW, hR⟩, fun ⟨hE, hW, hR⟩ => ⟨hE, hW, hR⟩⟩

/-- Embed a standard committed R1CS instance `(commW, x)` with `commE = 0` and `u = 1`. -/
@[expose] def toCommittedRelaxed {q m l : ℕ} {G : Type*} [Zero G]
    (commW : G) (x : Fin l → ZMod q) : CommittedRelaxedR1CS q G m l := ⟨0, 1, commW, x⟩

/-- Embed a standard R1CS witness `(W, rW)` into a relaxed R1CS witness with `E = 0, rE = 0`. -/
@[expose] def toRelaxedWitness {q m n : ℕ} (W : Fin n → ZMod q) (rW : ZMod q) :
    RelaxedR1CSWitness q m n := ⟨0, 0, W, rW⟩

/-- A standard committed R1CS pair `(commW, x)` and `(W, rW)` satisfies committed relaxed R1CS
iff `W` opens `commW` and satisfies standard R1CS for `x`. -/
theorem isSatisfied_toCommittedRelaxed_iff {q m l n : ℕ} {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (commW : G) (x : Fin l → ZMod q) (W : Fin n → ZMod q) (rW : ZMod q) :
    (toCommittedRelaxed (m := m) commW x).IsSatisfied S ck (toRelaxedWitness (m := m) W rW) ↔
      vecPedersen ck.gW ck.h W rW = commW ∧ S.IsSatisfied x W := by
  refine ⟨fun ⟨_, hW, hR⟩ => ⟨hW, ?_⟩,
    fun ⟨hW, hR⟩ => ⟨by simp [toCommittedRelaxed, toRelaxedWitness], hW, ?_⟩⟩ <;>
    simpa [RelaxedR1CS.IsSatisfied, R1CSInstance.IsSatisfied, toCommittedRelaxed,
      toRelaxedWitness] using hR

/-- Trivial base committed relaxed R1CS instance `(0, 0, 0, 0)` used to initialize Nova IVC. -/
@[expose] def novaTrivialInstance {q m l : ℕ} {G : Type*} [Zero G] :
    CommittedRelaxedR1CS q G m l := ⟨0, 0, 0, 0⟩

/-- Trivial base witness `(0, 0, 0, 0)` satisfying `novaTrivialInstance`. -/
@[expose] def novaTrivialWitness {q m n : ℕ} : RelaxedR1CSWitness q m n := ⟨0, 0, 0, 0⟩

/-- The trivial base accumulator `(0, 0, 0, 0)` always satisfies committed relaxed R1CS. -/
theorem novaTrivial_isSatisfied {q m l n : ℕ} {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n) :
    (novaTrivialInstance (q := q) (G := G) (m := m) (l := l)).IsSatisfied S ck
      (novaTrivialWitness (q := q) (m := m) (n := n)) where
  commE_eq := by simp [novaTrivialInstance, novaTrivialWitness]
  commW_eq := by simp [novaTrivialInstance, novaTrivialWitness]
  relaxed_sat := by simp [RelaxedR1CS.IsSatisfied, novaTrivialInstance, novaTrivialWitness]

end R1CSDefs

/-! ### Section 4: Nova Folding Scheme and Completeness -/

section NovaFoldingScheme

/-- Nova cross-term vector
`T = (A Z₁) * (B Z₂) + (A Z₂) * (B Z₁) - u₁ • (C Z₂) - u₂ • (C Z₁)`. -/
@[expose] def novaCrossTerm {F : Type*} [CommRing F] {m l n : ℕ}
    (S : R1CSInstance F m l n)
    (u₁ : F) (x₁ : Fin l → F) (W₁ : Fin n → F)
    (u₂ : F) (x₂ : Fin l → F) (W₂ : Fin n → F) : Fin m → F :=
  let Z₁ := assembleZ u₁ x₁ W₁
  let Z₂ := assembleZ u₂ x₂ W₂
  S.A.mulVec Z₁ * S.B.mulVec Z₂ + S.A.mulVec Z₂ * S.B.mulVec Z₁ -
    u₁ • S.C.mulVec Z₂ - u₂ • S.C.mulVec Z₁

/-- Verifier's folded committed relaxed R1CS instance for challenge `r : ZMod q` and cross-term
commitment `commT : G`. -/
@[expose] def novaFoldInstance {q m l : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (U₁ U₂ : CommittedRelaxedR1CS q G m l) (commT : G) (r : ZMod q) :
    CommittedRelaxedR1CS q G m l where
  commE := U₁.commE + r • commT + (r ^ 2) • U₂.commE
  u := U₁.u + r * U₂.u
  commW := U₁.commW + r • U₂.commW
  x := U₁.x + r • U₂.x

/-- Prover's folded relaxed R1CS witness for challenge `r : ZMod q`, cross-term `T`, and
blinding `rT`. -/
@[expose] def novaFoldWitness {q m n : ℕ}
    (W₁ W₂ : RelaxedR1CSWitness q m n) (T : Fin m → ZMod q) (rT r : ZMod q) :
    RelaxedR1CSWitness q m n where
  E := W₁.E + r • T + (r ^ 2) • W₂.E
  rE := W₁.rE + r * rT + (r ^ 2) * W₂.rE
  W := W₁.W + r • W₂.W
  rW := W₁.rW + r * W₂.rW

/-- Residual vector `(A *ᵥ Z) * (B *ᵥ Z) - (u • (C *ᵥ Z) + E)` of a relaxed R1CS constraint. -/
private def relaxedResidual {F : Type*} [CommRing F] {m l n : ℕ}
    (S : R1CSInstance F m l n) (u : F) (x : Fin l → F) (W : Fin n → F) (E : Fin m → F) :
    Fin m → F :=
  let Z := assembleZ u x W
  S.A.mulVec Z * S.B.mulVec Z - (u • S.C.mulVec Z + E)

private theorem relaxedResidual_eq_zero_iff {F : Type*} [CommRing F] {m l n : ℕ}
    (S : R1CSInstance F m l n) (u : F) (x : Fin l → F) (W : Fin n → F) (E : Fin m → F) :
    relaxedResidual S u x W E = 0 ↔ RelaxedR1CS.IsSatisfied S ⟨E, u, x⟩ W :=
  sub_eq_zero

/-- Algebraic expansion of the folded relaxed-R1CS residual at challenge `r`: the residual splits
exactly into degree-0, degree-1, and degree-2 defects in `r`. -/
private theorem relaxed_fold_residual_expand {F : Type*} [CommRing F] {m l n : ℕ}
    (S : R1CSInstance F m l n)
    (u₁ u₂ : F) (x₁ x₂ : Fin l → F) (W₁ W₂ : Fin n → F)
    (E₁ T E₂ : Fin m → F) (r : F) :
    relaxedResidual S (u₁ + r * u₂) (x₁ + r • x₂) (W₁ + r • W₂)
        (E₁ + r • T + (r ^ 2) • E₂) =
      relaxedResidual S u₁ x₁ W₁ E₁ +
        r • (novaCrossTerm S u₁ x₁ W₁ u₂ x₂ W₂ - T) +
        (r ^ 2) • relaxedResidual S u₂ x₂ W₂ E₂ := by
  dsimp only [relaxedResidual]
  have hZ' := assembleZ_linearCombo r u₁ u₂ x₁ x₂ W₁ W₂
  rw [hZ', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  funext i
  dsimp only [novaCrossTerm]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Completeness of Nova Folding**: folding any two satisfying
committed relaxed R1CS pairs `(U₁, W₁)` and `(U₂, W₂)` with cross-term `T = novaCrossTerm ...`
and commitment `commT = vecPedersen ck.gE ck.h T rT` yields a satisfying folded pair for every
challenge `r : ZMod q`. -/
theorem nova_fold_complete {q m l n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (U₁ U₂ : CommittedRelaxedR1CS q G m l) (W₁ W₂ : RelaxedR1CSWitness q m n)
    (h₁ : U₁.IsSatisfied S ck W₁) (h₂ : U₂.IsSatisfied S ck W₂)
    (rT r : ZMod q) :
    (novaFoldInstance U₁ U₂
        (vecPedersen ck.gE ck.h (novaCrossTerm S U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W) rT) r).IsSatisfied
      S ck (novaFoldWitness W₁ W₂ (novaCrossTerm S U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W) rT r) where
  commE_eq := by
    simp only [novaFoldInstance, novaFoldWitness]
    rw [vecPedersen_add, vecPedersen_add, vecPedersen_smul, vecPedersen_smul,
      h₁.commE_eq, h₂.commE_eq]
  commW_eq := by
    simp only [novaFoldInstance, novaFoldWitness]
    rw [vecPedersen_linearCombo, h₁.commW_eq, h₂.commW_eq]
  relaxed_sat := by
    rw [← relaxedResidual_eq_zero_iff]
    dsimp only [novaFoldInstance, novaFoldWitness]
    rw [relaxed_fold_residual_expand]
    rw [(relaxedResidual_eq_zero_iff ..).mpr h₁.relaxed_sat,
      (relaxedResidual_eq_zero_iff ..).mpr h₂.relaxed_sat, sub_self]
    simp

end NovaFoldingScheme

/-! ### Section 5: Explicit `2 × 2` and `3 × 3` Vandermonde Systems -/

section Vandermonde

/-- The `2 × 2` Vandermonde matrix for challenges `(r₀, r₁)`. -/
private def vandermonde2 {F : Type*} [CommRing F] (r₀ r₁ : F) : Matrix (Fin 2) (Fin 2) F :=
  ![![1, r₀], ![1, r₁]]

/-- Explicit inverse of `vandermonde2 r₀ r₁` when `r₀ ≠ r₁`. -/
private def vandermonde2Inv {F : Type*} [Field F] (r₀ r₁ : F) : Matrix (Fin 2) (Fin 2) F :=
  let d := r₁ - r₀
  ![![r₁ / d, -r₀ / d], ![-1 / d, 1 / d]]

/-- Left inverse identity for `vandermonde2Inv` when `r₀ ≠ r₁`. -/
private theorem vandermonde2Inv_mul {F : Type*} [Field F] {r₀ r₁ : F} (h01 : r₀ ≠ r₁) :
    vandermonde2Inv r₀ r₁ * vandermonde2 r₀ r₁ = 1 := by
  have hd : r₁ - r₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  match i, j with
  | 0, 0 | 1, 1 =>
    rw [Matrix.one_apply_eq]
    simp only [vandermonde2Inv, vandermonde2, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd]
    ring
  | 0, 1 | 1, 0 =>
    rw [Matrix.one_apply_ne (by decide)]
    simp only [vandermonde2Inv, vandermonde2, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd]
    ring

/-- Right inverse identity for `vandermonde2Inv` when `r₀ ≠ r₁`. -/
private theorem mul_vandermonde2Inv {F : Type*} [Field F] {r₀ r₁ : F} (h01 : r₀ ≠ r₁) :
    vandermonde2 r₀ r₁ * vandermonde2Inv r₀ r₁ = 1 :=
  mul_eq_one_comm.mp (vandermonde2Inv_mul h01)

/-- The `3 × 3` Vandermonde matrix for challenges `(r₀, r₁, r₂)`. -/
private def vandermonde3 {F : Type*} [CommRing F] (r₀ r₁ r₂ : F) : Matrix (Fin 3) (Fin 3) F :=
  ![![1, r₀, r₀ ^ 2], ![1, r₁, r₁ ^ 2], ![1, r₂, r₂ ^ 2]]

/-- Explicit Lagrange inverse of `vandermonde3 r₀ r₁ r₂` when `r₀, r₁, r₂` are pairwise distinct. -/
private def vandermonde3Inv {F : Type*} [Field F] (r₀ r₁ r₂ : F) : Matrix (Fin 3) (Fin 3) F :=
  let d₀ := (r₀ - r₁) * (r₀ - r₂)
  let d₁ := (r₁ - r₀) * (r₁ - r₂)
  let d₂ := (r₂ - r₀) * (r₂ - r₁)
  ![![r₁ * r₂ / d₀, r₀ * r₂ / d₁, r₀ * r₁ / d₂],
    ![-(r₁ + r₂) / d₀, -(r₀ + r₂) / d₁, -(r₀ + r₁) / d₂],
    ![1 / d₀, 1 / d₁, 1 / d₂]]

/-- Right inverse identity `vandermonde3 * vandermonde3Inv = 1` for pairwise distinct nodes. -/
private theorem mul_vandermonde3Inv {F : Type*} [Field F] {r₀ r₁ r₂ : F}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) :
    vandermonde3 r₀ r₁ r₂ * vandermonde3Inv r₀ r₁ r₂ = 1 := by
  have hd₀ : (r₀ - r₁) * (r₀ - r₂) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02)
  have hd₁ : (r₁ - r₀) * (r₁ - r₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h12)
  have hd₂ : (r₂ - r₀) * (r₂ - r₁) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 =>
    rw [Matrix.one_apply_eq]
    simp only [vandermonde3, vandermonde3Inv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hd₀, hd₁, hd₂]
    ring
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
    rw [Matrix.one_apply_ne (by decide)]
    simp only [vandermonde3, vandermonde3Inv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hd₀, hd₁, hd₂]
    ring

/-- Left inverse identity `vandermonde3Inv * vandermonde3 = 1` for pairwise distinct nodes. -/
private theorem vandermonde3Inv_mul {F : Type*} [Field F] {r₀ r₁ r₂ : F}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) :
    vandermonde3Inv r₀ r₁ r₂ * vandermonde3 r₀ r₁ r₂ = 1 :=
  mul_eq_one_comm.mp (mul_vandermonde3Inv h01 h02 h12)

end Vandermonde

/-! ### Section 6: 3-Special Soundness and Deterministic Extraction -/

section Extraction

variable {q m l n : ℕ} [Fact q.Prime]

/-- Output of the `2 × 2` Vandermonde witness extractor: `(W₁, rW₁)` and `(W₂, rW₂)`. -/
@[ext] private structure ExtractedW (q n : ℕ) where
  W₁ : Fin n → ZMod q
  rW₁ : ZMod q
  W₂ : Fin n → ZMod q
  rW₂ : ZMod q

/-- Output of the `3 × 3` Vandermonde error-vector extractor: `(E₁, rE₁)`, `(T, rT)`, and
`(E₂, rE₂)`. -/
@[ext] private structure ExtractedE (q m : ℕ) where
  E₁ : Fin m → ZMod q
  rE₁ : ZMod q
  T : Fin m → ZMod q
  rT : ZMod q
  E₂ : Fin m → ZMod q
  rE₂ : ZMod q

/-- Deterministic `2 × 2` Vandermonde witness extractor from two folded witnesses at distinct
challenges `r₀, r₁ : ZMod q`. -/
private def novaExtractW (r₀ r₁ : ZMod q) (W'₀ W'₁ : RelaxedR1CSWitness q m n) :
    ExtractedW q n :=
  let M := vandermonde2Inv r₀ r₁
  { W₁ := M 0 0 • W'₀.W + M 0 1 • W'₁.W
    rW₁ := M 0 0 * W'₀.rW + M 0 1 * W'₁.rW
    W₂ := M 1 0 • W'₀.W + M 1 1 • W'₁.W
    rW₂ := M 1 0 * W'₀.rW + M 1 1 * W'₁.rW }

/-- Deterministic `3 × 3` Vandermonde error-vector extractor from three folded witnesses at
pairwise distinct challenges `r₀, r₁, r₂ : ZMod q`. -/
private def novaExtractE (r₀ r₁ r₂ : ZMod q) (W'₀ W'₁ W'₂ : RelaxedR1CSWitness q m n) :
    ExtractedE q m :=
  let M := vandermonde3Inv r₀ r₁ r₂
  let Evec : Fin 3 → Fin m → ZMod q := ![W'₀.E, W'₁.E, W'₂.E]
  let rEvec : Fin 3 → ZMod q := ![W'₀.rE, W'₁.rE, W'₂.rE]
  { E₁ := ∑ j : Fin 3, M 0 j • Evec j
    rE₁ := ∑ j : Fin 3, M 0 j * rEvec j
    T := ∑ j : Fin 3, M 1 j • Evec j
    rT := ∑ j : Fin 3, M 1 j * rEvec j
    E₂ := ∑ j : Fin 3, M 2 j • Evec j
    rE₂ := ∑ j : Fin 3, M 2 j * rEvec j }

/-- Full deterministic 3-challenge extractor for Nova folding: inverts the `2 × 2` Vandermonde
system for `(W₁, W₂)` and the `3 × 3` Vandermonde system for `(E₁, T, E₂)`. If the third witness
`W'₂.W` matches `W₁ + r₂ • W₂`, returns `Sum.inl (W₁_full, W₂_full, T, rT)`; otherwise returns
`Sum.inr rel`, a nontrivial discrete-log relation on `(gW, h)` with `aE = 0`. -/
def novaExtractThreeChallenge (r₀ r₁ r₂ : ZMod q)
    (W'₀ W'₁ W'₂ : RelaxedR1CSWitness q m n) :
    (RelaxedR1CSWitness q m n × RelaxedR1CSWitness q m n × (Fin m → ZMod q) × ZMod q) ⊕
      DLRelation q m n :=
  let w := novaExtractW r₀ r₁ W'₀ W'₁
  if w.W₁ + r₂ • w.W₂ = W'₂.W then
    let e := novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂
    Sum.inl (⟨e.E₁, e.rE₁, w.W₁, w.rW₁⟩, ⟨e.E₂, e.rE₂, w.W₂, w.rW₂⟩, e.T, e.rT)
  else
    Sum.inr ⟨(w.W₁ + r₂ • w.W₂) - W'₂.W, 0, (w.rW₁ + r₂ * w.rW₂) - W'₂.rW⟩

/-- Evaluations of `v₀ + r • v₁ + r ^ 2 • v₂` at three nodes `(r₀, r₁, r₂)`. -/
private def quadEval {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    (r₀ r₁ r₂ : ZMod q) (v₀ v₁ v₂ : V) : Fin 3 → V :=
  ![v₀ + r₀ • v₁ + (r₀ ^ 2) • v₂,
    v₀ + r₁ • v₁ + (r₁ ^ 2) • v₂,
    v₀ + r₂ • v₁ + (r₂ ^ 2) • v₂]

/-- Shared `2 × 2` Vandermonde linear-inversion helper for any `ZMod q`-module. -/
private theorem vandermonde2_invert_pair {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    {r₀ r₁ : ZMod q} (h01 : r₀ ≠ r₁) (v₁ v₂ : V) :
    vandermonde2Inv r₀ r₁ 0 0 • (v₁ + r₀ • v₂) + vandermonde2Inv r₀ r₁ 0 1 • (v₁ + r₁ • v₂) = v₁ ∧
      vandermonde2Inv r₀ r₁ 1 0 • (v₁ + r₀ • v₂) + vandermonde2Inv r₀ r₁ 1 1 • (v₁ + r₁ • v₂) =
        v₂ := by
  have hM := vandermonde2Inv_mul h01
  have hrow (a : Fin 2) :
      vandermonde2Inv r₀ r₁ a 0 • (v₁ + r₀ • v₂) + vandermonde2Inv r₀ r₁ a 1 • (v₁ + r₁ • v₂) =
      (vandermonde2Inv r₀ r₁ * vandermonde2 r₀ r₁) a 0 • v₁ +
        (vandermonde2Inv r₀ r₁ * vandermonde2 r₀ r₁) a 1 • v₂ := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [vandermonde2, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [mul_one, smul_add, add_smul, smul_smul]
    abel
  refine ⟨?_, ?_⟩
  · simpa [hM, Matrix.one_apply] using hrow 0
  · simpa [hM, Matrix.one_apply] using hrow 1

/-- Shared `3 × 3` Vandermonde linear-inversion helper for any `ZMod q`-module. -/
private theorem vandermonde3_invert_triple {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    {r₀ r₁ r₂ : ZMod q} (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) (v₀ v₁ v₂ : V) :
    (∑ j : Fin 3, vandermonde3Inv r₀ r₁ r₂ 0 j • quadEval r₀ r₁ r₂ v₀ v₁ v₂ j) = v₀ ∧
      (∑ j : Fin 3, vandermonde3Inv r₀ r₁ r₂ 1 j • quadEval r₀ r₁ r₂ v₀ v₁ v₂ j) = v₁ ∧
      (∑ j : Fin 3, vandermonde3Inv r₀ r₁ r₂ 2 j • quadEval r₀ r₁ r₂ v₀ v₁ v₂ j) = v₂ := by
  have hM := vandermonde3Inv_mul h01 h02 h12
  have hrow (a : Fin 3) :
      (∑ j : Fin 3, vandermonde3Inv r₀ r₁ r₂ a j • quadEval r₀ r₁ r₂ v₀ v₁ v₂ j) =
        (vandermonde3Inv r₀ r₁ r₂ * vandermonde3 r₀ r₁ r₂) a 0 • v₀ +
        (vandermonde3Inv r₀ r₁ r₂ * vandermonde3 r₀ r₁ r₂) a 1 • v₁ +
        (vandermonde3Inv r₀ r₁ r₂ * vandermonde3 r₀ r₁ r₂) a 2 • v₂ := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [quadEval, vandermonde3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [mul_one, smul_add, add_smul, smul_smul]
    abel
  refine ⟨?_, ?_, ?_⟩
  · simpa [hM, Matrix.one_apply] using hrow 0
  · simpa [hM, Matrix.one_apply] using hrow 1
  · simpa [hM, Matrix.one_apply] using hrow 2

/-- `novaExtractW` recovers exact Pedersen openings to `U₁.commW` and `U₂.commW` from any two
folded witness openings at distinct challenges `r₀ ≠ r₁`. -/
private theorem novaExtractW_commitments {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (gW : Fin n → G) (h commW₁ commW₂ : G) {r₀ r₁ : ZMod q} (h01 : r₀ ≠ r₁)
    (W'₀ W'₁ : RelaxedR1CSWitness q m n)
    (hc₀ : vecPedersen gW h W'₀.W W'₀.rW = commW₁ + r₀ • commW₂)
    (hc₁ : vecPedersen gW h W'₁.W W'₁.rW = commW₁ + r₁ • commW₂) :
    vecPedersen gW h (novaExtractW r₀ r₁ W'₀ W'₁).W₁ (novaExtractW r₀ r₁ W'₀ W'₁).rW₁ = commW₁ ∧
      vecPedersen gW h (novaExtractW r₀ r₁ W'₀ W'₁).W₂ (novaExtractW r₀ r₁ W'₀ W'₁).rW₂ =
        commW₂ := by
  have ⟨h0, h1⟩ := vandermonde2_invert_pair h01 commW₁ commW₂
  dsimp only [novaExtractW]
  refine ⟨?_, ?_⟩
  · rw [vecPedersen_add, vecPedersen_smul, vecPedersen_smul, hc₀, hc₁, h0]
  · rw [vecPedersen_add, vecPedersen_smul, vecPedersen_smul, hc₀, hc₁, h1]

/-- `novaExtractW` reconstructs both `W'₀.W` and `W'₁.W` as `W₁ + r_k • W₂`. -/
private theorem novaExtractW_reconstruct {r₀ r₁ : ZMod q} (h01 : r₀ ≠ r₁)
    (W'₀ W'₁ : RelaxedR1CSWitness q m n) :
    (novaExtractW r₀ r₁ W'₀ W'₁).W₁ + r₀ • (novaExtractW r₀ r₁ W'₀ W'₁).W₂ = W'₀.W ∧
      (novaExtractW r₀ r₁ W'₀ W'₁).W₁ + r₁ • (novaExtractW r₀ r₁ W'₀ W'₁).W₂ = W'₁.W := by
  have hM := mul_vandermonde2Inv h01
  have hcol (k : Fin 2) (r : ZMod q) (hr : vandermonde2 r₀ r₁ k 1 = r) :
      (vandermonde2Inv r₀ r₁ 0 0 • W'₀.W + vandermonde2Inv r₀ r₁ 0 1 • W'₁.W) +
        r • (vandermonde2Inv r₀ r₁ 1 0 • W'₀.W + vandermonde2Inv r₀ r₁ 1 1 • W'₁.W) =
      (vandermonde2 r₀ r₁ * vandermonde2Inv r₀ r₁) k 0 • W'₀.W +
        (vandermonde2 r₀ r₁ * vandermonde2Inv r₀ r₁) k 1 • W'₁.W := by
    have hk0 : vandermonde2 r₀ r₁ k 0 = 1 := by fin_cases k <;> rfl
    funext i
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hk0, hr]
    simp only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  dsimp only [novaExtractW]
  refine ⟨?_, ?_⟩
  · simpa [hM, Matrix.one_apply] using hcol 0 r₀ rfl
  · simpa [hM, Matrix.one_apply] using hcol 1 r₁ rfl

/-- `novaExtractE` recovers exact Pedersen openings to `U₁.commE`, `commT`, and `U₂.commE` from
three folded error openings at pairwise distinct challenges `r₀, r₁, r₂`. -/
private theorem novaExtractE_commitments {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (gE : Fin m → G) (h commE₁ commT commE₂ : G) {r₀ r₁ r₂ : ZMod q}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (W'₀ W'₁ W'₂ : RelaxedR1CSWitness q m n)
    (hc₀ : vecPedersen gE h W'₀.E W'₀.rE = commE₁ + r₀ • commT + (r₀ ^ 2) • commE₂)
    (hc₁ : vecPedersen gE h W'₁.E W'₁.rE = commE₁ + r₁ • commT + (r₁ ^ 2) • commE₂)
    (hc₂ : vecPedersen gE h W'₂.E W'₂.rE = commE₁ + r₂ • commT + (r₂ ^ 2) • commE₂) :
    vecPedersen gE h (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).E₁
        (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).rE₁ = commE₁ ∧
      vecPedersen gE h (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).T
          (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).rT = commT ∧
      vecPedersen gE h (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).E₂
          (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).rE₂ = commE₂ := by
  have ⟨h0, h1, h2⟩ := vandermonde3_invert_triple h01 h02 h12 commE₁ commT commE₂
  have heq (j : Fin 3) :
      vecPedersen gE h (![W'₀.E, W'₁.E, W'₂.E] j) (![W'₀.rE, W'₁.rE, W'₂.rE] j) =
        quadEval r₀ r₁ r₂ commE₁ commT commE₂ j := by
    fin_cases j <;> simp [quadEval, hc₀, hc₁, hc₂]
  dsimp only [novaExtractE]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [vecPedersen_finset_sum] <;>
    simp only [vecPedersen_smul, heq]
  exacts [h0, h1, h2]

/-- `novaExtractE` reconstructs all three folded error vectors `W'₀.E`, `W'₁.E`, `W'₂.E` as
`E₁ + r_k • T + (r_k ^ 2) • E₂`. -/
private theorem novaExtractE_reconstruct {r₀ r₁ r₂ : ZMod q}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (W'₀ W'₁ W'₂ : RelaxedR1CSWitness q m n) :
    (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).E₁ + r₀ • (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).T +
        (r₀ ^ 2) • (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).E₂ = W'₀.E ∧
      (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).E₁ + r₁ • (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).T +
        (r₁ ^ 2) • (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).E₂ = W'₁.E ∧
      (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).E₁ + r₂ • (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).T +
        (r₂ ^ 2) • (novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂).E₂ = W'₂.E := by
  have hM := mul_vandermonde3Inv h01 h02 h12
  let Evec : Fin 3 → Fin m → ZMod q := ![W'₀.E, W'₁.E, W'₂.E]
  -- Evaluate each row of `V * V⁻¹` coordinatewise on `Evec`.
  have hpt (k : Fin 3) :
      (∑ j : Fin 3, vandermonde3Inv r₀ r₁ r₂ 0 j • Evec j) +
        vandermonde3 r₀ r₁ r₂ k 1 • (∑ j : Fin 3, vandermonde3Inv r₀ r₁ r₂ 1 j • Evec j) +
        vandermonde3 r₀ r₁ r₂ k 2 • (∑ j : Fin 3, vandermonde3Inv r₀ r₁ r₂ 2 j • Evec j) =
      Evec k := by
    have hk0 : vandermonde3 r₀ r₁ r₂ k 0 = 1 := by fin_cases k <;> rfl
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    calc
      _ = ∑ j : Fin 3, (vandermonde3 r₀ r₁ r₂ * vandermonde3Inv r₀ r₁ r₂) k j * Evec j i := by
        simp only [Matrix.mul_apply, Fin.sum_univ_three, hk0, one_mul]
        ring
      _ = Evec k i := by
        rw [hM]
        simp [Matrix.one_apply]
  exact ⟨hpt 0, hpt 1, hpt 2⟩

/-- Exact round-trip recovery: running `novaExtractThreeChallenge` on three honestly folded
witnesses at pairwise distinct challenges `r₀, r₁, r₂` recovers `(W₁, W₂, T, rT)` identically. -/
theorem novaExtractThreeChallenge_novaFoldWitness {r₀ r₁ r₂ : ZMod q}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (W₁ W₂ : RelaxedR1CSWitness q m n) (T : Fin m → ZMod q) (rT : ZMod q) :
    novaExtractThreeChallenge r₀ r₁ r₂ (novaFoldWitness W₁ W₂ T rT r₀)
      (novaFoldWitness W₁ W₂ T rT r₁) (novaFoldWitness W₁ W₂ T rT r₂) =
    Sum.inl (W₁, W₂, T, rT) := by
  have ⟨h0W, h1W⟩ := vandermonde2_invert_pair h01 W₁.W W₂.W
  have ⟨h0rW, h1rW⟩ := vandermonde2_invert_pair h01 W₁.rW W₂.rW
  have ⟨h0E, h1E, h2E⟩ := vandermonde3_invert_triple h01 h02 h12 W₁.E T W₂.E
  have ⟨h0rE, h1rE, h2rE⟩ := vandermonde3_invert_triple h01 h02 h12 W₁.rE rT W₂.rE
  simp only [smul_eq_mul] at h0rW h1rW h0rE h1rE h2rE
  have hW_eq : novaExtractW r₀ r₁ (novaFoldWitness W₁ W₂ T rT r₀)
      (novaFoldWitness W₁ W₂ T rT r₁) = ⟨W₁.W, W₁.rW, W₂.W, W₂.rW⟩ :=
    ExtractedW.ext h0W h0rW h1W h1rW
  have hE_eq : novaExtractE r₀ r₁ r₂ (novaFoldWitness W₁ W₂ T rT r₀)
      (novaFoldWitness W₁ W₂ T rT r₁) (novaFoldWitness W₁ W₂ T rT r₂) =
      ⟨W₁.E, W₁.rE, T, rT, W₂.E, W₂.rE⟩ :=
    ExtractedE.ext h0E h0rE h1E h1rE h2E h2rE
  unfold novaExtractThreeChallenge
  rw [hW_eq, hE_eq]
  simp only [novaFoldWitness, ↓reduceIte]

/-- Exact discrete-log collision branch: when the first two challenges come from honestly folded
witnesses and the third challenge deviates at `W'₂.W ≠ W₁.W + r₂ • W₂.W`,
`novaExtractThreeChallenge` returns `Sum.inr` with the explicit `gW`-collision relation. -/
theorem novaExtractThreeChallenge_eq_inr_of_foldWitness_ne {r₀ r₁ r₂ : ZMod q}
    (h01 : r₀ ≠ r₁) (W₁ W₂ : RelaxedR1CSWitness q m n) (T : Fin m → ZMod q) (rT : ZMod q)
    (W'₂ : RelaxedR1CSWitness q m n) (hne : W₁.W + r₂ • W₂.W ≠ W'₂.W) :
    novaExtractThreeChallenge r₀ r₁ r₂ (novaFoldWitness W₁ W₂ T rT r₀)
      (novaFoldWitness W₁ W₂ T rT r₁) W'₂ =
      Sum.inr ⟨(W₁.W + r₂ • W₂.W) - W'₂.W, 0, (W₁.rW + r₂ * W₂.rW) - W'₂.rW⟩ := by
  have ⟨h0W, h1W⟩ := vandermonde2_invert_pair h01 W₁.W W₂.W
  have ⟨h0rW, h1rW⟩ := vandermonde2_invert_pair h01 W₁.rW W₂.rW
  simp only [smul_eq_mul] at h0rW h1rW
  have hW_eq : novaExtractW r₀ r₁ (novaFoldWitness W₁ W₂ T rT r₀)
      (novaFoldWitness W₁ W₂ T rT r₁) = ⟨W₁.W, W₁.rW, W₂.W, W₂.rW⟩ :=
    ExtractedW.ext h0W h0rW h1W h1rW
  unfold novaExtractThreeChallenge
  rw [hW_eq]
  simp only [hne, ↓reduceIte]

/-- Vector-level vanishing of the folded quadratic residual when `W'` satisfies the folded
relaxed R1CS relation at challenge `r`. -/
private theorem fold_residual_zero_of_sat {S : R1CSInstance (ZMod q) m l n}
    {u₁ u₂ : ZMod q} {x₁ x₂ : Fin l → ZMod q} {W₁ W₂ : Fin n → ZMod q}
    {E₁ T E₂ : Fin m → ZMod q} {r : ZMod q} {W' : RelaxedR1CSWitness q m n}
    (hWeq : W₁ + r • W₂ = W'.W) (hEeq : E₁ + r • T + (r ^ 2) • E₂ = W'.E)
    (hR : RelaxedR1CS.IsSatisfied S ⟨W'.E, u₁ + r * u₂, x₁ + r • x₂⟩ W'.W) :
    relaxedResidual S u₁ x₁ W₁ E₁ +
      r • (novaCrossTerm S u₁ x₁ W₁ u₂ x₂ W₂ - T) +
      (r ^ 2) • relaxedResidual S u₂ x₂ W₂ E₂ = 0 := by
  rw [← relaxed_fold_residual_expand, hWeq, hEeq]
  exact (relaxedResidual_eq_zero_iff ..).mpr hR

/-- **Nova 3-Special Soundness / Deterministic Extraction**:
given three pairwise distinct challenges `r₀, r₁, r₂ : ZMod q` and three satisfying folded
witnesses `W'₀, W'₁, W'₂`, `novaExtractThreeChallenge` deterministically produces EITHER
`Sum.inl (W₁, W₂, T, rT)` (valid witnesses for `U₁`, `U₂`, and exact cross-term `T`) OR
`Sum.inr rel` (a nontrivial discrete-log relation with `rel.aW ≠ 0` and `rel.aE = 0`). -/
theorem nova_fold_threeChallenge_extract {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (U₁ U₂ : CommittedRelaxedR1CS q G m l) (commT : G)
    {r₀ r₁ r₂ : ZMod q} (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (W'₀ W'₁ W'₂ : RelaxedR1CSWitness q m n)
    (hsat₀ : (novaFoldInstance U₁ U₂ commT r₀).IsSatisfied S ck W'₀)
    (hsat₁ : (novaFoldInstance U₁ U₂ commT r₁).IsSatisfied S ck W'₁)
    (hsat₂ : (novaFoldInstance U₁ U₂ commT r₂).IsSatisfied S ck W'₂) :
    match novaExtractThreeChallenge r₀ r₁ r₂ W'₀ W'₁ W'₂ with
    | Sum.inl (W₁, W₂, T, rT) =>
      U₁.IsSatisfied S ck W₁ ∧ U₂.IsSatisfied S ck W₂ ∧
        T = novaCrossTerm S U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W ∧ vecPedersen ck.gE ck.h T rT = commT
    | Sum.inr rel => IsNontrivialDLRelation ck rel ∧ rel.aW ≠ 0 ∧ rel.aE = 0 := by
  -- Step 1: Invert the `2 × 2` Vandermonde system on `(r₀, r₁)` for `(W₁, W₂)`.
  obtain ⟨hWcomm₁, hWcomm₂⟩ := novaExtractW_commitments ck.gW ck.h U₁.commW U₂.commW h01
    W'₀ W'₁ hsat₀.commW_eq hsat₁.commW_eq
  obtain ⟨hWrec₀, hWrec₁⟩ := novaExtractW_reconstruct h01 W'₀ W'₁
  unfold novaExtractThreeChallenge
  set w := novaExtractW r₀ r₁ W'₀ W'₁
  by_cases hW2eq : w.W₁ + r₂ • w.W₂ = W'₂.W
  · -- Step 2 (consistent witness): invert the `3 × 3` system for `(E₁, T, E₂)` and residuals.
    simp only [hW2eq, ↓reduceIte]
    obtain ⟨hEcomm₁, hEcommT, hEcomm₂⟩ := novaExtractE_commitments ck.gE ck.h U₁.commE commT
      U₂.commE h01 h02 h12 W'₀ W'₁ W'₂ hsat₀.commE_eq hsat₁.commE_eq hsat₂.commE_eq
    obtain ⟨hErec₀, hErec₁, hErec₂⟩ := novaExtractE_reconstruct h01 h02 h12 W'₀ W'₁ W'₂
    set e := novaExtractE r₀ r₁ r₂ W'₀ W'₁ W'₂
    have hz₀ := fold_residual_zero_of_sat hWrec₀ hErec₀ hsat₀.relaxed_sat
    have hz₁ := fold_residual_zero_of_sat hWrec₁ hErec₁ hsat₁.relaxed_sat
    have hz₂ := fold_residual_zero_of_sat hW2eq hErec₂ hsat₂.relaxed_sat
    have hquad (j : Fin 3) :
        quadEval r₀ r₁ r₂ (relaxedResidual S U₁.u U₁.x w.W₁ e.E₁)
            (novaCrossTerm S U₁.u U₁.x w.W₁ U₂.u U₂.x w.W₂ - e.T)
            (relaxedResidual S U₂.u U₂.x w.W₂ e.E₂) j = 0 := by
      fin_cases j <;> simp [quadEval, hz₀, hz₁, hz₂]
    obtain ⟨hR₁, hT, hR₂⟩ := vandermonde3_invert_triple h01 h02 h12
      (relaxedResidual S U₁.u U₁.x w.W₁ e.E₁)
      (novaCrossTerm S U₁.u U₁.x w.W₁ U₂.u U₂.x w.W₂ - e.T)
      (relaxedResidual S U₂.u U₂.x w.W₂ e.E₂)
    simp only [hquad, smul_zero, Finset.sum_const_zero] at hR₁ hT hR₂
    exact ⟨⟨hEcomm₁, hWcomm₁, (relaxedResidual_eq_zero_iff ..).mp hR₁.symm⟩,
      ⟨hEcomm₂, hWcomm₂, (relaxedResidual_eq_zero_iff ..).mp hR₂.symm⟩,
      (sub_eq_zero.mp hT.symm).symm, hEcommT⟩
  · -- Step 3 (inconsistent witness): the third commitment yields a `gW` collision.
    simp only [hW2eq, ↓reduceIte]
    have hcoll : vecPedersen ck.gW ck.h (w.W₁ + r₂ • w.W₂) (w.rW₁ + r₂ * w.rW₂) =
        vecPedersen ck.gW ck.h W'₂.W W'₂.rW := by
      rw [vecPedersen_linearCombo, hWcomm₁, hWcomm₂, hsat₂.commW_eq]
      rfl
    exact ⟨isNontrivialDLRelation_of_gW_collision ck hW2eq hcoll, sub_ne_zero.mpr hW2eq, trivial⟩

/-- Deterministic 3-challenge extractor specialized to folding a running accumulator `U₁` with a
standard committed R1CS instance `(commW₂, x₂)` (`commE₂ = 0, u₂ = 1`). -/
@[expose] def novaExtractThreeChallengeStandard (r₀ r₁ r₂ : ZMod q)
    (W'₀ W'₁ W'₂ : RelaxedR1CSWitness q m n) :
    (RelaxedR1CSWitness q m n × (Fin n → ZMod q) × ZMod q) ⊕ DLRelation q m n :=
  match novaExtractThreeChallenge r₀ r₁ r₂ W'₀ W'₁ W'₂ with
  | Sum.inr rel => Sum.inr rel
  | Sum.inl (W₁, W₂, _, _) =>
    if W₂.E = 0 then Sum.inl (W₁, W₂.W, W₂.rW) else Sum.inr ⟨0, W₂.E, W₂.rE⟩

/-- **Deterministic 3-Challenge Extraction for a Standard R1CS Step**: folding a running
accumulator `U₁` with `toCommittedRelaxed commW₂ x₂` (`commE₂ = 0, u₂ = 1`) yields EITHER
`Sum.inl (W₁, W₂, rW₂)` (a valid relaxed witness for `U₁` and a valid standard R1CS witness for
`(commW₂, x₂)`) OR `Sum.inr rel` (an explicit nontrivial discrete-log relation). -/
theorem nova_fold_threeChallenge_extract_standard {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (U₁ : CommittedRelaxedR1CS q G m l) (commW₂ : G) (x₂ : Fin l → ZMod q) (commT : G)
    {r₀ r₁ r₂ : ZMod q} (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (W'₀ W'₁ W'₂ : RelaxedR1CSWitness q m n)
    (hsat₀ : (novaFoldInstance U₁ (toCommittedRelaxed commW₂ x₂) commT r₀).IsSatisfied S ck W'₀)
    (hsat₁ : (novaFoldInstance U₁ (toCommittedRelaxed commW₂ x₂) commT r₁).IsSatisfied S ck W'₁)
    (hsat₂ : (novaFoldInstance U₁ (toCommittedRelaxed commW₂ x₂) commT r₂).IsSatisfied S ck W'₂) :
    match novaExtractThreeChallengeStandard r₀ r₁ r₂ W'₀ W'₁ W'₂ with
    | Sum.inl (W₁, W₂, rW₂) =>
      U₁.IsSatisfied S ck W₁ ∧ vecPedersen ck.gW ck.h W₂ rW₂ = commW₂ ∧ S.IsSatisfied x₂ W₂
    | Sum.inr rel => IsNontrivialDLRelation ck rel := by
  have hext := nova_fold_threeChallenge_extract S ck U₁ (toCommittedRelaxed commW₂ x₂) commT
    h01 h02 h12 W'₀ W'₁ W'₂ hsat₀ hsat₁ hsat₂
  unfold novaExtractThreeChallengeStandard
  cases hres : novaExtractThreeChallenge r₀ r₁ r₂ W'₀ W'₁ W'₂ with
  | inr rel =>
    rw [hres] at hext
    exact hext.1
  | inl out =>
    rcases out with ⟨W₁, W₂, T, rT⟩
    rw [hres] at hext
    rcases hext with ⟨hU₁, ⟨hE₂, hW₂, hR₂⟩, -, -⟩
    by_cases hE0 : W₂.E = 0
    · -- Zero error vector means `W₂` directly witnesses the standard R1CS instance.
      simp only [hE0, ↓reduceIte]
      refine ⟨hU₁, hW₂, ?_⟩
      simpa [RelaxedR1CS.IsSatisfied, R1CSInstance.IsSatisfied, toCommittedRelaxed, hE0] using hR₂
    · -- Nonzero error vector opening `commE₂ = 0` yields a `gE` collision.
      simp only [hE0, ↓reduceIte]
      have hcoll : vecPedersen ck.gE ck.h W₂.E W₂.rE =
          vecPedersen ck.gE ck.h (0 : Fin m → ZMod q) 0 := by
        simpa only [toCommittedRelaxed, vecPedersen_zero] using hE₂
      simpa only [sub_zero] using isNontrivialDLRelation_of_gE_collision ck hE0 hcoll

end Extraction

/-! ### Section 7: Information-Theoretic `2 / q` Soundness Under Perfectly `gW`-Binding Keys -/

section BindingSoundness

variable {q m l n : ℕ} [Fact q.Prime]

/-- A nontrivial `gW`-only discrete-log relation (`rel.aW ≠ 0`, `rel.aE = 0`) contradicts
perfect `gW`-binding of `vecPedersen ck.gW ck.h`. -/
private theorem false_of_gW_binding_dlRelation {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (ck : NovaCommitmentKey q G m n) (rel : DLRelation q m n)
    (hgW : ∀ (v₁ v₂ : Fin n → ZMod q) (r₁ r₂ : ZMod q),
      vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂ → v₁ = v₂)
    (hrel : IsNontrivialDLRelation ck rel) (haW : rel.aW ≠ 0) (haE : rel.aE = 0) : False := by
  have hcomm : vecPedersen ck.gW ck.h rel.aW rel.b =
      vecPedersen ck.gW ck.h (0 : Fin n → ZMod q) (0 : ZMod q) := by
    have h0 := hrel.sum_eq_zero
    rw [haE] at h0
    simpa only [vecPedersen, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using h0
  exact haW (hgW rel.aW 0 rel.b 0 hcomm)

/-- **Information-Theoretic 3-Special Soundness Cardinality Bound**: information-theoretic
perfectly-binding-key step (not computational soundness in prime-order Pedersen groups, where
`vecPedersen ck.gW ck.h` admits discrete-log collisions whenever `n ≥ 1` with `ck.h ≠ 0` — i.e.,
every hiding Pedersen key — or whenever `n ≥ 2`). If at least one of `(U₁, U₂)` is unsatisfiable
and `vecPedersen ck.gW ck.h` is binding on witness vectors, any deterministic prover response map
`P : ZMod q → RelaxedR1CSWitness q m n` is accepted on at most `2` challenges. -/
theorem nova_fold_accepting_card_le_two_of_gW_binding {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (U₁ U₂ : CommittedRelaxedR1CS q G m l) (commT : G)
    (hunsat : ¬ (∃ W₁, U₁.IsSatisfied S ck W₁) ∨ ¬ (∃ W₂, U₂.IsSatisfied S ck W₂))
    (hgW : ∀ (v₁ v₂ : Fin n → ZMod q) (r₁ r₂ : ZMod q),
      vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂ → v₁ = v₂)
    (P : ZMod q → RelaxedR1CSWitness q m n) :
    (Finset.univ.filter fun r : ZMod q =>
      (novaFoldInstance U₁ U₂ commT r).IsSatisfied S ck (P r)).card ≤ 2 := by
  -- Assume at least three accepting challenges exist and pick a 3-element subset `{r₀, r₁, r₂}`.
  let S_acc := Finset.univ.filter fun r : ZMod q =>
    (novaFoldInstance U₁ U₂ commT r).IsSatisfied S ck (P r)
  change S_acc.card ≤ 2
  by_contra hgt
  push Not at hgt
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hgt
  rw [Finset.card_eq_three] at hcard
  rcases hcard with ⟨r₀, r₁, r₂, h01, h02, h12, rfl⟩
  have hr₀ : (novaFoldInstance U₁ U₂ commT r₀).IsSatisfied S ck (P r₀) :=
    (Finset.mem_filter.mp (ht (by simp))).2
  have hr₁ : (novaFoldInstance U₁ U₂ commT r₁).IsSatisfied S ck (P r₁) :=
    (Finset.mem_filter.mp (ht (by simp))).2
  have hr₂ : (novaFoldInstance U₁ U₂ commT r₂).IsSatisfied S ck (P r₂) :=
    (Finset.mem_filter.mp (ht (by simp))).2
  -- Run the 3-challenge extractor: `gW`-binding rules out the collision branch and `hunsat` rules
  -- out the witness branch.
  have hext := nova_fold_threeChallenge_extract S ck U₁ U₂ commT h01 h02 h12
    (P r₀) (P r₁) (P r₂) hr₀ hr₁ hr₂
  cases hres : novaExtractThreeChallenge r₀ r₁ r₂ (P r₀) (P r₁) (P r₂) with
  | inr rel =>
    rw [hres] at hext
    rcases hext with ⟨hrel, haW, haE⟩
    exact false_of_gW_binding_dlRelation ck rel hgW hrel haW haE
  | inl out =>
    rcases out with ⟨W₁, W₂, _, _⟩
    rw [hres] at hext
    obtain ⟨hU₁, hU₂, -, -⟩ := hext
    rcases hunsat with h1 | h2
    · exact h1 ⟨W₁, hU₁⟩
    · exact h2 ⟨W₂, hU₂⟩

/-- **Information-Theoretic Soundness Error `≤ 2 / q` under `gW`-Binding**:
information-theoretic perfectly-binding-key step (not computational soundness in prime-order
Pedersen groups, where `vecPedersen ck.gW ck.h` admits discrete-log collisions whenever `n ≥ 1`
with `ck.h ≠ 0` — i.e., every hiding Pedersen key — or whenever `n ≥ 2`). For a uniform random
verifier challenge `r ← PMF.uniformOfFintype (ZMod q)`, if either input instance is unsatisfiable
and `vecPedersen ck.gW ck.h` is binding on witness vectors, any prover response map `P` succeeds
with probability at most `2 / q`. -/
theorem nova_fold_interactive_soundness_le_of_gW_binding {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (U₁ U₂ : CommittedRelaxedR1CS q G m l) (commT : G)
    (hunsat : ¬ (∃ W₁, U₁.IsSatisfied S ck W₁) ∨ ¬ (∃ W₂, U₂.IsSatisfied S ck W₂))
    (hgW : ∀ (v₁ v₂ : Fin n → ZMod q) (r₁ r₂ : ZMod q),
      vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂ → v₁ = v₂)
    (P : ZMod q → RelaxedR1CSWitness q m n) :
    ((PMF.uniformOfFintype (ZMod q)).map fun r =>
        decide ((novaFoldInstance U₁ U₂ commT r).IsSatisfied S ck (P r))) true ≤
      (2 : ℝ≥0∞) / q := by
  have hcard := nova_fold_accepting_card_le_two_of_gW_binding S ck U₁ U₂ commT hunsat hgW P
  rw [PMF.map_apply, tsum_fintype]
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _)
  trans (∑ r ∈ Finset.univ.filter (fun r : ZMod q =>
      (novaFoldInstance U₁ U₂ commT r).IsSatisfied S ck (P r)), (q : ℝ≥0∞)⁻¹)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : (novaFoldInstance U₁ U₂ commT r).IsSatisfied S ck (P r) <;>
      simp [hr, PMF.uniformOfFintype_apply, ZMod.card]
  · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end BindingSoundness

/-! ### Section 7b: Generic `ZK.FoldingScheme` Instantiation -/

section GenericFolding

variable {q m l n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Instantiate `Cslib.Crypto.Protocols.ZK.FoldingScheme` for Nova's committed relaxed R1CS
folding scheme. -/
@[expose] def novaFoldingScheme (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n) :
    ZK.FoldingScheme (CommittedRelaxedR1CS q G m l) (RelaxedR1CSWitness q m n)
      G (ZMod q) (ZMod q) where
  Rel U W := U.IsSatisfied S ck W
  proverMsg U₁ U₂ W₁ W₂ rT :=
    vecPedersen ck.gE ck.h (novaCrossTerm S U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W) rT
  foldInstance := novaFoldInstance
  foldWitness U₁ U₂ W₁ W₂ rT r :=
    novaFoldWitness W₁ W₂ (novaCrossTerm S U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W) rT r
  foldVerify U₁ U₂ commT r U' := U' = novaFoldInstance U₁ U₂ commT r

/-- **Nova folding completeness** packaged as `ZK.FoldingScheme.FoldingComplete`. -/
theorem novaFoldingScheme_complete (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n) :
    (novaFoldingScheme S ck).FoldingComplete :=
  fun U₁ U₂ W₁ W₂ h₁ h₂ rT r => ⟨rfl, nova_fold_complete S ck U₁ U₂ W₁ W₂ h₁ h₂ rT r⟩

/-- **Nova `3`-special soundness under perfectly `gW`-binding keys** packaged as
`ZK.FoldingScheme.FoldingKSpecialSoundness 3`: information-theoretic perfectly-binding-key step
(not computational soundness in prime-order Pedersen groups, where `vecPedersen ck.gW ck.h` admits
discrete-log collisions whenever `n ≥ 1` with `ck.h ≠ 0` — i.e., every hiding Pedersen key — or
whenever `n ≥ 2`). -/
theorem novaFoldingScheme_specialSoundness_of_gW_binding [Fact q.Prime]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (hgW : ∀ (v₁ v₂ : Fin n → ZMod q) (r₁ r₂ : ZMod q),
      vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂ → v₁ = v₂) :
    (novaFoldingScheme S ck).FoldingKSpecialSoundness 3
      (fun _ _ _ chals resps =>
        match novaExtractThreeChallenge (chals 0) (chals 1) (chals 2)
            (resps 0).wit (resps 1).wit (resps 2).wit with
        | Sum.inl (W₁, W₂, _, _) => ⟨W₁, W₂⟩
        | Sum.inr _ => ⟨novaTrivialWitness, novaTrivialWitness⟩) := by
  intro U₁ U₂ commT chals resps hinj hacc
  have h01 : chals 0 ≠ chals 1 := fun h => absurd (hinj h) (by decide)
  have h02 : chals 0 ≠ chals 2 := fun h => absurd (hinj h) (by decide)
  have h12 : chals 1 ≠ chals 2 := fun h => absurd (hinj h) (by decide)
  have hsat (i : Fin 3) :
      (novaFoldInstance U₁ U₂ commT (chals i)).IsSatisfied S ck (resps i).wit := by
    have ⟨heq, hrel⟩ := hacc i
    exact heq ▸ hrel
  have hext := nova_fold_threeChallenge_extract S ck U₁ U₂ commT h01 h02 h12
    (resps 0).wit (resps 1).wit (resps 2).wit (hsat 0) (hsat 1) (hsat 2)
  cases hres : novaExtractThreeChallenge (chals 0) (chals 1) (chals 2)
      (resps 0).wit (resps 1).wit (resps 2).wit with
  | inl out =>
    rcases out with ⟨W₁, W₂, _, _⟩
    rw [hres] at hext
    simp only [hres]
    exact ⟨hext.1, hext.2.1⟩
  | inr rel =>
    rw [hres] at hext
    rcases hext with ⟨hrel, haW, haE⟩
    exact False.elim (false_of_gW_binding_dlRelation ck rel hgW hrel haW haE)

/-- **Nova folding soundness `≤ 2 / q` in `ℝ≥0` under perfectly `gW`-binding keys**:
information-theoretic perfectly-binding-key step (not computational soundness in prime-order
hiding Pedersen groups; see `novaFoldingScheme_specialSoundness_of_gW_binding`), obtained directly
from `ZK.FoldingScheme.kSpecialSoundness_implies_soundness`. -/
theorem novaFoldingScheme_soundness_of_gW_binding [Fact q.Prime]
    (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (hgW : ∀ (v₁ v₂ : Fin n → ZMod q) (r₁ r₂ : ZMod q),
      vecPedersen ck.gW ck.h v₁ r₁ = vecPedersen ck.gW ck.h v₂ r₂ → v₁ = v₂) :
    letI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
    (novaFoldingScheme S ck).FoldingSoundness ((2 : ℝ≥0) / (q : ℝ≥0)) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  simpa only [Nat.reduceSub, Nat.cast_ofNat, ZMod.card] using
    ZK.FoldingScheme.kSpecialSoundness_implies_soundness
      (novaFoldingScheme_specialSoundness_of_gW_binding S ck hgW)

end GenericFolding

/-! ### Section 8: Iterated `N`-Step Accumulator-Folding Completeness -/

section IVCInvariant

variable {q m l n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- One standard-R1CS step input to fold into the running committed relaxed R1CS accumulator: a
standard R1CS instance `x` with witness `(W, rW)`, prover cross-term blinding `rT`, and verifier
folding challenge `r`. -/
structure NovaIVCStep (q l n : ℕ) where
  /-- Public I/O vector `x` of the step's standard R1CS instance. -/
  x : Fin l → ZMod q
  /-- Private witness vector `W` of the step's standard R1CS instance. -/
  W : Fin n → ZMod q
  /-- Blinding scalar for the step's witness commitment `commW`. -/
  rW : ZMod q
  /-- Blinding scalar for the step's cross-term commitment `commT`. -/
  rT : ZMod q
  /-- Verifier's folding challenge `r : ZMod q`. -/
  r : ZMod q

/-- Verifier-visible transcript of one accumulator folding step: `(commW, x, commT, r)`. Its
size and the verifier's update cost scale only with `l`, independent of the witness size `n`,
constraint count `m`, and step count `N`. -/
structure NovaIVCVerifierStep (q : ℕ) (G : Type*) (l : ℕ) where
  /-- Commitment to the step's witness `W`. -/
  commW : G
  /-- Public I/O vector `x`. -/
  x : Fin l → ZMod q
  /-- Commitment to the step's cross-term `T`. -/
  commT : G
  /-- Folding challenge `r : ZMod q`. -/
  r : ZMod q

/-- Single-step IVC fold updating `(U_acc, W_acc)` by folding in one standard R1CS step
`(u = 1, E = 0)`. -/
@[expose] def novaIVCFoldStep (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n)
    (acc : CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n)
    (st : NovaIVCStep q l n) :
    CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n :=
  let commW := vecPedersen ck.gW ck.h st.W st.rW
  let U_step : CommittedRelaxedR1CS q G m l := toCommittedRelaxed commW st.x
  let W_step : RelaxedR1CSWitness q m n := toRelaxedWitness st.W st.rW
  let T := novaCrossTerm S acc.1.u acc.1.x acc.2.W 1 st.x st.W
  let commT := vecPedersen ck.gE ck.h T st.rT
  (novaFoldInstance acc.1 U_step commT st.r, novaFoldWitness acc.2 W_step T st.rT st.r)

/-- Inductive `N`-step IVC fold processing a list of `N = steps.length` standard R1CS steps into a
single running committed relaxed R1CS accumulator. -/
@[expose] def novaIVCFold (S : R1CSInstance (ZMod q) m l n) (ck : NovaCommitmentKey q G m n) :
    CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n → List (NovaIVCStep q l n) →
      CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n
  | acc, [] => acc
  | acc, st :: rest => novaIVCFold S ck (novaIVCFoldStep S ck acc st) rest

/-- Verifier-only single-step accumulator update: depends only on `(U_acc, commW, x, commT, r)`. -/
@[expose] def novaIVCVerifierStep (U_acc : CommittedRelaxedR1CS q G m l)
    (vt : NovaIVCVerifierStep q G l) : CommittedRelaxedR1CS q G m l :=
  novaFoldInstance U_acc (toCommittedRelaxed vt.commW vt.x) vt.commT vt.r

/-- Verifier-only `N`-step accumulator fold over a verifier transcript list. -/
@[expose] def novaIVCVerifierFold :
    CommittedRelaxedR1CS q G m l → List (NovaIVCVerifierStep q G l) →
      CommittedRelaxedR1CS q G m l
  | U_acc, [] => U_acc
  | U_acc, vt :: rest => novaIVCVerifierFold (novaIVCVerifierStep U_acc vt) rest

/-- Extract the verifier-visible transcript produced during an `N`-step Nova IVC execution. -/
@[expose] def novaIVCProverTranscript (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n) :
    CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n → List (NovaIVCStep q l n) →
      List (NovaIVCVerifierStep q G l)
  | _, [] => []
  | acc, st :: rest =>
    let commW := vecPedersen ck.gW ck.h st.W st.rW
    let T := novaCrossTerm S acc.1.u acc.1.x acc.2.W 1 st.x st.W
    let commT := vecPedersen ck.gE ck.h T st.rT
    ⟨commW, st.x, commT, st.r⟩ :: novaIVCProverTranscript S ck (novaIVCFoldStep S ck acc st) rest

/-- Small-verifier work per standard-R1CS folding step: since `commE₂ = 0` and `u₂ = 1`, updating
the running accumulator requires only two group scalar multiplications (`r • commT`, `r • commW₂`),
two group additions, and a length-`l` public-input update (`U₁.x + r • x₂`), independent of `m`,
`n`, and step count `N`. -/
theorem novaFoldInstance_of_toCommittedRelaxed (U₁ : CommittedRelaxedR1CS q G m l)
    (commW₂ : G) (x₂ : Fin l → ZMod q) (commT : G) (r : ZMod q) :
    novaFoldInstance U₁ (toCommittedRelaxed commW₂ x₂) commT r =
      ⟨U₁.commE + r • commT, U₁.u + r, U₁.commW + r • commW₂, U₁.x + r • x₂⟩ := by
  simp [novaFoldInstance, toCommittedRelaxed]

/-- Single-step invariant: folding a satisfying standard R1CS step into a satisfying committed
relaxed R1CS accumulator preserves exact satisfiability. -/
theorem nova_ivc_singleStep_invariant (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n)
    (acc : CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n)
    (st : NovaIVCStep q l n)
    (hacc : acc.1.IsSatisfied S ck acc.2)
    (hst : S.IsSatisfied st.x st.W) :
    (novaIVCFoldStep S ck acc st).1.IsSatisfied S ck (novaIVCFoldStep S ck acc st).2 := by
  have hstep : (toCommittedRelaxed (m := m) (vecPedersen ck.gW ck.h st.W st.rW) st.x).IsSatisfied
      S ck (toRelaxedWitness (m := m) st.W st.rW) :=
    (isSatisfied_toCommittedRelaxed_iff S ck _ st.x st.W st.rW).mpr ⟨rfl, hst⟩
  exact nova_fold_complete S ck acc.1 _ acc.2 _ hacc hstep st.rT st.r

/-- Embed a `NovaIVCStep` into a generic `ZK.AccumStep` for `novaFoldingScheme`. -/
@[expose] def novaStepToAccumStep (ck : NovaCommitmentKey q G m n) (st : NovaIVCStep q l n) :
    ZK.AccumStep (CommittedRelaxedR1CS q G m l) (RelaxedR1CSWitness q m n) (ZMod q) (ZMod q) where
  inst := toCommittedRelaxed (vecPedersen ck.gW ck.h st.W st.rW) st.x
  wit := toRelaxedWitness st.W st.rW
  challenge := st.r
  rand := st.rT

/-- Embed a `NovaIVCVerifierStep` into a generic `ZK.AccumVerifierStep` for `novaFoldingScheme`. -/
@[expose] def novaVerifierStepToAccumVerifierStep (vt : NovaIVCVerifierStep q G l) :
    ZK.AccumVerifierStep (CommittedRelaxedR1CS q G m l) G (ZMod q) where
  inst := toCommittedRelaxed vt.commW vt.x
  msg := vt.commT
  challenge := vt.r

/-- `(novaFoldingScheme S ck).accumFold` on embedded `NovaIVCStep`s agrees with `novaIVCFold`. -/
theorem novaFoldingScheme_accumFold_eq_novaIVCFold (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n)
    (acc : CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n)
    (steps : List (NovaIVCStep q l n)) :
    (novaFoldingScheme S ck).accumFold ⟨acc.1, acc.2⟩ (steps.map (novaStepToAccumStep ck)) =
      ⟨(novaIVCFold S ck acc steps).1, (novaIVCFold S ck acc steps).2⟩ := by
  induction steps generalizing acc with
  | nil => rfl
  | cons st rest ih =>
    simpa only [List.map_cons, ZK.FoldingScheme.accumFold_cons, ZK.FoldingScheme.accumStep,
      novaFoldingScheme, novaStepToAccumStep, novaIVCFold, novaIVCFoldStep,
      toCommittedRelaxed, toRelaxedWitness] using ih (novaIVCFoldStep S ck acc st)

/-- `(novaFoldingScheme S ck).accumProverTranscript` agrees with `novaIVCProverTranscript`. -/
theorem novaFoldingScheme_accumProverTranscript_eq (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n)
    (acc : CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n)
    (steps : List (NovaIVCStep q l n)) :
    (novaFoldingScheme S ck).accumProverTranscript ⟨acc.1, acc.2⟩
        (steps.map (novaStepToAccumStep ck)) =
      (novaIVCProverTranscript S ck acc steps).map
        (novaVerifierStepToAccumVerifierStep (m := m)) := by
  induction steps generalizing acc with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.map_cons, ZK.FoldingScheme.accumProverTranscript_cons,
      ZK.FoldingScheme.accumStep, novaFoldingScheme, novaStepToAccumStep,
      novaIVCProverTranscript, novaVerifierStepToAccumVerifierStep, novaIVCFoldStep,
      toCommittedRelaxed, toRelaxedWitness]
    exact congrArg (List.cons _) (ih (novaIVCFoldStep S ck acc st))

/-- `(novaFoldingScheme S ck).accumVerifierFold` agrees with `novaIVCVerifierFold`. -/
theorem novaFoldingScheme_accumVerifierFold_eq (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n) (U_acc : CommittedRelaxedR1CS q G m l)
    (vts : List (NovaIVCVerifierStep q G l)) :
    (novaFoldingScheme S ck).accumVerifierFold U_acc
        (vts.map (novaVerifierStepToAccumVerifierStep (m := m))) =
      novaIVCVerifierFold U_acc vts := by
  induction vts generalizing U_acc with
  | nil => rfl
  | cons vt rest ih =>
    simpa only [List.map_cons, ZK.FoldingScheme.accumVerifierFold_cons,
      novaFoldingScheme, novaVerifierStepToAccumVerifierStep, novaIVCVerifierFold,
      novaIVCVerifierStep] using ih (novaIVCVerifierStep U_acc vt)

/-- **Iterated `N`-Step Accumulator-Folding Completeness**:
folding any list of `N = steps.length` satisfying standard R1CS instances `(u = 1, E = 0)` into a
satisfying running committed relaxed R1CS accumulator preserves exact satisfiability (without
encoding state-transition linkage `z_{i+1} = F(z_i)` or recursive verifier arithmetization). -/
theorem nova_ivc_step_invariant (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n)
    (acc : CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n)
    (steps : List (NovaIVCStep q l n))
    (hacc : acc.1.IsSatisfied S ck acc.2)
    (hsteps : ∀ st ∈ steps, S.IsSatisfied st.x st.W) :
    (novaIVCFold S ck acc steps).1.IsSatisfied S ck (novaIVCFold S ck acc steps).2 := by
  have hinv := (ZK.FoldingScheme.accumFold_invariant (novaFoldingScheme_complete S ck)
    ⟨acc.1, acc.2⟩ (steps.map (novaStepToAccumStep ck)) hacc fun st hst => by
      rcases List.mem_map.mp hst with ⟨s, hs, rfl⟩
      exact (isSatisfied_toCommittedRelaxed_iff S ck _ s.x s.W s.rW).mpr ⟨rfl, hsteps s hs⟩).1
  rwa [novaFoldingScheme_accumFold_eq_novaIVCFold] at hinv

/-- Starting from the trivial base accumulator `(0, 0, 0, 0)`, iterated folding of `N` satisfying
standard R1CS steps produces a single satisfying committed relaxed R1CS accumulator. -/
theorem nova_ivc_from_trivial_invariant (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n) (steps : List (NovaIVCStep q l n))
    (hsteps : ∀ st ∈ steps, S.IsSatisfied st.x st.W) :
    (novaIVCFold S ck (novaTrivialInstance, novaTrivialWitness) steps).1.IsSatisfied S ck
      (novaIVCFold S ck (novaTrivialInstance, novaTrivialWitness) steps).2 :=
  nova_ivc_step_invariant S ck (novaTrivialInstance, novaTrivialWitness) steps
    (novaTrivial_isSatisfied S ck) hsteps

/-- **Verifier Transcript Replay Consistency**: the final running instance computed by
`novaIVCFold` equals the verifier-only fold `novaIVCVerifierFold` replayed over the `O(N)` prover
transcript (`novaIVCProverTranscript`). -/
theorem novaIVCFold_fst_eq_verifierFold (S : R1CSInstance (ZMod q) m l n)
    (ck : NovaCommitmentKey q G m n)
    (acc : CommittedRelaxedR1CS q G m l × RelaxedR1CSWitness q m n)
    (steps : List (NovaIVCStep q l n)) :
    (novaIVCFold S ck acc steps).1 =
      novaIVCVerifierFold acc.1 (novaIVCProverTranscript S ck acc steps) := by
  have h := (novaFoldingScheme S ck).accumFold_inst_eq_verifierFold
    ⟨acc.1, acc.2⟩ (steps.map (novaStepToAccumStep ck))
  rw [novaFoldingScheme_accumFold_eq_novaIVCFold,
    novaFoldingScheme_accumProverTranscript_eq,
    novaFoldingScheme_accumVerifierFold_eq] at h
  exact h

end IVCInvariant

end Cslib.Crypto.Protocols.NovaFolding

end
