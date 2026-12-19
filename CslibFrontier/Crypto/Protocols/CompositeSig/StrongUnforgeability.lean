/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.VerificationQueries
public import CslibFrontier.Crypto.Protocols.CompositeSig.Combiner
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Composite Signature Strong Unforgeability (`SUFCMA`) and RFC 10073 §9.2.2 Counterexamples

Formalizes the exact strong-unforgeability landscape of LAMPS Composite ML-DSA
([RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), Sections 9.2.2 and 10.4):

* **Positive SUF-CMA theorems (`sufCma_of_detRight`, `sufCma_of_detLeft`,
  `sufCma_of_both_and_one_det`):** `compositeScheme S₁ S₂ H tag hH` is `WordSignatureScheme.SUFCMA`
  when *both* components `S₁` and `S₂` are `SUFCMA`, the pre-hash `H` is `CollisionResistant`, and
  *at least one* component has deterministic signing (`IsDeterministicSign`, matching RFC 10073
  Section 10.4's recommendation of `id-MLDSA65-Ed25519-SHA512` where Ed25519 signing is
  deterministic). The concrete bounds (`succProbability_sufCmaGame_le_detRight`,
  `succProbability_sufCmaGame_le_detLeft`) reuse `leftForger` and `rightForger` from `Combiner`
  with tight loss factor `1` on each of `S₁`, `S₂`, and `H`.
* **Defensive counterexample 1 — single-component malleability pass-through
  (`not_sufCma_of_rightMalleable`):** if `S₂` admits a polynomial-time signature malleation map,
  the 1-query oracle-PPT attacker `malleableRightForger` breaks composite `SUFCMA` with exact
  probability `1`, even when `S₁` is `SUFCMA` and `H` is `CollisionResistant` (RFC 10073,
  Section 9.2.2).
* **Defensive counterexample 2 — randomized mix-and-match break (`not_sufCma_of_mixAndMatch`):**
  when *both* `S₁` and `S₂` are randomized so independent re-signing of the same message yields
  distinct signatures with positive constant probabilities `p₁, p₂ > 0`, the 2-query oracle-PPT
  attacker `mixAndMatchForger` cross-pairs `(σ₁, τ₂)` and wins composite `SUFCMA` with probability
  at least `p₁ * p₂ > 0`, breaking composite `SUFCMA` even if both components are individually
  `SUFCMA` (RFC 10073, Section 9.2.2).

## Main definitions

* `Cslib.Crypto.CompositeSig.IsDeterministicSign`: deterministic signing support condition.
* `Cslib.Crypto.CompositeSig.sufCollisionOf`, `Cslib.Crypto.CompositeSig.sufCollisionFinder`:
  distinct-message pre-hash collision extractor for SUF-CMA transcripts.
* `Cslib.Crypto.CompositeSig.malleableRightForger`: 1-query malleability pass-through attacker.
* `Cslib.Crypto.CompositeSig.mixAndMatchForger`, `Cslib.Crypto.CompositeSig.signDistinctProb`:
  2-query randomized mix-and-match attacker and component signature non-collision probability.

## Main results

* `Cslib.Crypto.CompositeSig.succProbability_sufCmaGame_le_detRight`,
  `Cslib.Crypto.CompositeSig.succProbability_sufCmaGame_le_detLeft`: tight concrete 3-term SUF-CMA
  bounds when `S₂` or `S₁` is deterministic.
* `Cslib.Crypto.CompositeSig.sufCma_of_detRight`, `Cslib.Crypto.CompositeSig.sufCma_of_detLeft`,
  `Cslib.Crypto.CompositeSig.sufCma_of_both_and_one_det`: asymptotic composite SUF-CMA security.
* `Cslib.Crypto.CompositeSig.succProbability_sufCmaGame_malleableRight_eq_one`,
  `Cslib.Crypto.CompositeSig.not_sufCma_of_rightMalleable`: single-component malleability break.
* `Cslib.Crypto.CompositeSig.le_succProbability_sufCmaGame_mixAndMatch`,
  `Cslib.Crypto.CompositeSig.not_sufCma_of_mixAndMatch`: randomized mix-and-match break.

## References

* M. Ounsworth, J. Gray, M. Pala, J. Klaußner, S. Fluhrer,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key
  Infrastructure*, [RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), November 2026,
  Sections 9.2.2 and 10.4.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.1 (Attack Game 13.2 and Definition 13.3, p. 530).
-/

@[expose] public section

namespace Cslib.Crypto.CompositeSig

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Determinism predicate and SUF-CMA collision extractor -/

/-- A `WordSignatureScheme` has deterministic signing if for every secret key `sk` and message
`msg`, all signatures in the support of `S.sign sk msg` are identical (as in Ed25519 per
[JosefssonLiusvaara2017] or deterministic ML-DSA per [NISTFIPS204]). -/
def IsDeterministicSign (S : WordSignatureScheme) : Prop :=
  ∀ sk msg σ₁ σ₂,
    σ₁ ∈ (ProbComp.eval (S.sign sk msg)).support →
    σ₂ ∈ (ProbComp.eval (S.sign sk msg)).support →
    σ₁ = σ₂

/-- Extract a distinct colliding message pair `(mStar, m)` from a composite `SUFCMA` pair-logging
transcript whenever some logged message `m ≠ mStar` hashes to `H hk mStar`. -/
def sufCollisionOf (H : List Bool → List Bool → List Bool) (hk : List Bool) :
    (List Bool × List Bool) × List (List Bool × List Bool) → List Bool × List Bool
  | ⟨⟨mStar, _⟩, pairs⟩ =>
    match pairs.find? fun p => (p.1 != mStar) && (H hk p.1 == H hk mStar) with
    | some p => (mStar, p.1)
    | none => ([], [])

/-- When `pairs.find?` locates a distinct pre-hash match for `mStar`, `sufCollisionOf` outputs a
genuine collision for `H hk`. -/
theorem isCollision_sufCollisionOf_of_isSome (H : List Bool → List Bool → List Bool) {n : ℕ}
    {hk mStar sig : List Bool} {pairs : List (List Bool × List Bool)}
    (hfind : (pairs.find? fun p => (p.1 != mStar) && (H hk p.1 == H hk mStar)).isSome = true) :
    isCollision H (fun _ _ => true) n hk
      (sufCollisionOf H hk ((mStar, sig), pairs)).1
      (sufCollisionOf H hk ((mStar, sig), pairs)).2 = true := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hfind
  have hpred := List.find?_some hp
  obtain ⟨hneB, heqB⟩ := Bool.and_eq_true_iff.mp hpred
  have hne : mStar ≠ p.1 := Ne.symm (bne_iff_ne.mp hneB)
  have heq : H hk mStar = H hk p.1 := (beq_iff_eq.mp heqB).symm
  simp only [sufCollisionOf, hp]
  simp [isCollision, hne, heq]

/-- `sufCollisionOf` is polynomial-time computable whenever `H` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_sufCollisionOf (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun ⟨hk, out⟩ => sufCollisionOf H hk out)
      (encProd encBits (encProd (encProd encBits encBits) (encList (encProd encBits encBits))))
      (encProd encBits encBits) := by
  realize_ppt [sufCollisionOf]

section PositiveSUF

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- **Pre-hash collision-finding reduction for SUF-CMA:** given `(n, hk)`, generates fresh keys for
`S₁` and `S₂`, runs `adversary` against `(compositeScheme S₁ S₂ H tag hH).signingPairOracle`, and
extracts a distinct colliding message pair via `sufCollisionOf`. -/
noncomputable def sufCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) : CollisionFinder :=
  fun n hk => do
    let (pk₁, sk₁) ← S₁.keyGen n
    let (pk₂, sk₂) ← S₂.keyGen n
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        ((compositeScheme S₁ S₂ H tag hH).signingPairOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩)))
      (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))).run []
    return sufCollisionOf H hk out

/-- `sufCollisionFinder` is uniformly strict PPT whenever `adversary` is oracle-PPT. -/
@[program_certificate]
theorem isPPT_sufCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT (encProd encBits encBits) (sufCollisionFinder S₁ S₂ H tag hH adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := S₂.keyGen_ppt
  have _ := (compositeScheme S₁ S₂ H tag hH).isPPTOn_run_signingPairOracle hadversary
  have _ := computableInPolyTime_sufCollisionOf H hH
  realize_ppt [sufCollisionFinder]

/-! ### Pair-oracle support invariant and simulation lemmas -/

/-- Support invariant for running any oracle program against `compositeScheme.signingPairOracle`:
every logged `(m, compSig)` pair encodes valid component signatures in the supports of `S₁.sign`
and `S₂.sign` on `framedRep tag H hk m`. -/
private theorem mem_support_run_composite_signingPairOracle
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {sk₁ sk₂ hk : List Bool} {α : Type} (program : FunctionOracleComp Unit α)
    {res : α} {pairs : List (List Bool × List Bool)}
    (hres : (res, pairs) ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        ((compositeScheme S₁ S₂ H tag hH).signingPairOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩)))
      program).run [])).support) :
    ∀ p ∈ pairs, ∃ σ₁ σ₂,
      p.2 = encCompositeSig ⟨σ₁, σ₂⟩ ∧
      σ₁ ∈ (ProbComp.eval (S₁.sign sk₁ (framedRep tag H hk p.1))).support ∧
      σ₂ ∈ (ProbComp.eval (S₂.sign sk₂ (framedRep tag H hk p.1))).support := by
  rw [ProbOracleComp.eval_run_interpret] at hres
  refine ProbOracleComp.run_interpret_invariant _
    (fun st => ∀ p ∈ st, ∃ σ₁ σ₂,
      p.2 = encCompositeSig ⟨σ₁, σ₂⟩ ∧
      σ₁ ∈ (ProbComp.eval (S₁.sign sk₁ (framedRep tag H hk p.1))).support ∧
      σ₂ ∈ (ProbComp.eval (S₂.sign sk₂ (framedRep tag H hk p.1))).support)
    (by
      rintro ⟨⟨⟩, msg⟩ st hst a next hnext
      simp only [WordSignatureScheme.signingPairOracle, compositeScheme, compositeSign_enc] at hnext
      supp_cases hnext with ⟨_, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, rfl, rfl⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩
      · exact hst p hp) program [] (by simp) res pairs hres

/-- Interpreting `leftSigningHandler` against `S₁.signingPairOracle sk₁` has the exact same joint
distribution as running `compositeScheme.signingPairOracle` while projecting each logged
`(msg, compSig)` to `(framedRep tag H hk msg, (decode compSig).pqSig)`. -/
private theorem eval_run_leftSigningHandler_pair
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ} {sk₁ sk₂ hk : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign sk₁ msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (S₁.signingPairOracle sk₁ q state))
      (runLeftSim S₂ H tag sk₂ hk n bound program) [] =
      (ProbComp.eval (ProbOracleComp.runState program
        ((compositeScheme S₁ S₂ H tag hH).signingPairOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩))
        [])).map (fun r =>
          ((r.1, ()), r.2.map fun p =>
            (framedRep tag H hk p.1, (compositeSigDecoder.decode p.2).pqSig))) := by
  refine eval_run_unitHandler_sim _ _ _
    (List.map fun (p : List Bool × List Bool) =>
      (framedRep tag H hk p.1, (compositeSigDecoder.decode p.2).pqSig)) []
    (fun msg pairs => ?_) program
  simp only [ProbOracleComp.runWith_eq_run_interpret, leftSigningHandler,
    OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbOracleComp.run_interpret_sample]
  simp only [StateT.run, WordSignatureScheme.signingPairOracle,
    compositeScheme, compositeSign_enc, List.map_cons, compositeSigDecoder.decode_enc, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun σ₁ hσ₁ => ?_
  rw [List.take_of_length_le (hbound _ σ₁ hσ₁)]

/-- Symmetric pair-logging simulation lemma for `rightSigningHandler` against
`S₂.signingPairOracle sk₂`. -/
private theorem eval_run_rightSigningHandler_pair
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ} {sk₁ sk₂ hk : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign sk₂ msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (S₂.signingPairOracle sk₂ q state))
      (runRightSim S₁ H tag sk₁ hk n bound program) [] =
      (ProbComp.eval (ProbOracleComp.runState program
        ((compositeScheme S₁ S₂ H tag hH).signingPairOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩))
        [])).map (fun r =>
          ((r.1, ()), r.2.map fun p =>
            (framedRep tag H hk p.1, (compositeSigDecoder.decode p.2).tradSig))) := by
  refine eval_run_unitHandler_sim _ _ _
    (List.map fun (p : List Bool × List Bool) =>
      (framedRep tag H hk p.1, (compositeSigDecoder.decode p.2).tradSig)) []
    (fun msg pairs => ?_) program
  simp only [ProbOracleComp.runWith_eq_run_interpret, rightSigningHandler,
    OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbOracleComp.run_interpret_sample]
  simp only [StateT.run, WordSignatureScheme.signingPairOracle,
    compositeScheme, compositeSign_enc, List.map_cons, compositeSigDecoder.decode_enc, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun σ₁ _ =>
    PMF.bind_congr_on_support _ _ _ fun σ₂ hσ₂ => ?_
  rw [List.take_of_length_le (hbound _ σ₂ hσ₂)]

/-! ### Concrete SUF-CMA reductions -/

/-- Pointwise case split when either component has deterministic signing: composite SUF-CMA win
implies either a component SUF-CMA win (for `S₁` or `S₂`) or a distinct-message pre-hash
collision. -/
private theorem suf_pointwise_le_of_det {n : ℕ}
    {pk₁ sk₁ pk₂ sk₂ hk mStar sig : List Bool} {pairs : List (List Bool × List Bool)}
    (hdet : IsDeterministicSign S₂ ∨ IsDeterministicSign S₁)
    (hinv : ∀ p ∈ pairs, ∃ σ₁ σ₂,
      p.2 = encCompositeSig ⟨σ₁, σ₂⟩ ∧
      σ₁ ∈ (ProbComp.eval (S₁.sign sk₁ (framedRep tag H hk p.1))).support ∧
      σ₂ ∈ (ProbComp.eval (S₂.sign sk₂ (framedRep tag H hk p.1))).support) :
    Game.succProbability (PMF.pure
        (compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) mStar sig &&
          !pairs.contains (mStar, sig))) ≤
      Game.succProbability (PMF.pure
        ((S₁.verify pk₁ (framedRep tag H hk mStar) (compositeSigDecoder.decode sig).pqSig &&
            !(pairs.map fun p => (framedRep tag H hk p.1,
              (compositeSigDecoder.decode p.2).pqSig)).contains
              (framedRep tag H hk mStar, (compositeSigDecoder.decode sig).pqSig)) ||
          (S₂.verify pk₂ (framedRep tag H hk mStar) (compositeSigDecoder.decode sig).tradSig &&
            !(pairs.map fun p => (framedRep tag H hk p.1,
              (compositeSigDecoder.decode p.2).tradSig)).contains
              (framedRep tag H hk mStar, (compositeSigDecoder.decode sig).tradSig)))) +
      Game.succProbability (PMF.pure
        (isCollision H (fun _ _ => true) n hk
          (sufCollisionOf H hk ((mStar, sig), pairs)).1
          (sufCollisionOf H hk ((mStar, sig), pairs)).2)) := by
  set sigRec := compositeSigDecoder.decode sig
  set m' := framedRep tag H hk mStar
  set pairs₁ := pairs.map fun p => (framedRep tag H hk p.1, (compositeSigDecoder.decode p.2).pqSig)
  set pairs₂ := pairs.map fun p =>
    (framedRep tag H hk p.1, (compositeSigDecoder.decode p.2).tradSig)
  cases hwin : (compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) mStar sig &&
      !pairs.contains (mStar, sig))
  · simp [Game.succProbability]
  · obtain ⟨hver, hfresh⟩ := Bool.and_eq_true_iff.mp hwin
    simp only [compositeVerify_enc, Bool.and_eq_true, beq_iff_eq] at hver
    obtain ⟨⟨hcan, hv₁⟩, hv₂⟩ := hver
    have hnotmem : (mStar, sig) ∉ pairs := fun hmem => by simp [hmem] at hfresh
    by_cases h1 : pairs₁.contains (m', sigRec.pqSig) = false
    · rw [show S₁.verify pk₁ m' sigRec.pqSig = true from hv₁, h1]
      simp only [Bool.not_false, Bool.and_self, Bool.true_or]
      exact le_self_add
    · by_cases h2 : pairs₂.contains (m', sigRec.tradSig) = false
      · rw [show S₂.verify pk₂ m' sigRec.tradSig = true from hv₂, h2]
        simp only [Bool.not_false, Bool.and_self, Bool.or_true]
        exact le_self_add
      · obtain ⟨⟨m₁, s₁⟩, hp₁, heq₁⟩ :=
          List.mem_map.mp (List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false h1))
        obtain ⟨⟨m₂, s₂⟩, hp₂, heq₂⟩ :=
          List.mem_map.mp (List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false h2))
        obtain ⟨hrep₁, hσ₁eq⟩ := Prod.mk.inj heq₁
        obtain ⟨hrep₂, hσ₂eq⟩ := Prod.mk.inj heq₂
        obtain ⟨a₁, b₁, hs₁eq, ha₁supp, hb₁supp⟩ := hinv (m₁, s₁) hp₁
        obtain ⟨a₂, b₂, hs₂eq, ha₂supp, hb₂supp⟩ := hinv (m₂, s₂) hp₂
        dsimp only at hrep₁ hrep₂ hs₁eq hs₂eq ha₁supp hb₁supp ha₂supp hb₂supp
        have ha₁ : a₁ = sigRec.pqSig := by
          simpa only [hs₁eq, compositeSigDecoder.decode_enc] using hσ₁eq
        have hb₂ : b₂ = sigRec.tradSig := by
          simpa only [hs₂eq, compositeSigDecoder.decode_enc] using hσ₂eq
        have hmk : ∀ {m s}, (m, s) ∈ pairs → framedRep tag H hk m = m' → m ≠ mStar →
            (pairs.find? fun p => (p.1 != mStar) && (H hk p.1 == H hk mStar)).isSome = true :=
          fun hp hrep hne => List.find?_isSome.mpr
            ⟨_, hp, by simp [hne, (framedRep_eq_iff tag H hk _ mStar).mp hrep]⟩
        have hfind : (pairs.find? fun p => (p.1 != mStar) && (H hk p.1 == H hk mStar)).isSome =
            true := by
          rcases hdet with hdet₂ | hdet₁
          · refine hmk hp₁ hrep₁ fun hm => hnotmem ?_
            subst hm
            have hb := hdet₂ sk₂ m' b₁ b₂ hb₁supp (hrep₂ ▸ hb₂supp)
            rwa [show s₁ = sig by rw [hs₁eq, ha₁, hb, hb₂, ← hcan]] at hp₁
          · refine hmk hp₂ hrep₂ fun hm => hnotmem ?_
            subst hm
            have ha := hdet₁ sk₁ m' a₂ a₁ ha₂supp (hrep₁ ▸ ha₁supp)
            rwa [show s₂ = sig by rw [hs₂eq, ha, ha₁, hb₂, ← hcan]] at hp₂
        rw [isCollision_sufCollisionOf_of_isSome H hfind]
        exact le_add_left le_rfl

/-- Evaluation of `S₁.sufCmaGame (leftForger ...)` over the shared composite pair-oracle trace. -/
private theorem eval_sufCmaGame_left
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound₁ : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound₁ : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound₁ n msg.length) :
    ProbComp.eval (S₁.sufCmaGame (leftForger S₂ H tag bound₁ adversary) n) =
      ((ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingPairOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun ⟨⟨mStar, sig⟩, pairs⟩ =>
              PMF.pure (S₁.verify k₁.1 (framedRep tag H hk mStar)
                  (compositeSigDecoder.decode sig).pqSig &&
                !(pairs.map fun p => (framedRep tag H hk p.1,
                  (compositeSigDecoder.decode p.2).pqSig)).contains
                  (framedRep tag H hk mStar, (compositeSigDecoder.decode sig).pqSig))) := by
  simp only [WordSignatureScheme.sufCmaGame, leftForger, ProbOracleComp.eval_run_interpret,
    OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.run_interpret_sample,
    OracleComp.interpret_pure, StateT.run_pure, BitString.eval_sampleList, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ =>
    PMF.bind_congr_on_support _ _ _ fun k₂ _ =>
      PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
  rw [← ProbOracleComp.runWith_eq_run_interpret,
    eval_run_leftSigningHandler_pair S₁ S₂ H tag hH (hbound₁ k₁ hk₁), PMF.bind_map]
  rfl

/-- Evaluation of `S₂.sufCmaGame (rightForger ...)` over the shared composite pair-oracle trace. -/
private theorem eval_sufCmaGame_right
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound₂ : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound₂ : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound₂ n msg.length) :
    ProbComp.eval (S₂.sufCmaGame (rightForger S₁ H tag bound₂ adversary) n) =
      ((ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingPairOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun ⟨⟨mStar, sig⟩, pairs⟩ =>
              PMF.pure (S₂.verify k₂.1 (framedRep tag H hk mStar)
                  (compositeSigDecoder.decode sig).tradSig &&
                !(pairs.map fun p => (framedRep tag H hk p.1,
                  (compositeSigDecoder.decode p.2).tradSig)).contains
                  (framedRep tag H hk mStar, (compositeSigDecoder.decode sig).tradSig))) := by
  simp only [WordSignatureScheme.sufCmaGame, rightForger, ProbOracleComp.eval_run_interpret,
    OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.run_interpret_sample,
    OracleComp.interpret_pure, StateT.run_pure, BitString.eval_sampleList, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun k₁ _ =>
    PMF.bind_congr_on_support _ _ _ fun k₂ hk₂ =>
      PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
  rw [← ProbOracleComp.runWith_eq_run_interpret,
    eval_run_rightSigningHandler_pair S₁ S₂ H tag hH (hbound₂ k₂ hk₂), PMF.bind_map]
  rfl

/-- Shared concrete composite SUF-CMA bound whenever either component has deterministic signing. -/
private theorem succProbability_sufCmaGame_le_of_det
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdet : IsDeterministicSign S₂ ∨ IsDeterministicSign S₁)
    {bound₁ bound₂ : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound₁ : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound₁ n msg.length)
    (hbound₂ : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound₂ n msg.length) :
    Game.succProbability (ProbComp.eval
        ((compositeScheme S₁ S₂ H tag hH).sufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₁.sufCmaGame (leftForger S₂ H tag bound₁ adversary) n)) +
      Game.succProbability (ProbComp.eval
        (S₂.sufCmaGame (rightForger S₁ H tag bound₂ adversary) n)) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true)
          (sufCollisionFinder S₁ S₂ H tag hH adversary) n)) := by
  rw [eval_sufCmaGame_left S₁ S₂ H tag hH adversary n hbound₁,
    eval_sufCmaGame_right S₁ S₂ H tag hH adversary n hbound₂]
  simp only [WordSignatureScheme.sufCmaGame, compositeScheme, compositeKeyGen, collisionGame,
    sufCollisionFinder, ProbOracleComp.runState, BitString.eval_sampleList, pmf_norm]
  rw [PMF.bind_comm (BitString.uniformList n) (ProbComp.eval (S₁.keyGen n))]
  simp_rw [PMF.bind_comm (BitString.uniformList n) (ProbComp.eval (S₂.keyGen n))]
  have hor : ∀ a b : Bool, Game.succProbability (PMF.pure (a || b)) ≤
      Game.succProbability (PMF.pure a) + Game.succProbability (PMF.pure b) :=
    fun a b => by cases a <;> cases b <;> simp [Game.succProbability]
  refine le_trans ?_ (add_le_add (Game.succProbability_bind_le_add_on_support _ fun _ _ =>
    Game.succProbability_bind_le_add_on_support _ fun _ _ =>
      Game.succProbability_bind_le_add_on_support _ fun _ _ =>
        Game.succProbability_bind_le_add_on_support _ fun _ _ => hor _ _) (le_refl _))
  exact Game.succProbability_bind_le_add_on_support _ fun k₁ _ =>
    Game.succProbability_bind_le_add_on_support _ fun k₂ _ =>
      Game.succProbability_bind_le_add_on_support _ fun hk _ =>
        Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, sig⟩, pairs⟩ hout =>
          suf_pointwise_le_of_det S₁ S₂ H tag hdet
            (mem_support_run_composite_signingPairOracle S₁ S₂ H tag hH _ hout)

/-- **Concrete composite SUF-CMA reduction when `S₂` is deterministic** (RFC 10073, Sections 9.2.2
and 10.4 — e.g. `ML-DSA` paired with deterministic `Ed25519`): winning the composite `sufCmaGame`
is bounded tightly by the sum of `leftForger` on `S₁`, `rightForger` on `S₂`, and
`sufCollisionFinder` on `H`. -/
theorem succProbability_sufCmaGame_le_detRight
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdet₂ : IsDeterministicSign S₂)
    {bound₁ bound₂ : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound₁ : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound₁ n msg.length)
    (hbound₂ : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound₂ n msg.length) :
    Game.succProbability (ProbComp.eval
        ((compositeScheme S₁ S₂ H tag hH).sufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₁.sufCmaGame (leftForger S₂ H tag bound₁ adversary) n)) +
      Game.succProbability (ProbComp.eval
        (S₂.sufCmaGame (rightForger S₁ H tag bound₂ adversary) n)) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true)
          (sufCollisionFinder S₁ S₂ H tag hH adversary) n)) :=
  succProbability_sufCmaGame_le_of_det S₁ S₂ H tag hH (Or.inl hdet₂) adversary n hbound₁ hbound₂

/-- **Concrete composite SUF-CMA reduction when `S₁` is deterministic** (e.g. deterministic ML-DSA
paired with a strongly unforgeable classical component). -/
theorem succProbability_sufCmaGame_le_detLeft
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdet₁ : IsDeterministicSign S₁)
    {bound₁ bound₂ : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound₁ : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound₁ n msg.length)
    (hbound₂ : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound₂ n msg.length) :
    Game.succProbability (ProbComp.eval
        ((compositeScheme S₁ S₂ H tag hH).sufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₁.sufCmaGame (leftForger S₂ H tag bound₁ adversary) n)) +
      Game.succProbability (ProbComp.eval
        (S₂.sufCmaGame (rightForger S₁ H tag bound₂ adversary) n)) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true)
          (sufCollisionFinder S₁ S₂ H tag hH adversary) n)) :=
  succProbability_sufCmaGame_le_of_det S₁ S₂ H tag hH (Or.inr hdet₁) adversary n hbound₁ hbound₂

/-- **Combined RFC 10073 §9.2.2 / §10.4 SUF-CMA theorem:** `compositeScheme` is `SUFCMA` when both
components are `SUFCMA`, `H` is collision-resistant, and at least one component has deterministic
signing. -/
theorem sufCma_of_both_and_one_det
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.SUFCMA) (hS₂ : S₂.SUFCMA) (hCR : CollisionResistant H)
    (hdet : IsDeterministicSign S₁ ∨ IsDeterministicSign S₂) :
    (compositeScheme S₁ S₂ H tag hH).SUFCMA := by
  obtain ⟨bound₁, hbound₁Poly, hbound₁⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  obtain ⟨bound₂, hbound₂Poly, hbound₂⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  apply WordSignatureScheme.SUFCMA.of_negligible
  intro adversary hadversary
  have h₁ := hS₁.negligible (leftForger S₂ H tag bound₁ adversary)
    (isOraclePPT_leftForger S₂ H tag hH hbound₁Poly hadversary)
  have h₂ := hS₂.negligible (rightForger S₁ H tag bound₂ adversary)
    (isOraclePPT_rightForger S₁ H tag hH hbound₂Poly hadversary)
  have hcol := hCR.negligible (sufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_sufCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n =>
    succProbability_sufCmaGame_le_of_det S₁ S₂ H tag hH hdet.symm adversary n
      (hbound₁ n) (hbound₂ n)

/-- **Asymptotic composite SUF-CMA (deterministic right component):** if both `S₁` and `S₂` are
`SUFCMA`, `H` is collision-resistant, and `S₂` has deterministic signing (RFC 10073, Sections 9.2.2
and 10.4), then `compositeScheme S₁ S₂ H tag hH` is `SUFCMA`. -/
theorem sufCma_of_detRight
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.SUFCMA) (hS₂ : S₂.SUFCMA) (hCR : CollisionResistant H)
    (hdet₂ : IsDeterministicSign S₂) :
    (compositeScheme S₁ S₂ H tag hH).SUFCMA :=
  sufCma_of_both_and_one_det S₁ S₂ H tag hH hS₁ hS₂ hCR (Or.inr hdet₂)

/-- **Asymptotic composite SUF-CMA (deterministic left component):** symmetric to
`sufCma_of_detRight` when `S₁` has deterministic signing. -/
theorem sufCma_of_detLeft
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.SUFCMA) (hS₂ : S₂.SUFCMA) (hCR : CollisionResistant H)
    (hdet₁ : IsDeterministicSign S₁) :
    (compositeScheme S₁ S₂ H tag hH).SUFCMA :=
  sufCma_of_both_and_one_det S₁ S₂ H tag hH hS₁ hS₂ hCR (Or.inl hdet₁)

end PositiveSUF

/-! ### Defensive Counterexample 1: Single-Component Malleability Pass-Through (RFC 10073 §9.2.2) -/

section MalleabilityCounterexample

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- One-query SUF-CMA attacker witnessing RFC 10073 Section 9.2.2: queries the composite signing
oracle once on `[]` (truncating the reply to `replyBound n`), applies a signature-malleating
transform `malleate` to the right component signature, and re-packages
`encCompositeSig ⟨σ₁, malleate pk₂ m' σ₂⟩`. -/
def malleableRightForger (replyBound : ℕ → ℕ)
    (malleate : List Bool → List Bool → List Bool → List Bool) : Forger :=
  fun n pk => do
    let pkRec := compositePKDecoder.decode pk
    let compSig ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
    let sigRec := compositeSigDecoder.decode compSig
    let m' := framedRep tag H pkRec.hashKey []
    return ([], encCompositeSig ⟨sigRec.pqSig, malleate pkRec.tradPK m' sigRec.tradSig⟩)

/-- `malleableRightForger` is uniformly strict oracle-PPT whenever `H`, `replyBound`, and
`malleate` are polynomial-time computable. -/
theorem isOraclePPT_malleableRightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {replyBound : ℕ → ℕ}
    (hreply : ComputableInPolyTime replyBound encUnary encUnary)
    {malleate : List Bool → List Bool → List Bool → List Bool}
    (hmalleate : ComputableInPolyTime (fun ⟨pk, msg, sig⟩ => malleate pk msg sig)
      (encProd encBits (encProd encBits encBits)) encBits) :
    IsOraclePPT (encProd encBits encBits) (malleableRightForger H tag replyBound malleate) := by
  realize_ppt [malleableRightForger, framedRep]

/-- **Defensive counterexample (RFC 10073 §9.2.2 — malleability pass-through):** if `malleate`
turns every valid `S₂` signature on `m'` into a distinct valid `S₂` signature on `m'` and
`replyBound n` bounds composite signatures on `[]`, then `malleableRightForger` wins
`(compositeScheme S₁ S₂ H tag hH).sufCmaGame` with exact probability `1`, regardless of whether
`S₁` is `SUFCMA`. -/
theorem succProbability_sufCmaGame_malleableRight_eq_one
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {replyBound : ℕ → ℕ}
    {malleate : List Bool → List Bool → List Bool → List Bool}
    (hmalleate_spec : ∀ n pk₂ sk₂, (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support →
      ∀ msg σ₂, σ₂ ∈ (ProbComp.eval (S₂.sign sk₂ msg)).support →
        malleate pk₂ msg σ₂ ≠ σ₂ ∧ S₂.verify pk₂ msg (malleate pk₂ msg σ₂) = true)
    (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).sign keys.2 [])).support →
        sig.length ≤ replyBound n) :
    Game.succProbability (ProbComp.eval
      ((compositeScheme S₁ S₂ H tag hH).sufCmaGame
        (malleableRightForger H tag replyBound malleate) n)) = 1 := by
  have heval : ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).sufCmaGame
        (malleableRightForger H tag replyBound malleate) n) = PMF.pure true := by
    simp only [WordSignatureScheme.sufCmaGame, malleableRightForger, compositeScheme,
      compositeKeyGen, OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_map,
      StateT.run_pure]
    simp only [StateT.run, WordSignatureScheme.signingPairOracle, compositeSign_enc,
      compositePKDecoder.decode_enc, BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk₁, sk₁⟩ hk₁ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk₂, sk₂⟩ hk₂ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun hk hhk => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun σ₁ hσ₁ => ?_
    refine PMF.bind_eq_pure_of_forall_mem_support fun σ₂ hσ₂ => ?_
    rw [List.take_of_length_le (hreply _ (mem_support_compositeKeyGen_mk S₁ S₂ hk₁ hk₂ hhk) _
        (mem_support_compositeSign_mk S₁ S₂ H tag hσ₁ hσ₂)),
      compositeSigDecoder.decode_enc, compositeVerify_enc_sig]
    have hv₁ : S₁.verify pk₁ (framedRep tag H hk []) σ₁ = true :=
      S₁.verify_sign n pk₁ sk₁ hk₁ _ σ₁ hσ₁
    obtain ⟨hne₂, hv₂⟩ := hmalleate_spec n pk₂ sk₂ hk₂ (framedRep tag H hk []) σ₂ hσ₂
    simp [hv₁, hv₂, hne₂]
  rw [heval]
  simp [Game.succProbability]

/-- **Non-SUF-CMA under a malleable component (RFC 10073 §9.2.2):** parallel composite signing does
NOT achieve hybrid-OR strong unforgeability; a single malleable component breaks composite
`SUFCMA` unconditionally. -/
theorem not_sufCma_of_rightMalleable
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {malleate : List Bool → List Bool → List Bool → List Bool}
    (hmalleate_ppt : ComputableInPolyTime (fun ⟨pk, msg, sig⟩ => malleate pk msg sig)
      (encProd encBits (encProd encBits encBits)) encBits)
    (hmalleate_spec : ∀ n pk₂ sk₂, (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support →
      ∀ msg σ₂, σ₂ ∈ (ProbComp.eval (S₂.sign sk₂ msg)).support →
        malleate pk₂ msg σ₂ ≠ σ₂ ∧ S₂.verify pk₂ msg (malleate pk₂ msg σ₂) = true) :
    ¬ (compositeScheme S₁ S₂ H tag hH).SUFCMA := by
  intro hSUF
  obtain ⟨bound, hboundPoly, hbound⟩ :=
    (compositeScheme S₁ S₂ H tag hH).toSignatureScheme.exists_sign_length_bound
  have hreplyPoly : ComputableInPolyTime (fun n => bound n 0) encUnary encUnary := by
    realize_ppt
  have hneg := hSUF.negligible (malleableRightForger H tag (fun n => bound n 0) malleate)
    (isOraclePPT_malleableRightForger H tag hH hreplyPoly hmalleate_ppt)
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    negligible using fun n =>
      (succProbability_sufCmaGame_malleableRight_eq_one S₁ S₂ H tag hH
        (replyBound := fun n => bound n 0) hmalleate_spec n
        (fun keys hk sig hs => hbound n keys hk [] sig hs)).ge
  exact not_negligible_const one_ne_zero hconst

end MalleabilityCounterexample

/-! ### Defensive Counterexample 2: Randomized Mix-and-Match Break (RFC 10073 §9.2.2) -/

section MixAndMatchCounterexample

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- Two-query mix-and-match SUF-CMA attacker (RFC 10073, Section 9.2.2): queries the composite
signing oracle twice on `[]` (truncating each reply to `replyBound n`) to receive `(σ₁, σ₂)` and
`(τ₁, τ₂)`, then outputs the cross-paired signature `([], encCompositeSig ⟨σ₁, τ₂⟩)`. -/
def mixAndMatchForger (replyBound : ℕ → ℕ) : Forger := fun n _ => do
  let c₁ ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
  let c₂ ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
  let s₁ := compositeSigDecoder.decode c₁
  let s₂ := compositeSigDecoder.decode c₂
  return ([], encCompositeSig ⟨s₁.pqSig, s₂.tradSig⟩)

/-- `mixAndMatchForger` is uniformly strict oracle-PPT whenever `replyBound` is polynomial-time. -/
theorem isOraclePPT_mixAndMatchForger {replyBound : ℕ → ℕ}
    (hreply : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (mixAndMatchForger replyBound) := by
  realize_ppt [mixAndMatchForger]

/-- Probability that two independent invocations of `S.sign sk msg` produce distinct signatures. -/
noncomputable def signDistinctProb (S : WordSignatureScheme) (sk msg : List Bool) : ℝ≥0 :=
  Game.succProbability
    ((ProbComp.eval (S.sign sk msg)).bind fun σ₁ =>
      (ProbComp.eval (S.sign sk msg)).bind fun σ₂ =>
        PMF.pure (decide (σ₁ ≠ σ₂)))

/-- Key-conditioned lower bound helper for the randomized mix-and-match counterexample. -/
private theorem le_mixAndMatch_inner
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {replyBound : ℕ → ℕ} {p₁ p₂ : ℝ≥0} {n : ℕ}
    {pk₁ sk₁ pk₂ sk₂ hk : List Bool}
    (hk₁ : (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support)
    (hk₂ : (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support)
    (hhk : hk ∈ (BitString.uniformList n).support)
    (hreply : ∀ keys ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).sign keys.2 [])).support →
        sig.length ≤ replyBound n)
    (hp₁ : p₁ ≤ signDistinctProb S₁ sk₁ (framedRep tag H hk []))
    (hp₂ : p₂ ≤ signDistinctProb S₂ sk₂ (framedRep tag H hk [])) :
    ((p₁ * p₂ : ℝ≥0) : ℝ≥0∞) ≤
      ((ProbComp.eval (S₁.sign sk₁ (framedRep tag H hk []))).bind fun σ₁ =>
        (ProbComp.eval (S₂.sign sk₂ (framedRep tag H hk []))).bind fun σ₂ =>
          (ProbComp.eval (S₁.sign sk₁ (framedRep tag H hk []))).bind fun τ₁ =>
            (ProbComp.eval (S₂.sign sk₂ (framedRep tag H hk []))).bind fun τ₂ =>
              let c₁ := List.take (replyBound n) (encCompositeSig ⟨σ₁, σ₂⟩)
              let c₂ := List.take (replyBound n) (encCompositeSig ⟨τ₁, τ₂⟩)
              let s₁ := compositeSigDecoder.decode c₁
              let s₂ := compositeSigDecoder.decode c₂
              let outSig := encCompositeSig ⟨s₁.pqSig, s₂.tradSig⟩
              PMF.pure
                (compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) [] outSig &&
                  !([(([] : List Bool), encCompositeSig ⟨τ₁, τ₂⟩),
                      (([] : List Bool), encCompositeSig ⟨σ₁, σ₂⟩)].contains
                    (([] : List Bool), outSig)))) true := by
  set m' := framedRep tag H hk []
  have htake : ∀ a b, a ∈ (ProbComp.eval (S₁.sign sk₁ m')).support →
      b ∈ (ProbComp.eval (S₂.sign sk₂ m')).support →
      List.take (replyBound n) (encCompositeSig ⟨a, b⟩) = encCompositeSig ⟨a, b⟩ :=
    fun a b ha hb => List.take_of_length_le
      (hreply _ (mem_support_compositeKeyGen_mk S₁ S₂ hk₁ hk₂ hhk) _
        (mem_support_compositeSign_mk S₁ S₂ H tag ha hb))
  have hpair (S : WordSignatureScheme) (sk : List Bool) {p : ℝ≥0}
      (hp : p ≤ signDistinctProb S sk m') :
      (p : ℝ≥0∞) ≤ (((ProbComp.eval (S.sign sk m')).bind fun a =>
        (ProbComp.eval (S.sign sk m')).bind fun b => PMF.pure (a, b)).map
          fun x => decide (x.1 ≠ x.2)) true := by
    simpa only [signDistinctProb, Game.succProbability,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), PMF.map_bind, PMF.pure_map] using
      ENNReal.coe_le_coe.mpr hp
  calc ((p₁ * p₂ : ℝ≥0) : ℝ≥0∞)
      = (p₁ : ℝ≥0∞) * (p₂ : ℝ≥0∞) := ENNReal.coe_mul p₁ p₂
    _ ≤ _ := mul_le_mul' (hpair S₁ sk₁ hp₁) (hpair S₂ sk₂ hp₂)
    _ = _ := (PMF.bind_and_apply_true _ _ _ _).symm
    _ = _ := congrFun (congrArg DFunLike.coe ?_) true
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun σ₁ hσ₁ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun σ₂ hσ₂ =>
    PMF.bind_congr_on_support _ _ _ fun τ₁ hτ₁ =>
      PMF.bind_congr_on_support _ _ _ fun τ₂ hτ₂ => ?_
  rw [htake σ₁ σ₂ hσ₁ hσ₂, htake τ₁ τ₂ hτ₁ hτ₂, compositeSigDecoder.decode_enc,
    compositeSigDecoder.decode_enc, compositeVerify_enc_sig,
    S₁.verify_sign n pk₁ sk₁ hk₁ m' σ₁ hσ₁, S₂.verify_sign n pk₂ sk₂ hk₂ m' τ₂ hτ₂]
  simp only [Bool.and_self, Bool.true_and, List.contains_eq_mem, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, true_and, encCompositeSig.injective.eq_iff,
    CompositeSigVal.mk.injEq]
  by_cases h1 : σ₁ = τ₁ <;> by_cases h2 : σ₂ = τ₂ <;> simp [h1, h2, eq_comm]

/-- **Concrete mix-and-match success lower bound (RFC 10073 §9.2.2):** if independent re-signing of
`framedRep tag H hk []` yields distinct signatures with probability at least `p₁` in `S₁` and `p₂`
in `S₂` across supported keys, then `mixAndMatchForger` breaks composite `SUFCMA` with probability
at least `p₁ * p₂`. -/
theorem le_succProbability_sufCmaGame_mixAndMatch
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {replyBound : ℕ → ℕ} {p₁ p₂ : ℝ≥0} (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).sign keys.2 [])).support →
        sig.length ≤ replyBound n)
    (hp₁ : ∀ pk₁ sk₁, (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support →
      ∀ hk, hk.length = n → p₁ ≤ signDistinctProb S₁ sk₁ (framedRep tag H hk []))
    (hp₂ : ∀ pk₂ sk₂, (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support →
      ∀ hk, hk.length = n → p₂ ≤ signDistinctProb S₂ sk₂ (framedRep tag H hk [])) :
    p₁ * p₂ ≤ Game.succProbability (ProbComp.eval
      ((compositeScheme S₁ S₂ H tag hH).sufCmaGame (mixAndMatchForger replyBound) n)) := by
  rw [Game.le_succProbability_iff_le_apply_true]
  simp only [WordSignatureScheme.sufCmaGame, mixAndMatchForger, compositeScheme, compositeKeyGen,
    OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
  simp only [StateT.run, WordSignatureScheme.signingPairOracle, compositeSign_enc,
    BitString.eval_sampleList, pmf_norm]
  exact PMF.le_bind_apply_on_support _ fun ⟨pk₁, sk₁⟩ hk₁ =>
    PMF.le_bind_apply_on_support _ fun ⟨pk₂, sk₂⟩ hk₂ =>
      PMF.le_bind_apply_on_support _ fun hk hhk =>
        le_mixAndMatch_inner S₁ S₂ H tag hH hk₁ hk₂ hhk hreply
          (hp₁ pk₁ sk₁ hk₁ hk (BitString.length_of_mem_support_uniformList hhk))
          (hp₂ pk₂ sk₂ hk₂ hk (BitString.length_of_mem_support_uniformList hhk))

/-- **Defensive counterexample (RFC 10073 §9.2.2 — randomized mix-and-match break):** if both
components have constant non-zero re-signing divergence probabilities `p₁, p₂ > 0`, then
`compositeScheme S₁ S₂ H tag hH` is NOT `SUFCMA`, even if both `S₁` and `S₂` are individually
`SUFCMA` and `H` is `CollisionResistant`. -/
theorem not_sufCma_of_mixAndMatch
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {p₁ p₂ : ℝ≥0} (hp₁pos : p₁ ≠ 0) (hp₂pos : p₂ ≠ 0)
    (hp₁ : ∀ n pk₁ sk₁, (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support →
      ∀ hk, hk.length = n → p₁ ≤ signDistinctProb S₁ sk₁ (framedRep tag H hk []))
    (hp₂ : ∀ n pk₂ sk₂, (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support →
      ∀ hk, hk.length = n → p₂ ≤ signDistinctProb S₂ sk₂ (framedRep tag H hk [])) :
    ¬ (compositeScheme S₁ S₂ H tag hH).SUFCMA := by
  intro hSUF
  obtain ⟨bound, hboundPoly, hbound⟩ :=
    (compositeScheme S₁ S₂ H tag hH).toSignatureScheme.exists_sign_length_bound
  have hreplyPoly : ComputableInPolyTime (fun n => bound n 0) encUnary encUnary := by
    realize_ppt
  have hneg := hSUF.negligible (mixAndMatchForger (fun n => bound n 0))
    (isOraclePPT_mixAndMatchForger hreplyPoly)
  have hconst : Negligible (fun _ => p₁ * p₂) := by
    negligible using fun n =>
      le_succProbability_sufCmaGame_mixAndMatch S₁ S₂ H tag hH
        (replyBound := fun n => bound n 0) n
        (fun keys hk sig hs => hbound n keys hk [] sig hs) (hp₁ n) (hp₂ n)
  exact not_negligible_const (mul_ne_zero hp₁pos hp₂pos) hconst

end MixAndMatchCounterexample

end Cslib.Crypto.CompositeSig
