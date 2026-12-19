/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption
public import Mathlib.Algebra.Module.ZMod
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Key-Policy and Ciphertext-Policy Attribute-Based Encryption (`KP-ABE` / `CP-ABE`)

This module formalizes canonical Key-Policy Attribute-Based Encryption (`KPABE`) and
Ciphertext-Policy Attribute-Based Encryption (`CPABE`), their embeddings into `Cslib.Crypto.FE`
(`CslibFrontier/Crypto/Computational/Encryption/Functional.lean`), their collusion-resistant
multi-key adaptive `IND-CPA` security games, and a checked **2-key collusion attack** (`advantage =
1`) against a concrete honest-correct public-key CP-ABE scheme with unrandomized per-attribute keys.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.AccessPolicy`, `Cslib.Crypto.AdvancedEnc.AccessPolicy.eval`: monotone
  Boolean access policy trees (`attr`, `and`, `or`, `top`, `bot`) over an attribute universe.
* `Cslib.Crypto.AdvancedEnc.KPABE`, `Cslib.Crypto.AdvancedEnc.KPABE.Correct`,
  `Cslib.Crypto.AdvancedEnc.KPABE.toFunctionality`, `Cslib.Crypto.AdvancedEnc.KPABE.toFE`:
  canonical KP-ABE scheme record, decryption correctness, and functional-encryption embedding.
* `Cslib.Crypto.AdvancedEnc.CPABE`, `Cslib.Crypto.AdvancedEnc.CPABE.Correct`,
  `Cslib.Crypto.AdvancedEnc.CPABE.toFunctionality`, `Cslib.Crypto.AdvancedEnc.CPABE.toFE`:
  canonical CP-ABE scheme record, decryption correctness, and functional-encryption embedding.
* `Cslib.Crypto.AdvancedEnc.KPABE.admissible`, `Cslib.Crypto.AdvancedEnc.KPABE.indCpaExperiment`,
  `Cslib.Crypto.AdvancedEnc.CPABE.admissible`, `Cslib.Crypto.AdvancedEnc.CPABE.indCpaExperiment`:
  collusion-resistant multi-key adaptive `IND-CPA` experiments where every individually queried key
  must fail the access predicate on the challenge.
* `Cslib.Crypto.AdvancedEnc.WordKPABE`, `Cslib.Crypto.AdvancedEnc.KPABEINDCPA`,
  `Cslib.Crypto.AdvancedEnc.WordCPABE`, `Cslib.Crypto.AdvancedEnc.CPABEINDCPA`: asymptotic
  word-level uniform strict oracle-PPT collusion-resistant `IND-CPA` security predicates.
* `Cslib.Crypto.AdvancedEnc.naiveSplitCPABE`,
  `Cslib.Crypto.AdvancedEnc.naiveSplitCPABECollusionAdversary`: concrete ElGamal-based public-key
  CP-ABE using additive secret splitting and unrandomized per-attribute keys, together with its
  admissible 2-key collusion attacker.

## Main results

* `Cslib.Crypto.AdvancedEnc.AccessPolicy.eval_mono`: monotonicity of `AccessPolicy.eval`.
* `Cslib.Crypto.AdvancedEnc.KPABE.toFE_correct_iff`,
  `Cslib.Crypto.AdvancedEnc.CPABE.toFE_correct_iff`: exact correctness correspondence with
  `Cslib.Crypto.FE.Correct`.
* `Cslib.Crypto.AdvancedEnc.KPABE.admissible_iff_fe_admissible`,
  `Cslib.Crypto.AdvancedEnc.CPABE.admissible_iff_fe_admissible`: collusion-resistant ABE
  admissibility coincides with `FE.Functionality.admissible` on distinct messages.
* `Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_correct`,
  `Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_collusionAdversary_admissible`,
  `Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_collusionAttack_advantage`: checked 2-key collusion
  attack witness proving that `naiveSplitCPABE` is single-key correct, the 2-key adversary querying
  `[false]` and `[true]` on `a₀ ∧ a₁` is 100% admissible, yet combining the two keys achieves exact
  `Experiment.advantage = 1`.
* `Cslib.Crypto.AdvancedEnc.cleartextKPABE_advantage_eq_one`,
  `Cslib.Crypto.AdvancedEnc.constCPABE_advantage_eq_zero`,
  `Cslib.Crypto.AdvancedEnc.constKPABE_advantage_eq_zero`,
  `Cslib.Crypto.AdvancedEnc.cpabe_admissible_separation_witness`: negative attack and non-vacuity
  witnesses for both KP-ABE and CP-ABE.

## References

* [J. Bethencourt, A. Sahai, B. Waters, *Ciphertext-Policy Attribute-Based
  Encryption*][BethencourtSahaiWaters2007] (IEEE S&P 2007; bibliographic background for CP-ABE and
  collusion resistance; exact section/page locators not verified in this formalization).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.7 (Definition 15.13, Attack Game 15.9, pp. 658–661, for
  the underlying `Cslib.Crypto.FE` framework).
-/

public section

namespace Cslib.Crypto.AdvancedEnc

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Monotone Boolean access policies -/

/-- Monotone Boolean access policy tree over an attribute universe `Attr`. -/
inductive AccessPolicy (Attr : Type) where
  /-- Require membership of a single attribute `a`. -/
  | attr (a : Attr)
  /-- Conjunction: both sub-policies must be satisfied. -/
  | and (left right : AccessPolicy Attr)
  /-- Disjunction: at least one sub-policy must be satisfied. -/
  | or (left right : AccessPolicy Attr)
  /-- Always satisfied policy. -/
  | top
  /-- Unsatisfiable policy. -/
  | bot
  deriving DecidableEq, Repr

namespace AccessPolicy

variable {Attr : Type} [DecidableEq Attr]

/-- Evaluate a monotone access policy `p` against a list of held attributes `attrs`. -/
@[expose] def eval : AccessPolicy Attr → List Attr → Bool
  | .attr a, attrs => attrs.contains a
  | .and p₁ p₂, attrs => p₁.eval attrs && p₂.eval attrs
  | .or p₁ p₂, attrs => p₁.eval attrs || p₂.eval attrs
  | .top, _ => true
  | .bot, _ => false

/-- Evaluating an atomic policy checks attribute membership. -/
@[simp, scoped grind =]
theorem eval_attr (a : Attr) (attrs : List Attr) :
    (AccessPolicy.attr a).eval attrs = attrs.contains a := rfl

/-- Evaluating a conjunction evaluates both branches. -/
@[simp, scoped grind =]
theorem eval_and (p₁ p₂ : AccessPolicy Attr) (attrs : List Attr) :
    (AccessPolicy.and p₁ p₂).eval attrs = (p₁.eval attrs && p₂.eval attrs) := rfl

/-- Evaluating a disjunction evaluates either branch. -/
@[simp, scoped grind =]
theorem eval_or (p₁ p₂ : AccessPolicy Attr) (attrs : List Attr) :
    (AccessPolicy.or p₁ p₂).eval attrs = (p₁.eval attrs || p₂.eval attrs) := rfl

/-- The top policy is always satisfied. -/
@[simp, scoped grind =]
theorem eval_top (attrs : List Attr) : (AccessPolicy.top : AccessPolicy Attr).eval attrs = true :=
  rfl

/-- The bottom policy is never satisfied. -/
@[simp, scoped grind =]
theorem eval_bot (attrs : List Attr) : (AccessPolicy.bot : AccessPolicy Attr).eval attrs = false :=
  rfl

/-- `AccessPolicy.eval` is monotone in the attribute set: adding attributes preserves
satisfaction. -/
theorem eval_mono {A₁ A₂ : List Attr} (hsub : ∀ a ∈ A₁, a ∈ A₂) :
    ∀ p : AccessPolicy Attr, p.eval A₁ = true → p.eval A₂ = true
  | .attr a, h => by
    simp only [eval_attr, List.contains_eq_mem, decide_eq_true_eq] at h ⊢
    exact hsub a h
  | .and p₁ p₂, h => by
    simp only [eval_and, Bool.and_eq_true] at h ⊢
    exact ⟨eval_mono hsub p₁ h.1, eval_mono hsub p₂ h.2⟩
  | .or p₁ p₂, h => by
    simp only [eval_or, Bool.or_eq_true] at h ⊢
    exact h.imp (eval_mono hsub p₁) (eval_mono hsub p₂)
  | .top, _ => rfl
  | .bot, h => by simp at h

end AccessPolicy

private theorem abe_toFE_correct_iff {MPK MSK KeyTag CtTag SK M C : Type}
    (setup : ProbComp (MPK × MSK)) (keyGen : MSK → KeyTag → ProbComp SK)
    (encrypt : MPK → CtTag → M → ProbComp C) (decrypt : SK → C → Option M)
    (pred : KeyTag → CtTag → Bool) (tagOf : C → CtTag) :
    ({ setup,
       keyGen := fun msk f => match f with | none => pure none | some k => some <$> keyGen msk k,
       encrypt := fun mpk msg => encrypt mpk msg.1 msg.2,
       decrypt := fun sk c => match sk with
         | none => some (Sum.inr (tagOf c))
         | some k => (decrypt k c).map Sum.inl } :
       FE MPK MSK (Option KeyTag) (Option SK) (CtTag × M) C (M ⊕ CtTag)).Correct
      { eval := fun f msg => match f with
          | none => some (Sum.inr msg.1)
          | some k => if pred k msg.1 then some (Sum.inl msg.2) else none,
        null := none } ↔
      (∀ keys ∈ (ProbComp.eval setup).support, ∀ k t m, pred k t = true →
        ∀ sk ∈ (ProbComp.eval (keyGen keys.2 k)).support,
          ∀ c ∈ (ProbComp.eval (encrypt keys.1 t m)).support, decrypt sk c = some m) ∧
        ∀ keys ∈ (ProbComp.eval setup).support, ∀ t m,
          ∀ c ∈ (ProbComp.eval (encrypt keys.1 t m)).support, tagOf c = t := by
  refine ⟨fun h => ⟨fun keys hkeys k t m hsat sk hsk c hc => ?_,
    fun keys hkeys t m c hc => ?_⟩, ?_⟩
  · simpa using h keys hkeys (some k) (t, m) (Sum.inl m) (by simp [hsat])
      (some sk) (by simpa using hsk) c hc
  · simpa using h keys hkeys none (t, m) (Sum.inr t) rfl none (by simp) c hc
  · rintro ⟨hE, htag⟩ keys hkeys f ⟨t, m⟩ y hy sk hsk c hc
    cases f with
    | none =>
      simp only [Option.some.injEq] at hy
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsk
      subst hsk
      simp [← hy, htag keys hkeys t m c hc]
    | some k =>
      dsimp only at hy hsk
      split_ifs at hy with hsat
      simp only [Option.some.injEq] at hy
      simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hsk
      rcases hsk with ⟨k', hk', rfl⟩
      simp [← hy, hE keys hkeys k t m hsat k' hk' c hc]

private theorem abe_admissible_iff_fe_admissible {KeyTag CtTag M : Type}
    [DecidableEq M] [DecidableEq CtTag]
    (pred : KeyTag → CtTag → Bool) (queried : List KeyTag) (tag : CtTag)
    {m₀ m₁ : M} (hne : m₀ ≠ m₁) :
    ({ eval := fun f msg => match f with
         | none => some (Sum.inr msg.1)
         | some k => if pred k msg.1 then some (Sum.inl msg.2) else none,
       null := none } : FE.Functionality (Option KeyTag) (CtTag × M) (M ⊕ CtTag)).admissible
      (queried.map some) ⟨(tag, m₀), (tag, m₁)⟩ = queried.all fun k => !pred k tag := by
  simp only [FE.Functionality.admissible, List.all_cons, decide_true, Bool.true_and, List.all_map]
  induction queried with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.all_cons, Function.comp_apply, ih]
    by_cases h : pred k tag = true <;> simp [h, hne]

/-! ### Key-Policy Attribute-Based Encryption (`KP-ABE`) -/

/-- A Key-Policy Attribute-Based Encryption (`KP-ABE`) scheme: secret keys are associated with
access policies `Policy` and ciphertexts are associated with attribute sets `AttrSet`. -/
structure KPABE (MPK MSK Policy AttrSet SK M C : Type) where
  /-- Setup algorithm: sample a master public/secret key pair. -/
  setup : ProbComp (MPK × MSK)
  /-- Key generation algorithm: derive a secret key for access policy `P`. -/
  keyGen : MSK → Policy → ProbComp SK
  /-- Encryption algorithm: encrypt message `m` under attribute set `A`. -/
  encrypt : MPK → AttrSet → M → ProbComp C
  /-- Deterministic decryption algorithm, returning `none` on rejection. -/
  decrypt : SK → C → Option M

namespace KPABE

variable {MPK MSK Policy AttrSet SK M C σ : Type}

/-- Zero-error decryption correctness of a KP-ABE scheme with respect to `satisfies`: whenever
`satisfies P A = true`, decrypting an honest encryption of `m` under `A` with an honest key for `P`
returns `some m`. -/
@[expose] def Correct (E : KPABE MPK MSK Policy AttrSet SK M C)
    (satisfies : Policy → AttrSet → Bool) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.setup).support, ∀ P A m, satisfies P A = true →
    ∀ sk ∈ (ProbComp.eval (E.keyGen keys.2 P)).support,
      ∀ c ∈ (ProbComp.eval (E.encrypt keys.1 A m)).support,
        E.decrypt sk c = some m

/-- The `Cslib.Crypto.FE.Functionality` corresponding to KP-ABE with access predicate `satisfies`:
`none` is the null identifier leaking the ciphertext's attribute set `Sum.inr A`, and `some P`
reveals `Sum.inl m` iff `satisfies P A = true`. -/
@[expose] def toFunctionality (satisfies : Policy → AttrSet → Bool) :
    FE.Functionality (Option Policy) (AttrSet × M) (M ⊕ AttrSet) where
  eval f msg := match f with
    | none => some (Sum.inr msg.1)
    | some P => if satisfies P msg.1 then some (Sum.inl msg.2) else none
  null := none

/-- Embed a `KPABE` scheme into `Cslib.Crypto.FE` given a public attribute extractor `attrOf`. -/
@[expose] def toFE (E : KPABE MPK MSK Policy AttrSet SK M C) (attrOf : C → AttrSet) :
    FE MPK MSK (Option Policy) (Option SK) (AttrSet × M) C (M ⊕ AttrSet) where
  setup := E.setup
  keyGen msk f := match f with
    | none => pure none
    | some P => some <$> E.keyGen msk P
  encrypt mpk msg := E.encrypt mpk msg.1 msg.2
  decrypt sk c := match sk with
    | none => some (Sum.inr (attrOf c))
    | some k => (E.decrypt k c).map Sum.inl

/-- `E.toFE attrOf` is FE-correct for `KPABE.toFunctionality satisfies` if and only if `E` is
KP-ABE-correct and `attrOf` recovers the encryption attribute set on every honest ciphertext. -/
theorem toFE_correct_iff (E : KPABE MPK MSK Policy AttrSet SK M C)
    (satisfies : Policy → AttrSet → Bool) (attrOf : C → AttrSet) :
    (E.toFE attrOf).Correct (toFunctionality satisfies) ↔
      E.Correct satisfies ∧
        ∀ keys ∈ (ProbComp.eval E.setup).support, ∀ A m,
          ∀ c ∈ (ProbComp.eval (E.encrypt keys.1 A m)).support, attrOf c = A :=
  abe_toFE_correct_iff E.setup E.keyGen E.encrypt E.decrypt satisfies attrOf

/-- Challenge output of a KP-ABE adversary: a target attribute set `attrs` and a pair of challenge
messages `(msg₀, msg₁)`. -/
structure Challenge (AttrSet M : Type) where
  /-- Target attribute set under which the challenge ciphertext is encrypted. -/
  attrs : AttrSet
  /-- Challenge message pair. -/
  pair : MessagePair M

/-- Adaptive multi-key KP-ABE adversary querying the policy key-generation oracle before and after
receiving the challenge ciphertext. -/
structure Adversary (MPK Policy AttrSet SK M C σ : Type) where
  /-- Stage 1: given `mpk`, adaptively query keys for policies and output a challenge and state. -/
  choose : MPK → ProbOracleComp (fun _ : Policy => SK) (Challenge AttrSet M × σ)
  /-- Stage 2: given saved state and challenge ciphertext, query further policies and guess. -/
  guess : σ → C → ProbOracleComp (fun _ : Policy => SK) Bool

/-- Collusion-resistant KP-ABE admissibility: every individually queried policy `P` fails
`satisfies P attrs`. -/
@[expose] def admissible (satisfies : Policy → AttrSet → Bool) (queried : List Policy)
    (attrs : AttrSet) : Bool :=
  queried.all fun P => !satisfies P attrs

/-- Collusion-resistant KP-ABE admissibility matches `FE.Functionality.admissible` on distinct
challenge messages sharing attribute set `attrs`. -/
theorem admissible_iff_fe_admissible [DecidableEq M] [DecidableEq AttrSet]
    (satisfies : Policy → AttrSet → Bool) (queried : List Policy) (attrs : AttrSet)
    {m₀ m₁ : M} (hne : m₀ ≠ m₁) :
    (toFunctionality satisfies).admissible (queried.map some) ⟨(attrs, m₀), (attrs, m₁)⟩ =
      admissible satisfies queried attrs :=
  abe_admissible_iff_fe_admissible satisfies queried attrs hne

/-- Experiment `b` of collusion-resistant adaptive IND-CPA security for KP-ABE: runs both oracle
stages against the logged key-generation oracle flanking challenge encryption of `ch.pair.select b`
under `ch.attrs`, gating the output on `KPABE.admissible`. -/
@[expose] def indCpaExperiment (satisfies : Policy → AttrSet → Bool)
    (E : KPABE MPK MSK Policy AttrSet SK M C)
    (A : Adversary MPK Policy AttrSet SK M C σ) (b : Bool) : Experiment := do
  let (mpk, msk) ← E.setup
  let ((ch, state), log₁) ← (A.choose mpk).runLog (E.keyGen msk)
  let ct ← E.encrypt mpk ch.attrs (ch.pair.select b)
  let (guess, log₂) ← (A.guess state ct).runLog (E.keyGen msk)
  return guess && admissible satisfies ((log₁ ++ log₂).map Prod.fst) ch.attrs

end KPABE

/-! ### Ciphertext-Policy Attribute-Based Encryption (`CP-ABE`) -/

/-- A Ciphertext-Policy Attribute-Based Encryption (`CP-ABE`) scheme: secret keys are associated
with user attribute sets `AttrSet` and ciphertexts are associated with access policies `Policy`. -/
structure CPABE (MPK MSK Policy AttrSet SK M C : Type) where
  /-- Setup algorithm: sample a master public/secret key pair. -/
  setup : ProbComp (MPK × MSK)
  /-- Key generation algorithm: derive a secret key for attribute set `A`. -/
  keyGen : MSK → AttrSet → ProbComp SK
  /-- Encryption algorithm: encrypt message `m` under access policy `P`. -/
  encrypt : MPK → Policy → M → ProbComp C
  /-- Deterministic decryption algorithm, returning `none` on rejection. -/
  decrypt : SK → C → Option M

namespace CPABE

variable {MPK MSK Policy AttrSet SK M C σ : Type}

/-- Zero-error decryption correctness of a CP-ABE scheme with respect to `satisfies`: whenever
`satisfies P A = true`, decrypting an honest encryption of `m` under policy `P` with an honest key
for attribute set `A` returns `some m`. -/
@[expose] def Correct (E : CPABE MPK MSK Policy AttrSet SK M C)
    (satisfies : Policy → AttrSet → Bool) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.setup).support, ∀ P A m, satisfies P A = true →
    ∀ sk ∈ (ProbComp.eval (E.keyGen keys.2 A)).support,
      ∀ c ∈ (ProbComp.eval (E.encrypt keys.1 P m)).support,
        E.decrypt sk c = some m

/-- The `Cslib.Crypto.FE.Functionality` corresponding to CP-ABE with access predicate `satisfies`:
`none` is the null identifier leaking the ciphertext's policy `Sum.inr P`, and `some A` reveals
`Sum.inl m` iff `satisfies P A = true`. -/
@[expose] def toFunctionality (satisfies : Policy → AttrSet → Bool) :
    FE.Functionality (Option AttrSet) (Policy × M) (M ⊕ Policy) where
  eval f msg := match f with
    | none => some (Sum.inr msg.1)
    | some A => if satisfies msg.1 A then some (Sum.inl msg.2) else none
  null := none

/-- Embed a `CPABE` scheme into `Cslib.Crypto.FE` given a public policy extractor `policyOf`. -/
@[expose] def toFE (E : CPABE MPK MSK Policy AttrSet SK M C) (policyOf : C → Policy) :
    FE MPK MSK (Option AttrSet) (Option SK) (Policy × M) C (M ⊕ Policy) where
  setup := E.setup
  keyGen msk f := match f with
    | none => pure none
    | some A => some <$> E.keyGen msk A
  encrypt mpk msg := E.encrypt mpk msg.1 msg.2
  decrypt sk c := match sk with
    | none => some (Sum.inr (policyOf c))
    | some k => (E.decrypt k c).map Sum.inl

/-- `E.toFE policyOf` is FE-correct for `CPABE.toFunctionality satisfies` if and only if `E` is
CP-ABE-correct and `policyOf` recovers the encryption policy on every honest ciphertext. -/
theorem toFE_correct_iff (E : CPABE MPK MSK Policy AttrSet SK M C)
    (satisfies : Policy → AttrSet → Bool) (policyOf : C → Policy) :
    (E.toFE policyOf).Correct (toFunctionality satisfies) ↔
      E.Correct satisfies ∧
        ∀ keys ∈ (ProbComp.eval E.setup).support, ∀ P m,
          ∀ c ∈ (ProbComp.eval (E.encrypt keys.1 P m)).support, policyOf c = P :=
  (abe_toFE_correct_iff E.setup E.keyGen E.encrypt E.decrypt (fun A P => satisfies P A)
      policyOf).trans
    ⟨fun ⟨hE, hp⟩ => ⟨fun keys hk P A => hE keys hk A P, hp⟩,
      fun ⟨hE, hp⟩ => ⟨fun keys hk A P => hE keys hk P A, hp⟩⟩

/-- Challenge output of a CP-ABE adversary: a target access policy `policy` and a pair of challenge
messages `(msg₀, msg₁)`. -/
structure Challenge (Policy M : Type) where
  /-- Target access policy under which the challenge ciphertext is encrypted. -/
  policy : Policy
  /-- Challenge message pair. -/
  pair : MessagePair M

/-- Adaptive multi-key CP-ABE adversary querying the attribute-set key-generation oracle before and
after receiving the challenge ciphertext. -/
structure Adversary (MPK Policy AttrSet SK M C σ : Type) where
  /-- Stage 1: given `mpk`, adaptively query keys for attribute sets and output a challenge and
  state. -/
  choose : MPK → ProbOracleComp (fun _ : AttrSet => SK) (Challenge Policy M × σ)
  /-- Stage 2: given saved state and challenge ciphertext, query further attribute sets and
  guess. -/
  guess : σ → C → ProbOracleComp (fun _ : AttrSet => SK) Bool

/-- Collusion-resistant CP-ABE admissibility: every individually queried attribute set `A` fails
`satisfies policy A`, even if the union of multiple queried attribute sets satisfies `policy`. -/
@[expose] def admissible (satisfies : Policy → AttrSet → Bool) (queried : List AttrSet)
    (policy : Policy) : Bool :=
  queried.all fun A => !satisfies policy A

/-- Collusion-resistant CP-ABE admissibility matches `FE.Functionality.admissible` on distinct
challenge messages sharing policy `policy`. -/
theorem admissible_iff_fe_admissible [DecidableEq M] [DecidableEq Policy]
    (satisfies : Policy → AttrSet → Bool) (queried : List AttrSet) (policy : Policy)
    {m₀ m₁ : M} (hne : m₀ ≠ m₁) :
    (toFunctionality satisfies).admissible (queried.map some) ⟨(policy, m₀), (policy, m₁)⟩ =
      admissible satisfies queried policy :=
  abe_admissible_iff_fe_admissible (fun A P => satisfies P A) queried policy hne

/-- Experiment `b` of collusion-resistant adaptive IND-CPA security for CP-ABE: runs both oracle
stages against the logged key-generation oracle flanking challenge encryption of `ch.pair.select b`
under `ch.policy`, gating the output on `CPABE.admissible`. -/
@[expose] def indCpaExperiment (satisfies : Policy → AttrSet → Bool)
    (E : CPABE MPK MSK Policy AttrSet SK M C)
    (A : Adversary MPK Policy AttrSet SK M C σ) (b : Bool) : Experiment := do
  let (mpk, msk) ← E.setup
  let ((ch, state), log₁) ← (A.choose mpk).runLog (E.keyGen msk)
  let ct ← E.encrypt mpk ch.policy (ch.pair.select b)
  let (guess, log₂) ← (A.guess state ct).runLog (E.keyGen msk)
  return guess && admissible satisfies ((log₁ ++ log₂).map Prod.fst) ch.policy

end CPABE

/-! ### Asymptotic word-level KP-ABE and CP-ABE IND-CPA security -/

/-- A security-parameter-indexed family of word-level KP-ABE schemes. -/
abbrev WordKPABE (Msg : Type) : Type :=
  ℕ → KPABE (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) Msg (List Bool)

/-- A security-parameter-indexed family of word-level CP-ABE schemes. -/
abbrev WordCPABE (Msg : Type) : Type :=
  ℕ → CPABE (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) Msg (List Bool)

/-- Word-level challenge output pairing a target word (attribute set for KP-ABE, policy for CP-ABE)
with a message pair. -/
structure WordABEChallenge (Msg : Type) where
  /-- Target word (`attrs` in KP-ABE or `policy` in CP-ABE). -/
  target : List Bool
  /-- Challenge message pair. -/
  pair : MessagePair Msg

/-- Bit-string encoding of `WordABEChallenge Msg`. -/
enc_structure encWordABEChallenge (Msg : Type) (encMsg : Msg ↪ List Bool) :
    WordABEChallenge Msg where
  target : encBits,
  pair : (encMessagePair encMsg)

/-- Uniform strict oracle-PPT adaptive adversary for word-level KP-ABE or CP-ABE. -/
structure WordABEAdversaryOf (Msg : Type) where
  /-- Saved state type passed from `choose` to `guess`. -/
  State : Type
  /-- Injective bit-string encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Stage 1: given `(n, mpk)`, query key-generation oracle and output challenge and state. -/
  choose : ℕ → List Bool → FunctionOracleComp Unit (WordABEChallenge Msg × State)
  /-- Stage 2: given `(n, state, ct)`, query key-generation oracle and output a guess bit. -/
  guess : ℕ → State → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict oracle-PPT admissibility of a `WordABEAdversaryOf`. -/
structure WordABEAdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (A : WordABEAdversaryOf Msg) : Prop where
  /-- Stage 1 is uniform strict oracle PPT on `(n, mpk)`. -/
  choose : IsOraclePPT (Operation := Unit)
    (encProd (encWordABEChallenge Msg encMsg) A.encState) A.choose
  /-- Stage 2 is uniform strict oracle PPT on `(n, state, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) (encFEGuessInput A.State A.encState) encBool
    (fun x => A.guess x.secParam x.state x.ct)

/-- Experiment `bit` of asymptotic collusion-resistant KP-ABE IND-CPA security. -/
@[expose] noncomputable def kpAbeExperiment {Msg : Type}
    (satisfies : ℕ → List Bool → List Bool → Bool)
    (valid : ℕ → List Bool → List Bool → Msg → Msg → Bool)
    (E : WordKPABE Msg) (A : WordABEAdversaryOf Msg) (bit : Bool) (n : ℕ) : Experiment := do
  let (mpk, msk) ← (E n).setup
  let ((ch, state), log₁) ←
    ((A.choose n mpk).runState (loggingWordOracle ((E n).keyGen msk))).run []
  if valid n mpk ch.target ch.pair.msg₀ ch.pair.msg₁ then
    let ct ← (E n).encrypt mpk ch.target (ch.pair.select bit)
    let (guess, log₂) ←
      ((A.guess n state ct).runState (loggingWordOracle ((E n).keyGen msk))).run log₁
    return guess && KPABE.admissible (satisfies n) log₂ ch.target
  else
    return false

/-- Asymptotic collusion-resistant IND-CPA security for a word-level KP-ABE family. -/
@[expose] def KPABEINDCPA {Msg : Type}
    (satisfies : ℕ → List Bool → List Bool → Bool)
    (valid : ℕ → List Bool → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (E : WordKPABE Msg) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (kpAbeExperiment satisfies valid E A false n))
    (fun A n => ProbComp.eval (kpAbeExperiment satisfies valid E A true n))
    (WordABEAdversaryOf.IsPPT encMsg)

/-- Experiment `bit` of asymptotic collusion-resistant CP-ABE IND-CPA security. -/
@[expose] noncomputable def cpAbeExperiment {Msg : Type}
    (satisfies : ℕ → List Bool → List Bool → Bool)
    (valid : ℕ → List Bool → List Bool → Msg → Msg → Bool)
    (E : WordCPABE Msg) (A : WordABEAdversaryOf Msg) (bit : Bool) (n : ℕ) : Experiment := do
  let (mpk, msk) ← (E n).setup
  let ((ch, state), log₁) ←
    ((A.choose n mpk).runState (loggingWordOracle ((E n).keyGen msk))).run []
  if valid n mpk ch.target ch.pair.msg₀ ch.pair.msg₁ then
    let ct ← (E n).encrypt mpk ch.target (ch.pair.select bit)
    let (guess, log₂) ←
      ((A.guess n state ct).runState (loggingWordOracle ((E n).keyGen msk))).run log₁
    return guess && CPABE.admissible (satisfies n) log₂ ch.target
  else
    return false

/-- Asymptotic collusion-resistant IND-CPA security for a word-level CP-ABE family. -/
@[expose] def CPABEINDCPA {Msg : Type}
    (satisfies : ℕ → List Bool → List Bool → Bool)
    (valid : ℕ → List Bool → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (E : WordCPABE Msg) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (cpAbeExperiment satisfies valid E A false n))
    (fun A n => ProbComp.eval (cpAbeExperiment satisfies valid E A true n))
    (WordABEAdversaryOf.IsPPT encMsg)

/-! ### Checked 2-key collusion attack against naive secret-splitting CP-ABE -/

section CollusionAttack

/-- Master public key for the naive 2-attribute ElGamal secret-splitting CP-ABE scheme: one
public group element per attribute `false` (`a₀`) and `true` (`a₁`). -/
structure NaiveCPABEMpk (G : Type) where
  /-- Public key for attribute `false` (`a₀`). -/
  pkFalse : G
  /-- Public key for attribute `true` (`a₁`). -/
  pkTrue : G

/-- Master secret key for `naiveSplitCPABE`: independent secret exponents for `a₀` and `a₁`. -/
structure NaiveCPABEMsk (q : ℕ) where
  /-- Secret exponent for attribute `false` (`a₀`). -/
  skFalse : ZMod q
  /-- Secret exponent for attribute `true` (`a₁`). -/
  skTrue : ZMod q

/-- User secret key for `naiveSplitCPABE`: an unrandomized association list mapping each held
attribute to its raw master exponent (no per-user randomizer binds attributes together!). -/
structure NaiveCPABESk (q : ℕ) where
  /-- Unrandomized `(attribute, masterExponent)` key entries. -/
  entries : List (Bool × ZMod q)

/-- Recursive ciphertext tree for `naiveSplitCPABE` mirroring the policy structure. -/
inductive NaiveCPABECt (G : Type) where
  /-- Leaf ciphertext: `none` for `.top` (unmasked), `some a` for ElGamal under `pk_a`. -/
  | leaf (attr? : Option Bool) (ephemeral : G) (body : G)
  /-- Conjunction ciphertext splitting `m = m₁ + m₂` across left and right sub-policies. -/
  | and (left right : NaiveCPABECt G)
  /-- Disjunction ciphertext encrypting `m` independently under both sub-policies. -/
  | or (left right : NaiveCPABECt G)
  /-- Unsatisfiable `.bot` leaf. -/
  | bot

variable {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)

/-- Recursive public-key encryption for `naiveSplitCPABE` using additive secret splitting across
`and` nodes and ElGamal encryption at attribute leaves. -/
@[expose] noncomputable def naiveSplitEncrypt (mpk : NaiveCPABEMpk G) :
    AccessPolicy Bool → G → ProbComp (NaiveCPABECt G)
  | .top, m => pure (.leaf none 0 m)
  | .bot, _ => pure .bot
  | .attr a, m => do
    let r ← $ᵗ ZMod q
    let pk := if a then mpk.pkTrue else mpk.pkFalse
    return .leaf (some a) (r • g) (r • pk + m)
  | .and p₁ p₂, m => do
    let α ← $ᵗ ZMod q
    let m₁ := α • g
    let c₁ ← naiveSplitEncrypt mpk p₁ m₁
    let c₂ ← naiveSplitEncrypt mpk p₂ (m - m₁)
    return .and c₁ c₂
  | .or p₁ p₂, m => do
    let c₁ ← naiveSplitEncrypt mpk p₁ m
    let c₂ ← naiveSplitEncrypt mpk p₂ m
    return .or c₁ c₂

/-- Deterministic decryption for `naiveSplitCPABE`: recovers each satisfied leaf via ElGamal
decryption using the matching entry in `sk.entries` and recombines additive shares at `and`. -/
@[expose] def naiveSplitDecrypt (sk : NaiveCPABESk q) : NaiveCPABECt G → Option G
  | .leaf none _ body => some body
  | .bot => none
  | .leaf (some a) eph body =>
    (sk.entries.find? fun p => p.1 == a).map fun p => body - p.2 • eph
  | .and c₁ c₂ =>
    match naiveSplitDecrypt sk c₁, naiveSplitDecrypt sk c₂ with
    | some m₁, some m₂ => some (m₁ + m₂)
    | _, _ => none
  | .or c₁ c₂ =>
    match naiveSplitDecrypt sk c₁ with
    | some m => some m
    | none => naiveSplitDecrypt sk c₂

/-- **Concrete naive non-collusion-resistant public-key CP-ABE scheme**: honest encryption uses
only `mpk` and additive secret splitting across `and` clauses, while `keyGen` hands out
unrandomized per-attribute master exponents. It is single-key correct (`naiveSplitCPABE_correct`)
yet completely broken by an admissible 2-key collusion attack
(`naiveSplitCPABE_collusionAttack_advantage`). -/
@[expose] noncomputable def naiveSplitCPABE :
    CPABE (NaiveCPABEMpk G) (NaiveCPABEMsk q) (AccessPolicy Bool) (List Bool)
      (NaiveCPABESk q) G (NaiveCPABECt G) where
  setup := do
    let s₀ ← $ᵗ ZMod q
    let s₁ ← $ᵗ ZMod q
    return (⟨s₀ • g, s₁ • g⟩, ⟨s₀, s₁⟩)
  keyGen msk attrs :=
    pure ⟨attrs.map fun a => (a, if a then msk.skTrue else msk.skFalse)⟩
  encrypt mpk P m := naiveSplitEncrypt q g mpk P m
  decrypt sk ct := naiveSplitDecrypt q sk ct

private theorem naiveSplitDecrypt_sound (msk : NaiveCPABEMsk q) (sk : NaiveCPABESk q)
    (hcons : ∀ p ∈ sk.entries, p.2 = if p.1 then msk.skTrue else msk.skFalse) :
    ∀ (P : AccessPolicy Bool) (m : G) (c : NaiveCPABECt G),
      c ∈ (ProbComp.eval (naiveSplitEncrypt q g ⟨msk.skFalse • g, msk.skTrue • g⟩ P m)).support →
      ∀ v, naiveSplitDecrypt q sk c = some v → v = m
  | .top, m, c, hc, v, hv => by
    supp_cases hc [naiveSplitEncrypt] with rfl
    exact Option.some.inj hv.symm
  | .bot, _, c, hc, _, hv => by
    supp_cases hc [naiveSplitEncrypt] with rfl
    simp [naiveSplitDecrypt] at hv
  | .attr a, m, c, hc, v, hv => by
    supp_cases hc [naiveSplitEncrypt] with ⟨r, rfl⟩
    simp only [naiveSplitDecrypt, Option.map_eq_some_iff] at hv
    rcases hv with ⟨q', hq', rfl⟩
    have hq'_mem : q' ∈ sk.entries := List.mem_of_find?_eq_some hq'
    have hq'_fst : q'.1 = a := by simpa using List.find?_some hq'
    have hq'_snd : q'.2 = if a then msk.skTrue else msk.skFalse := hq'_fst ▸ hcons q' hq'_mem
    rw [hq'_snd]
    cases a <;>
      simp only [↓reduceIte, Bool.false_eq_true, smul_smul, mul_comm r, add_sub_cancel_left]
  | .and p₁ p₂, m, c, hc, v, hv => by
    supp_cases hc [naiveSplitEncrypt] with ⟨α, c₁, hc₁, c₂, hc₂, rfl⟩
    simp only [naiveSplitDecrypt] at hv
    cases h₁ : naiveSplitDecrypt q sk c₁ with
    | none => simp [h₁] at hv
    | some m₁ =>
      cases h₂ : naiveSplitDecrypt q sk c₂ with
      | none => simp [h₁, h₂] at hv
      | some m₂ =>
        simp only [h₁, h₂, Option.some.injEq] at hv
        have hm₁ := naiveSplitDecrypt_sound msk sk hcons p₁ (α • g) c₁ hc₁ m₁ h₁
        have hm₂ := naiveSplitDecrypt_sound msk sk hcons p₂ (m - α • g) c₂ hc₂ m₂ h₂
        rw [← hv, hm₁, hm₂, add_sub_cancel]
  | .or p₁ p₂, m, c, hc, v, hv => by
    supp_cases hc [naiveSplitEncrypt] with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    simp only [naiveSplitDecrypt] at hv
    cases h₁ : naiveSplitDecrypt q sk c₁ with
    | some m₁ =>
      simp only [h₁, Option.some.injEq] at hv
      exact hv ▸ naiveSplitDecrypt_sound msk sk hcons p₁ m c₁ hc₁ m₁ h₁
    | none =>
      simp only [h₁] at hv
      exact naiveSplitDecrypt_sound msk sk hcons p₂ m c₂ hc₂ v hv

private theorem naiveSplitDecrypt_of_entries (msk : NaiveCPABEMsk q) (attrs : List Bool)
    (sk : NaiveCPABESk q)
    (hcons : ∀ p ∈ sk.entries, p.2 = if p.1 then msk.skTrue else msk.skFalse)
    (hcov : ∀ a ∈ attrs, ∃ p ∈ sk.entries, p.1 = a) :
    ∀ (P : AccessPolicy Bool) (m : G), P.eval attrs = true →
      ∀ c ∈ (ProbComp.eval (naiveSplitEncrypt q g ⟨msk.skFalse • g, msk.skTrue • g⟩ P m)).support,
        naiveSplitDecrypt q sk c = some m
  | .top, m, _, c, hc => by
    supp_cases hc [naiveSplitEncrypt] with rfl
    rfl
  | .bot, _, hsat, _, _ => by simp at hsat
  | .attr a, m, hsat, c, hc => by
    simp only [AccessPolicy.eval_attr, List.contains_eq_mem, decide_eq_true_eq] at hsat
    supp_cases hc [naiveSplitEncrypt] with ⟨r, rfl⟩
    obtain ⟨p, hp_mem, hp_fst⟩ := hcov a hsat
    have hsome : ∃ q', sk.entries.find? (fun p => p.1 == a) = some q' := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨p, hp_mem, beq_iff_eq.mpr hp_fst⟩
    rcases hsome with ⟨q', hq'⟩
    have hq'_mem : q' ∈ sk.entries := List.mem_of_find?_eq_some hq'
    have hq'_fst : q'.1 = a := by simpa using List.find?_some hq'
    have hq'_snd : q'.2 = if a then msk.skTrue else msk.skFalse := hq'_fst ▸ hcons q' hq'_mem
    simp only [naiveSplitDecrypt, hq', Option.map_some, hq'_snd]
    cases a <;>
      simp only [↓reduceIte, Bool.false_eq_true, smul_smul, mul_comm r, add_sub_cancel_left]
  | .and p₁ p₂, m, hsat, c, hc => by
    simp only [AccessPolicy.eval_and, Bool.and_eq_true] at hsat
    supp_cases hc [naiveSplitEncrypt] with ⟨α, c₁, hc₁, c₂, hc₂, rfl⟩
    rw [naiveSplitDecrypt,
      naiveSplitDecrypt_of_entries msk attrs sk hcons hcov p₁ (α • g) hsat.1 c₁ hc₁,
      naiveSplitDecrypt_of_entries msk attrs sk hcons hcov p₂ (m - α • g) hsat.2 c₂ hc₂]
    simp [add_sub_cancel]
  | .or p₁ p₂, m, hsat, c, hc => by
    simp only [AccessPolicy.eval_or, Bool.or_eq_true] at hsat
    supp_cases hc [naiveSplitEncrypt] with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    rw [naiveSplitDecrypt]
    rcases hsat with h₁ | h₂
    · rw [naiveSplitDecrypt_of_entries msk attrs sk hcons hcov p₁ m h₁ c₁ hc₁]
    · cases hdec₁ : naiveSplitDecrypt q sk c₁ with
      | some m' =>
        exact congrArg some (naiveSplitDecrypt_sound q g msk sk hcons p₁ m c₁ hc₁ m' hdec₁)
      | none => exact naiveSplitDecrypt_of_entries msk attrs sk hcons hcov p₂ m h₂ c₂ hc₂

/-- **Honest single-key correctness of `naiveSplitCPABE`**: for every policy `P`, attribute set `A`,
and message `m`, if `P.eval A = true`, honest decryption with a single key for `A` recovers
`some m` with zero error. -/
theorem naiveSplitCPABE_correct :
    (naiveSplitCPABE (G := G) q g).Correct AccessPolicy.eval := by
  intro keys hkeys P attrs m hsat sk hsk c hc
  supp_cases hkeys [naiveSplitCPABE] with ⟨s₀, s₁, rfl⟩
  supp_cases hsk [naiveSplitCPABE] with rfl
  refine naiveSplitDecrypt_of_entries q g ⟨s₀, s₁⟩ attrs _ ?_ ?_ P m hsat c hc
  · intro p hp
    rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
    rfl
  · intro a ha
    exact ⟨(a, if a then s₁ else s₀), List.mem_map_of_mem ha, rfl⟩

/-- Conjunction policy `a₀ ∧ a₁` requiring both attributes `false` and `true`. -/
@[expose] def conjPolicy : AccessPolicy Bool :=
  .and (.attr false) (.attr true)

/-- **Admissibility of the 2-key collusion query**: querying `[false]` and `[true]` separately on
challenge policy `conjPolicy = a₀ ∧ a₁` is 100% admissible under `CPABE.admissible` because
neither single key satisfies `a₀ ∧ a₁`. -/
theorem naiveSplitCPABE_collusionAdversary_admissible :
    CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy = true := by
  decide

/-- The 2-key collusion adversary attacking `naiveSplitCPABE`: queries `[false]` and `[true]`
separately (both fail `conjPolicy`), challenges on `(0, g)` under `conjPolicy`, then combines
`sk₀.entries ++ sk₁.entries` to decrypt the challenge ciphertext. -/
@[expose] def naiveSplitCPABECollusionAdversary [DecidableEq G] :
    CPABE.Adversary (NaiveCPABEMpk G) (AccessPolicy Bool) (List Bool)
      (NaiveCPABESk q) G (NaiveCPABECt G) (NaiveCPABESk q × NaiveCPABESk q) where
  choose _ := do
    let sk₀ ← ProbOracleComp.query ([false] : List Bool)
    let sk₁ ← ProbOracleComp.query ([true] : List Bool)
    return (⟨conjPolicy, ⟨0, g⟩⟩, (sk₀, sk₁))
  guess state ct :=
    let combined : NaiveCPABESk q := ⟨state.1.entries ++ state.2.entries⟩
    pure (decide (naiveSplitDecrypt q combined ct = some g))

/-- **Checked 2-key collusion attack (`Experiment.advantage = 1`)**: `naiveSplitCPABE` is
single-key correct (`naiveSplitCPABE_correct`) and `naiveSplitCPABECollusionAdversary` makes only
individually admissible queries (`naiveSplitCPABE_collusionAdversary_admissible`), yet combining
the two keys recovers the challenge bit with exact advantage `1` whenever `g ≠ 0`. -/
theorem naiveSplitCPABE_collusionAttack_advantage [DecidableEq G] (hg : g ≠ 0) :
    Experiment.advantage
      ((naiveSplitCPABE (G := G) q g).indCpaExperiment AccessPolicy.eval
        (naiveSplitCPABECollusionAdversary q g) false)
      ((naiveSplitCPABE (G := G) q g).indCpaExperiment AccessPolicy.eval
        (naiveSplitCPABECollusionAdversary q g) true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval ((naiveSplitCPABE (G := G) q g).indCpaExperiment AccessPolicy.eval
        (naiveSplitCPABECollusionAdversary q g) b) = PMF.pure b := by
    intro b
    simp only [CPABE.indCpaExperiment, naiveSplitCPABE, naiveSplitCPABECollusionAdversary,
      ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    dsimp only [StateT.run]
    simp only [map_pure, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      List.nil_append, List.append_nil, List.cons_append, List.map_cons, List.map_nil]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
      fun s₀ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
      fun s₁ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
      fun c hc => ?_).trans (PMF.bind_const _ _)
    let combined : NaiveCPABESk q := ⟨[(false, s₀), (true, s₁)]⟩
    have hdec : naiveSplitDecrypt q combined c = some ((⟨0, g⟩ : MessagePair G).select b) := by
      refine naiveSplitDecrypt_of_entries q g ⟨s₀, s₁⟩ [false, true] combined ?_ ?_ conjPolicy _
        (by decide) c hc
      · intro p hp
        simp only [combined, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rfl
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨(false, s₀), by simp [combined], rfl⟩
        · exact ⟨(true, s₁), by simp [combined], rfl⟩
    have hadm : CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy = true :=
      naiveSplitCPABE_collusionAdversary_admissible
    change PMF.pure (decide (naiveSplitDecrypt q combined c = some g) &&
      CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy) = PMF.pure b
    rw [hdec, hadm, Bool.and_true]
    cases b <;> simp [hg.symm]
  simp only [Experiment.advantage, heval false, heval true, Game.advantage, Game.succProbability]
  simp

end CollusionAttack

/-! ### KP-ABE negative attack witness and ABE non-vacuity witnesses -/

/-- Cleartext KP-ABE scheme over Boolean messages: encrypts the message in the clear alongside the
attribute set, breaking IND-CPA with exact advantage `1`. -/
@[expose] def cleartextKPABE :
    KPABE Unit Unit (AccessPolicy Bool) (List Bool)
      (AccessPolicy Bool) Bool (List Bool × Bool) where
  setup := pure ((), ())
  keyGen _ P := pure P
  encrypt _ attrs m := pure (attrs, m)
  decrypt P ct := if P.eval ct.1 then some ct.2 else none

-- `cleartextKPABE` is correct for `AccessPolicy.eval`.
private example : cleartextKPABE.Correct AccessPolicy.eval := by
  intro keys _ P A m hsat sk hsk c hc
  supp_cases hsk [cleartextKPABE] with rfl
  supp_cases hc [cleartextKPABE] with rfl
  simp [cleartextKPABE, hsat]

/-- Admissible KP-ABE attacker querying policy `.attr true` and challenging on attribute set
`[false]` (which fails `.attr true`). -/
@[expose] def cleartextKPABEAdversary :
    KPABE.Adversary Unit (AccessPolicy Bool) (List Bool) (AccessPolicy Bool) Bool
      (List Bool × Bool) Unit where
  choose _ := do
    let _ ← ProbOracleComp.query (AccessPolicy.attr true)
    return (⟨[false], ⟨false, true⟩⟩, ())
  guess _ ct := pure ct.2

/-- **Negative attack witness for KP-ABE**: `cleartextKPABEAdversary` is admissible yet achieves
exact `Experiment.advantage = 1` against `cleartextKPABE`. -/
theorem cleartextKPABE_advantage_eq_one :
    Experiment.advantage
      (cleartextKPABE.indCpaExperiment AccessPolicy.eval cleartextKPABEAdversary false)
      (cleartextKPABE.indCpaExperiment AccessPolicy.eval cleartextKPABEAdversary true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval
        (cleartextKPABE.indCpaExperiment AccessPolicy.eval cleartextKPABEAdversary b) =
        PMF.pure b := by
    intro b
    simp only [KPABE.indCpaExperiment, cleartextKPABE, cleartextKPABEAdversary,
      ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    dsimp only [StateT.run]
    simp only [map_pure, pure_bind, ProbComp.eval_pure]
    cases b <;> rfl
  simp only [Experiment.advantage, heval false, heval true, Game.advantage, Game.succProbability]
  simp

/-- Trivial constant-ciphertext CP-ABE scheme (non-vacuity witness achieving exact advantage
`0 < 1` for every adversary). -/
@[expose] def constCPABE {Policy AttrSet M : Type} :
    CPABE Unit Unit Policy AttrSet Unit M Unit where
  setup := pure ((), ())
  keyGen _ _ := pure ()
  encrypt _ _ _ := pure ()
  decrypt _ _ := none

/-- Trivial constant-ciphertext KP-ABE scheme (non-vacuity witness achieving exact advantage
`0 < 1` for every adversary). -/
@[expose] def constKPABE {Policy AttrSet M : Type} :
    KPABE Unit Unit Policy AttrSet Unit M Unit where
  setup := pure ((), ())
  keyGen _ _ := pure ()
  encrypt _ _ _ := pure ()
  decrypt _ _ := none

/-- **Non-vacuity witness for CP-ABE**: `constCPABE` achieves exact `Experiment.advantage = 0`
against every adversary `A`. -/
theorem constCPABE_advantage_eq_zero {Policy AttrSet M σ : Type}
    (satisfies : Policy → AttrSet → Bool)
    (A : CPABE.Adversary Unit Policy AttrSet Unit M Unit σ) :
    Experiment.advantage (constCPABE.indCpaExperiment satisfies A false)
      (constCPABE.indCpaExperiment satisfies A true) = 0 := by
  simp [Experiment.advantage, CPABE.indCpaExperiment, constCPABE]

/-- **Non-vacuity witness for KP-ABE**: `constKPABE` achieves exact `Experiment.advantage = 0`
against every adversary `A`. -/
theorem constKPABE_advantage_eq_zero {Policy AttrSet M σ : Type}
    (satisfies : Policy → AttrSet → Bool)
    (A : KPABE.Adversary Unit Policy AttrSet Unit M Unit σ) :
    Experiment.advantage (constKPABE.indCpaExperiment satisfies A false)
      (constKPABE.indCpaExperiment satisfies A true) = 0 := by
  simp [Experiment.advantage, KPABE.indCpaExperiment, constKPABE]

/-- **Admissibility boundary witness**: for `conjPolicy = a₀ ∧ a₁`, querying `[false]` and `[true]`
separately is admissible (`true`), whereas querying `[false, true]` together is inadmissible
(`false`). -/
theorem cpabe_admissible_separation_witness :
    CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy = true ∧
      CPABE.admissible AccessPolicy.eval [[false, true]] conjPolicy = false := by
  decide

/-! ### Asymptotic `KPABEINDCPA` / `CPABEINDCPA` PPT, negative attack, and non-vacuity witnesses -/

/-- Broken word-level KP-ABE family outputting `[m]` in the clear. -/
@[expose] def cleartextWordKPABE : WordKPABE Bool := fun _ =>
  { setup := pure ([], []), keyGen := fun _ p => pure p, encrypt := fun _ _ m => pure [m],
    decrypt := fun _ ct => match ct with | [b] => some b | _ => none }

/-- Broken word-level CP-ABE family outputting `[m]` in the clear. -/
@[expose] def cleartextWordCPABE : WordCPABE Bool := fun _ =>
  { setup := pure ([], []), keyGen := fun _ a => pure a, encrypt := fun _ _ m => pure [m],
    decrypt := fun _ ct => match ct with | [b] => some b | _ => none }

/-- Trivial constant-ciphertext word-level KP-ABE family (positive non-vacuity witness). -/
@[expose] def constWordKPABE {Msg : Type} : WordKPABE Msg := fun _ =>
  { setup := pure ([], []), keyGen := fun _ _ => pure [], encrypt := fun _ _ _ => pure [],
    decrypt := fun _ _ => none }

/-- Trivial constant-ciphertext word-level CP-ABE family (positive non-vacuity witness). -/
@[expose] def constWordCPABE {Msg : Type} : WordCPABE Msg := fun _ =>
  { setup := pure ([], []), keyGen := fun _ _ => pure [], encrypt := fun _ _ _ => pure [],
    decrypt := fun _ _ => none }

/-- Input-reading, oracle-querying word-level ABE adversary: queries the key-generation oracle on
`[false]` (admissible for equality satisfaction on target `[true]`), challenges on `(false, true)`,
and reads the challenge ciphertext `ct`. -/
@[expose] def wordABECleartextAdversary : WordABEAdversaryOf Bool where
  State := Unit
  encState := encUnit
  choose _ _ := do
    let _ ← ProbOracleComp.query ((), [false])
    return (⟨[true], ⟨false, true⟩⟩, ())
  guess _ _ ct := pure (ct == [true])

/-- Uniform strict oracle-PPT certificate for `wordABECleartextAdversary` (witnesses non-vacuity of
`WordABEAdversaryOf.IsPPT` for an oracle-querying, ciphertext-reading adversary). -/
theorem isPPT_wordABECleartextAdversary : wordABECleartextAdversary.IsPPT encBool where
  choose := isOraclePPTOn_constQuery_ignore [false]
    (.const ((⟨[true], ⟨false, true⟩⟩ : WordABEChallenge Bool), ()))
  guess := by realize_ppt [wordABECleartextAdversary]

private theorem cleartextWordABE_advantage_eq_one (adm : List (List Bool) → List Bool → Bool)
    (hadm : adm [[false]] [true] = true) (n : ℕ) :
    let run (b : Bool) : Experiment := do
      let (mpk, _) ← (pure ([], []) : ProbComp (List Bool × List Bool))
      let ((ch, state), log₁) ←
        ((wordABECleartextAdversary.choose n mpk).runState
          (loggingWordOracle fun w => pure w)).run []
      let ct ← (pure [ch.pair.select b] : ProbComp (List Bool))
      let (guess, log₂) ←
        ((wordABECleartextAdversary.guess n state ct).runState
          (loggingWordOracle fun w => pure w)).run log₁
      return guess && adm log₂ ch.target
    Experiment.advantage (run false) (run true) = 1 := by
  intro run
  have heval : ∀ b : Bool, ProbComp.eval (run b) = PMF.pure b := fun b => by
    simp only [run, wordABECleartextAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    dsimp only [StateT.run]
    simp only [loggingWordOracle, pure_bind, hadm, Bool.and_true]
    cases b <;> rfl
  simp only [Experiment.advantage, heval false, heval true, Game.advantage, Game.succProbability]
  simp

/-- **Refutation witness for `KPABEINDCPA`**: `cleartextWordKPABE` fails `KPABEINDCPA`. -/
theorem not_kpabeINDCPA_cleartext :
    ¬ KPABEINDCPA (fun _ p a => p == a) (fun _ _ _ _ _ => true) encBool cleartextWordKPABE :=
  fun h => not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)
    ((h wordABECleartextAdversary isPPT_wordABECleartextAdversary).congr fun n =>
      cleartextWordABE_advantage_eq_one (KPABE.admissible fun p a => p == a) rfl n)

/-- **Refutation witness for `CPABEINDCPA`**: `cleartextWordCPABE` fails `CPABEINDCPA`. -/
theorem not_cpabeINDCPA_cleartext :
    ¬ CPABEINDCPA (fun _ p a => p == a) (fun _ _ _ _ _ => true) encBool cleartextWordCPABE :=
  fun h => not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)
    ((h wordABECleartextAdversary isPPT_wordABECleartextAdversary).congr fun n =>
      cleartextWordABE_advantage_eq_one (CPABE.admissible fun p a => p == a) rfl n)

/-- **Positive non-vacuity witness for `KPABEINDCPA`**: `constWordKPABE` satisfies
`KPABEINDCPA` with exact advantage `0 < 1`. -/
theorem kpabeINDCPA_const {Msg : Type}
    (satisfies : ℕ → List Bool → List Bool → Bool)
    (valid : ℕ → List Bool → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) :
    KPABEINDCPA satisfies valid encMsg (constWordKPABE (Msg := Msg)) := fun A _ =>
  negligible_zero.congr fun n => by simp [kpAbeExperiment, constWordKPABE]

/-- **Positive non-vacuity witness for `CPABEINDCPA`**: `constWordCPABE` satisfies
`CPABEINDCPA` with exact advantage `0 < 1`. -/
theorem cpabeINDCPA_const {Msg : Type}
    (satisfies : ℕ → List Bool → List Bool → Bool)
    (valid : ℕ → List Bool → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) :
    CPABEINDCPA satisfies valid encMsg (constWordCPABE (Msg := Msg)) := fun A _ =>
  negligible_zero.congr fun n => by simp [cpAbeExperiment, constWordCPABE]

end Cslib.Crypto.AdvancedEnc
