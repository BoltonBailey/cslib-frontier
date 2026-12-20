/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.CDS
public import CslibFrontier.Crypto.Protocols.PIR.Symmetric.GIKM.Basic

import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Malicious-user multi-server SPIR from conditional disclosure of secrets

Zero-sum masking (`Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.Basic`) protects the database only
against honest users: a malicious user can send query tuples that no honest user sends and learn a
function of several entries (`not_isMaliciousDataPrivate_twoServerZeroSum`). Following Gertner,
Ishai, Kushilevitz and Malkin [GertnerIshaiKushilevitzMalkin2000], this is repaired with
*conditional disclosure of secrets* (CDS): the masks are disclosed to the user only on query tuples
that an honest user could have sent. This module formalizes that compiler on top of
`Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.Basic` using the unified
`Cslib.Crypto.Protocols.MPC.CDSScheme`.

1. **The truth-table CDS** (`truthTableCDS`). For an arbitrary predicate on finite inputs: for
   every input tuple `a` the parties additively share the secret, and party `s` reveals its share
   for `a` if `a` satisfies the predicate and agrees with its input at `s`, and sends `0`
   otherwise (`isCorrect_truthTableCDS`, `isPrivate_truthTableCDS`).
2. **The PIR + CDS compiler** (`pirCDSCompiler`). For a PIR scheme with linear reconstruction
   (`LinearRecon`) and a CDS (`CDSScheme`) for the predicate `HonestQuery P` (the query tuple is
   in the support of an honest query), the servers share a uniform mask tuple `m`; server `s`
   returns its masked answer and its CDS message for the secret `∑ m`. The compiled scheme is
   correct, keeps the `t`-privacy of the PIR scheme, and is data private against malicious users
   (`isMaliciousDataPrivate_pirCDSCompiler`): on an honest query tuple for `i` the answers depend
   only on `x i`, and on any other tuple not on the database at all.
3. **Instances.** Exponential-size truth-table instantiations of malicious-user two-server SPIR
   from CGKS two-server PIR (`truthTableTwoServerSPIR`; honest two-server query tuples are
   exactly the pairs adding up to a unit vector, `honestQuery_twoServer_iff`) and malicious-user
   `t`-private SPIR from linear Shamir PIR (`truthTableShamirSPIR`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.truthTableMsg`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.truthTableCDS` (with interface equations
  `enc_truthTableCDS` and `dec_truthTableCDS`).
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.HonestQuery`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.pirCDSCompiler`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.truthTableTwoServerSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.truthTableShamirSPIR`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isCorrect_truthTableCDS`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isPrivate_truthTableCDS`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isCorrect_pirCDSCompiler`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isTPrivate_pirCDSCompiler`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isMaliciousDataPrivate_pirCDSCompiler`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isHonestDataPrivate_pirCDSCompiler`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.honestQuery_twoServer_iff`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isCorrect_truthTableTwoServerSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isUserPrivate_truthTableTwoServerSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isMaliciousDataPrivate_truthTableTwoServerSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isCorrect_truthTableShamirSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isTPrivate_truthTableShamirSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isMaliciousDataPrivate_truthTableShamirSPIR`.

## Implementation notes

* The CDS used in `truthTableTwoServerSPIR` and `truthTableShamirSPIR` is the generic truth-table
  CDS, whose randomness and messages are indexed by all `|S → Q|` input tuples (exponential answer
  size). [GertnerIshaiKushilevitzMalkin2000] use communication-efficient linear CDS schemes for the
  specific PIR query-validity predicates; correctness and malicious data privacy are formalized
  here, not communication complexity bounds (tracked in #13384, #5293).
* The CDS predicate is the support of the honest query generator itself (`HonestQuery`), so the
  compiler needs no separate description of valid queries; for the two-server scheme it is
  characterized explicitly by `honestQuery_twoServer_iff`.
* Internal theorem/section numbering of [GertnerIshaiKushilevitzMalkin2000] is omitted and
  result registration is deferred because the full journal text was not inspected directly
  (tracked in #13384).

## References

* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting Data Privacy in Private Information
  Retrieval Schemes*][GertnerIshaiKushilevitzMalkin2000], J. Comput. Syst. Sci. 60(3), 592–629,
  2000 (preliminary version STOC 1998)
* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval*][ChorGoldreichKushilevitzSudan1998], J. ACM 45(6), 1998
-/

public section

open Cslib Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MPC

namespace Cslib.Crypto.Protocols.PIR.Symmetric.GIKM

/-! ### 1. The truth-table CDS for an arbitrary predicate -/

section TruthTable

variable {S X G : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [AddCommGroup G] [Fintype G]

/-- The message of party `s` with input `xs` in the truth-table CDS: for every input tuple `a`, its
additive share `fixSum s₀ σ (c a) s` of the secret if `pred a` holds and `a s = xs`, and `0`
otherwise. -/
@[expose] def truthTableMsg (pred : (S → X) → Prop) [DecidablePred pred] (s₀ s : S) (xs : X) (σ : G)
    (c : (S → X) → S → G) (a : S → X) : G :=
  if pred a ∧ a s = xs then fixSum s₀ σ (c a) s else 0

/-- **The truth-table CDS** for an arbitrary predicate `pred` on `S → X`: for every input tuple
`a`, the parties additively share the secret with fresh shares `fixSum s₀ σ (c a)`; party `s` sends
its share for `a` when `pred a` holds and `a s = x s`, and `0` otherwise. The referee adds the
shares for `a = x`. -/
noncomputable def truthTableCDS (pred : (S → X) → Prop) [DecidablePred pred] (s₀ : S) :
    CDSScheme S (fun _ => X) (fun _ => (S → X) → G) G ((S → X) → S → G) where
  randDist := Probability.PMF.uniformOfFintype _
  enc := truthTableMsg pred s₀
  dec x m := ∑ s, m s x

/-- The truth-table CDS is correct for `pred`. -/
theorem isCorrect_truthTableCDS (pred : (S → X) → Prop) [DecidablePred pred] (s₀ : S) :
    (truthTableCDS (G := G) pred s₀).IsCorrect pred :=
  CDSScheme.isCorrect_of_forall _ pred fun x hx σ c => by
    simp [truthTableCDS, CDSScheme.msg, truthTableMsg, hx, sum_fixSum]

/-- The truth-table CDS is perfectly private for `pred`. -/
theorem isPrivate_truthTableCDS (pred : (S → X) → Prop) [DecidablePred pred] (s₀ : S) :
    (truthTableCDS (G := G) pred s₀).IsPrivate pred := by
  intro x σ₀ σ₁ hx
  classical
  dsimp only [CDSScheme.msgDist, truthTableCDS, CDSScheme.msg]
  let δ : (S → X) → S → G := fun a =>
    if h : ∃ s, a s ≠ x s then Pi.single s₀ (σ₀ - σ₁) - Pi.single h.choose (σ₀ - σ₁) else 0
  relabel_uniform (Equiv.addRight δ) with c
  funext j a
  dsimp only [CDSScheme.msg]
  by_cases ha : pred a ∧ a j = x j
  · have hex : ∃ s, a s ≠ x s := by
      by_contra hno
      exact hx (funext (fun s => not_not.mp (fun h => hno ⟨s, h⟩)) ▸ ha.1)
    have hj : j ≠ hex.choose := fun hjc => hex.choose_spec (hjc ▸ ha.2)
    simp only [truthTableMsg, ha, and_self, ite_true, Equiv.coe_addRight, Pi.add_apply, δ, hex,
      ↓reduceDIte, fixSum, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_pi_single', Finset.mem_univ, sub_self, add_zero, Pi.single_eq_of_ne hj,
      sub_zero]
    by_cases hjs : j = s₀
    · subst hjs
      simp only [Pi.single_eq_same]
      abel
    · simp [Pi.single_eq_of_ne hjs]
  · simp [truthTableMsg, ha]

/-- The encoder of `truthTableCDS` is `truthTableMsg`. -/
theorem enc_truthTableCDS (pred : (S → X) → Prop) [DecidablePred pred] (s₀ : S) :
    (truthTableCDS (G := G) pred s₀).enc = truthTableMsg pred s₀ := by
  rfl

/-- The decoder of `truthTableCDS` sums all parties' entries at `x`. -/
theorem dec_truthTableCDS (pred : (S → X) → Prop) [DecidablePred pred] (s₀ : S)
    (x : S → X) (m : S → (S → X) → G) :
    (truthTableCDS (G := G) pred s₀).dec x m = ∑ s, m s x := by
  rfl

end TruthTable

/-! ### 2. From linear PIR and CDS to malicious-user SPIR -/

section Compiler

variable {ι S R Q G CRand Msg : Type} [Fintype S] [DecidableEq S] [AddCommGroup G] [Fintype G]

/-- A query tuple is *honest* for the PIR scheme `P` when an honest user can send it, for some
index and some retained state. -/
@[expose] def HonestQuery (P : PIR.Scheme ι S R Q G) (q : S → Q) : Prop :=
  ∃ i r, (r, q) ∈ (ProbComp.eval (P.query i)).support

variable (P : PIR.Scheme ι S R Q G) (L : LinearRecon P)
  (cds : CDSScheme S (fun _ => Q) (fun _ => Msg) G CRand)

/-- **The PIR + CDS compiler** (after [GertnerIshaiKushilevitzMalkin2000]): the servers share a
uniform mask tuple `m` and CDS randomness `c`; server `s` returns its masked PIR answer
`answer s x (q s) + (weight s)⁻¹ (m s)` together with its CDS message disclosing the total mask
`∑ m` under the condition that the query tuple is honest. The user recovers `∑ m` and unmasks the
weighted sum of the answers. -/
noncomputable def pirCDSCompiler :
    SPIRScheme ι S (R × (S → Q)) Q (G × Msg) ((S → G) × CRand) where
  query i := (fun rq => (rq, rq.2)) <$> P.query i
  srLaw := (Probability.PMF.uniformOfFintype (S → G)).bind fun m => cds.randDist.map (m, ·)
  answer s x sr q := (P.answer s x q + (L.weight s).symm (sr.1 s), cds.enc s q (∑ j, sr.1 j) sr.2)
  reconstruct i st a :=
    L.decode i st.1 (∑ s, L.weight s (a s).1 - cds.dec st.2 fun s => (a s).2)

/-- The compiled user keeps its queries in its state. -/
theorem queryDist_pirCDSCompiler (i : ι) :
    (pirCDSCompiler P L cds).queryDist i =
      (ProbComp.eval (P.query i)).map fun rq => (rq, rq.2) := by
  simp only [SPIRScheme.queryDist, pirCDSCompiler, ProbComp.eval_map]

/-- The answer law of the compiled scheme on the query tuple `q` when the weighted sum of the
honest answers is `σ`: uniform masked answers, with the CDS disclosing `∑ u - σ`. -/
private noncomputable def maskedAnswerDist (q : S → Q) (σ : G) : PMF (S → G × Msg) :=
  (Probability.PMF.uniformOfFintype (S → G)).bind fun u =>
    cds.randDist.map fun c s => ((L.weight s).symm (u s), cds.enc s (q s) (∑ j, u j - σ) c)

variable {P cds}

/-- **The PIR + CDS compiler preserves correctness**: on honest queries the CDS discloses the
total mask, which the user subtracts from the weighted sum of the answers. -/
theorem isCorrect_pirCDSCompiler (hcds : cds.IsCorrect (HonestQuery P)) (hP : P.IsCorrect) :
    (pirCDSCompiler P L cds).IsCorrect := by
  rw [SPIRScheme.isCorrect_iff]
  intro x i st q' hst sr hsr
  rw [queryDist_pirCDSCompiler] at hst
  supp_cases hst with ⟨⟨r, q⟩, hrq, rfl, rfl⟩
  simp only [pirCDSCompiler] at hsr
  supp_cases hsr with ⟨m, c, hc, rfl⟩
  have hdec := (CDSScheme.isCorrect_iff_forall_support _ _).mp hcds q ⟨i, r, hrq⟩ (∑ j, m j) c hc
  change cds.dec q (fun s => cds.enc s (q s) (∑ j, m j) c) = ∑ j, m j at hdec
  simp only [pirCDSCompiler, hdec, map_add, AddEquiv.apply_symm_apply, Finset.sum_add_distrib,
    add_sub_cancel_right]
  rw [← L.reconstruct_eq]
  exact hP.reconstruct_eq x i hrq

/-- **The PIR + CDS compiler preserves `t`-privacy**: the queries are unchanged. -/
theorem isTPrivate_pirCDSCompiler {t : ℕ} (hP : P.IsTPrivate t) :
    (pirCDSCompiler P L cds).IsTPrivate t := fun T hT i₀ i₁ => by
  simpa only [SPIRScheme.eval_coalitionQuery, queryDist_pirCDSCompiler, PMF.map_comp,
    Function.comp_def, PIR.IndexedScheme.eval_coalitionQuery] using
      hP.eval_coalitionQuery_eq T hT i₀ i₁

/-- The answer law of the compiled scheme depends on the database only through the weighted sum
of the honest PIR answers. -/
private theorem answerDist_pirCDSCompiler (x : ι → Bool) (q : S → Q) :
    (pirCDSCompiler P L cds).answerDist x q =
      maskedAnswerDist P L cds q (∑ s, L.weight s (P.answer s x (q s))) := by
  simp only [SPIRScheme.answerDist, pirCDSCompiler, maskedAnswerDist, PMF.map_bind, PMF.map_comp]
  relabel_uniform ← (Equiv.subRight fun s => L.weight s (P.answer s x (q s))) with u
  congr 1
  funext c s
  simp [Finset.sum_sub_distrib]

/-- **The PIR + CDS compiler is data private against malicious users**
(after [GertnerIshaiKushilevitzMalkin2000]). On an honest query tuple for `i` the answers depend
only on `x i`; on any other query tuple they do not depend on the database at all. -/
theorem isMaliciousDataPrivate_pirCDSCompiler (hcds : cds.IsPrivate (HonestQuery P)) :
    (pirCDSCompiler P L cds).IsMaliciousDataPrivate := by
  intro q
  by_cases hq : HonestQuery P q
  · obtain ⟨i, r, hrq⟩ := hq
    refine Or.inl ⟨i, fun x₀ x₁ hx => ?_⟩
    rw [answerDist_pirCDSCompiler, answerDist_pirCDSCompiler, L.sum_answer_eq x₀ i r q hrq,
      L.sum_answer_eq x₁ i r q hrq, hx]
  · refine Or.inr fun x₀ x₁ => ?_
    rw [answerDist_pirCDSCompiler, answerDist_pirCDSCompiler]
    unfold maskedAnswerDist
    congr 1
    funext u
    have key : ∀ σ, cds.randDist.map (fun c s => ((L.weight s).symm (u s),
        cds.enc s (q s) (∑ j, u j - σ) c)) =
        (cds.msgDist q (∑ j, u j - σ)).map
          (fun ms s => ((L.weight s).symm (u s), ms s)) := fun σ => by
      rw [CDSScheme.msgDist, PMF.map_comp]
      rfl
    rw [key, key, hcds q _ _ hq]

/-- The PIR + CDS compiler is data private against honest users (directly from `LinearRecon`,
without requiring `P.IsCorrect`). -/
theorem isHonestDataPrivate_pirCDSCompiler :
    (pirCDSCompiler P L cds).IsHonestDataPrivate := by
  rw [SPIRScheme.isHonestDataPrivate_iff]
  intro i x₀ x₁ hx st q' hst
  rw [queryDist_pirCDSCompiler] at hst
  supp_cases hst with ⟨⟨r, q⟩, hrq, rfl, rfl⟩
  rw [answerDist_pirCDSCompiler, answerDist_pirCDSCompiler, L.sum_answer_eq x₀ i r q hrq,
    L.sum_answer_eq x₁ i r q hrq, hx]

end Compiler

/-! ### 3. Malicious-user two-server and `t`-private Shamir SPIR -/

section Instances

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- An honest two-server query tuple is exactly a pair of sets adding up to a unit vector. -/
theorem honestQuery_twoServer_iff (q : Bool → ι → Bool) :
    HonestQuery (PIR.twoServer ι) q ↔ ∃ i, q false + q true = Pi.single i true := by
  constructor
  · rintro ⟨i, r, hrq⟩
    exact ⟨i, PIR.query_add_query_twoServer hrq⟩
  · rintro ⟨i, hi⟩
    have hmem : q false ∈ (ProbComp.eval ((PIR.twoServer ι).serverQuery false i)).support := by
      rw [PIR.eval_serverQuery_twoServer]
      exact Probability.PMF.mem_support_uniformOfFintype _
    rw [PIR.IndexedScheme.eval_serverQuery] at hmem
    supp_cases hmem with ⟨⟨r, q'⟩, hrq', hq'⟩
    have hsum := PIR.query_add_query_twoServer hrq'
    refine ⟨i, r, ?_⟩
    have hq : q' = q := by
      funext b
      cases b
      · exact hq'
      · have h2 : q' false + q' true = q false + q true := hsum.trans hi.symm
        have hq'' : q' false = q false := hq'
        rw [hq''] at h2
        exact add_left_cancel h2
    rwa [hq] at hrq'

open Classical in
/-- **Exponential-size truth-table malicious-user two-server SPIR** (following
[GertnerIshaiKushilevitzMalkin2000]): CGKS two-server PIR compiled via `pirCDSCompiler` with
`truthTableCDS` for honest query tuples. Because `truthTableCDS` indexes messages by all
`|Bool → ι → Bool|` query tuples, each server's answer has exponential size rather than GIKM's
communication-efficient linear-CDS construction; this certifies correctness and malicious data
privacy, not communication bounds. -/
noncomputable def truthTableTwoServerSPIR :
    SPIRScheme ι Bool (Unit × (Bool → ι → Bool)) (ι → Bool) (Bool × ((Bool → ι → Bool) → Bool))
      ((Bool → Bool) × ((Bool → ι → Bool) → Bool → Bool)) :=
  pirCDSCompiler (PIR.twoServer ι) (twoServerLinearRecon ι)
    (truthTableCDS (HonestQuery (PIR.twoServer ι)) false)

variable {ι}

open Classical in
/-- The truth-table malicious-user two-server scheme is correct. -/
theorem isCorrect_truthTableTwoServerSPIR : (truthTableTwoServerSPIR ι).IsCorrect :=
  isCorrect_pirCDSCompiler _ (isCorrect_truthTableCDS _ _) PIR.isCorrect_twoServer

/-- The truth-table malicious-user two-server scheme is user private. -/
theorem isUserPrivate_truthTableTwoServerSPIR : (truthTableTwoServerSPIR ι).IsUserPrivate :=
  isTPrivate_pirCDSCompiler _ (PIR.IndexedScheme.isTPrivate_one_iff.mpr PIR.isPrivate_twoServer)

open Classical in
/-- The truth-table malicious-user two-server scheme is data private against malicious users. -/
theorem isMaliciousDataPrivate_truthTableTwoServerSPIR :
    (truthTableTwoServerSPIR ι).IsMaliciousDataPrivate :=
  isMaliciousDataPrivate_pirCDSCompiler _ (isPrivate_truthTableCDS _ _)

open Cslib.Crypto.Protocols.SecretSharing

variable {F S : Type} [Field F] [Fintype F] [Fintype S] [DecidableEq S] (ι)

open Classical in
/-- **Exponential-size truth-table malicious-user `t`-private SPIR** (following
[GertnerIshaiKushilevitzMalkin2000]): linear Shamir PIR compiled via `pirCDSCompiler` with
`truthTableCDS` for honest query tuples (valid degree-`t` sharings of unit vectors). Because
`truthTableCDS` indexes messages by all `|S → ι → F|` query tuples, each server's answer has
exponential size rather than GIKM's communication-efficient linear-CDS construction; this certifies
correctness and malicious data privacy, not communication bounds. -/
noncomputable def truthTableShamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    SPIRScheme ι S (Unit × (S → ι → F)) (ι → F) (F × ((S → ι → F) → F))
      ((S → F) × ((S → ι → F) → S → F)) :=
  pirCDSCompiler (PIR.shamir ι params) (shamirLinearRecon ι params)
    (truthTableCDS (HonestQuery (PIR.shamir ι params)) s₀)

variable {ι}

open Classical in
/-- The truth-table malicious-user Shamir scheme is correct. -/
theorem isCorrect_truthTableShamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (truthTableShamirSPIR ι params s₀).IsCorrect :=
  isCorrect_pirCDSCompiler _ (isCorrect_truthTableCDS _ _) (PIR.isCorrect_shamir params)

/-- The truth-table malicious-user Shamir scheme is `t`-private for `t = params.threshold`. -/
theorem isTPrivate_truthTableShamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (truthTableShamirSPIR ι params s₀).IsTPrivate params.threshold :=
  isTPrivate_pirCDSCompiler _ (PIR.isTPrivate_shamir params)

open Classical in
/-- The truth-table malicious-user Shamir scheme is data private against malicious users. -/
theorem isMaliciousDataPrivate_truthTableShamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (truthTableShamirSPIR ι params s₀).IsMaliciousDataPrivate :=
  isMaliciousDataPrivate_pirCDSCompiler _ (isPrivate_truthTableCDS _ _)

end Instances

end Cslib.Crypto.Protocols.PIR.Symmetric.GIKM
