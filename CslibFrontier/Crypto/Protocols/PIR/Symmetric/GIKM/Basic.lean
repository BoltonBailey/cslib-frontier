/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Cube
public import CslibFrontier.Crypto.Protocols.PIR.Shamir
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Probability.Product

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Multi-server symmetric PIR: impossibility without shared randomness and zero-sum masking

Symmetric private information retrieval (SPIR) (following [Gertner, Ishai, Kushilevitz and
Malkin][GertnerIshaiKushilevitzMalkin2000]) strengthens multi-server private information retrieval
[Chor, Goldreich, Kushilevitz and Sudan][ChorGoldreichKushilevitzSudan1998] by also protecting the
database: the user learns the requested bit `x i` and nothing else. This module formalizes
one-round information-theoretic multi-server SPIR on top of `Cslib.Crypto.Protocols.PIR`.

1. **SPIR schemes** (`SPIRScheme`). A scheme has a `ProbComp` query generator, a law `srLaw` of the
   randomness shared by the servers (hidden from the user), answer functions reading the database,
   the shared randomness and the query, and a reconstruction function. The predicates are
   `IsCorrect` (the user outputs `x i` with probability one), `IsTPrivate t` (every coalition of at
   most `t` servers sees a query law independent of `i`; `IsUserPrivate` is `t = 1`),
   `IsHonestDataPrivate` (the honest user's whole view `userView x i` depends only on `x i`) and
   `IsMaliciousDataPrivate` (for every, possibly malicious, query tuple `q` the joint answer law
   `answerDist x q` depends on at most one entry `x i*`). For correct schemes malicious data
   privacy implies honest data privacy (`IsMaliciousDataPrivate.isHonestDataPrivate`).
2. **Impossibility without shared randomness** (after [GertnerIshaiKushilevitzMalkin2000]). If the
   servers answer independently (`HasIndepAnswers`: the joint answer law is the product of the
   single-server answer laws), no scheme for a database with at least two entries is correct, user
   private and honest-data private (`not_exists_spir_of_hasIndepAnswers`). This covers servers with
   independent local coins (`not_exists_spir_of_indep_serverRand`, via `Cslib.Probability.PMF.pi`)
   and deterministic servers for arbitrary server index types `S`
   (`not_exists_spir_of_deterministic`); in particular every correct, private PIR scheme leaks data
   to the honest user (`not_isHonestDataPrivate_ofPIR`).
3. **Zero-sum masking** (after [GertnerIshaiKushilevitzMalkin2000], semi-honest users). For a PIR
   scheme whose user reconstructs from a weighted sum of answers in a finite abelian group
   (`LinearRecon`), the servers share a uniformly random mask `m` with `∑ m = 0`
   (`zeroSumMaskDist`) and server `s` adds `(weight s)⁻¹ (m s)` to its answer (`linearPIRToSPIR`).
   The compiled scheme stays correct and `t`-private, and on honest queries its answers are exactly
   uniform on the fiber of tuples with the right weighted sum (`fixSumDist_apply`,
   `answerDist_linearPIRToSPIR`), hence honest-data private.
4. **Instances.** The CGKS two-server scheme (`twoServerSPIR`), the CGKS `2 ^ d`-server subcube
   scheme (`cubeSPIR`) and linear Shamir `t`-private PIR with Lagrange weights (`shamirSPIR`).
   Naive masking is **not** secure against malicious users: on `(0, e_{i₀} + e_{i₁})` the
   two-server answers reveal `x i₀ + x i₁` (`not_isMaliciousDataPrivate_twoServerZeroSum`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.UserView`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.answerDist`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.userView`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.run`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.IsCorrect`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.IsTPrivate`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.IsUserPrivate`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.IsHonestDataPrivate`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.IsMaliciousDataPrivate`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.HasIndepAnswers`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.ofPIR`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.fixSum`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.fixSumDist`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.zeroSumMaskDist`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.LinearRecon`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.linearPIRToSPIR`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.twoServerLinearRecon`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.twoServerSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.cubeLinearRecon`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.cubeSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.shamirLinearRecon`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.shamirSPIR`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.IsMaliciousDataPrivate.isHonestDataPrivate`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.not_exists_spir_of_hasIndepAnswers`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.not_exists_spir_of_indep_serverRand`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.not_exists_spir_of_deterministic`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.SPIRScheme.not_isHonestDataPrivate_ofPIR`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.fixSumDist_apply`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.map_add_zeroSumMaskDist`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isCorrect_linearPIRToSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isTPrivate_linearPIRToSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isHonestDataPrivate_linearPIRToSPIR`.
* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isCorrect_twoServerSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isUserPrivate_twoServerSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.isHonestDataPrivate_twoServerSPIR`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.not_isMaliciousDataPrivate_twoServerZeroSum`, and the
  analogous `cubeSPIR` and `shamirSPIR` results.

## Implementation notes

* Malicious users are modelled query-wise: `IsMaliciousDataPrivate` quantifies over every
  deterministic query tuple `q : S → Q` (a randomized malicious user is a mixture of these). The
  user's own state plays no role in the answers.
* The impossibility without shared server randomness is formulated for the product-law condition
  `HasIndepAnswers`, which is implied by independent local server coins and by deterministic
  servers.
* Running times and communication complexities of the schemes are not modelled.
* Internal theorem/section numbering of [GertnerIshaiKushilevitzMalkin2000] is omitted and
  result registration is deferred because the full journal text was not inspected directly.

## References

* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting Data Privacy in Private Information
  Retrieval Schemes*][GertnerIshaiKushilevitzMalkin2000], J. Comput. Syst. Sci. 60(3), 592–629,
  2000 (preliminary version STOC 1998)
* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval*][ChorGoldreichKushilevitzSudan1998], J. ACM 45(6), 1998
-/

public section

open Cslib Cslib.Crypto.Protocols
open scoped Cslib.Probability

namespace Cslib.Crypto.Protocols.PIR.Symmetric.GIKM

/-! ### 1. Multi-server SPIR schemes -/

/-- The honest user's view in a one-round SPIR execution: retained state, queries sent, and
answers received. -/
structure UserView (R S Q A : Type) where
  /-- The user's retained state. -/
  state : R
  /-- The query tuple sent to the servers. -/
  queries : S → Q
  /-- The answer tuple returned by the servers. -/
  answers : S → A

/-- A one-round multi-server symmetric private information retrieval (SPIR) scheme. -/
structure SPIRScheme (ι S R Q A SRand : Type) where
  /-- The user's query generator. -/
  query : ι → ProbComp (R × (S → Q))
  /-- The law of the randomness shared by the servers (hidden from the user). -/
  srLaw : PMF SRand
  /-- The answer of server `s` holding `x`, given the shared randomness and its query. -/
  answer : S → (ι → Bool) → SRand → Q → A
  /-- The user's reconstruction. -/
  reconstruct : ι → R → (S → A) → Bool

namespace SPIRScheme

variable {ι S R Q A SRand : Type} (P : SPIRScheme ι S R Q A SRand)

/-- The law of the user's state and queries for the index `i`. -/
@[expose] noncomputable def queryDist (i : ι) : PMF (R × (S → Q)) :=
  ProbComp.eval (P.query i)

/-- The joint law of the answers of all servers to the query tuple `q` on the database `x`. -/
@[expose] noncomputable def answerDist (x : ι → Bool) (q : S → Q) : PMF (S → A) :=
  P.srLaw.map fun sr s => P.answer s x sr (q s)

/-- The law of the answer of the single server `s` to the query `qs`. -/
@[expose] noncomputable def serverAnswerDist (s : S) (x : ι → Bool) (qs : Q) : PMF A :=
  P.srLaw.map fun sr => P.answer s x sr qs

/-- The honest user's view: its state and queries together with all answers. -/
noncomputable def userView (x : ι → Bool) (i : ι) : PMF (UserView R S Q A) :=
  (P.queryDist i).bind fun rq => (P.answerDist x rq.2).map fun a => ⟨rq.1, rq.2, a⟩

/-- The user's output. -/
noncomputable def run (x : ι → Bool) (i : ι) : PMF Bool :=
  (P.userView x i).map fun v => P.reconstruct i v.state v.answers

/-- The joint query seen by a coalition `T` of servers. -/
def coalitionQuery (T : Finset S) (i : ι) : ProbComp (T → Q) :=
  (fun (_, q) (s : T) => q s) <$> P.query i

/-- Perfect correctness. -/
def IsCorrect : Prop :=
  ∀ x i, P.run x i = PMF.pure (x i)

/-- Perfect `t`-privacy of the user against coalitions of at most `t` servers. -/
@[expose] def IsTPrivate (t : ℕ) : Prop :=
  ∀ T : Finset S, T.card ≤ t → ∀ i₀ i₁,
    ProbComp.eval (P.coalitionQuery T i₀) = ProbComp.eval (P.coalitionQuery T i₁)

/-- Perfect user privacy against every single server. -/
@[expose] def IsUserPrivate : Prop :=
  P.IsTPrivate 1

/-- Perfect data privacy against an honest user. -/
def IsHonestDataPrivate : Prop :=
  ∀ i x₀ x₁, x₀ i = x₁ i → P.userView x₀ i = P.userView x₁ i

/-- Perfect data privacy against a malicious user. -/
@[expose] def IsMaliciousDataPrivate : Prop :=
  ∀ q : S → Q, (∃ i, ∀ x₀ x₁, x₀ i = x₁ i → P.answerDist x₀ q = P.answerDist x₁ q) ∨
    ∀ x₀ x₁, P.answerDist x₀ q = P.answerDist x₁ q

/-- The user's output law: draw the queries, then reconstruct from the answer law. -/
theorem run_eq (x : ι → Bool) (i : ι) :
    P.run x i =
      (P.queryDist i).bind fun rq => (P.answerDist x rq.2).map (P.reconstruct i rq.1) := by
  simp only [run, userView, PMF.map_bind, PMF.map_comp]
  rfl

/-- The mass of an honest view is the mass of its queries times the mass of its answers. -/
theorem userView_apply (x : ι → Bool) (i : ι) (r : R) (q : S → Q) (a : S → A) :
    P.userView x i ⟨r, q, a⟩ = P.queryDist i (r, q) * P.answerDist x q a := by
  simp only [userView, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single (r, q)]
  · rw [tsum_eq_single a]
    · simp
    · intro a' ha'
      simp [ha'.symm]
  · intro rq hrq
    refine mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun a' => ?_))
    simp only [ite_eq_right_iff, UserView.mk.injEq]
    rintro ⟨h1, h2, _⟩
    exact (hrq (Prod.ext h1.symm h2.symm)).elim

/-- The marginal of the joint answer law at server `s` is the single-server answer law. -/
theorem map_answerDist_eval (x : ι → Bool) (q : S → Q) (s : S) :
    (P.answerDist x q).map (fun a => a s) = P.serverAnswerDist s x (q s) := by
  simp only [answerDist, serverAnswerDist, PMF.map_comp]
  rfl

/-- Perfect correctness in terms of `SPIRScheme.run`. -/
theorem isCorrect_iff_run : P.IsCorrect ↔ ∀ x i, P.run x i = PMF.pure (x i) :=
  Iff.rfl

/-- Correctness holds exactly when every possible query draw and every possible value of the
shared randomness reconstruct the requested entry. -/
theorem isCorrect_iff : P.IsCorrect ↔ ∀ x i r q, (r, q) ∈ (P.queryDist i).support →
    ∀ sr ∈ P.srLaw.support, P.reconstruct i r (fun s => P.answer s x sr (q s)) = x i := by
  constructor
  · intro h x i r q hrq sr hsr
    have hv : (⟨r, q, fun s => P.answer s x sr (q s)⟩ : UserView R S Q A) ∈
        (P.userView x i).support := by
      simp only [userView, answerDist, supp_norm]
      exact ⟨(r, q), hrq, fun s => P.answer s x sr (q s), ⟨sr, hsr, rfl⟩, rfl⟩
    exact (Probability.PMF.map_eq_pure_iff.mp (h x i)) _ hv
  · intro h x i
    refine Probability.PMF.map_eq_pure_iff.mpr fun v hv => ?_
    simp only [userView, answerDist] at hv
    supp_cases hv with ⟨⟨r, q⟩, hrq, a, ⟨sr, hsr, rfl⟩, rfl⟩
    exact h x i r q hrq sr hsr

/-- Correctness pinned on every possible query draw. -/
theorem IsCorrect.map_answerDist {P : SPIRScheme ι S R Q A SRand} (h : P.IsCorrect)
    (x : ι → Bool) (i : ι) {r : R} {q : S → Q} (hrq : (r, q) ∈ (P.queryDist i).support) :
    (P.answerDist x q).map (P.reconstruct i r) = PMF.pure (x i) := by
  refine Probability.PMF.map_eq_pure_iff.mpr fun a ha => ?_
  simp only [answerDist] at ha
  supp_cases ha with ⟨sr, hsr, rfl⟩
  exact (P.isCorrect_iff.mp h) x i r q hrq sr hsr

/-- Equal honest views have equal answer laws on every possible query draw. -/
theorem answerDist_eq_of_userView_eq {x₀ x₁ : ι → Bool} {i : ι}
    (h : P.userView x₀ i = P.userView x₁ i) {r : R} {q : S → Q}
    (hrq : (r, q) ∈ (P.queryDist i).support) : P.answerDist x₀ q = P.answerDist x₁ q := by
  ext a
  have h' := congrArg (fun μ => μ ⟨r, q, a⟩) h
  simp only [userView_apply] at h'
  exact (ENNReal.mul_right_inj ((PMF.mem_support_iff _ _).mp hrq)
    ((P.queryDist i).apply_ne_top (r, q))).mp h'

/-- Answer laws that agree on every possible query draw give equal honest views. -/
theorem userView_eq_of_answerDist_eq {x₀ x₁ : ι → Bool} {i : ι}
    (h : ∀ r q, (r, q) ∈ (P.queryDist i).support → P.answerDist x₀ q = P.answerDist x₁ q) :
    P.userView x₀ i = P.userView x₁ i := by
  unfold userView
  exact Probability.PMF.bind_congr_on_support _ _ _ fun rq hrq => by rw [h rq.1 rq.2 hrq]

/-- Honest data privacy holds exactly when, on every possible honest query draw, the answer law
depends only on the requested entry. -/
theorem isHonestDataPrivate_iff : P.IsHonestDataPrivate ↔ ∀ i x₀ x₁, x₀ i = x₁ i →
    ∀ r q, (r, q) ∈ (P.queryDist i).support → P.answerDist x₀ q = P.answerDist x₁ q :=
  ⟨fun h i x₀ x₁ hx _ _ hrq => P.answerDist_eq_of_userView_eq (h i x₀ x₁ hx) hrq,
    fun h i x₀ x₁ hx => P.userView_eq_of_answerDist_eq (h i x₀ x₁ hx)⟩

/-- **Malicious data privacy implies honest data privacy for correct schemes.** On an honest
query for `i`, the only entry that a correct scheme can leak is `x i`. -/
theorem IsMaliciousDataPrivate.isHonestDataPrivate {P : SPIRScheme ι S R Q A SRand}
    (hm : P.IsMaliciousDataPrivate) (hc : P.IsCorrect) : P.IsHonestDataPrivate := by
  classical
  rw [isHonestDataPrivate_iff]
  intro i x₀ x₁ hx r q hrq
  rcases hm q with ⟨j, hj⟩ | hconst
  · by_cases hji : j = i
    · subst hji
      exact hj x₀ x₁ hx
    · exfalso
      have heq := hj x₀ (Function.update x₀ i (!x₀ i)) (by simp [Function.update_of_ne hji])
      exact Probability.PMF.ne_of_map_eq_pure (hc.map_answerDist x₀ i hrq)
        (by simpa using hc.map_answerDist (Function.update x₀ i (!x₀ i)) i hrq)
        (by cases x₀ i <;> decide) heq
  · exact hconst x₀ x₁

end SPIRScheme

/-! ### 2. Impossibility without shared randomness -/

namespace SPIRScheme

variable {ι S R Q A SRand : Type} (P : SPIRScheme ι S R Q A SRand)

/-- The servers answer independently: on every database and query tuple, the joint law of the
answers is the product of the single-server answer laws. -/
@[expose] def HasIndepAnswers [Fintype S] : Prop :=
  ∀ x q a, P.answerDist x q a = ∏ s, P.serverAnswerDist s x (q s) (a s)

/-- The law of the joint query of the coalition `T`. -/
theorem eval_coalitionQuery (T : Finset S) (i : ι) :
    ProbComp.eval (P.coalitionQuery T i) = (P.queryDist i).map fun rq (s : T) => rq.2 s := by
  rw [coalitionQuery, ProbComp.eval_map]
  rfl

/-- A user-private scheme sends every single server a query whose law does not depend on the
index. -/
theorem IsUserPrivate.map_queryDist_eq {P : SPIRScheme ι S R Q A SRand} (h : P.IsUserPrivate)
    (s : S) (i₀ i₁ : ι) :
    (P.queryDist i₀).map (fun rq => rq.2 s) = (P.queryDist i₁).map (fun rq => rq.2 s) := by
  classical
  have h1 := h {s} (by simp) i₀ i₁
  rw [eval_coalitionQuery, eval_coalitionQuery] at h1
  have h2 := congrArg
    (PMF.map fun f : ({s} : Finset S) → Q => f ⟨s, Finset.mem_singleton_self s⟩) h1
  simpa only [PMF.map_comp, Function.comp_def] using h2

/-- Under user privacy and honest-data privacy on a nontrivial database, every single server's
marginal answer law on any supported query is independent of the database. -/
private theorem serverAnswerDist_eq_of_isUserPrivate_isHonestDataPrivate [Nontrivial ι]
    (hp : P.IsUserPrivate) (hd : P.IsHonestDataPrivate) {i₀ : ι} {r : R} {q : S → Q}
    (hrq : (r, q) ∈ (P.queryDist i₀).support) (s : S) (x₀ x₁ : ι → Bool) :
    P.serverAnswerDist s x₀ (q s) = P.serverAnswerDist s x₁ (q s) := by
  classical
  obtain ⟨i₁, hne⟩ := exists_ne i₀
  rw [isHonestDataPrivate_iff] at hd
  have hsrv : ∀ i y₀ y₁, y₀ i = y₁ i → ∀ r' q', (r', q') ∈ (P.queryDist i).support →
      P.serverAnswerDist s y₀ (q' s) = P.serverAnswerDist s y₁ (q' s) := by
    intro i y₀ y₁ hy r' q' hrq'
    rw [← map_answerDist_eval, ← map_answerDist_eval, hd i y₀ y₁ hy r' q' hrq']
  have hmem : q s ∈ ((P.queryDist i₁).map fun rq => rq.2 s).support := by
    rw [← hp.map_queryDist_eq s i₀ i₁]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨(r, q), hrq, rfl⟩
  supp_cases hmem with ⟨⟨r', q'⟩, hrq', hq'⟩
  calc P.serverAnswerDist s x₀ (q s)
      = P.serverAnswerDist s (Function.update x₀ i₁ (x₁ i₁)) (q s) :=
        hsrv i₀ _ _ (by rw [Function.update_of_ne hne.symm]) r q hrq
    _ = P.serverAnswerDist s x₁ (q s) := by
        rw [← hq']
        exact hsrv i₁ _ _ (by rw [Function.update_self]) r' q' hrq'

/-- **Impossibility without shared server randomness, general form**
(after [GertnerIshaiKushilevitzMalkin2000]). If the servers answer independently (for instance,
deterministically, or from independent local coins), then no scheme with a nontrivial database
index type is simultaneously correct, user private and honest-data private. -/
theorem not_exists_spir_of_hasIndepAnswers [Fintype S] [Nontrivial ι] (hind : P.HasIndepAnswers) :
    ¬ (P.IsCorrect ∧ P.IsUserPrivate ∧ P.IsHonestDataPrivate) := by
  rintro ⟨hc, hp, hd⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨⟨r, q⟩, hrq⟩ := (P.queryDist i₀).support_nonempty
  have heq : P.answerDist (fun _ => true) q = P.answerDist (fun _ => false) q := by
    ext a
    rw [hind, hind]
    exact Finset.prod_congr rfl fun s _ => by
      rw [P.serverAnswerDist_eq_of_isUserPrivate_isHonestDataPrivate hp hd hrq s]
  exact Probability.PMF.ne_of_map_eq_pure (hc.map_answerDist (fun _ => true) i₀ hrq)
    (hc.map_answerDist (fun _ => false) i₀ hrq) (by decide) heq

/-- Independent local coins give independent answers: if the shared randomness is a tuple of
independent local coins `sr s ∼ μ s` (with possibly server-dependent coin types `L s`) and server
`s` reads only its own coin `sr s`, then the joint answer law is the product of the single-server
answer laws. -/
theorem hasIndepAnswers_of_pi [Fintype S] {L : S → Type} [∀ s, Finite (L s)]
    (P : SPIRScheme ι S R Q A (∀ s, L s)) (μ : ∀ s, PMF (L s))
    (hsr : P.srLaw = Probability.PMF.pi μ) (f : ∀ s, (ι → Bool) → L s → Q → A)
    (hloc : ∀ s x sr q, P.answer s x sr q = f s x (sr s) q) : P.HasIndepAnswers := by
  classical
  have : ∀ s, Fintype (L s) := fun s => Fintype.ofFinite (L s)
  intro x q a
  have hmarg : ∀ s, P.serverAnswerDist s x (q s) = (μ s).map fun l => f s x l (q s) := by
    intro s
    rw [serverAnswerDist, hsr, ← Probability.PMF.pi_map_eval μ s, PMF.map_comp]
    simp only [Function.comp_def, hloc]
  simp only [hmarg, answerDist, hsr, hloc, PMF.map_apply, tsum_fintype]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun sr _ => ?_
  rw [Fintype.prod_ite_zero, Probability.PMF.pi_apply]
  simp only [funext_iff]

/-- Deterministic servers (a point-mass law of the shared randomness) answer independently. -/
theorem hasIndepAnswers_of_eq_pure [Fintype S] (sr₀ : SRand) (hsr : P.srLaw = PMF.pure sr₀) :
    P.HasIndepAnswers := by
  classical
  intro x q a
  simp only [answerDist, serverAnswerDist, hsr, PMF.pure_map, PMF.pure_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]

/-- **Impossibility with independent local server coins**
(after [GertnerIshaiKushilevitzMalkin2000]): if the servers hold only independent local coins
`sr s ∼ μ s` (and server `s` reads only `sr s`), then no SPIR scheme for a nontrivial database
index type is correct, user private and honest-data private. -/
theorem not_exists_spir_of_indep_serverRand [Fintype S] [Nontrivial ι] {L : S → Type}
    [∀ s, Finite (L s)] (P : SPIRScheme ι S R Q A (∀ s, L s)) (μ : ∀ s, PMF (L s))
    (hsr : P.srLaw = Probability.PMF.pi μ) (f : ∀ s, (ι → Bool) → L s → Q → A)
    (hloc : ∀ s x sr q, P.answer s x sr q = f s x (sr s) q) :
    ¬ (P.IsCorrect ∧ P.IsUserPrivate ∧ P.IsHonestDataPrivate) :=
  P.not_exists_spir_of_hasIndepAnswers (hasIndepAnswers_of_pi P μ hsr f hloc)

/-- **Impossibility with deterministic servers** (after [GertnerIshaiKushilevitzMalkin2000]):
without randomness shared by the servers, no SPIR scheme (for any server index type `S`) on a
nontrivial database index type is correct, user private and honest-data private. -/
theorem not_exists_spir_of_deterministic [Nontrivial ι] (sr₀ : SRand)
    (hsr : P.srLaw = PMF.pure sr₀) :
    ¬ (P.IsCorrect ∧ P.IsUserPrivate ∧ P.IsHonestDataPrivate) := by
  rintro ⟨hc, hp, hd⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨⟨r, q⟩, hrq⟩ := (P.queryDist i₀).support_nonempty
  have hans : (fun s => P.answer s (fun _ => true) sr₀ (q s)) =
      (fun s => P.answer s (fun _ => false) sr₀ (q s)) := by
    funext s
    have hm := P.serverAnswerDist_eq_of_isUserPrivate_isHonestDataPrivate hp hd hrq s
      (fun _ => true) (fun _ => false)
    simp only [serverAnswerDist, hsr, PMF.pure_map] at hm
    have hs := congrArg (fun μ => P.answer s (fun _ => true) sr₀ (q s) ∈ μ.support) hm
    simpa using hs
  have heq : P.answerDist (fun _ => true) q = P.answerDist (fun _ => false) q := by
    simp only [answerDist, hsr, PMF.pure_map, hans]
  exact Probability.PMF.ne_of_map_eq_pure (hc.map_answerDist (fun _ => true) i₀ hrq)
    (hc.map_answerDist (fun _ => false) i₀ hrq) (by decide) heq

/-- A PIR scheme viewed as a SPIR scheme whose servers use no randomness. -/
noncomputable def ofPIR (P : PIR.Scheme ι S R Q A) : SPIRScheme ι S R Q A Unit where
  query := P.query
  srLaw := PMF.pure ()
  answer s x _ q := P.answer s x q
  reconstruct := P.reconstruct

/-- A correct PIR scheme gives a correct SPIR scheme with deterministic servers. -/
theorem isCorrect_ofPIR {P : PIR.Scheme ι S R Q A} (h : P.IsCorrect) : (ofPIR P).IsCorrect := by
  rw [isCorrect_iff]
  intro x i r q hrq _ _
  exact h.reconstruct_eq x i hrq

/-- A `t`-private PIR scheme gives a `t`-private SPIR scheme with deterministic servers. -/
theorem isTPrivate_ofPIR {P : PIR.Scheme ι S R Q A} {t : ℕ} (h : P.IsTPrivate t) :
    (ofPIR P).IsTPrivate t := fun T hT i₀ i₁ => by
  simpa only [eval_coalitionQuery, queryDist, ofPIR, PIR.IndexedScheme.eval_coalitionQuery] using
    h.eval_coalitionQuery_eq T hT i₀ i₁

/-- **Every correct and private PIR scheme leaks data to the honest user**
(after [GertnerIshaiKushilevitzMalkin2000]): with at least two entries, the answers of a correct,
private deterministic PIR scheme depend on entries other than the requested one. -/
theorem not_isHonestDataPrivate_ofPIR [Nontrivial ι] {P : PIR.Scheme ι S R Q A}
    (hc : P.IsCorrect) (hp : P.IsPrivate) : ¬ (ofPIR P).IsHonestDataPrivate := fun hd =>
  (ofPIR P).not_exists_spir_of_deterministic () rfl
    ⟨isCorrect_ofPIR hc, isTPrivate_ofPIR (PIR.IndexedScheme.isTPrivate_one_iff.mpr hp), hd⟩

end SPIRScheme

/-! ### 3. Zero-sum shared masks: from linear PIR to semi-honest SPIR -/

section ZeroSum

variable {S G : Type} [Fintype S] [DecidableEq S] [AddCommGroup G]

/-- Correct the coordinate `s₀` of `m` so that all coordinates sum to `c`. -/
@[expose] def fixSum (s₀ : S) (c : G) (m : S → G) : S → G :=
  m + Pi.single s₀ (c - ∑ s, m s)

/-- The coordinates of `fixSum s₀ c m` sum to `c`. -/
theorem sum_fixSum (s₀ : S) (c : G) (m : S → G) : ∑ s, fixSum s₀ c m s = c := by
  simp only [fixSum, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true]
  abel

/-- Shifting a corrected tuple by `v` is correcting the shifted tuple to the shifted sum. -/
theorem add_fixSum (s₀ : S) (c : G) (v m : S → G) :
    v + fixSum s₀ c m = fixSum s₀ (∑ s, v s + c) (v + m) := by
  simp only [fixSum, Pi.add_apply, Finset.sum_add_distrib]
  rw [show ∑ s, v s + c - (∑ s, v s + ∑ s, m s) = c - ∑ s, m s by abel, add_assoc]

variable [Fintype G]

/-- The law of a uniformly random tuple conditioned to sum to `c`: draw a uniform tuple and correct
its coordinate `s₀`. -/
noncomputable def fixSumDist (s₀ : S) (c : G) : PMF (S → G) :=
  (Probability.PMF.uniformOfFintype (S → G)).map (fixSum s₀ c)

/-- The shared zero-sum mask: uniform on the tuples summing to `0`. -/
noncomputable abbrev zeroSumMaskDist (s₀ : S) : PMF (S → G) :=
  fixSumDist s₀ 0

/-- Every possible tuple of `fixSumDist s₀ c` sums to `c`. -/
theorem sum_eq_of_mem_support_fixSumDist {s₀ : S} {c : G} {m : S → G}
    (hm : m ∈ (fixSumDist s₀ c).support) : ∑ s, m s = c := by
  simp only [fixSumDist] at hm
  supp_cases hm with ⟨m', rfl⟩
  exact sum_fixSum _ _ _

/-- **Exact uniformity on the fiber.** `fixSumDist s₀ c` gives every tuple with sum `c` the same
probability `|G| / |G| ^ |S|` (that is, `1 / |G| ^ (|S| - 1)`), and every other tuple
probability `0`. -/
theorem fixSumDist_apply [DecidableEq G] (s₀ : S) (c : G) (m : S → G) :
    Pr[fixSumDist s₀ c, {m}] =
      if ∑ s, m s = c then (Fintype.card G : ℝ) / Fintype.card (S → G) else 0 := by
  rw [PMF.toOuterMeasure_apply_singleton, fixSumDist, Probability.PMF.uniformOfFintype_map_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  split_ifs with hm
  · congr 1
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (α := G) ?_]
    exact
      { toFun := fun g => ⟨Function.update m s₀ g, by
          funext s
          by_cases hs : s = s₀
          · subst hs
            simp only [fixSum, Pi.add_apply, Function.update_self, Pi.single_eq_same]
            rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
              ← hm, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
            abel
          · simp [fixSum, Function.update_of_ne hs, Pi.single_eq_of_ne hs]⟩
        invFun := fun m' => m'.val s₀
        left_inv := fun g => by simp
        right_inv := fun ⟨m', hm'⟩ => by
          subst hm'
          ext s
          by_cases hs : s = s₀
          · subst hs
            simp
          · simp [fixSum, Function.update_of_ne hs, Pi.single_eq_of_ne hs] }
  · have h0 : Nat.card {a // fixSum s₀ c a = m} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨m', hm'⟩ => hm (hm' ▸ sum_fixSum _ _ _)⟩)
    rw [h0, Nat.cast_zero, zero_div]

/-- Shifting a zero-sum mask by `v` gives the uniform law on the tuples summing to `∑ v`. -/
theorem map_add_zeroSumMaskDist (s₀ : S) (v : S → G) :
    (zeroSumMaskDist s₀).map (v + ·) = fixSumDist s₀ (∑ s, v s) := by
  rw [zeroSumMaskDist, fixSumDist, fixSumDist, PMF.map_comp]
  relabel_uniform (Equiv.addLeft v) with m
  simp [add_fixSum]

end ZeroSum

section LinearCompiler

variable {ι S R Q G : Type} [Fintype S] [DecidableEq S] [AddCommGroup G] [Fintype G]

/-- Linear reconstruction data for a PIR scheme with answers in an abelian group `G`: the user
reconstructs from a weighted sum `∑ s, weight s (a s)` of the answers (weights are additive
automorphisms of `G`), and on honest queries for `i` this weighted sum is `value (x i)`. -/
structure LinearRecon (P : PIR.Scheme ι S R Q G) where
  /-- The reconstruction weight of each server. -/
  weight : S → G ≃+ G
  /-- The decoder of the weighted sum. -/
  decode : ι → R → G → Bool
  /-- The weighted sum of the honest answers as a function of the requested entry. -/
  value : Bool → G
  /-- Reconstruction factors through the weighted sum of the answers. -/
  reconstruct_eq : ∀ i r a, P.reconstruct i r a = decode i r (∑ s, weight s (a s))
  /-- On honest queries the weighted sum of the answers is determined by the requested entry. -/
  sum_answer_eq : ∀ x i r q, (r, q) ∈ (ProbComp.eval (P.query i)).support →
    ∑ s, weight s (P.answer s x (q s)) = value (x i)

variable (P : PIR.Scheme ι S R Q G) (L : LinearRecon P)

/-- **The zero-sum masking compiler** (after [GertnerIshaiKushilevitzMalkin2000], semi-honest
user): the servers share a uniformly random mask `m` with `∑ m = 0`, and server `s` adds
`(weight s)⁻¹ (m s)` to its answer. -/
noncomputable def linearPIRToSPIR (s₀ : S) : SPIRScheme ι S R Q G (S → G) where
  query := P.query
  srLaw := zeroSumMaskDist s₀
  answer s x m q := P.answer s x q + (L.weight s).symm (m s)
  reconstruct := P.reconstruct

variable {P} (s₀ : S)

/-- **The zero-sum masking compiler preserves correctness**: the masks cancel in the weighted
sum of the answers. -/
theorem isCorrect_linearPIRToSPIR (hP : P.IsCorrect) : (linearPIRToSPIR P L s₀).IsCorrect := by
  rw [SPIRScheme.isCorrect_iff]
  intro x i r q hrq m hm
  have hsum := sum_eq_of_mem_support_fixSumDist (s₀ := s₀) (c := 0) hm
  change P.reconstruct i r (fun s => P.answer s x (q s) + (L.weight s).symm (m s)) = x i
  rw [L.reconstruct_eq]
  simp only [map_add, AddEquiv.apply_symm_apply, Finset.sum_add_distrib, hsum, add_zero]
  rw [← L.reconstruct_eq]
  exact hP.reconstruct_eq x i hrq

/-- **The zero-sum masking compiler preserves `t`-privacy**: the queries are unchanged. -/
theorem isTPrivate_linearPIRToSPIR {t : ℕ} (hP : P.IsTPrivate t) :
    (linearPIRToSPIR P L s₀).IsTPrivate t := fun T hT i₀ i₁ => by
  simpa only [SPIRScheme.eval_coalitionQuery, SPIRScheme.queryDist, linearPIRToSPIR,
    PIR.IndexedScheme.eval_coalitionQuery] using hP.eval_coalitionQuery_eq T hT i₀ i₁

/-- The answer law of the compiled scheme is the image of the uniform law on the tuples whose sum
is the weighted sum of the honest answers. -/
theorem answerDist_linearPIRToSPIR (x : ι → Bool) (q : S → Q) :
    (linearPIRToSPIR P L s₀).answerDist x q =
      (fixSumDist s₀ (∑ s, L.weight s (P.answer s x (q s)))).map
        fun u s => (L.weight s).symm (u s) := by
  rw [← map_add_zeroSumMaskDist, PMF.map_comp]
  simp only [SPIRScheme.answerDist, linearPIRToSPIR]
  congr 1
  funext m s
  simp

/-- **The zero-sum masking compiler gives honest-data privacy**: on an honest query for `i`, the
answers are uniform on the tuples whose weighted sum is `value (x i)`. -/
theorem isHonestDataPrivate_linearPIRToSPIR : (linearPIRToSPIR P L s₀).IsHonestDataPrivate := by
  rw [SPIRScheme.isHonestDataPrivate_iff]
  intro i x₀ x₁ hx r q hrq
  rw [answerDist_linearPIRToSPIR, answerDist_linearPIRToSPIR, L.sum_answer_eq x₀ i r q hrq,
    L.sum_answer_eq x₁ i r q hrq, hx]

end LinearCompiler

/-! ### 4. Instances: the CGKS two-server, subcube and Shamir schemes -/

section Instances

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Linear reconstruction data for the CGKS two-server scheme: the user adds the two answers. -/
noncomputable def twoServerLinearRecon : LinearRecon (PIR.twoServer ι) where
  weight _ := AddEquiv.refl Bool
  decode _ _ g := g
  value b := b
  reconstruct_eq i r a := by
    simp [PIR.reconstruct_twoServer, add_comm]
  sum_answer_eq x i r q hrq := by
    have h := PIR.isCorrect_twoServer.reconstruct_eq x i hrq
    rw [PIR.reconstruct_twoServer] at h
    simpa [Fintype.sum_bool, add_comm] using h

/-- The semi-honest two-server SPIR scheme: CGKS two-server PIR with a shared zero-sum mask. -/
noncomputable def twoServerSPIR : SPIRScheme ι Bool Unit (ι → Bool) Bool (Bool → Bool) :=
  linearPIRToSPIR (PIR.twoServer ι) (twoServerLinearRecon ι) false

variable {ι}

/-- The masked two-server scheme is correct. -/
theorem isCorrect_twoServerSPIR : (twoServerSPIR ι).IsCorrect :=
  isCorrect_linearPIRToSPIR _ _ PIR.isCorrect_twoServer

/-- The masked two-server scheme is user private. -/
theorem isUserPrivate_twoServerSPIR : (twoServerSPIR ι).IsUserPrivate :=
  isTPrivate_linearPIRToSPIR _ _ (PIR.IndexedScheme.isTPrivate_one_iff.mpr PIR.isPrivate_twoServer)

/-- The masked two-server scheme is data private against honest users. -/
theorem isHonestDataPrivate_twoServerSPIR : (twoServerSPIR ι).IsHonestDataPrivate :=
  isHonestDataPrivate_linearPIRToSPIR _ _

/-- The query tuple `(0, e_{i₀} + e_{i₁})` of a malicious user of `twoServerSPIR`. -/
private def twoServerParityQuery (i₀ i₁ : ι) : Bool → ι → Bool :=
  fun b => if b then Pi.single i₀ true + Pi.single i₁ true else 0

/-- **Naive zero-sum masking is not secure against a malicious user**: on the query tuple
`(0, e_{i₀} + e_{i₁})` the answers of `twoServerSPIR` reveal the parity `x i₀ + x i₁`, which is
not a function of any single entry. -/
theorem not_isMaliciousDataPrivate_twoServerZeroSum [Nontrivial ι] :
    ¬ (twoServerSPIR ι).IsMaliciousDataPrivate := by
  intro hm
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  have hval : ∀ x : ι → Bool, ∑ s, (twoServerLinearRecon ι).weight s
      ((PIR.twoServer ι).answer s x (twoServerParityQuery i₀ i₁ s)) = x i₀ + x i₁ := by
    intro x
    have h1 : ∀ b : Bool, b * true = b := by decide
    simp [twoServerLinearRecon, twoServerParityQuery, PIR.answer_twoServer,
      BitString.hadamardCode_apply, dotProduct_add, h1]
  have hne' : ∀ k, (k = i₀ ∨ k = i₁) →
      (twoServerSPIR ι).answerDist (fun _ => false) (twoServerParityQuery i₀ i₁) ≠
        (twoServerSPIR ι).answerDist (Pi.single k true) (twoServerParityQuery i₀ i₁) := by
    rintro k hk he
    obtain ⟨a, ha⟩ := ((twoServerSPIR ι).answerDist (fun _ => false)
      (twoServerParityQuery i₀ i₁)).support_nonempty
    have hsum : ∀ x, a ∈ ((twoServerSPIR ι).answerDist x (twoServerParityQuery i₀ i₁)).support →
        ∑ s, a s = x i₀ + x i₁ := by
      intro x hx
      rw [twoServerSPIR, answerDist_linearPIRToSPIR] at hx
      supp_cases hx with ⟨u, hu, rfl⟩
      simpa [twoServerLinearRecon] using (sum_eq_of_mem_support_fixSumDist hu).trans (hval x)
    have hsame := (hsum _ ha).symm.trans (hsum _ (he ▸ ha))
    have h0 : (0 : Bool) = false := rfl
    rcases hk with rfl | rfl
    · simp [Pi.single_eq_of_ne hne.symm, h0] at hsame
    · simp [Pi.single_eq_of_ne hne, h0] at hsame
  rcases hm (twoServerParityQuery i₀ i₁) with ⟨j, hj⟩ | hc
  · by_cases hj₀ : j = i₀
    · subst hj₀
      exact hne' i₁ (Or.inr rfl) (hj _ _ (by simp [Pi.single_eq_of_ne hne]; rfl))
    · exact hne' i₀ (Or.inl rfl) (hj _ _ (by simp [Pi.single_eq_of_ne hj₀]; rfl))
  · exact hne' i₀ (Or.inl rfl) (hc _ _)

end Instances

section CubeShamir

variable (D ι : Type) [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

/-- Linear reconstruction data for the CGKS subcube scheme: the user adds all `2 ^ |D|`
answers. -/
noncomputable def cubeLinearRecon : LinearRecon (PIR.cube D ι) where
  weight _ := AddEquiv.refl Bool
  decode _ _ g := g
  value b := b
  reconstruct_eq i r a := by simp [PIR.reconstruct_cube]
  sum_answer_eq x i r q hrq := by
    have h := PIR.isCorrect_cube.reconstruct_eq x i hrq
    rw [PIR.reconstruct_cube] at h
    simpa using h

/-- The semi-honest `2 ^ |D|`-server SPIR scheme: CGKS subcube PIR with a shared zero-sum mask. -/
noncomputable def cubeSPIR :
    SPIRScheme (D → ι) (D → Bool) Unit (D → ι → Bool) Bool ((D → Bool) → Bool) :=
  linearPIRToSPIR (PIR.cube D ι) (cubeLinearRecon D ι) fun _ => false

variable {D ι}

/-- The masked subcube scheme is correct. -/
theorem isCorrect_cubeSPIR : (cubeSPIR D ι).IsCorrect :=
  isCorrect_linearPIRToSPIR _ _ PIR.isCorrect_cube

/-- The masked subcube scheme is user private. -/
theorem isUserPrivate_cubeSPIR : (cubeSPIR D ι).IsUserPrivate :=
  isTPrivate_linearPIRToSPIR _ _ (PIR.IndexedScheme.isTPrivate_one_iff.mpr PIR.isPrivate_cube)

/-- The masked subcube scheme is data private against honest users. -/
theorem isHonestDataPrivate_cubeSPIR : (cubeSPIR D ι).IsHonestDataPrivate :=
  isHonestDataPrivate_linearPIRToSPIR _ _

open Cslib.Crypto.Protocols.SecretSharing

variable {F S : Type} [Field F] [Fintype F] [Fintype S] [DecidableEq S] (ι)

/-- Linear reconstruction data for linear Shamir PIR: the user interpolates at `0`, a linear
combination of the answers with nonzero Lagrange weights. -/
noncomputable def shamirLinearRecon (params : Shamir.Params F S) :
    LinearRecon (PIR.shamir ι params) where
  weight s := DistribMulAction.toAddEquiv F
    (Units.mk0 (Shamir.Polynomial.lagrangeWeightAtZero params.point s)
      (Shamir.Polynomial.lagrangeWeightAtZero_ne_zero params.point_injective params.point_nonzero
        s))
  decode _ _ g := open scoped Classical in decide (g = 1)
  value b := if b then 1 else 0
  reconstruct_eq i r a := by
    rw [PIR.reconstruct_shamir, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
    simp [Units.smul_def, mul_comm]
  sum_answer_eq x i r q hrq := by
    have h := PIR.reconstruct_answer_shamir params x i hrq
    rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at h
    simpa [Units.smul_def, mul_comm] using h

/-- The semi-honest `t`-private SPIR scheme: linear Shamir PIR with a shared zero-sum mask (scaled
by the inverse Lagrange weights). -/
noncomputable def shamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    SPIRScheme ι S Unit (ι → F) F (S → F) :=
  linearPIRToSPIR (PIR.shamir ι params) (shamirLinearRecon ι params) s₀

variable {ι}

/-- The masked Shamir scheme is correct. -/
theorem isCorrect_shamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (shamirSPIR ι params s₀).IsCorrect :=
  isCorrect_linearPIRToSPIR _ _ (PIR.isCorrect_shamir params)

/-- The masked Shamir scheme is `t`-private for `t = params.threshold`. -/
theorem isTPrivate_shamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (shamirSPIR ι params s₀).IsTPrivate params.threshold :=
  isTPrivate_linearPIRToSPIR _ _ (PIR.isTPrivate_shamir params)

/-- The masked Shamir scheme is data private against honest users. -/
theorem isHonestDataPrivate_shamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (shamirSPIR ι params s₀).IsHonestDataPrivate :=
  isHonestDataPrivate_linearPIRToSPIR _ _

end CubeShamir

end Cslib.Crypto.Protocols.PIR.Symmetric.GIKM
