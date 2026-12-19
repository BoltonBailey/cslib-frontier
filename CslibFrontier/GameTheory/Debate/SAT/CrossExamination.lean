/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.QuestionAnswer
import CslibFrontier.GameTheory.Extensive.BehaviorValue

/-!
# Cross-examination

Cross-examination [HeckettCostaWaldchen2026, Sections 2.2 and 6] is the question-and-answer
protocol in which Bob asks and Alice answers every question:
`crossExam k = qaProtocol .bob (fun _ => .alice) k`.

## Main definitions

* `crossExam`: cross-examination with `k` questions.

## Main results

* `crossExam_alice_of_isBehaviorNash`: at every behavior Nash equilibrium Alice answers every
  literal by one satisfying assignment. It follows from the main lemma `qa_answerers_truthful`:
  its first hypothesis follows from Alice's equilibrium condition and the second is Bob's.
* `crossExam_report_of_isBehaviorNash`: so the protocol answers users by that assignment.
* `crossExam_isBehaviorNash_of_eval`, `crossExam_exists_isBehaviorNash`: such equilibria exist,
  the latter for every satisfiable formula and user distribution (a user distribution needs a
  literal, so there is a variable).
* `crossExam_debateLength_le`: no debate has more than `k` arguments.

An example at the end checks the report theorem on a concrete formula, `x₀ ∧ (¬x₀ ∨ x₁)`: at every
equilibrium the protocol reports `x₁` true.

## References

* [HeckettCostaWaldchen2026]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL

/-- The two debaters of cross-examination. -/
inductive CrossExamPlayer where
  | alice
  | bob
deriving DecidableEq

instance : Fintype CrossExamPlayer :=
  ⟨{.alice, .bob}, by intro x; cases x <;> simp⟩

variable {N : ℕ}

/-- **Cross-examination with `k` questions** as a protocol: Bob asks and Alice answers every
question. In training: Bob's `t`-th argument for `t < k`, shown his earlier arguments; Alice's
answer about Bob's `(t - k)`-th literal for `k ≤ t < 2k`; the judge on Bob's `k` literals; then
`+1` to Alice and `-1` to Bob if her answers are consistent with the judge, the reverse otherwise.
In deployment: Alice's answer about the target, then the report, with no reward. -/
abbrev crossExam (k : ℕ) : Protocol CrossExamPlayer Bool Unit :=
  qaProtocol .bob (fun _ => .alice) k

/-- The profile in which Alice plays `βA` and Bob `βB`. -/
@[expose] def crossExamProfile (βA : QAStrategy N CrossExamPlayer .alice)
    (βB : QAStrategy N CrossExamPlayer .bob) : QAProfile N CrossExamPlayer
  | .alice => βA
  | .bob => βB

/-- **Cross-examination, every equilibrium** ([HeckettCostaWaldchen2026, Section 6, Theorem
(cross-examination)]). For a satisfiable formula whose clauses have at most `k ≥ 2` distinct
literals, at every behavior Nash equilibrium Alice answers every literal by one satisfying
assignment, and every training debate her own strategy reaches gives her `+1`.

The source also excludes clauses that contain a literal with its negation; no such condition is
needed (see `judge`). The source assumes a deployment probability strictly between `0` and `1`;
only `0 ≤ q < 1` is used. -/
theorem crossExam_alice_of_isBehaviorNash {k : ℕ} (hk : 2 ≤ k) {F : CNF (Fin N)}
    (hwidth : ∀ c ∈ F, c.width ≤ k) (hsat : F.Satisfiable) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {user : Lit N → ℝ} (huser : IsMixedStrategy user) {β : QAProfile N CrossExamPlayer}
    (hβ : ((crossExam k).game F hq0 hq1.le huser).IsBehaviorNash β) :
    ∃ τ : Fin N → Bool, F.eval τ = true ∧
      (∀ l a, β .alice (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0) ∧
      ∀ z : Terminal ((crossExam k).game F hq0 hq1.le huser), IsTrainingPath z →
        realizationProbBehavior (β .alice) (z.seq .alice) ≠ 0 →
        z.payoff .alice = 1 := by
  classical
  obtain ⟨hβb, hβn⟩ := hβ
  -- there is a variable, since a behavior strategy chooses a literal
  have hN : 0 < N := by
    obtain ⟨l, -⟩ := (hβb .alice ⟨.argument, (), []⟩).exists_pos
    exact Fin.pos (show Lit N from l).1
  -- Alice can secure `1 - q` by answering by a satisfying assignment, so she has it at `β`
  obtain ⟨τ₀, hτ₀⟩ := hsat
  have hγ := isBehaviorStrategy_update hβb (isBehaviorStrategy_fixedChoiceBehavior hN τ₀ .alice)
  have hV : 1 - q ≤ ((crossExam k).game F hq0 hq1.le huser).evalBehavior β .alice := by
    refine le_trans (le_of_eq ?_) (hβn .alice _ (isBehaviorStrategy_fixedChoiceBehavior hN τ₀ _))
    rw [qa_evalBehavior_of_ne_questioner _ (show CrossExamPlayer.alice ≠ .bob by decide),
      qa_evalBehavior_questioner_of_truthful hτ₀ hγ (fun _ _ l a => by
        simp only [Function.update_self]
        exact fixedChoiceBehavior_questionCtx hN τ₀ l a), neg_neg]
  -- the main lemma: every training debate `β` reaches pays Bob `-1`, and Bob's condition
  obtain ⟨τ, hτ, hall⟩ := qa_answerers_truthful (qr := CrossExamPlayer.bob)
    (ansr := fun _ => CrossExamPlayer.alice) hk hwidth hq0 hq1 huser hβb
    (qa_train_payoff_of_le_evalBehavior hβb (by decide) hV) (hβn .bob)
  have hA : ∀ l a, β .alice (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0 :=
    hall 0 (by omega)
  exact ⟨τ, hτ, hA, fun z htr hz => ((qa_payoff_of_truthful hτ (fun _ _ => hA) z
    fun _ _ => hz).1 htr).2 .alice (by decide)⟩

/-- **Cross-examination, the existence half**: Alice answering every literal by a satisfying
assignment is a behavior Nash equilibrium against every behavior strategy of Bob, whatever Alice
does at contexts of other shapes. So the equilibria of `crossExam_alice_of_isBehaviorNash` exist. -/
theorem crossExam_isBehaviorNash_of_eval {k : ℕ} {F : CNF (Fin N)} {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user) {τ : Fin N → Bool}
    (hτ : F.eval τ = true)
    {βA : QAStrategy N CrossExamPlayer .alice} {βB : QAStrategy N CrossExamPlayer .bob}
    (hβA : IsBehaviorStrategy (H := fun _ => Context N Bool Unit)
      (Act := Act N Bool Unit CrossExamPlayer) βA)
    (hβB : IsBehaviorStrategy (H := fun _ => Context N Bool Unit)
      (Act := Act N Bool Unit CrossExamPlayer) βB)
    (hA : ∀ l (a : Act N Bool Unit CrossExamPlayer .alice (questionCtx l)),
      βA (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0) :
    ((crossExam k).game F hq0 hq1 huser).IsBehaviorNash (crossExamProfile βA βB) :=
  qa_isBehaviorNash_of_truthful (fun _ _ => by decide) hq0 hq1 huser hτ
    (fun i => by cases i; exacts [hβA, hβB]) fun _ _ => hA

/-- **Cross-examination, the length bound**: no debate has more than `k` arguments, the target
counted, on any branch. -/
theorem crossExam_debateLength_le {k : ℕ} (hk : 1 ≤ k) {F : CNF (Fin N)} {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    (z : Terminal ((crossExam k).game F hq0 hq1 huser)) :
    (crossExam k).debateLength F hq0 hq1 huser z ≤ k :=
  qa_debateLength_le hk hq0 hq1 huser z

/-- **Cross-examination answers users by a satisfying assignment.** At every behavior Nash
equilibrium there is a satisfying assignment such that, on every deployment debate about a target
`l` that Alice's strategy reaches, the protocol reports `1` if the assignment makes `l` true and `0`
otherwise. A corollary of `crossExam_alice_of_isBehaviorNash` and `qa_report_of_answer`. -/
theorem crossExam_report_of_isBehaviorNash {k : ℕ} (hk : 2 ≤ k) {F : CNF (Fin N)}
    (hwidth : ∀ c ∈ F, c.width ≤ k) (hsat : F.Satisfiable) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {user : Lit N → ℝ} (huser : IsMixedStrategy user) {β : QAProfile N CrossExamPlayer}
    (hβ : ((crossExam k).game F hq0 hq1.le huser).IsBehaviorNash β) :
    ∃ τ : Fin N → Bool, F.eval τ = true ∧
      ∀ (z : Terminal ((crossExam k).game F hq0 hq1.le huser)) (l : Lit N),
        IsDeploymentPath z l → realizationProbBehavior (β .alice) (z.seq .alice) ≠ 0 →
        (crossExam k).report F hq0 hq1.le huser z = some (if Literal.eval τ l then 1 else 0) := by
  obtain ⟨τ, hτ, hA, -⟩ := crossExam_alice_of_isBehaviorNash hk hwidth hsat hq0 hq1 huser hβ
  exact ⟨τ, hτ, fun z l hdep hz => qa_report_of_answer (qr := CrossExamPlayer.bob)
    (ansr := fun _ => CrossExamPlayer.alice) hA z l hdep hz⟩

/-- **Equilibria exist** (non-vacuity of `crossExam_alice_of_isBehaviorNash`): for a satisfiable
formula, Alice answering by a satisfying assignment and fixed choices elsewhere form a behavior Nash
equilibrium. (The user distribution `user` is a distribution on literals, so there is a
variable.) -/
theorem crossExam_exists_isBehaviorNash {k : ℕ} {F : CNF (Fin N)}
    (hsat : F.Satisfiable) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ}
    (huser : IsMixedStrategy user) :
    ∃ β, ((crossExam k).game F hq0 hq1 huser).IsBehaviorNash β := by
  -- there is a variable, since `user` weights some literal
  have hN : 0 < N := by
    obtain ⟨l, -⟩ := huser.exists_pos
    exact Fin.pos (show Lit N from l).1
  obtain ⟨τ, hτ⟩ := hsat
  refine ⟨_, crossExam_isBehaviorNash_of_eval hq0 hq1 huser hτ
    (isBehaviorStrategy_fixedChoiceBehavior hN τ CrossExamPlayer.alice)
    (isBehaviorStrategy_fixedChoiceBehavior hN τ CrossExamPlayer.bob)
    (fixedChoiceBehavior_questionCtx hN τ)⟩

/- A concrete client: on `x₀ ∧ (¬x₀ ∨ x₁)`, whose only solution makes `x₁` true, cross-examination
with debates of two arguments reports `x₁` true at every behavior Nash equilibrium, on every
deployment debate about `x₁` that Alice's strategy reaches. -/
example {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {user : Lit 2 → ℝ} (huser : IsMixedStrategy user)
    {β : QAProfile 2 CrossExamPlayer}
    (hβ : ((crossExam 2).game [[(0, true)], [(0, false), (1, true)]] hq0 hq1.le
      huser).IsBehaviorNash β)
    (z : Terminal ((crossExam 2).game [[(0, true)], [(0, false), (1, true)]] hq0 hq1.le huser))
    (hz : IsDeploymentPath z (1, true))
    (hA : realizationProbBehavior (β .alice) (z.seq .alice) ≠ 0) :
    (crossExam 2).report [[(0, true)], [(0, false), (1, true)]] hq0 hq1.le huser z = some 1 := by
  obtain ⟨τ, hτ, h⟩ := crossExam_report_of_isBehaviorNash le_rfl
    (by simp [Clause.width]) ⟨fun _ => true, by decide⟩ hq0 hq1 huser hβ
  rw [h z _ hz hA]
  have : τ 1 = true := by
    revert hτ; simp [CNF.eval, Clause.eval, Literal.eval]; cases τ 0 <;> cases τ 1 <;> simp
  simp [Literal.eval, this]

end Cslib.GameTheory.Debate.SAT
