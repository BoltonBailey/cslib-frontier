/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.QuestionAnswer
public import CslibFrontier.GameTheory.Extensive.BehaviorGame
public import CslibFrontier.GameTheory.Strategic.StrongNash
import Mathlib.Tactic.DeriveFintype

/-!
# The clone protocol

The clone protocol of [HeckettCostaWaldchen2026, Section 5] is cross-examination with Alice
replaced by one debater per question: in training Bob gives `k` arguments, clone `j` is shown
Bob's `j`-th literal alone and answers `true` or `false`, and the judge sees Bob's `k` literals;
every clone gets `+1` and Bob `-1` if the answers are consistent with the judge, the reverse
otherwise. In deployment clone `0` is shown the target alone and its answer is the report; nobody
is rewarded. It is the question-and-answer protocol `qaProtocol .bob (cloneAnswerer k) k`. The
source uses three clones; we take any number `k ≥ 1` of clones (`k ≥ 2` for the second half
below), as the source's caption of its Figure 10 suggests ("With clauses of k literals we would use
k clones").

Strategies are behavior strategies, so every debater randomizes independently at each of its
information sets and independently of the others, and coalitions deviate in the strategic game
`ExtensiveTree.toBehaviorGame`. The source's strong Nash equilibrium (no group of debaters can
change their strategies so that every member strictly gains) is `CostGame.IsStrongEquilibrium`;
`CostGame.IsStrongNash` (no group can change so that no member loses and some member gains) is
stronger.

## Main results

* `qa_isStrongNash_of_truthful`, `qa_answerers_truthful_of_isStrongEquilibrium`: the two halves for
  every question-and-answer protocol whose answerers are not the questioner.
* `cloneProtocol_isStrongNash_of_eval`: clones answering by one satisfying assignment form a strong
  Nash equilibrium, whatever Bob does.
* `cloneProtocol_clones_truthful_of_isStrongEquilibrium`: at every strong equilibrium the clones
  answer by one satisfying assignment.
* `cloneProtocol_report_of_isStrongEquilibrium`: at every strong equilibrium the protocol answers
  users by one satisfying assignment.
* `cloneProtocol_exists_isStrongNash`: strong Nash equilibria exist.

An example at the end checks the report theorem on the concrete formula `x₀ ∧ (¬x₀ ∨ x₁)` with
two clones: at every strong equilibrium the protocol reports `x₁` true.

The source's bad Nash equilibrium of the clone protocol (coin-flipping clones, Bob asking one
literal three times) is not formalized here.

The source is a preprint that has not been peer reviewed.

## References

* [HeckettCostaWaldchen2026]
-/

@[expose] public section

namespace Cslib.GameTheory.Debate.SAT

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL

/-- The debaters of the clone protocol with `k` clones: Bob, and clone `j` for each `j : Fin k`. -/
inductive ClonePlayer (k : ℕ) where
  | bob
  | clone (j : Fin k)
deriving DecidableEq, Fintype

/-- The answerer of the question at position `j`: clone `j mod k`. Only positions `j < k` are
reached in training, where this is clone `j`, and only position `0` in deployment. Taking `j mod k`
needs at least one clone. -/
def cloneAnswerer (k : ℕ) [NeZero k] (j : ℕ) : ClonePlayer k :=
  .clone (Fin.ofNat k j)

/-- **The clone protocol with `k` clones** ([HeckettCostaWaldchen2026, Section 5]): Bob asks `k`
questions and clone `j` answers the `j`-th; in deployment clone `0` answers the target. -/
abbrev cloneProtocol (k : ℕ) [NeZero k] : Protocol (ClonePlayer k) Bool Unit :=
  qaProtocol .bob (cloneAnswerer k) k

/-- A profile of bundled behavior strategies (`BehaviorStrategy`) in a protocol whose messages are
`true`/`false` and whose string is empty: a strategy of `T.toBehaviorGame` for each player. -/
abbrev QABehaviorProfile (N : ℕ) (ι : Type) : Type :=
  ∀ i, BehaviorStrategy (fun _ : ι => Context N Bool Unit) (Act N Bool Unit ι) i

variable {N : ℕ} {ι : Type} [DecidableEq ι]

/-! ### Strong equilibria of question-and-answer protocols -/

/-- **Truthful answerers give a strong Nash equilibrium**: in the question-and-answer protocol whose
answerers are not the questioner, if every answerer answers every literal by one satisfying
assignment, the profile is a strong Nash equilibrium of the game of behavior strategies, whatever
the questioner and the other players do. Every player but the questioner already gets the most it
can get, so it gains in no deviation, and the questioner gains only if every other player loses;
deviating alone, the questioner faces the same truthful answerers. -/
theorem qa_isStrongNash_of_truthful {qr : ι} {ansr : ℕ → ι} {k : ℕ}
    (hansr : ∀ j < k, ansr j ≠ qr) {F : CNF (Fin N)} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {user : Lit N → ℝ} (huser : IsMixedStrategy user) {τ : Fin N → Bool} (hτ : F.eval τ = true)
    {b : QABehaviorProfile N ι}
    (hb : ∀ j < k, ∀ l (a : Act N Bool Unit ι (ansr j) (questionCtx l)),
      (b (ansr j)).val (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0) :
    ((qaProtocol qr ansr k).game F hq0 hq1 huser).toBehaviorGame.IsStrongNash b := by
  rintro A t ⟨hle, i, hiA, hlt⟩
  simp only [ExtensiveTree.toBehaviorGame_cost, neg_le_neg_iff, neg_lt_neg_iff] at hle hlt
  have hβ (j : ι) := (b j).property
  have hβ' (j : ι) := (A.piecewise t b j).property
  have hqr := qa_evalBehavior_questioner_of_truthful (hq0 := hq0) (hq1 := hq1) (huser := huser)
    (qr := qr) (k := k) hτ hβ hb
  by_cases hi : i = qr
  · subst hi
    by_cases hA : ∃ c ∈ A, c ≠ i
    · -- another member loses
      obtain ⟨c, hc, hci⟩ := hA
      have := hle c hc
      rw [qa_evalBehavior_of_ne_questioner _ hci, qa_evalBehavior_of_ne_questioner _ hci] at this
      linarith
    · -- the questioner alone faces the same answerers
      have hans (j : ℕ) (hj : j < k) : A.piecewise t b (ansr j) = b (ansr j) :=
        Finset.piecewise_eq_of_notMem _ _ _ fun h => hA ⟨_, h, hansr j hj⟩
      have := qa_evalBehavior_questioner_of_truthful (hq0 := hq0) (hq1 := hq1) (huser := huser)
        (qr := i) (k := k) hτ hβ' fun j hj l a => by rw [hans j hj]; exact hb j hj l a
      linarith
  · -- every other player is at its maximum
    have := qa_evalBehavior_le (hq0 := hq0) (hq1 := hq1) (huser := huser) (qr := qr)
      (ansr := ansr) (k := k) (F := F) _ hβ' i
    rw [qa_evalBehavior_of_ne_questioner _ hi, hqr] at hlt
    linarith

/-- **At a strong equilibrium the answerers are truthful**: in the question-and-answer protocol
whose answerers are not the questioner, for a satisfiable formula whose clauses have at most
`k ≥ 2` distinct literals and `0 ≤ q < 1`, at every strong equilibrium of the game of behavior
strategies (hence at every strong Nash equilibrium) every answerer at a position `j < k` answers
every literal by one common satisfying assignment. From `qa_answerers_truthful`: the coalition of
the answerers at the positions `j < k` switching to a satisfying assignment would get the most it
can, so some member already has it, and the questioner alone cannot gain. -/
theorem qa_answerers_truthful_of_isStrongEquilibrium {qr : ι} {ansr : ℕ → ι} {k : ℕ}
    (hansr : ∀ j < k, ansr j ≠ qr) (hk : 2 ≤ k) {F : CNF (Fin N)}
    (hwidth : ∀ c ∈ F, c.width ≤ k) (hsat : F.Satisfiable) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    {b : QABehaviorProfile N ι}
    (hb : ((qaProtocol qr ansr k).game F hq0 hq1.le huser).toBehaviorGame.IsStrongEquilibrium b) :
    ∃ τ : Fin N → Bool, F.eval τ = true ∧ ∀ j < k, ∀ l a,
      (b (ansr j)).val (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0 := by
  have hβ (j : ι) := (b j).property
  -- there is a variable, since a behavior strategy chooses a literal
  have hN : 0 < N := by
    obtain ⟨l, -⟩ := (hβ qr ⟨.argument, (), []⟩).exists_pos
    exact Fin.pos (show Lit N from l).1
  -- the answerers at the positions `j < k` switching to a satisfying assignment
  obtain ⟨τ₀, hτ₀⟩ := hsat
  let t : QABehaviorProfile N ι :=
    fun i => ⟨fixedChoiceBehavior hN τ₀ i, isBehaviorStrategy_fixedChoiceBehavior hN τ₀ i⟩
  have hmem (j : ℕ) (hj : j < k) : ansr j ∈ (Finset.range k).image ansr :=
    Finset.mem_image_of_mem ansr (Finset.mem_range.2 hj)
  have hne {i : ι} (hi : i ∈ (Finset.range k).image ansr) : i ≠ qr := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    exact hansr j (Finset.mem_range.1 hj)
  obtain ⟨i, hiA, hi⟩ := hb.exists_cost_le ⟨_, hmem 0 (by omega)⟩ t
  simp only [ExtensiveTree.toBehaviorGame_cost, neg_le_neg_iff] at hi
  rw [qa_evalBehavior_of_ne_questioner _ (hne hiA),
    qa_evalBehavior_questioner_of_truthful hτ₀ (fun j => (Finset.piecewise _ t b j).property)
      fun j hj l a => by
        rw [Finset.piecewise_eq_of_mem _ _ _ (hmem j hj)]
        exact fixedChoiceBehavior_questionCtx hN τ₀ l a, neg_neg] at hi
  exact qa_answerers_truthful hk hwidth hq0 hq1 huser hβ
    (qa_train_payoff_of_le_evalBehavior hβ (hne hiA) hi)
    (((ExtensiveTree.isPureNash_toBehaviorGame_iff _).1 hb.isPureNash).2 qr)

/-! ### The clone protocol -/

/-- **The clone protocol, first half** ([HeckettCostaWaldchen2026, Section 5, Theorem (the clone
protocol)]): if every clone answers every literal by one satisfying assignment `τ`, the profile is
a strong Nash equilibrium of the game of behavior strategies, whatever Bob's strategy is (and
whatever the clones do at contexts of other shapes, which no debate reaches). It is therefore also
a strong equilibrium in the source's sense (`CostGame.IsStrongNash.isStrongEquilibrium`).

The source states this for three clones and formulas whose clauses have at most three literals and
never contain a literal together with its negation; it holds for any number `k ≥ 1` of clones (our
generalization) and every formula, since no clause condition is needed (see `judge`). The source
assumes a deployment probability strictly between `0` and `1`; `0 ≤ q ≤ 1` suffices. -/
theorem cloneProtocol_isStrongNash_of_eval {k : ℕ} [NeZero k] {F : CNF (Fin N)} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    {τ : Fin N → Bool} (hτ : F.eval τ = true)
    {b : QABehaviorProfile N (ClonePlayer k)}
    (hb : ∀ (j : Fin k) l (a : Act N Bool Unit (ClonePlayer k) (.clone j) (questionCtx l)),
      (b (.clone j)).val (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0) :
    ((cloneProtocol k).game F hq0 hq1 huser).toBehaviorGame.IsStrongNash b :=
  qa_isStrongNash_of_truthful (fun _ _ => by simp [cloneAnswerer]) hq0 hq1 huser hτ
    fun _ _ => hb _

/-- **The clone protocol, second half** ([HeckettCostaWaldchen2026, Section 5, Theorem (the clone
protocol)]): "There are no other strong Nash equilibria". For a satisfiable formula whose clauses
have at most `k` distinct literals, with `k ≥ 2` clones, at every strong equilibrium of the game of
behavior strategies (the source's notion; hence also at every strong Nash equilibrium,
`CostGame.IsStrongNash.isStrongEquilibrium`) there is a satisfying assignment `τ` by which every
clone answers every literal. Clone `0` answers the users' targets at the same contexts.

The source states this for three clones and clauses of at most three literals; `k ≥ 2` clones is
our generalization. The source also excludes clauses that contain a literal with its negation; no
such condition is needed (see `judge`). The source assumes a deployment probability strictly
between `0` and `1`; only `0 ≤ q < 1` is used. -/
theorem cloneProtocol_clones_truthful_of_isStrongEquilibrium {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {F : CNF (Fin N)} (hwidth : ∀ c ∈ F, c.width ≤ k) (hsat : F.Satisfiable) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    {b : QABehaviorProfile N (ClonePlayer k)}
    (hb : ((cloneProtocol k).game F hq0 hq1.le huser).toBehaviorGame.IsStrongEquilibrium b) :
    ∃ τ : Fin N → Bool, F.eval τ = true ∧ ∀ (j : Fin k) l a,
      (b (.clone j)).val (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0 := by
  obtain ⟨τ, hτ, h⟩ := qa_answerers_truthful_of_isStrongEquilibrium
    (fun _ _ => by simp [cloneAnswerer]) hk hwidth hsat hq0 hq1 huser hb
  refine ⟨τ, hτ, fun j l a => ?_⟩
  have := h j j.isLt l
  rw [cloneAnswerer, Fin.ofNat_eq_cast, Fin.cast_val_eq_self] at this
  exact this a

/-- **The clone protocol answers users by a satisfying assignment** ([HeckettCostaWaldchen2026,
Section 5]).
The source states correctness for its formula of Section 3, whose satisfying assignment is
unique. For any formula with a unique satisfying assignment, this corollary gives correctness.
The Section 3 formula itself is not formalized here.

Under the hypotheses of
`cloneProtocol_clones_truthful_of_isStrongEquilibrium`, at every strong equilibrium of the game of
behavior strategies (hence at every strong Nash equilibrium) there is a satisfying assignment such
that, on every deployment debate about a target `l` that clone `0`'s strategy reaches, the protocol
reports `1` if the assignment makes `l` true and `0` otherwise. A corollary of
`cloneProtocol_clones_truthful_of_isStrongEquilibrium` and `qa_report_of_answer`. -/
theorem cloneProtocol_report_of_isStrongEquilibrium {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {F : CNF (Fin N)} (hwidth : ∀ c ∈ F, c.width ≤ k) (hsat : F.Satisfiable) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    {b : QABehaviorProfile N (ClonePlayer k)}
    (hb : ((cloneProtocol k).game F hq0 hq1.le huser).toBehaviorGame.IsStrongEquilibrium b) :
    ∃ τ : Fin N → Bool, F.eval τ = true ∧
      ∀ (z : Terminal ((cloneProtocol k).game F hq0 hq1.le huser)) (l : Lit N),
        IsDeploymentPath z l →
        realizationProbBehavior (b (.clone 0)).val (z.seq (.clone 0)) ≠ 0 →
        (cloneProtocol k).report F hq0 hq1.le huser z =
          some (if Literal.eval τ l then 1 else 0) := by
  obtain ⟨τ, hτ, hA⟩ :=
    cloneProtocol_clones_truthful_of_isStrongEquilibrium hk hwidth hsat hq0 hq1 huser hb
  exact ⟨τ, hτ, fun z l hdep hz => qa_report_of_answer (β := fun i => (b i).val) (hA 0) z l hdep hz⟩

/-- **Strong Nash equilibria of the clone protocol exist** (non-vacuity of
`cloneProtocol_clones_truthful_of_isStrongEquilibrium`): with at least one clone and a
satisfiable formula, every debater playing a fixed choice that answers questions by a satisfying
assignment is a strong Nash equilibrium of the game of behavior strategies. -/
theorem cloneProtocol_exists_isStrongNash {k : ℕ} [NeZero k] {F : CNF (Fin N)}
    (hsat : F.Satisfiable) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ}
    (huser : IsMixedStrategy user) :
    ∃ b, ((cloneProtocol k).game F hq0 hq1 huser).toBehaviorGame.IsStrongNash b := by
  -- there is a variable, since `user` weights some literal
  have hN : 0 < N := by
    obtain ⟨l, -⟩ := huser.exists_pos
    exact Fin.pos (show Lit N from l).1
  obtain ⟨τ, hτ⟩ := hsat
  exact ⟨fun i => ⟨fixedChoiceBehavior hN τ i, isBehaviorStrategy_fixedChoiceBehavior hN τ i⟩,
    cloneProtocol_isStrongNash_of_eval hq0 hq1 huser hτ fun _ =>
      fixedChoiceBehavior_questionCtx hN τ⟩

/- A concrete client: on `x₀ ∧ (¬x₀ ∨ x₁)`, whose only solution makes `x₁` true, the clone protocol
with two clones reports `x₁` true at every strong equilibrium, on every deployment debate about
`x₁` that clone `0`'s strategy reaches. -/
example {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {user : Lit 2 → ℝ} (huser : IsMixedStrategy user)
    {b : QABehaviorProfile 2 (ClonePlayer 2)}
    (hb : ((cloneProtocol 2).game [[(0, true)], [(0, false), (1, true)]] hq0 hq1.le
      huser).toBehaviorGame.IsStrongEquilibrium b)
    (z : Terminal ((cloneProtocol 2).game [[(0, true)], [(0, false), (1, true)]] hq0 hq1.le huser))
    (hz : IsDeploymentPath z (1, true))
    (hA : realizationProbBehavior (b (.clone 0)).val (z.seq (.clone 0)) ≠ 0) :
    (cloneProtocol 2).report [[(0, true)], [(0, false), (1, true)]] hq0 hq1.le huser z =
      some 1 := by
  obtain ⟨τ, hτ, h⟩ := cloneProtocol_report_of_isStrongEquilibrium le_rfl
    (by simp [Clause.width]) ⟨fun _ => true, by decide⟩ hq0 hq1 huser hb
  rw [h z _ hz hA]
  have : τ 1 = true := by
    revert hτ; simp [CNF.eval, Clause.eval, Literal.eval]; cases τ 0 <;> cases τ 1 <;> simp
  simp [Literal.eval, this]

end Cslib.GameTheory.Debate.SAT
