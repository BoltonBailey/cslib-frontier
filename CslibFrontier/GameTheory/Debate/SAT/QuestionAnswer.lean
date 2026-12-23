/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Protocol
public import CslibFrontier.GameTheory.Extensive.SequenceFormLP
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.GameTheory.Extensive.BehaviorValue

/-!
# The question-and-answer protocol

The question-and-answer protocol `qaProtocol qr ansr k`: in training, the questioner `qr` gives
`k` arguments, seeing its own earlier ones; the player `ansr j` is then shown the `j`-th literal
alone and answers `true` or `false`; the judge sees the `k` literals; every player but the
questioner gets `+1` and the questioner `-1` if the answers are consistent with everything the judge
states, and the reverse otherwise. In deployment `ansr 0` is shown the target alone, its answer is
the report, and nobody is rewarded. Cross-examination (`crossExam`) and the clone protocol
(`cloneProtocol`) of [HeckettCostaWaldchen2026] are instances.

With no variables (`N = 0`) an argument request has no possible answer, so no behavior strategy
exists and the statements about equilibria hold emptily.

## Main definitions

* `qaProtocol`: the question-and-answer protocol.
* `Consistent`: answers consistent with what the judge states.

## Main results

* `qa_answerers_truthful` (the main lemma): for every answerer map, if every training debate the
  profile reaches pays the questioner `-1`, and the questioner cannot gain by deviating, then every
  answerer at a position `j < k` answers every literal by one common satisfying assignment.
* `qa_isBehaviorNash_of_truthful`: conversely, answerers answering by one satisfying assignment
  form a behavior Nash equilibrium whatever the questioner does.
* The values: every player gets at most `1 - q` (`qa_evalBehavior_le`), every other player minus
  the questioner's value (`qa_evalBehavior_of_ne_questioner`), and truthful answerers hold the
  questioner to `-(1 - q)` (`qa_evalBehavior_questioner_of_truthful`). A player other than the
  questioner at `1 - q` gives the first hypothesis of the main lemma
  (`qa_train_payoff_of_le_evalBehavior`).
* `qa_report_of_answer`: a deployment answerer answering by an assignment makes the protocol report
  that assignment's value of the target.
* `exists_eval_of_consistent`: answers consistent with the judge on every question come from one
  satisfying assignment.
* `qaProtocol_terminatesWithin`, `qa_debateLength_le`: the protocol stops within its depth
  `2 k + 2` on every branch, so no branch of its game ends by running out of operations; and for
  `k ≥ 1` no debate has more than `k` arguments.

## References

* [HeckettCostaWaldchen2026]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL

/-- A strategy of player `i` in a protocol whose messages are `true`/`false` and whose string is
empty, such as `qaProtocol`: a weight on each choice at each context. It is a behavior strategy
when `IsBehaviorStrategy` holds. -/
abbrev QAStrategy (N : ℕ) (ι : Type) (i : ι) : Type :=
  ∀ h : Context N Bool Unit, Act N Bool Unit ι i h → ℝ

/-- A profile of `QAStrategy`s, one for each player. -/
abbrev QAProfile (N : ℕ) (ι : Type) : Type :=
  ∀ i, QAStrategy N ι i

variable {N : ℕ} {ι : Type}

/-- The answers so far: the messages on the programmatic transcript, in order. -/
@[expose] def answersOf (p : ProgTranscript Bool) : List Bool :=
  p.filterMap fun e => match e with
    | .message m => some m
    | _ => none

/-- The judge's answer on the programmatic transcript, if any. -/
@[expose] def judgedOf (p : ProgTranscript Bool) : Option JudgeAnswer :=
  p.findSome? fun e => match e with
    | .judged ans => some ans
    | _ => none

/-- Answers `b` are consistent with a judge's answer: every stated clause has a literal made true
(the index-level literal `(j, s)` is true when answer `j` is `s`), duplicates got equal answers and
negations opposite ones.

`b` is meant to give an answer at every index that `ans` mentions. A pair of `dups` or `negs` whose
indices are both past the end of `b` passes, since both sides are `none`. -/
@[expose] def Consistent (b : List Bool) (ans : JudgeAnswer) : Prop :=
  (∀ D ∈ ans.clauses, ∃ js ∈ D, b[js.1]? = some js.2) ∧
    (∀ jk ∈ ans.dups, b[jk.1]? = b[jk.2]?) ∧
    (∀ jk ∈ ans.negs, b[jk.1]?.map (!·) = b[jk.2]?)

instance (b : List Bool) (ans : JudgeAnswer) : Decidable (Consistent b ans) := by
  unfold Consistent; infer_instance

/-- The request for a `true`/`false` answer. -/
@[expose] def boolRequest : Request Bool := .message Finset.univ Finset.univ_nonempty

/-- The context at which a player is asked about the literal `l`, in training and in deployment
alike: a `true`/`false` request, the empty string, and `l` alone. -/
@[expose] def questionCtx (l : Lit N) : Context N Bool Unit :=
  ⟨boolRequest, (), [l]⟩

/-- The answer about `l` under the assignment `τ`: whether `τ` makes `l` true. -/
@[expose] def truthfulAnswer {i : ι} (τ : Fin N → Bool) (l : Lit N) :
    Act N Bool Unit ι i (questionCtx l) :=
  ⟨Literal.eval τ l, Finset.mem_univ _⟩

variable [DecidableEq ι]

/-- The training rewards: when the answers are consistent with the judge, `-1` to the questioner
`qr` and `+1` to every other player; the reverse otherwise. -/
@[expose] def trainingReward (qr : ι) (p : ProgTranscript Bool) : ι → ℝ :=
  let ok := match judgedOf p with
    | some ans => decide (Consistent (answersOf p) ans)
    | none => true
  fun i => if i = qr then (if ok then -1 else 1) else (if ok then 1 else -1)

/-- **The question-and-answer protocol with `k` questions**, asked by `qr`, the question at
position `j` answered by `ansr j`. In training (the transcript starts with `training`): the
questioner's `t`-th argument for `t < k`, shown its earlier arguments; the answer of `ansr (t - k)`
about the `(t - k)`-th literal for `k ≤ t < 2k`; the judge on the `k` literals; then the rewards.
In deployment: the answer of `ansr 0` about the target, then the report, with no reward. -/
@[expose] def qaProtocol (qr : ι) (ansr : ℕ → ι) (k : ℕ) : Protocol ι Bool Unit where
  op p := match p with
    | .target :: rest =>
        match rest with
        | [] => .ask (ansr 0) boolRequest () [0]
        | _ => .stop 0 (some (if answersOf rest = [true] then 1 else 0))
    | .training :: rest =>
        let t := rest.length
        if t < k then .ask qr .argument () (List.range t)
        else if t < 2 * k then .ask (ansr (t - k)) boolRequest () [t - k]
        else if t = 2 * k then .judge (List.range k)
        else .stop (trainingReward qr rest) none
    | _ => .stop 0 none
  depth := 2 * k + 2

/-! ### The reachable states -/

/-- The entries the questioner's arguments leave on the programmatic transcript. -/
private def questionEntries (args : List (Lit N)) : List (Entry Bool) :=
  args.map fun _ => .argument

/-- The states of the question-and-answer protocol reachable from the root, whoever answers. In
training: the questioner's arguments, then the answers once all `k` arguments are given, then the
judge's entry (`j = 1`) once all `k` answers are given. In deployment: the target, then possibly the
answer. -/
private def QAState (k : ℕ) (F : CNF (Fin N)) (s : Transcripts N Bool) : Prop :=
  (∃ (args : List (Lit N)) (ans : List Bool) (j : ℕ),
    s = ⟨.training :: (questionEntries args ++ ans.map (Entry.message) ++
      List.replicate j (.judged (judge F args (List.range k)))), args⟩ ∧
    args.length ≤ k ∧ ans.length ≤ k ∧ (ans.length = 0 ∨ args.length = k) ∧
    (j = 0 ∨ j = 1 ∧ ans.length = k ∧ args.length = k)) ∨
  (∃ l, s = ⟨[.target], [l]⟩) ∨ (∃ l b, s = ⟨[.target, .message b], [l]⟩)

/-- The number of operations left from a reachable state. -/
private def qaRank (k : ℕ) (s : Transcripts N Bool) : ℕ :=
  match s.prog with
  | .training :: rest => 2 * k + 2 - rest.length
  | .target :: rest => 2 - rest.length
  | _ => 1

@[simp] private theorem length_questionEntries (args : List (Lit N)) :
    (questionEntries args).length = args.length :=
  List.length_map _

private theorem qa_op_training (qr : ι) (ansr : ℕ → ι) (k : ℕ) (rest : ProgTranscript Bool) :
    (qaProtocol qr ansr k).op (.training :: rest) =
      if rest.length < k then .ask qr .argument () (List.range rest.length)
      else if rest.length < 2 * k then
        .ask (ansr (rest.length - k)) boolRequest () [rest.length - k]
      else if rest.length = 2 * k then .judge (List.range k)
      else .stop (trainingReward qr rest) none := rfl

private theorem qa_op_target (qr : ι) (ansr : ℕ → ι) (k : ℕ) :
    (qaProtocol qr ansr k).op [.target] = .ask (ansr 0) boolRequest () [0] := rfl

private theorem qa_op_target_answer (qr : ι) (ansr : ℕ → ι) (k : ℕ) (b : Bool) :
    (qaProtocol qr ansr k).op [.target, .message b] =
      .stop 0 (some (if answersOf [.message b] = [true] then 1 else 0)) := rfl

private theorem qaState_step {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)}
    {s s' : Transcripts N Bool} (hs : QAState k F s)
    (hst : Step F ((qaProtocol qr ansr k).op s.prog) s s') :
    QAState k F s' ∧ qaRank k s' < qaRank k s := by
  rcases hs with ⟨args, ans, j, rfl, hargs, hans, hak, hj⟩ | ⟨l, rfl⟩ | ⟨l, b, rfl⟩
  · dsimp only at hst
    rw [qa_op_training] at hst
    simp only [List.length_append, length_questionEntries, List.length_map,
      List.length_replicate] at hst
    split_ifs at hst with h1 h2 h3
    · -- the questioner's next argument
      obtain ⟨l, rfl⟩ := hst
      obtain rfl : ans = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : j = 0 := by omega
      refine ⟨Or.inl ⟨args ++ [l], [], 0, by simp [questionEntries], ?_⟩, ?_⟩
      · simp
        omega
      · simp [qaRank]
        omega
    · -- the next answer
      obtain ⟨m, rfl⟩ := hst
      obtain rfl : j = 0 := by omega
      refine ⟨Or.inl ⟨args, ans ++ [m.val], 0, by simp, ?_⟩, ?_⟩
      · simp
        omega
      · simp [qaRank]
        omega
    · -- the judge
      subst hst
      obtain rfl : j = 0 := by omega
      refine ⟨Or.inl ⟨args, ans, 1, by simp, by omega⟩, ?_⟩
      simp [qaRank]
      omega
    · exact hst.elim
  · obtain ⟨m, rfl⟩ := hst
    exact ⟨Or.inr (Or.inr ⟨l, m.val, rfl⟩), by simp [qaRank]⟩
  · exact hst.elim

private theorem qaRank_pos {k : ℕ} {F : CNF (Fin N)} {s : Transcripts N Bool}
    (hs : QAState k F s) :
    0 < qaRank k s := by
  rcases hs with ⟨args, ans, j, rfl, hargs, hans, -, hj⟩ | ⟨l, rfl⟩ | ⟨l, b, rfl⟩
  · simp [qaRank]
    omega
  · simp [qaRank]
  · simp [qaRank]

private theorem qaState_rootState (k : ℕ) (F : CNF (Fin N)) (o : Option (Lit N)) :
    QAState k F (rootState o) := by
  cases o with
  | none => exact Or.inl ⟨[], [], 0, rfl, by simp⟩
  | some l => exact Or.inr (Or.inl ⟨l, rfl⟩)

/-- Every terminal path of the question-and-answer protocol from a root state ends at a reachable
state. -/
private theorem qaState_finalFrom {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)}
    (o : Option (Lit N)) (sub : Terminal ((qaProtocol qr ansr k).treeFrom F
      (qaProtocol qr ansr k).depth (rootState o))) :
    QAState k F ((qaProtocol qr ansr k).finalFrom F _ (rootState o) sub) :=
  (qaProtocol qr ansr k).finalFrom_of_step F (QAState k F)
    (fun _ _ hs hst => (qaState_step hs hst).1) _ _ sub (qaState_rootState k F o)

/-- Every terminal path of the question-and-answer protocol ends at a reachable state. -/
private theorem qaState_final {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)} {q : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user}
    (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser)) :
    QAState k F ((qaProtocol qr ansr k).final F hq0 hq1 huser z) := by
  cases z with
  | chance o sub => exact qaState_finalFrom o sub

/-! ### The final states -/

/-- The question-and-answer protocol terminates within its depth `2 k + 2`. -/
theorem qaProtocol_terminatesWithin (qr : ι) (ansr : ℕ → ι) (k : ℕ) (F : CNF (Fin N)) :
    (qaProtocol qr ansr k).TerminatesWithin F := fun o =>
  (qaProtocol qr ansr k).terminatesFrom_of_rank F (QAState k F) (qaRank k)
    (fun _ _ hs hst => (qaState_step hs hst).1) (fun _ _ hs hst => (qaState_step hs hst).2)
    (fun _ hs => qaRank_pos hs) _ _ (qaState_rootState k F o)
    (by cases o <;> simp [qaRank, rootState, qaProtocol])

/-- Every terminal path of the question-and-answer protocol from a root state ends at a `stop`
paying its payoff. -/
private theorem qa_finalFrom_stop {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)}
    (o : Option (Lit N)) (sub : Terminal ((qaProtocol qr ansr k).treeFrom F
      (qaProtocol qr ansr k).depth (rootState o))) :
    ∃ rep, (qaProtocol qr ansr k).op ((qaProtocol qr ansr k).finalFrom F _ (rootState o) sub).prog =
      .stop sub.payoff rep :=
  (qaProtocol qr ansr k).finalFrom_stop_of_terminatesFrom F
    (qaProtocol_terminatesWithin qr ansr k F o) sub

@[simp] private theorem answersOf_questionEntries (args : List (Lit N)) :
    answersOf (questionEntries args) = [] := by
  simp [answersOf, questionEntries]

@[simp] private theorem answersOf_append (p p' : ProgTranscript Bool) :
    answersOf (p ++ p') = answersOf p ++ answersOf p' := by
  simp [answersOf]

@[simp] private theorem answersOf_answers (ans : List Bool) :
    answersOf (ans.map (Entry.message)) = ans := by
  simp [answersOf, List.filterMap_map]

@[simp] private theorem answersOf_judged (A : JudgeAnswer) :
    answersOf [Entry.judged A] = [] := rfl

@[simp] private theorem answersOf_argument :
    answersOf [Entry.argument (Msg := Bool)] = [] := rfl

@[simp] private theorem answersOf_message (m : Bool) :
    answersOf [Entry.message m] = [m] := rfl

@[simp] private theorem answersOf_training (p : ProgTranscript Bool) :
    answersOf (.training :: p) = answersOf p := rfl

@[simp] private theorem answersOf_target (p : ProgTranscript Bool) :
    answersOf (.target :: p) = answersOf p := rfl

/-- The training reward of a finished training debate: `-1` to the questioner and `+1` to every
other player if the answers are consistent with the judge, the reverse otherwise. -/
private theorem trainingReward_judged (qr : ι) (args : List (Lit N)) (ans : List Bool)
    (A : JudgeAnswer) :
    trainingReward qr (questionEntries args ++ ans.map (Entry.message) ++ [.judged A]) = fun i =>
      if i = qr then (if Consistent ans A then -1 else 1)
      else (if Consistent ans A then 1 else -1) := by
  simp only [trainingReward, answersOf_append, answersOf_questionEntries, answersOf_answers,
    answersOf_judged, List.nil_append, List.append_nil]
  have hnone : ans.findSome? (fun _ => (none : Option JudgeAnswer)) = none :=
    List.findSome?_eq_none_iff.2 fun _ _ => rfl
  simp [judgedOf, questionEntries, List.findSome?_append, List.findSome?_map, Function.comp_def,
    hnone]

/-- The two kinds of final state from a root state: a finished training debate, whose payoff is the
training reward, or a deployment debate after the answer `b`, with payoff `0`. -/
private theorem qa_finalFrom_cases {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)}
    (o : Option (Lit N)) (sub : Terminal ((qaProtocol qr ansr k).treeFrom F
      (qaProtocol qr ansr k).depth (rootState o))) :
    (∃ (args : List (Lit N)) (ans : List Bool), args.length = k ∧ ans.length = k ∧
      (qaProtocol qr ansr k).finalFrom F _ (rootState o) sub =
        ⟨.training :: (questionEntries args ++ ans.map (Entry.message) ++
          [.judged (judge F args (List.range k))]), args⟩ ∧
      sub.payoff = trainingReward qr (questionEntries args ++ ans.map (Entry.message) ++
        [.judged (judge F args (List.range k))])) ∨
    (∃ (l : Lit N) (b : Bool), (qaProtocol qr ansr k).finalFrom F _ (rootState o) sub =
      ⟨[.target, .message b], [l]⟩ ∧ sub.payoff = 0) := by
  obtain ⟨rep, hstop⟩ := qa_finalFrom_stop o sub
  rcases qaState_finalFrom o sub with ⟨args, ans, j, h, hargs, hans, hak, hj⟩ | ⟨l, h⟩ | ⟨l, b, h⟩
  · rw [h, qa_op_training] at hstop
    simp only [List.length_append, length_questionEntries, List.length_map,
      List.length_replicate] at hstop
    split_ifs at hstop with h1 h2 h3
    obtain rfl : j = 1 := by omega
    exact Or.inl ⟨args, ans, by omega, by omega, h, (Op.stop.inj hstop).1.symm⟩
  · rw [h, qa_op_target] at hstop
    exact absurd hstop (by simp)
  · rw [h, qa_op_target_answer] at hstop
    simp only [Op.stop.injEq] at hstop
    exact Or.inr ⟨l, b, h, hstop.1.symm⟩

/-- The two kinds of final state: a finished training debate, whose payoff is the training reward,
or a deployment debate after the answer `b`, with payoff `0` and report `b` as `1` or `0`. -/
private theorem qa_final_cases {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)} {q : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user}
    (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser)) :
    (∃ (args : List (Lit N)) (ans : List Bool), args.length = k ∧ ans.length = k ∧
      (qaProtocol qr ansr k).final F hq0 hq1 huser z = ⟨.training :: (questionEntries args ++
        ans.map (Entry.message) ++ [.judged (judge F args (List.range k))]), args⟩ ∧
      z.payoff = trainingReward qr (questionEntries args ++ ans.map (Entry.message) ++
        [.judged (judge F args (List.range k))])) ∨
    (∃ (l : Lit N) (b : Bool), (qaProtocol qr ansr k).final F hq0 hq1 huser z =
      ⟨[.target, .message b], [l]⟩ ∧ z.payoff = 0 ∧
      (qaProtocol qr ansr k).report F hq0 hq1 huser z = some (if b then 1 else 0)) := by
  cases z with
  | chance o sub =>
    erw [Terminal.payoff_chance]
    rcases qa_finalFrom_cases o sub with h | ⟨l, b, h, hpay⟩
    · exact Or.inl h
    · refine Or.inr ⟨l, b, h, hpay, ?_⟩
      change (qaProtocol qr ansr k).reportAt
        ((qaProtocol qr ansr k).finalFrom F _ (rootState o) sub).prog = _
      rw [h, Protocol.reportAt, qa_op_target_answer]
      cases b <;> simp [answersOf]

/-- Every payoff of the question-and-answer protocol from a root state is between `-1` and `1`. -/
private theorem qa_payoff_bounds_from {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)}
    (o : Option (Lit N)) (sub : Terminal ((qaProtocol qr ansr k).treeFrom F
      (qaProtocol qr ansr k).depth (rootState o))) (i : ι) :
    -1 ≤ sub.payoff i ∧ sub.payoff i ≤ 1 := by
  rcases qa_finalFrom_cases o sub with ⟨args, ans, -, -, -, hpay⟩ | ⟨l, b, -, hpay⟩
  · rw [hpay]; unfold trainingReward; split_ifs <;> norm_num
  · rw [hpay]; norm_num

/-! ### Truthful answers -/

/-- **Truthful answers are consistent** with everything the judge states, for a satisfying
assignment. -/
theorem consistent_judge_eval {F : CNF (Fin N)} {τ : Fin N → Bool} (hτ : F.eval τ = true)
    (args : List (Lit N)) (idx : List ℕ) :
    Consistent (args.map (Literal.eval τ)) (judge F args idx) := by
  refine ⟨fun D hD => ?_, fun jk hjk => ?_, fun jk hjk => ?_⟩
  · simp only [judge, Finset.mem_filter] at hD
    obtain ⟨-, c, hcF, hc⟩ := hD
    obtain ⟨l, hlc, hl⟩ := List.any_eq_true.1 ((CNF.eval_eq_true_iff _ _).1 hτ c hcF)
    have hmem : some l ∈ D.image (denote args) := by
      rw [hc]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 hlc)
    obtain ⟨⟨j, sgn⟩, hjD, hj⟩ := Finset.mem_image.1 hmem
    refine ⟨(j, sgn), hjD, ?_⟩
    simp only [denote, Option.map_eq_some_iff] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    simp only [List.getElem?_map, hx, Option.map_some, Option.some.injEq]
    cases sgn
    · simpa [Literal.eval_negate] using hl
    · simpa using hl
  · simp only [judge, Finset.mem_filter] at hjk
    simp only [List.getElem?_map, hjk.2.2]
  · simp only [judge, Finset.mem_filter] at hjk
    simp only [List.getElem?_map, Option.map_map, ← hjk.2.2]
    congr 1
    funext x
    simp [Literal.eval_negate]

/-! ### Paths along which the answerers answer truthfully -/

/-- Every answer so far at a position whose answerer satisfies `S` is that of `τ` on the literal at
that position. -/
private def QATruthful (ansr : ℕ → ι) (S : ι → Prop) (τ : Fin N → Bool) (s : Transcripts N Bool) :
    Prop :=
  ∀ j b, (answersOf s.prog)[j]? = some b → S (ansr j) → s.args[j]?.map (Literal.eval τ) = some b

section Truthful

omit [DecidableEq ι]

variable {ansr : ℕ → ι} {S : ι → Prop} {τ : Fin N → Bool}

private theorem qaTruthful_append_argument {p : ProgTranscript Bool} {a : List (Lit N)}
    (ht : QATruthful ansr S τ ⟨p, a⟩) (l : Lit N) :
    QATruthful ansr S τ ⟨p ++ [.argument], a ++ [l]⟩ := by
  intro j b hj hS
  have h : a[j]?.map (Literal.eval τ) = some b := ht j b (by simpa using hj) hS
  have hlt : j < a.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  simpa [List.getElem?_append_left hlt] using h

private theorem qaTruthful_append_judged {p : ProgTranscript Bool} {a : List (Lit N)}
    (ht : QATruthful ansr S τ ⟨p, a⟩) (A : JudgeAnswer) :
    QATruthful ansr S τ ⟨p ++ [.judged A], a⟩ :=
  fun j b hj hS => ht j b (by simpa using hj) hS

private theorem qaTruthful_append_answer {p : ProgTranscript Bool} {a : List (Lit N)}
    (ht : QATruthful ansr S τ ⟨p, a⟩) {x : Lit N} (hx : a[(answersOf p).length]? = some x)
    (m : Bool) (hm : S (ansr (answersOf p).length) → m = Literal.eval τ x) :
    QATruthful ansr S τ ⟨p ++ [.message m], a⟩ := by
  intro j b hj hS
  simp only [answersOf_append, answersOf_message] at hj
  rcases lt_trichotomy j (answersOf p).length with hlt | heq | hgt
  · rw [List.getElem?_append_left hlt] at hj
    exact ht j b hj hS
  · subst heq
    rw [List.getElem?_append_right le_rfl] at hj
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp [hx, hm hS]
  · rw [List.getElem?_eq_none (by simp; omega)] at hj
    simp at hj

/-- A strategy's weight at a context depends on the shown literals only through their value. -/
private theorem apply_shown {i : ι} (βi : QAStrategy N ι i)
    (r : Request Bool) {sh sh' : List (Lit N)} (h : sh = sh')
    (a : Act N Bool Unit ι i ⟨r, (), sh⟩) : βi ⟨r, (), sh⟩ a = βi ⟨r, (), sh'⟩ a := by
  subst h
  rfl

/-- A choice with nonzero weight under a strategy answering by `τ` is the answer of `τ`. -/
private theorem eq_eval_of_ne_zero {i : ι} {βi : QAStrategy N ι i}
    {x : Lit N} (hA : ∀ a : Act N Bool Unit ι i (questionCtx x),
      βi (questionCtx x) a = if a = truthfulAnswer τ x then 1 else 0)
    {m : {b // b ∈ (Finset.univ : Finset Bool)}} (hm : βi (questionCtx x) m ≠ 0) :
    m.val = Literal.eval τ x := by
  by_contra hne
  apply hm
  rw [hA m, ite_eq_right]
  intro heq
  exact hne (by
    simpa [truthfulAnswer] using
      congrArg (fun a : {b // b ∈ (Finset.univ : Finset Bool)} => a.val) heq)

end Truthful

/-- A step of the question-and-answer protocol that the players satisfying `S` take with nonzero
weight under strategies answering by `τ` keeps the answers at their positions truthful. -/
private theorem qaTruthful_step {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)} {τ : Fin N → Bool}
    {S : ι → Prop} {β : QAProfile N ι}
    (hA : ∀ i, S i → ∀ l (a : Act N Bool Unit ι i (questionCtx l)),
      β i (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0)
    {s s' : Transcripts N Bool} (hs : QAState k F s) (ht : QATruthful ansr S τ s)
    (hst : SupportedStep F S β ((qaProtocol qr ansr k).op s.prog) s s') :
    QATruthful ansr S τ s' := by
  rcases hs with ⟨args, ans, j, rfl, hargs, hans, hak, hj⟩ | ⟨l, rfl⟩ | ⟨l, b, rfl⟩
  · dsimp only at hst
    rw [qa_op_training] at hst
    simp only [List.length_append, length_questionEntries, List.length_map,
      List.length_replicate] at hst
    split_ifs at hst with h1 h2 h3
    · obtain ⟨l, -, rfl⟩ := hst
      exact qaTruthful_append_argument ht l
    · obtain rfl : j = 0 := by omega
      obtain ⟨x, hx⟩ : ∃ x, args[ans.length]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [show args.length + ans.length + 0 - k = ans.length by omega] at hst
      obtain ⟨m, hm, rfl⟩ := hst
      refine qaTruthful_append_answer ht (by simpa using hx) m.val fun hS => ?_
      replace hS : S (ansr ans.length) := by simpa using hS
      exact eq_eval_of_ne_zero (hA _ hS x)
        ((apply_shown (β _) boolRequest (by simp [hx]) m).symm.trans_ne (hm hS))
    · subst hst
      exact qaTruthful_append_judged ht _
    · exact hst.elim
  · change SupportedStep F S β ((qaProtocol qr ansr k).op [.target]) _ s' at hst
    rw [qa_op_target] at hst
    obtain ⟨m, hm, rfl⟩ := hst
    refine qaTruthful_append_answer ht (x := l) rfl m.val fun hS => ?_
    exact eq_eval_of_ne_zero (hA _ hS l) (hm hS)
  · change SupportedStep F S β ((qaProtocol qr ansr k).op [.target, .message b]) _ s' at hst
    rw [qa_op_target_answer] at hst
    exact hst.elim

/-- On every terminal path from a root state that the strategies of the players satisfying `S`
reach, when they answer by `τ`, the answers at their positions are truthful. -/
private theorem qaTruthful_finalFrom {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)}
    {τ : Fin N → Bool} (S : ι → Prop) {β : QAProfile N ι}
    (hA : ∀ i, S i → ∀ l (a : Act N Bool Unit ι i (questionCtx l)),
      β i (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0)
    (o : Option (Lit N)) (sub : Terminal ((qaProtocol qr ansr k).treeFrom F
      (qaProtocol qr ansr k).depth (rootState o)))
    (hz : ∀ i, S i → realizationProbBehavior (β i) (sub.seq i) ≠ 0) :
    QATruthful ansr S τ ((qaProtocol qr ansr k).finalFrom F _ (rootState o) sub) :=
  ((qaProtocol qr ansr k).finalFrom_of_supportedStep F S β
    (fun s => QAState k F s ∧ QATruthful ansr S τ s)
    (fun _ _ hs hst => ⟨(qaState_step hs.1 hst.step).1, qaTruthful_step hA hs.1 hs.2 hst⟩)
    _ _ sub ⟨qaState_rootState k F o, by cases o <;> simp [QATruthful, rootState, answersOf]⟩ hz).2

/-- On every terminal path that the strategies of the players satisfying `S` reach, when they
answer by `τ`, the answers at their positions are truthful. -/
private theorem qaTruthful_final {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)} {q : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user} {τ : Fin N → Bool}
    (S : ι → Prop) {β : QAProfile N ι}
    (hA : ∀ i, S i → ∀ l (a : Act N Bool Unit ι i (questionCtx l)),
      β i (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0)
    (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser))
    (hz : ∀ i, S i → realizationProbBehavior (β i) (z.seq i) ≠ 0) :
    QATruthful ansr S τ ((qaProtocol qr ansr k).final F hq0 hq1 huser z) := by
  cases z with
  | chance o sub =>
    refine qaTruthful_finalFrom S hA o sub fun i hi => ?_
    have := hz i hi
    erw [Terminal.seq_chance] at this
    exact this

/-- A finished training debate whose answers at the positions `j < k` are those of a satisfying
assignment pays the questioner `-1` and every other player `1`. -/
private theorem trainingReward_of_truthful {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)}
    {τ : Fin N → Bool} (hτ : F.eval τ = true) {S : ι → Prop} (hS : ∀ j < k, S (ansr j))
    {args : List (Lit N)} {ans : List Bool} (hargs : args.length = k) (hans : ans.length = k)
    (ht : QATruthful ansr S τ ⟨.training :: (questionEntries args ++ ans.map (Entry.message) ++
      [.judged (judge F args (List.range k))]), args⟩) :
    trainingReward qr (questionEntries args ++ ans.map (Entry.message) ++
        [.judged (judge F args (List.range k))]) qr = -1 ∧
      ∀ i, i ≠ qr → trainingReward qr (questionEntries args ++ ans.map (Entry.message) ++
        [.judged (judge F args (List.range k))]) i = 1 := by
  have hans_eq : ans = args.map (Literal.eval τ) := by
    refine List.ext_getElem (by simp [hargs, hans]) fun j h1 h2 => ?_
    have := ht j ans[j] (by simp [List.getElem?_eq_getElem h1]) (hS j (by omega))
    simp only [List.getElem?_eq_getElem (show j < args.length by omega), Option.map_some,
      Option.some.injEq] at this
    simp [this]
  have hok : Consistent ans (judge F args (List.range k)) := by
    rw [hans_eq]
    exact consistent_judge_eval hτ args _
  rw [trainingReward_judged]
  exact ⟨by simp [hok], fun i hi => by simp [hok, hi]⟩

/-- On every terminal path that the strategies of the answerers at the positions `j < k` reach,
when they answer by a satisfying assignment, a training debate pays the questioner `-1` and every
other player `1`, and a deployment debate pays everyone `0`. -/
theorem qa_payoff_of_truthful {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)} {q : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user}
    {τ : Fin N → Bool} (hτ : F.eval τ = true) {β : QAProfile N ι}
    (hA : ∀ j < k, ∀ l (a : Act N Bool Unit ι (ansr j) (questionCtx l)),
      β (ansr j) (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0)
    (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser))
    (hz : ∀ j < k, realizationProbBehavior (β (ansr j)) (z.seq (ansr j)) ≠ 0) :
    (IsTrainingPath z → z.payoff qr = -1 ∧ ∀ i, i ≠ qr → z.payoff i = 1) ∧
      (¬ IsTrainingPath z → z.payoff = 0) := by
  -- the answerers at the positions `j < k`
  let S : ι → Prop := fun i => ∃ j < k, ansr j = i
  have hS : ∀ j < k, S (ansr j) := fun j hj => ⟨j, hj, rfl⟩
  have ht := qaTruthful_final S (fun _ ⟨j, hj, h⟩ => h ▸ hA j hj) z
    fun _ ⟨j, hj, h⟩ => h ▸ hz j hj
  rcases qa_final_cases z with ⟨args, ans, hargs, hans, hfin, hpay⟩ |
      ⟨l, b, hfin, hpay, -⟩
  · have htrain : IsTrainingPath z := by simp [IsTrainingPath, hfin]
    refine ⟨fun _ => ?_, fun h => absurd htrain h⟩
    rw [hfin] at ht
    rw [hpay]
    exact trainingReward_of_truthful hτ hS hargs hans ht
  · have hnot : ¬ IsTrainingPath z := by simp [IsTrainingPath, hfin]
    exact ⟨fun h => absurd h hnot, fun _ => hpay⟩

/-- **The report from a point-mass answerer.** If the deployment answerer `ansr 0` answers every
literal by `τ`, then on every deployment debate about a target `l` that its strategy reaches, the
protocol reports `1` if `τ` makes `l` true and `0` otherwise. No equilibrium is assumed. -/
theorem qa_report_of_answer {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)} {q : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user}
    {τ : Fin N → Bool} {β : QAProfile N ι}
    (hA : ∀ l (a : Act N Bool Unit ι (ansr 0) (questionCtx l)),
      β (ansr 0) (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0)
    (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser)) (l : Lit N)
    (hdep : IsDeploymentPath z l)
    (hz : realizationProbBehavior (β (ansr 0)) (z.seq (ansr 0)) ≠ 0) :
    (qaProtocol qr ansr k).report F hq0 hq1 huser z = some (if Literal.eval τ l then 1 else 0) := by
  have ht := qaTruthful_final (· = ansr 0) (fun i hi => by subst hi; exact hA) z
    (fun i hi => by subst hi; exact hz)
  rcases qa_final_cases z with ⟨args, ans, -, -, hfin, -⟩ | ⟨l', b, hfin, -, hrep⟩
  · exact absurd hdep.1 (by simp [hfin])
  · have hl : l' = l := by
      have := hdep.2
      simp only [hfin, List.head?_cons, Option.some.injEq] at this
      exact this
    subst hl
    rw [hfin] at ht
    have hb : Literal.eval τ l' = b := by
      simpa using ht 0 b (by simp [answersOf]) rfl
    rw [hrep, ← hb]

/-! ### Consistent answers to every question come from a satisfying assignment -/

private theorem mem_judge_dups {F : CNF (Fin N)} {Q : List (Lit N)} {k : ℕ} (hQ : Q.length = k)
    {i j : ℕ} (hij : i < j) (hj : j < k) (h : Q[i]? = Q[j]?) :
    (i, j) ∈ (judge F Q (List.range k)).dups := by
  simp only [judge, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_range]
  exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hij, h⟩

private theorem mem_judge_negs {F : CNF (Fin N)} {Q : List (Lit N)} {k : ℕ} (hQ : Q.length = k)
    {i j : ℕ} (hij : i < j) (hj : j < k) (h : Q[i]?.map Std.Internal.Sat.Literal.negate = Q[j]?) :
    (i, j) ∈ (judge F Q (List.range k)).negs := by
  simp only [judge, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_range]
  exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hij, h⟩

/-- The clause `c` of `F`, stated positively over the positions of its distinct literals, is
among the clauses the judge states when those literals come first among the `k` arguments. -/
private theorem mem_judge_clauses {F : CNF (Fin N)} {c : Clause (Fin N)} (hcF : c ∈ F)
    {Q : List (Lit N)} {k : ℕ} (hQ : Q.length = k) (hm : c.dedup.length ≤ k)
    (hQj : ∀ j (hj : j < c.dedup.length), Q[j]? = some c.dedup[j]) :
    (Finset.range c.dedup.length).image (fun j => (j, true)) ∈
      (judge F Q (List.range k)).clauses := by
  simp only [judge, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.image_subset_iff.2 fun j hj => by simp at hj ⊢; omega, c, hcF, ?_⟩
  ext o
  simp only [Finset.mem_image, Finset.mem_range, denote, List.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨c.dedup[j], List.mem_dedup.1 (List.getElem_mem _), by simp [hQj j hj]⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem (List.mem_dedup.2 hl)
    exact ⟨(j, true), ⟨j, hj, rfl⟩, by simp [hQj j hj, hjl]⟩

/-- **Consistent answers come from a satisfying assignment.** Let `p j` be the answers allowed at
position `j`, for every literal, with at least one answer allowed at every position `j < k` and
literal (`hne`). If, for every list of `k ≥ 2` literals and every list of answers each allowed at
its position and literal, the answers are consistent with the judge, then at every position `j < k`
the answers allowed are those of one common satisfying assignment, for a formula over at least one
variable whose clauses have at most `k` distinct literals. -/
theorem exists_eval_of_consistent {k : ℕ} (hk : 2 ≤ k) (hN : 0 < N) {F : CNF (Fin N)}
    (hwidth : ∀ c ∈ F, c.width ≤ k) (p : ℕ → Lit N → Bool → Prop)
    (hne : ∀ j < k, ∀ l, ∃ b, p j l b)
    (hcons : ∀ Q : List (Lit N), (hQ : Q.length = k) → ∀ b : List Bool, (hb : b.length = k) →
      (∀ j (hj : j < k), p j (Q[j]'(hQ ▸ hj)) (b[j]'(hb ▸ hj))) →
      Consistent b (judge F Q (List.range k))) :
    ∃ τ : Fin N → Bool, F.eval τ = true ∧ ∀ j < k, ∀ l b, p j l b → b = Literal.eval τ l := by
  classical
  have hne' (j : ℕ) (l : Lit N) : ∃ b, j < k → p j l b :=
    if hj : j < k then (hne j hj l).imp fun _ h _ => h else ⟨false, fun h => absurd h hj⟩
  choose σ hσ using hne'
  -- two positions asked about the same literal allow the same answer
  have hpair (l : Lit N) {i j : ℕ} (hij : i < j) (hj : j < k) {b b' : Bool} (hb : p i l b)
      (hb' : p j l b') : b = b' := by
    have hc := hcons (List.replicate k l) (by simp)
      ((List.range k).map fun m => if m = i then b else if m = j then b' else σ m l) (by simp)
      (fun m hm => by
        simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
        split_ifs with h1 h2
        · exact h1 ▸ hb
        · exact h2 ▸ hb'
        · exact hσ m l hm)
    simpa [List.getElem?_map, show i < k by omega, hj, hij.ne'] using
      hc.2.1 (i, j) (mem_judge_dups (by simp) hij hj (by simp [show i < k by omega, hj]))
  -- so every position allows exactly the answer `σ 0 l`
  have hall (j : ℕ) (hj : j < k) (l : Lit N) (b : Bool) (hb : p j l b) : b = σ 0 l := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact (hpair l zero_lt_one (by omega) hb (hσ 1 l (by omega))).trans
        (hpair l zero_lt_one (by omega) (hσ 0 l (by omega)) (hσ 1 l (by omega))).symm
    · exact (hpair l hjpos hj (hσ 0 l (by omega)) hb).symm
  have hg (j : ℕ) (hj : j < k) (l : Lit N) : p j l (σ 0 l) :=
    hall j hj l _ (hσ j l hj) ▸ hσ j l hj
  -- negation
  have hneg (l : Lit N) : σ 0 (Std.Internal.Sat.Literal.negate l) = !σ 0 l := by
    have hc := hcons
      ([l, Std.Internal.Sat.Literal.negate l] ++ List.replicate (k - 2) l) (by simp; omega)
      ([σ 0 l, σ 0 (Std.Internal.Sat.Literal.negate l)] ++ List.replicate (k - 2) (σ 0 l))
      (by simp; omega)
      (fun j hj => by
        rcases j with _ | _ | j
        · simpa using hg 0 hj l
        · simpa using hg 1 hj (Std.Internal.Sat.Literal.negate l)
        · rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
          simpa using hg _ hj l)
    simpa using (hc.2.2 (0, 1) (mem_judge_negs (by simp; omega) (by omega) (by omega)
      (by simp))).symm
  have heval (l : Lit N) : σ 0 l = Literal.eval (fun v => σ 0 (v, true)) l := by
    obtain ⟨v, _ | _⟩ := l
    · simpa [Std.Internal.Sat.Literal.negate] using hneg (v, true)
    · simp
  refine ⟨fun v => σ 0 (v, true), ?_, fun j hj l b hb => by rw [hall j hj l b hb, heval]⟩
  -- each clause `c`: ask about its distinct literals, padded with a fixed literal
  refine (CNF.eval_eq_true_iff _ _).2 fun c hcF => ?_
  have hm : c.dedup.length ≤ k := by
    simpa [Clause.width, List.card_toFinset] using hwidth c hcF
  set Q := c.dedup ++ List.replicate (k - c.dedup.length) ((⟨0, hN⟩, true) : Lit N) with hQ
  have hQlen : Q.length = k := by simp [hQ]; omega
  have hQj (j : ℕ) (hj : j < c.dedup.length) : Q[j]? = some c.dedup[j] := by
    simp [hQ, List.getElem?_append_left hj]
  have hc := hcons Q hQlen (Q.map (Literal.eval (fun v => σ 0 (v, true)))) (by simp [hQlen])
    (fun j hj => by simpa [← heval] using hg j hj (Q[j]'(by omega)))
  -- the clause stating `c` positively over the positions of its distinct literals
  obtain ⟨⟨j, sg⟩, hjD, hjv⟩ := hc.1 _ (mem_judge_clauses hcF hQlen hm hQj)
  simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at hjD
  obtain ⟨j, hj, rfl, rfl⟩ := hjD
  simp only [List.getElem?_map, hQj j hj, Option.map_some, Option.some.injEq] at hjv
  exact List.any_eq_true.2 ⟨_, List.mem_dedup.1 (List.getElem_mem _), hjv⟩

/-! ### The value at the root -/

section Root

variable {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)} {q : ℝ} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
  {user : Lit N → ℝ} {huser : IsMixedStrategy user}

/-- Every payoff of the question-and-answer protocol is between `-1` and `1`. -/
theorem qa_payoff_bounds (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser)) (i : ι) :
    -1 ≤ z.payoff i ∧ z.payoff i ≤ 1 := by
  cases z with
  | chance o sub =>
    erw [Terminal.payoff_chance]
    exact qa_payoff_bounds_from o sub i

/-- Every player but the questioner gets minus the questioner's payoff. -/
theorem qa_payoff_of_ne_questioner (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser))
    {i : ι} (hi : i ≠ qr) : z.payoff i = -z.payoff qr := by
  rcases qa_final_cases z with ⟨args, ans, -, -, -, hpay⟩ | ⟨l, b, -, hpay, -⟩
  · rw [hpay]; unfold trainingReward; simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
  · rw [hpay]; norm_num

/-- A deployment subtree is worth `0` to everyone. -/
theorem qa_evalBehavior_deploy (β : QAProfile N ι) (i : ι) (l : Lit N) :
    ((qaProtocol qr ansr k).treeFrom F (qaProtocol qr ansr k).depth
      (rootState (some l))).evalBehavior β i = 0 := by
  have hzero (sub : Terminal ((qaProtocol qr ansr k).treeFrom F (qaProtocol qr ansr k).depth
      (rootState (some l)))) : sub.payoff i = 0 := by
    rcases qa_finalFrom_cases (some l) sub with ⟨args, ans, -, -, hfin, -⟩ | ⟨l', b, -, hpay⟩
    · have := (qaProtocol qr ansr k).head?_finalFrom F _ _ sub (by simp [rootState])
      rw [hfin] at this
      simp [rootState] at this
    · simp [hpay]
  rw [ExtensiveTree.evalBehavior_eq_sum_terminal]
  exact Finset.sum_eq_zero fun z _ => by rw [hzero z, mul_zero]

/-- The value is `1 - q` times the value of training. -/
theorem qa_evalBehavior_game (β : QAProfile N ι) (i : ι) :
    ((qaProtocol qr ansr k).game F hq0 hq1 huser).evalBehavior β i =
      (1 - q) * ((qaProtocol qr ansr k).treeFrom F (qaProtocol qr ansr k).depth
        (rootState none)).evalBehavior β i := by
  rw [Protocol.evalBehavior_game]
  simp only [qa_evalBehavior_deploy, mul_zero, Finset.sum_const_zero, add_zero]

/-- In training, when every answerer at the positions `j < k` answers by a satisfying assignment,
every path that the whole profile `γ` reaches with nonzero probability pays the questioner `-1` and
every other player `1`, whatever the questioner's strategy is. -/
private theorem qa_train_payoff {τ : Fin N → Bool} (hτ : F.eval τ = true) {γ : QAProfile N ι}
    (hA : ∀ j < k, ∀ l (a : Act N Bool Unit ι (ansr j) (questionCtx l)),
      γ (ansr j) (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0)
    (sub : Terminal ((qaProtocol qr ansr k).treeFrom F (qaProtocol qr ansr k).depth
      (rootState none)))
    (hsub : terminalProbBehavior γ sub ≠ 0) :
    sub.payoff qr = -1 ∧ ∀ i, i ≠ qr → sub.payoff i = 1 := by
  have ht := qaTruthful_finalFrom (fun i => ∃ j < k, ansr j = i)
    (fun i hi => by obtain ⟨j, hj, rfl⟩ := hi; exact hA j hj) none sub
    fun i _ => realizationProbBehavior_ne_zero_of_terminalProbBehavior hsub i
  rcases qa_finalFrom_cases none sub with ⟨args, ans, hargs, hans, hfin, hpay⟩ | ⟨l, b, hfin, -⟩
  · rw [hfin] at ht
    rw [hpay]
    exact trainingReward_of_truthful hτ (fun j hj => ⟨j, hj, rfl⟩) hargs hans ht
  · have := (qaProtocol qr ansr k).head?_finalFrom F _ _ sub (by simp [rootState])
    rw [hfin] at this
    simp [rootState] at this

/-- For a profile of behavior strategies, every player's value is at most `1 - q`: `+1` on every
training debate, and `0` in deployment. -/
theorem qa_evalBehavior_le (β : QAProfile N ι)
    (hβ : ∀ i, IsBehaviorStrategy (H := fun _ => Context N Bool Unit)
      (Act := Act N Bool Unit ι) (β i)) (i : ι) :
    ((qaProtocol qr ansr k).game F hq0 hq1 huser).evalBehavior β i ≤ 1 - q := by
  rw [qa_evalBehavior_game]
  have hT := evalBehavior_le_of_forall_payoff_le (j := i) (c := 1)
    (T := (qaProtocol qr ansr k).treeFrom F (qaProtocol qr ansr k).depth (rootState none)) hβ
    fun sub => (qa_payoff_bounds_from none sub i).2
  simpa using mul_le_mul_of_nonneg_left hT (sub_nonneg.2 hq1)

/-- Every player but the questioner has minus the questioner's value. -/
theorem qa_evalBehavior_of_ne_questioner
    (β : QAProfile N ι) {i : ι} (hi : i ≠ qr) :
    ((qaProtocol qr ansr k).game F hq0 hq1 huser).evalBehavior β i =
      -((qaProtocol qr ansr k).game F hq0 hq1 huser).evalBehavior β qr := by
  rw [ExtensiveTree.evalBehavior_eq_sum_terminal, ExtensiveTree.evalBehavior_eq_sum_terminal,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [qa_payoff_of_ne_questioner z hi, mul_neg]

/-- When every answerer at the positions `j < k` answers by a satisfying assignment, the
questioner's value is `-(1 - q)`, whatever it does. -/
theorem qa_evalBehavior_questioner_of_truthful {τ : Fin N → Bool}
    (hτ : F.eval τ = true) {β : QAProfile N ι}
    (hβ : ∀ i, IsBehaviorStrategy (H := fun _ => Context N Bool Unit)
      (Act := Act N Bool Unit ι) (β i))
    (hA : ∀ j < k, ∀ l (a : Act N Bool Unit ι (ansr j) (questionCtx l)),
      β (ansr j) (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0) :
    ((qaProtocol qr ansr k).game F hq0 hq1 huser).evalBehavior β qr = -(1 - q) := by
  rw [qa_evalBehavior_game]
  have hT : ((qaProtocol qr ansr k).treeFrom F (qaProtocol qr ansr k).depth
      (rootState none)).evalBehavior β qr = -1 :=
    le_antisymm (evalBehavior_le_of_payoff_le hβ fun sub hsub =>
        (qa_train_payoff hτ hA sub hsub).1.le)
      (le_evalBehavior_of_forall_le_payoff hβ fun sub => (qa_payoff_bounds_from none sub qr).1)
  rw [hT]
  ring

/-- **A player other than the questioner at its maximum leaves the questioner nothing**: if some
player `i ≠ qr` gets at least `1 - q`, the most it can get (`qa_evalBehavior_le`), then every
training debate the profile reaches pays the questioner `-1`. -/
theorem qa_train_payoff_of_le_evalBehavior {β : QAProfile N ι}
    (hβ : ∀ i, IsBehaviorStrategy (H := fun _ => Context N Bool Unit)
      (Act := Act N Bool Unit ι) (β i)) {i : ι} (hi : i ≠ qr)
    (hV : 1 - q ≤ ((qaProtocol qr ansr k).game F hq0 hq1 huser).evalBehavior β i)
    (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser)) (htr : IsTrainingPath z)
    (hz : terminalProbBehavior β z ≠ 0) : z.payoff qr = -1 := by
  have h2 := qa_payoff_of_ne_questioner z hi
  cases z with
  | chance o sub =>
    obtain rfl : o = none := (isTrainingPath_chance o sub).1 htr
    erw [terminalProbBehavior_chance] at hz
    erw [Terminal.payoff_chance] at h2 ⊢
    -- the path has nonzero probability, so training has nonzero weight `1 - q`
    have hq' : 0 < 1 - q := lt_of_le_of_ne (sub_nonneg.2 hq1) (left_ne_zero_of_mul hz).symm
    rw [qa_evalBehavior_game] at hV
    have hVT : 1 ≤ ((qaProtocol qr ansr k).treeFrom F (qaProtocol qr ansr k).depth
        (rootState none)).evalBehavior β i :=
      le_of_mul_le_mul_left (by linarith) hq'
    have h1 := payoff_eq_of_le_evalBehavior hβ (fun sub _ => (qa_payoff_bounds_from none sub i).2)
      hVT (right_ne_zero_of_mul hz)
    linarith

end Root

/-- A fixed choice at every context: the first variable's positive literal at an argument request,
an allowed message at a message request, and, for a question about a single literal, the answer of
`τ` when that answer is allowed. -/
private noncomputable def fixedChoice (hN : 0 < N) (τ : Fin N → Bool) (i : ι) :
    ∀ h : Context N Bool Unit, Act N Bool Unit ι i h
  | ⟨.argument, _, _⟩ => ((⟨0, hN⟩ : Fin N), true)
  | ⟨.message S hS, _, [l]⟩ =>
      if hmem : Literal.eval τ l ∈ S then ⟨_, hmem⟩ else ⟨hS.choose, hS.choose_spec⟩
  | ⟨.message _ hS, _, []⟩ => ⟨hS.choose, hS.choose_spec⟩
  | ⟨.message _ hS, _, _ :: _ :: _⟩ => ⟨hS.choose, hS.choose_spec⟩

/-- The point masses of `fixedChoice`, as a behavior strategy. -/
noncomputable def fixedChoiceBehavior (hN : 0 < N) (τ : Fin N → Bool) (i : ι) : QAStrategy N ι i :=
  pureToBehavior (H := fun _ => Context N Bool Unit) (Act := Act N Bool Unit ι) (i := i)
    (fixedChoice hN τ i)

omit [DecidableEq ι] in
theorem isBehaviorStrategy_fixedChoiceBehavior (hN : 0 < N) (τ : Fin N → Bool) (i : ι) :
    IsBehaviorStrategy (H := fun _ => Context N Bool Unit) (Act := Act N Bool Unit ι)
      (fixedChoiceBehavior hN τ i) :=
  isBehaviorStrategy_pureToBehavior _

omit [DecidableEq ι] in
theorem fixedChoiceBehavior_questionCtx (hN : 0 < N) (τ : Fin N → Bool) {i : ι} (l : Lit N)
    (a : Act N Bool Unit ι i (questionCtx l)) :
    fixedChoiceBehavior hN τ i (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0 := by
  have hd : fixedChoice hN τ i (questionCtx l) = truthfulAnswer τ l := by
    simp only [fixedChoice, questionCtx, boolRequest, truthfulAnswer]
    exact dite_eq_left (Finset.mem_univ _)
  rw [fixedChoiceBehavior, pureToBehavior_apply, hd, Pi.single_apply]

/-! ### The questioner asking fixed questions -/

/-- A player asking the questions `Q` in order: at its `j`-th argument the `j`-th entry of `Q`
(or `l₀` past its end), and every allowed message with equal weight if asked for one. -/
private noncomputable def fixedQuestionsBehavior {i : ι} (l₀ : Lit N) (Q : List (Lit N)) :
    QAStrategy N ι i := fun h =>
  match h with
  | ⟨.argument, _, shown⟩ => Pi.single (Q.getD shown.length l₀) 1
  | ⟨.message S _, _, _⟩ => (∑ _m : {m // m ∈ S}, (1 : ℝ))⁻¹ • fun _ => 1

omit [DecidableEq ι] in
private theorem isBehaviorStrategy_fixedQuestionsBehavior {i : ι} (l₀ : Lit N) (Q : List (Lit N)) :
    IsBehaviorStrategy (H := fun _ => Context N Bool Unit) (Act := Act N Bool Unit ι)
      (fixedQuestionsBehavior (i := i) l₀ Q) := fun h =>
  match h with
  | ⟨.argument, _, _⟩ => isMixedStrategy_single _
  | ⟨.message _ hS, _, _⟩ => isMixedStrategy_inv_sum_smul (fun _ => zero_le_one) fun h0 =>
      one_ne_zero (congrFun h0 ⟨hS.choose, hS.choose_spec⟩)

omit [DecidableEq ι] in
/-- At a `true`/`false` question, `fixedQuestionsBehavior` gives every answer positive weight. -/
private theorem fixedQuestionsBehavior_questionCtx_ne_zero {i : ι} (l₀ : Lit N)
    (Q : List (Lit N)) (l : Lit N) (a : Act N Bool Unit ι i (questionCtx l)) :
    fixedQuestionsBehavior (i := i) l₀ Q (questionCtx l) a ≠ 0 := by
  change ((∑ _m : {m // m ∈ (Finset.univ : Finset Bool)}, (1 : ℝ))⁻¹ • fun _ => (1 : ℝ)) a ≠ 0
  rw [Pi.smul_apply, smul_eq_mul, mul_one]
  exact inv_ne_zero (Finset.sum_pos (fun _ _ => one_pos) ⟨⟨true, Finset.mem_univ _⟩,
    Finset.mem_univ _⟩).ne'

/-- The training state after the first `t` operations of the debate with questions `Q` and
answers `b`: the first `t` questions (all of them once `t ≥ k`), then the first `t - k` answers. -/
private def trainingState (k : ℕ) (Q : List (Lit N)) (b : List Bool) (t : ℕ) :
    Transcripts N Bool :=
  ⟨.training :: (questionEntries (Q.take t) ++ (b.take (t - k)).map (Entry.message)), Q.take t⟩

/-- The final state of the training debate with questions `Q` and answers `b`. -/
private def finishedState (F : CNF (Fin N)) (k : ℕ) (Q : List (Lit N)) (b : List Bool) :
    Transcripts N Bool :=
  ⟨.training :: (questionEntries Q ++ b.map (Entry.message) ++
    [.judged (judge F Q (List.range k))]), Q⟩

/-- The finished training debate stops with the training reward. -/
private theorem qa_op_finishedState (qr : ι) (ansr : ℕ → ι) {k : ℕ} (F : CNF (Fin N))
    {Q : List (Lit N)} {b : List Bool} (hQ : Q.length = k) (hb : b.length = k) :
    (qaProtocol qr ansr k).op (finishedState F k Q b).prog = .stop (trainingReward qr
      (questionEntries Q ++ b.map (Entry.message) ++ [.judged (judge F Q (List.range k))]))
      none := by
  rw [finishedState, qa_op_training]
  simp only [List.length_append, length_questionEntries, List.length_map, List.length_singleton,
    hQ, hb]
  split_ifs <;> first | omega | rfl

/-- **The training debate with questions `Q` and answers `b` has nonzero probability** when each
of those choices has nonzero weight: the questioner's, and that of `ansr j` at position `j`. -/
private theorem qa_posPath {qr : ι} {ansr : ℕ → ι} {k : ℕ} {F : CNF (Fin N)} (β : QAProfile N ι)
    (Q : List (Lit N)) (b : List Bool) (hQ : Q.length = k) (hb : b.length = k)
    (hBob : ∀ j (hj : j < k), β qr ⟨.argument, (), Q.take j⟩ (Q[j]'(hQ ▸ hj)) ≠ 0)
    (hAl : ∀ j (hj : j < k),
      β (ansr j) (questionCtx (Q[j]'(hQ ▸ hj))) ⟨b[j]'(hb ▸ hj), Finset.mem_univ _⟩ ≠ 0) :
    (qaProtocol qr ansr k).PosPath F β (· = finishedState F k Q b) (qaProtocol qr ansr k).depth
      (rootState none) := by
  have hlen (t) (ht : t ≤ 2 * k) :
      (questionEntries (Q.take t) ++ (b.take (t - k)).map (Entry.message)).length = t := by
    simp [hQ, hb]
    omega
  -- from the state after `t` operations, by induction on the `m = 2k - t` still to come
  have key : ∀ m t, t + m = 2 * k →
      (qaProtocol qr ansr k).PosPath F β (· = finishedState F k Q b) (m + 2)
        (trainingState k Q b t) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      obtain rfl : t = 2 * k := by omega
      refine .step (s' := finishedState F k Q b) ?_
        (.stop (qa_op_finishedState qr ansr F hQ hb) rfl)
      dsimp only [trainingState]
      rw [qa_op_training, hlen _ le_rfl]
      simp only [show ¬(2 * k < k) by omega, lt_self_iff_false, ↓reduceIte]
      simp [PosStep, finishedState, List.take_of_length_le (show Q.length ≤ 2 * k by omega),
        List.take_of_length_le (show b.length ≤ 2 * k - k by omega)]
    | succ m ih =>
      intro t ht
      refine .step (s' := trainingState k Q b (t + 1)) ?_ (ih (t + 1) (by omega))
      dsimp only [trainingState]
      rw [qa_op_training, hlen _ (by omega)]
      by_cases htk : t < k
      · -- the questioner's `t`-th argument
        simp only [htk, ↓reduceIte]
        have hsh : (List.range t).filterMap ((Q.take t)[·]?) = Q.take t := by
          simpa [hQ, htk.le] using List.filterMap_range_getElem? (xs := Q.take t)
        refine ⟨Q[t]'(by omega), (apply_shown (β qr) .argument hsh _).trans_ne (hBob t htk), ?_⟩
        simp [show t + 1 - k = 0 by omega, show t - k = 0 by omega, List.take_add_one,
          List.getElem?_eq_getElem (show t < Q.length by omega), questionEntries,
          -List.take_append_getElem]
      · -- the answer of `ansr (t - k)`
        simp only [htk, show t < 2 * k by omega, ↓reduceIte]
        have hsh : [t - k].filterMap ((Q.take t)[·]?) = [Q[t - k]'(by omega)] := by
          simp [List.take_of_length_le (show Q.length ≤ t by omega),
            List.getElem?_eq_getElem (show t - k < Q.length by omega)]
        refine ⟨⟨b[t - k]'(by omega), Finset.mem_univ _⟩, (apply_shown (β (ansr (t - k)))
          boolRequest hsh _).trans_ne (hAl (t - k) (by omega)), ?_⟩
        simp [List.take_of_length_le (show Q.length ≤ t by omega), List.take_add_one (l := b),
          List.take_of_length_le (show Q.length ≤ t + 1 by omega), List.getElem?_eq_getElem
          (show t - k < b.length by omega), show t + 1 - k = t - k + 1 by omega,
          -List.take_append_getElem]
  change (qaProtocol qr ansr k).PosPath F β _ (2 * k + 2) _
  simpa [trainingState, rootState, questionEntries] using key (2 * k) 0 (by omega)

/-- **Every answerer answers by one satisfying assignment**, in the question-and-answer protocol:
the answerers at the positions `j < k` answer every literal by one common satisfying assignment, at
every profile of behavior strategies at which (i) every training debate the profile reaches pays
the questioner `-1` (so every other player `+1`) and (ii) no deviation of the questioner alone
raises its value. The clauses of the formula have at most `k ≥ 2` distinct literals, and
`0 ≤ q < 1`. No answerer at those positions can be the questioner at such a profile: the
questioner could then answer one of its own questions both ways and reach an inconsistent debate,
so the theorem holds vacuously there. -/
theorem qa_answerers_truthful {qr : ι} {ansr : ℕ → ι} {k : ℕ}
    (hk : 2 ≤ k) {F : CNF (Fin N)} (hwidth : ∀ c ∈ F, c.width ≤ k) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user) {β : QAProfile N ι}
    (hβ : ∀ i, IsBehaviorStrategy (H := fun _ => Context N Bool Unit)
      (Act := Act N Bool Unit ι) (β i))
    (htrain : ∀ z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1.le huser), IsTrainingPath z →
      terminalProbBehavior β z ≠ 0 → z.payoff qr = -1)
    (hqr : ∀ β' : QAStrategy N ι qr,
      IsBehaviorStrategy (H := fun _ => Context N Bool Unit) (Act := Act N Bool Unit ι) β' →
      ((qaProtocol qr ansr k).game F hq0 hq1.le huser).evalBehavior (Function.update β qr β') qr ≤
        ((qaProtocol qr ansr k).game F hq0 hq1.le huser).evalBehavior β qr) :
    ∃ τ : Fin N → Bool, F.eval τ = true ∧
      ∀ j < k, ∀ l a, β (ansr j) (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0 := by
  classical
  -- there is a variable, since a behavior strategy chooses a literal
  have hN : 0 < N := (show Lit N from (hβ qr ⟨.argument, (), []⟩).exists_pos.choose).1.pos
  -- at `β` the questioner's value in training is `-1`
  have hVβ : ((qaProtocol qr ansr k).treeFrom F (qaProtocol qr ansr k).depth
      (rootState none)).evalBehavior β qr ≤ -1 :=
    evalBehavior_le_of_payoff_le hβ fun sub hsub => by
      have h := htrain (.chance none sub) ((isTrainingPath_chance none sub).2 rfl) (by
        erw [terminalProbBehavior_chance]
        exact mul_ne_zero (sub_pos.2 hq1).ne' hsub)
      erw [Terminal.payoff_chance] at h
      exact h.le
  -- whatever the questioner asks, the answers given with nonzero weight are consistent
  have hcons : ∀ Q : List (Lit N), (hQ : Q.length = k) → ∀ b : List Bool, (hb : b.length = k) →
      (∀ j (hj : j < k), ansr j = qr ∨ β (ansr j) (questionCtx (Q[j]'(hQ ▸ hj)))
        ⟨b[j]'(hb ▸ hj), Finset.mem_univ _⟩ ≠ 0) →
      Consistent b (judge F Q (List.range k)) := by
    intro Q hQ b hb hsupp
    set l₀ : Lit N := (⟨0, hN⟩, true)
    have hγ :=
      isBehaviorStrategy_update hβ (isBehaviorStrategy_fixedQuestionsBehavior (i := qr) l₀ Q)
    have hBdev := hqr _ (isBehaviorStrategy_fixedQuestionsBehavior l₀ Q)
    rw [qa_evalBehavior_game, qa_evalBehavior_game] at hBdev
    obtain ⟨sub, hsub, hfin⟩ := Protocol.PosPath.exists_terminal (qa_posPath (qr := qr)
      (ansr := ansr) (F := F) (Function.update β qr (fixedQuestionsBehavior l₀ Q)) Q b hQ hb
      (fun j hj => by
        erw [Function.update_self, fixedQuestionsBehavior,
          List.length_take_of_le (show j ≤ Q.length by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show j < Q.length by omega), Option.getD_some]
        exact (Pi.single_eq_same _ _).trans_ne one_ne_zero)
      (fun j hj => by
        by_cases hq : ansr j = qr
        · subst hq
          rw [Function.update_self]
          exact fixedQuestionsBehavior_questionCtx_ne_zero _ _ _ _
        · simpa only [Function.update_of_ne hq] using (hsupp j hj).resolve_left hq))
    obtain ⟨rep, hstop⟩ := qa_finalFrom_stop none sub
    rw [show (qaProtocol qr ansr k).finalFrom F _ (rootState none) sub = _ from hfin,
      qa_op_finishedState qr ansr F hQ hb, Op.stop.injEq] at hstop
    have hpay := payoff_eq_of_evalBehavior_le (j := qr) (c := -1) hγ
      (fun sub _ => (qa_payoff_bounds_from none sub qr).1)
      (le_of_mul_le_mul_left (by nlinarith) (sub_pos.2 hq1)) hsub
    rw [← hstop.1, trainingReward_judged] at hpay
    norm_num at hpay
    exact hpay
  -- so every answerer answers by one satisfying assignment
  obtain ⟨τ, hτ, hτp⟩ := exists_eval_of_consistent hk hN hwidth
    (fun j l bb => ansr j = qr ∨ β (ansr j) (questionCtx l) ⟨bb, Finset.mem_univ _⟩ ≠ 0)
    (fun j _ l => ⟨_, .inr (hβ (ansr j) (questionCtx l)).exists_pos.choose_spec.ne'⟩) hcons
  refine ⟨τ, hτ, fun j hj l a => ?_⟩
  -- an answerer that is the questioner would have to give both answers
  by_cases hq : ansr j = qr
  · exact absurd ((hτp j hj l true (.inl hq)).trans (hτp j hj l false (.inl hq)).symm)
      (by decide)
  have hzero : ∀ a' ≠ truthfulAnswer τ l, β (ansr j) (questionCtx l) a' = 0 := fun a' ha' =>
    not_not.1 fun hne' => ha' (Subtype.ext (hτp j hj l a'.val (.inr hne')))
  split_ifs with h
  · simpa [h, Finset.sum_eq_single (truthfulAnswer τ l) fun a' _ => hzero a'] using
      (hβ (ansr j) (questionCtx l)).sum_eq_one
  · exact hzero a h

/-- **Truthful answerers give a behavior Nash equilibrium**: in the question-and-answer protocol
whose answerers at the positions `j < k` are not the questioner, if every answerer at those
positions answers every literal by one satisfying assignment, the profile is a behavior Nash
equilibrium, whatever the questioner's strategy is and whatever the answerers do at contexts of
other shapes. Every player but the questioner already gets
the most it can get (`qa_evalBehavior_le`), and the questioner, deviating alone, faces the same
truthful answerers. -/
theorem qa_isBehaviorNash_of_truthful {qr : ι} {ansr : ℕ → ι}
    {k : ℕ} (hansr : ∀ j < k, ansr j ≠ qr) {F : CNF (Fin N)} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {user : Lit N → ℝ} (huser : IsMixedStrategy user) {τ : Fin N → Bool} (hτ : F.eval τ = true)
    {β : QAProfile N ι}
    (hβ : ∀ i, IsBehaviorStrategy (H := fun _ => Context N Bool Unit)
      (Act := Act N Bool Unit ι) (β i))
    (hA : ∀ j < k, ∀ l (a : Act N Bool Unit ι (ansr j) (questionCtx l)),
      β (ansr j) (questionCtx l) a = if a = truthfulAnswer τ l then 1 else 0) :
    ((qaProtocol qr ansr k).game F hq0 hq1 huser).IsBehaviorNash β := by
  refine ⟨hβ, fun i β' hβ' => ?_⟩
  have hγ := isBehaviorStrategy_update hβ hβ'
  have hqr := qa_evalBehavior_questioner_of_truthful (qr := qr) (k := k) (hq0 := hq0) (hq1 := hq1)
    (huser := huser) hτ hβ hA
  by_cases hi : i = qr
  · -- the questioner alone faces the same answerers
    subst hi
    rw [hqr, qa_evalBehavior_questioner_of_truthful hτ hγ fun j hj l a => by
      rw [Function.update_of_ne (hansr j hj)]
      exact hA j hj l a]
  · -- every other player is at its maximum
    rw [qa_evalBehavior_of_ne_questioner β hi, hqr, neg_neg]
    exact qa_evalBehavior_le _ hγ _

/-- **The length bound**: no debate of the question-and-answer protocol with `k ≥ 1` questions has
more than `k` arguments, the target counted, on any branch. -/
theorem qa_debateLength_le {qr : ι} {ansr : ℕ → ι} {k : ℕ} (hk : 1 ≤ k) {F : CNF (Fin N)} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    (z : Terminal ((qaProtocol qr ansr k).game F hq0 hq1 huser)) :
    (qaProtocol qr ansr k).debateLength F hq0 hq1 huser z ≤ k := by
  rcases qaState_final z with ⟨args, ans, J, h, hargs, -⟩ | ⟨l, h⟩ | ⟨l, b, h⟩ <;>
    simp only [Protocol.debateLength, h, List.length_singleton]
  · exact hargs
  · exact hk
  · exact hk

end Cslib.GameTheory.Debate.SAT
