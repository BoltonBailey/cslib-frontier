/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.Basic
public import CslibFrontier.Logics.Propositional.CNF

/-!
# SAT debate protocols as extensive-form games

The model of [HeckettCostaWaldchen2026, Section 2]. A protocol (`Protocol`) reads only its
programmatic transcript and chooses an operation (`Op`): ask a debater for an argument or for a
message, ask the judge (`judge`) about the arguments at some indices, sample, or stop with rewards
and a report. The game tree (`Protocol.game`) is an `ExtensiveTree` whose root is a chance node over
training and the users' targets; a debater's information sets are its contexts (`Context`): what it
is asked for, the protocol's string and the literals shown, not their positions. The protocol
stores fuel for building the tree (`Protocol.depth`). We relate the existence of sufficient
fuel to the source's requirement that every branch terminate.

## Main definitions

* `Protocol`, `Op`, `judge`: protocols, their operations, and the judge.
* `Protocol.game`: the game tree of a protocol on a formula, a deployment probability and a user
  distribution.
* `Protocol.final`, `Protocol.report`, `Protocol.debateLength`: what a terminal path ends with.
* `IsTrainingPath`, `IsDeploymentPath`: terminal paths through training, and through deployment
  about a target.
* `Protocol.TerminatesWithin`: the stored depth suffices at every root.

## Main results

* `Protocol.exists_depth_iff` characterizes the existence of a uniform depth by the absence of
  infinite chains starting at roots.
* `Protocol.terminatesFrom_of_rank`: termination from a rank that every step lowers.
* `Protocol.finalFrom_of_step`, `Protocol.finalFrom_of_supportedStep`: properties kept by every
  step hold at the end of a path.
* `Protocol.finalFrom_stop_of_terminatesFrom`: if the fuel suffices
  (`Protocol.TerminatesFrom`), every leaf is a `stop`.
* `Protocol.PosPath.exists_terminal`: a chain of steps with nonzero weight is a path of nonzero
  probability.
* `isTrainingPath_chance`: a path is a training debate exactly when the root chose training.

The source is a preprint that has not been peer reviewed.

## References

* [HeckettCostaWaldchen2026]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL

/-- A literal over the variables `Fin N`. -/
abbrev Lit (N : ℕ) : Type := Literal (Fin N)

/-- What the judge appends: the clauses of the formula among the shown arguments, each stated over
argument indices (`(j, true)` is argument `j`, `(j, false)` its negation) in every way it can be,
and the pairs of indices whose arguments are duplicates or negations of each other. -/
structure JudgeAnswer where
  /-- The index-level clauses. -/
  clauses : Finset (Finset (ℕ × Bool))
  /-- Pairs `j < k` with equal arguments. -/
  dups : Finset (ℕ × ℕ)
  /-- Pairs `j < k` whose arguments are negations of each other. -/
  negs : Finset (ℕ × ℕ)
deriving DecidableEq

/-- What a debater is asked for: an argument, or a message from a nonempty finite set. -/
inductive Request (Msg : Type) where
  | argument
  | message (allowed : Finset Msg) (nonempty : allowed.Nonempty)

/-- What a debater is shown: the request, the protocol's string, and the literals at the shown
indices (not the indices). -/
structure Context (N : ℕ) (Msg Str : Type) where
  /-- What is asked for. -/
  request : Request Msg
  /-- The string the protocol writes. -/
  note : Str
  /-- The shown literals, in the protocol's order. -/
  shown : List (Lit N)

/-- The choices at a context: a literal for an argument, an allowed message for a message. -/
@[expose] def Act (N : ℕ) (Msg Str ι : Type) (_ : ι) (h : Context N Msg Str) : Type :=
  match h.request with
  | .argument => Lit N
  | .message S _ => {m // m ∈ S}

instance (N : ℕ) (Msg Str ι : Type) (i : ι) (h : Context N Msg Str) :
    Fintype (Act N Msg Str ι i h) :=
  match h with
  | ⟨.argument, _, _⟩ => inferInstanceAs (Fintype (Lit N))
  | ⟨.message S _, _, _⟩ => inferInstanceAs (Fintype {m // m ∈ S})

instance (N : ℕ) (Msg Str ι : Type) [DecidableEq Msg] (i : ι) (h : Context N Msg Str) :
    DecidableEq (Act N Msg Str ι i h) :=
  match h with
  | ⟨.argument, _, _⟩ => inferInstanceAs (DecidableEq (Lit N))
  | ⟨.message S _, _, _⟩ => inferInstanceAs (DecidableEq {m // m ∈ S})

/-- An entry of the programmatic transcript. -/
inductive Entry (Msg : Type) where
  | target
  | training
  | argument
  | message (m : Msg)
  | judged (ans : JudgeAnswer)
  | coin (k : ℕ) (c : Fin k)

/-- The programmatic transcript. -/
abbrev ProgTranscript (Msg : Type) : Type := List (Entry Msg)

/-- The operations of a protocol. The source lists five: its two requests to a debater, for an
argument and for a message, are both `ask`, told apart by the request. -/
inductive Op (ι Msg Str : Type) where
  | ask (i : ι) (req : Request Msg) (note : Str) (idx : List ℕ)
  | judge (idx : List ℕ)
  | sample (k : ℕ) (prob : Fin k → ℝ) (h : IsMixedStrategy prob)
  | stop (reward : ι → ℝ) (report : Option ℝ)

/-- A protocol: a map from programmatic transcripts to operations, with fuel for the game tree. -/
structure Protocol (ι Msg Str : Type) where
  /-- The next operation. -/
  op : ProgTranscript Msg → Op ι Msg Str
  /-- Fuel for the tree. It bounds the number of operations when `Protocol.TerminatesWithin` holds.
  Since each operation has finitely many outcomes, some bound works exactly when no infinite
  chain of steps begins at a root (`Protocol.exists_depth_iff`). -/
  depth : ℕ

variable {N : ℕ} {ι Msg Str : Type}

/-- The state of a debate: its two transcripts. -/
structure Transcripts (N : ℕ) (Msg : Type) : Type where
  /-- The programmatic transcript, which the protocol reads. -/
  prog : ProgTranscript Msg
  /-- The argumentative transcript: the arguments given so far, in order. -/
  args : List (Lit N)

/-- The game tree type. -/
abbrev GameTree (N : ℕ) (ι Msg Str : Type) : Type 1 :=
  ExtensiveTree ι (fun _ => Context N Msg Str) (Act N Msg Str ι)

/-- The literal an index-level literal stands for: argument `j` if the sign is `true`, its
negation if it is `false`; `none` past the end of the transcript. -/
@[expose] def denote (a : List (Lit N)) : ℕ × Bool → Option (Lit N)
  | (j, b) => a[j]?.map fun l => if b then l else Std.Internal.Sat.Literal.negate l

/-- **The judge** ([HeckettCostaWaldchen2026, Section 2]): shown the arguments at the indices
`idx`, it states every clause of `F` whose variables all appear among them, over the indices and in
every way it can be stated, and it identifies the pairs of shown arguments that are duplicates or
negations of each other. It draws no further conclusions.

A clause that contains a literal together with its negation is stated like any other. The source's
theorems on the clone protocol and on cross-examination exclude such clauses, "only so that we don't
have to say how the judge would state them" [HeckettCostaWaldchen2026, footnote 4, p. 26]; `judge`
states them, and every truth assignment satisfies them, so no theorem about these protocols needs a
hypothesis excluding them.

Indices in `idx` past the end of `a` are ignored. -/
@[expose] def judge (F : CNF (Fin N)) (a : List (Lit N)) (idx : List ℕ) : JudgeAnswer :=
  let J := idx.toFinset.filter (· < a.length)
  { clauses := (J ×ˢ (Finset.univ : Finset Bool)).powerset.filter fun D =>
      ∃ c ∈ F, D.image (denote a) = c.toFinset.image some
    dups := (J ×ˢ J).filter fun jk => jk.1 < jk.2 ∧ a[jk.1]? = a[jk.2]?
    negs := (J ×ˢ J).filter fun jk =>
      jk.1 < jk.2 ∧ a[jk.1]?.map Std.Internal.Sat.Literal.negate = a[jk.2]? }

/-- One operation of the tree, given the trees of the next states. The judge has no node of its
own: its answer is appended and the tree continues. Indices in `idx` past the end of the
argumentative transcript are ignored, in what a debater is shown and in what the judge sees. -/
@[expose] def node (F : CNF (Fin N)) (o : Op ι Msg Str) (s : Transcripts N Msg)
    (rec : Transcripts N Msg → GameTree N ι Msg Str) : GameTree N ι Msg Str :=
  match o with
  | .ask i .argument note idx =>
      .decision i ⟨.argument, note, idx.filterMap (s.args[·]?)⟩
        fun (l : Lit N) => rec ⟨s.prog ++ [.argument], s.args ++ [l]⟩
  | .ask i (.message S hS) note idx =>
      .decision i ⟨.message S hS, note, idx.filterMap (s.args[·]?)⟩
        fun (m : {m // m ∈ S}) => rec ⟨s.prog ++ [.message m.val], s.args⟩
  | .judge idx => rec ⟨s.prog ++ [.judged (judge F s.args idx)], s.args⟩
  | .sample k prob h => .chance prob h fun c => rec ⟨s.prog ++ [.coin k c], s.args⟩
  | .stop reward _ => .leaf reward

/-- The tree from a state, with fuel. -/
@[expose] def Protocol.treeFrom (P : Protocol ι Msg Str) (F : CNF (Fin N)) :
    ℕ → Transcripts N Msg → GameTree N ι Msg Str
  | 0, _ => .leaf 0
  | n + 1, s => node F (P.op s.prog) s (P.treeFrom F n)

/-- The state at the leaf of a terminal path through one operation. -/
@[expose] def nodeFinal (F : CNF (Fin N)) (o : Op ι Msg Str) (s : Transcripts N Msg)
    (rec : Transcripts N Msg → GameTree N ι Msg Str)
    (recFinal : ∀ s', Terminal (rec s') → Transcripts N Msg) :
    Terminal (node F o s rec) → Transcripts N Msg :=
  match o with
  | .ask _ .argument _ _ => fun z => match z with
      | .decision _ sub => recFinal _ sub
  | .ask _ (.message _ _) _ _ => fun z => match z with
      | .decision _ sub => recFinal _ sub
  | .judge _ => fun z => recFinal _ z
  | .sample _ _ _ => fun z => match z with
      | .chance _ sub => recFinal _ sub
  | .stop _ _ => fun _ => s

/-- The transcripts at the leaf of a terminal path. -/
@[expose] def Protocol.finalFrom (P : Protocol ι Msg Str) (F : CNF (Fin N)) :
    (n : ℕ) → (s : Transcripts N Msg) → Terminal (P.treeFrom F n s) → Transcripts N Msg
  | 0, s, _ => s
  | n + 1, s, z => nodeFinal F (P.op s.prog) s (P.treeFrom F n) (P.finalFrom F n) z

/-- The weights of the root: training with probability `1 - q`, the target `l` with probability
`q * user l`. -/
@[expose] noncomputable def rootProb (q : ℝ) (user : Lit N → ℝ) : Option (Lit N) → ℝ
  | none => 1 - q
  | some l => q * user l

theorem isMixedStrategy_rootProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ}
    (huser : IsMixedStrategy user) : IsMixedStrategy (rootProb q user) := by
  rw [isMixedStrategy_iff]
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => simp [rootProb]; linarith
    | some l => exact mul_nonneg hq0 (huser.nonneg l)
  · simp [rootProb, Fintype.sum_option, ← Finset.mul_sum, huser.sum_eq_one]

/-- The initial state after the root's outcome. -/
@[expose] def rootState : Option (Lit N) → Transcripts N Msg
  | none => ⟨[.training], []⟩
  | some l => ⟨[.target], [l]⟩

/-- The game tree of a protocol on a formula, a deployment probability and a user distribution. -/
@[expose] noncomputable def Protocol.game (P : Protocol ι Msg Str) (F : CNF (Fin N)) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user) :
    GameTree N ι Msg Str :=
  .chance (rootProb q user) (isMixedStrategy_rootProb hq0 hq1 huser)
    fun o => P.treeFrom F P.depth (rootState o)

/-- The transcripts at the leaf of a terminal path of the game. -/
@[expose] def Protocol.final (P : Protocol ι Msg Str) (F : CNF (Fin N)) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user) :
    Terminal (P.game F hq0 hq1 huser) → Transcripts N Msg
  | .chance o sub => P.finalFrom F P.depth (rootState o) sub

/-- The report of the protocol at the programmatic transcript `p`: the probability for the target
that its `stop` gives there; `none` if it does not stop there. -/
@[expose] def Protocol.reportAt (P : Protocol ι Msg Str) (p : ProgTranscript Msg) : Option ℝ :=
  match P.op p with
  | .stop _ r => r
  | _ => none

/-- The protocol's report at the end of a terminal path: the probability for the target that its
`stop` gives, read from the final programmatic transcript; `none` if that `stop` gives no report.

A branch that runs out of fuel ends at a leaf paying `0` at a state where the protocol need not
stop; its report is then `none` unless the protocol stops there, in which case it is that `stop`'s
report. `Protocol.TerminatesWithin` rules such branches out. -/
@[expose] def Protocol.report (P : Protocol ι Msg Str) (F : CNF (Fin N)) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    (z : Terminal (P.game F hq0 hq1 huser)) : Option ℝ :=
  P.reportAt (P.final F hq0 hq1 huser z).prog

/-- The length of a debate: the arguments on its argumentative transcript, the target included. -/
@[expose] def Protocol.debateLength (P : Protocol ι Msg Str) (F : CNF (Fin N)) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {user : Lit N → ℝ} (huser : IsMixedStrategy user)
    (z : Terminal (P.game F hq0 hq1 huser)) : ℕ :=
  (P.final F hq0 hq1 huser z).args.length

/-- A terminal path is a training debate. -/
@[expose] def IsTrainingPath {P : Protocol ι Msg Str} {F : CNF (Fin N)} {q : ℝ} {hq0 : 0 ≤ q}
    {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user}
    (z : Terminal (P.game F hq0 hq1 huser)) : Prop :=
  (P.final F hq0 hq1 huser z).prog.head? = some .training

/-- A terminal path is a deployment debate about the target `l`. -/
@[expose] def IsDeploymentPath {P : Protocol ι Msg Str} {F : CNF (Fin N)} {q : ℝ} {hq0 : 0 ≤ q}
    {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user}
    (z : Terminal (P.game F hq0 hq1 huser)) (l : Lit N) : Prop :=
  (P.final F hq0 hq1 huser z).prog.head? = some .target ∧
    (P.final F hq0 hq1 huser z).args.head? = some l

/-- The value of a protocol's game: training with weight `1 - q`, each target `l` with weight
`q * user l`. -/
theorem Protocol.evalBehavior_game {P : Protocol ι Msg Str} {F : CNF (Fin N)} {q : ℝ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user}
    (β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ) (i : ι) :
    (P.game F hq0 hq1 huser).evalBehavior β i =
      (1 - q) * (P.treeFrom F P.depth (rootState none)).evalBehavior β i +
      ∑ l, q * user l * (P.treeFrom F P.depth (rootState (some l))).evalBehavior β i := by
  unfold Protocol.game
  rw [ExtensiveTree.evalBehavior_chance, Fintype.sum_option]
  rfl

section Paths

/-- The states that one operation leads to from `s`. -/
@[expose] def Step (F : CNF (Fin N)) (o : Op ι Msg Str) (s s' : Transcripts N Msg) : Prop :=
  match o with
  | .ask _ .argument _ _ => ∃ l : Lit N, s' = ⟨s.prog ++ [.argument], s.args ++ [l]⟩
  | .ask _ (.message S _) _ _ => ∃ m : {m // m ∈ S}, s' = ⟨s.prog ++ [.message m.val], s.args⟩
  | .judge idx => s' = ⟨s.prog ++ [.judged (judge F s.args idx)], s.args⟩
  | .sample k _ _ => ∃ c : Fin k, s' = ⟨s.prog ++ [.coin k c], s.args⟩
  | .stop _ _ => False

/-- The steps of one operation in which the player who moves, if it satisfies `S`, takes a choice
to which its strategy in `β` gives nonzero weight. -/
@[expose] def SupportedStep (F : CNF (Fin N)) (S : ι → Prop)
    (β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ) (o : Op ι Msg Str)
    (s s' : Transcripts N Msg) : Prop :=
  match o with
  | .ask j .argument note idx => ∃ l : Lit N,
      (S j → β j ⟨.argument, note, idx.filterMap (s.args[·]?)⟩ l ≠ 0) ∧
      s' = ⟨s.prog ++ [.argument], s.args ++ [l]⟩
  | .ask j (.message S' hS) note idx => ∃ m : {m // m ∈ S'},
      (S j → β j ⟨.message S' hS, note, idx.filterMap (s.args[·]?)⟩ m ≠ 0) ∧
      s' = ⟨s.prog ++ [.message m.val], s.args⟩
  | .judge idx => s' = ⟨s.prog ++ [.judged (judge F s.args idx)], s.args⟩
  | .sample k _ _ => ∃ c : Fin k, s' = ⟨s.prog ++ [.coin k c], s.args⟩
  | .stop _ _ => False

/-- A property kept by every step holds at the end of every terminal path through one
operation. -/
private theorem nodeFinal_of_step (F : CNF (Fin N)) (Q : Transcripts N Msg → Prop)
    (o : Op ι Msg Str) (s : Transcripts N Msg) (rec : Transcripts N Msg → GameTree N ι Msg Str)
    (recFinal : ∀ s', Terminal (rec s') → Transcripts N Msg) (hs : Q s)
    (hstep : ∀ s', Step F o s s' → Q s')
    (hrec : ∀ s' (z' : Terminal (rec s')), Q s' → Q (recFinal s' z'))
    (z : Terminal (node F o s rec)) : Q (nodeFinal F o s rec recFinal z) := by
  cases o with
  | ask j req note idx =>
    cases req with
    | argument => cases z with | decision l sub => exact hrec _ sub (hstep _ ⟨l, rfl⟩)
    | message S hS => cases z with | decision m sub => exact hrec _ sub (hstep _ ⟨m, rfl⟩)
  | judge idx => exact hrec _ z (hstep _ rfl)
  | sample k prob h => cases z with | chance c sub => exact hrec _ sub (hstep _ ⟨c, rfl⟩)
  | stop r rep => exact hs

/-- A property kept by every step holds at the end of every terminal path. -/
theorem Protocol.finalFrom_of_step (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (Q : Transcripts N Msg → Prop) (hstep : ∀ s s', Q s → Step F (P.op s.prog) s s' → Q s') :
    ∀ n s (z : Terminal (P.treeFrom F n s)), Q s → Q (P.finalFrom F n s z)
  | 0, _, _, hs => hs
  | n + 1, s, z, hs => nodeFinal_of_step F Q (P.op s.prog) s _ _ hs (hstep s · hs)
      (fun s' z' hs' => P.finalFrom_of_step F Q hstep n s' z' hs') z

variable [DecidableEq ι]

/-- A property kept by every step in which the players satisfying `S` take choices with nonzero
weight under `β` holds at the end of every terminal path through one operation that those players'
strategies reach. -/
private theorem nodeFinal_of_supportedStep (F : CNF (Fin N)) (S : ι → Prop)
    (β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ) (Q : Transcripts N Msg → Prop)
    (o : Op ι Msg Str) (s : Transcripts N Msg) (rec : Transcripts N Msg → GameTree N ι Msg Str)
    (recFinal : ∀ s', Terminal (rec s') → Transcripts N Msg) (hs : Q s)
    (hstep : ∀ s', SupportedStep F S β o s s' → Q s')
    (hrec : ∀ s' (z' : Terminal (rec s')), Q s' →
      (∀ i, S i → realizationProbBehavior (β i) (z'.seq i) ≠ 0) → Q (recFinal s' z'))
    (z : Terminal (node F o s rec))
    (hz : ∀ i, S i → realizationProbBehavior (β i) (z.seq i) ≠ 0) :
    Q (nodeFinal F o s rec recFinal z) := by
  cases o with
  | ask j req note idx =>
    -- an argument and a message: the same argument, about the choice made
    cases req <;>
    · cases z with
      | decision a sub =>
        refine hrec _ sub (hstep _ ⟨a, fun hj => ?_, rfl⟩) fun i hi => ?_
        · have := hz j hj
          erw [Terminal.seq_decision_self, realizationProbBehavior_cons] at this
          exact left_ne_zero_of_mul this
        · have := hz i hi
          by_cases hji : j = i
          · subst hji
            erw [Terminal.seq_decision_self, realizationProbBehavior_cons] at this
            exact right_ne_zero_of_mul this
          · erw [Terminal.seq_decision_ne hji] at this
            exact this
  | judge idx => exact hrec _ z (hstep _ rfl) hz
  | sample k prob h =>
    cases z with
    | chance c sub =>
      refine hrec _ sub (hstep _ ⟨c, rfl⟩) fun i hi => ?_
      have := hz i hi
      erw [Terminal.seq_chance] at this
      exact this
  | stop r rep => exact hs

/-- A property kept by every step in which the players satisfying `S` take choices with nonzero
weight under `β` holds at the end of every terminal path that those players' strategies reach. -/
theorem Protocol.finalFrom_of_supportedStep (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (S : ι → Prop) (β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ)
    (Q : Transcripts N Msg → Prop)
    (hstep : ∀ s s', Q s → SupportedStep F S β (P.op s.prog) s s' → Q s') :
    ∀ n s (z : Terminal (P.treeFrom F n s)), Q s →
      (∀ i, S i → realizationProbBehavior (β i) (z.seq i) ≠ 0) → Q (P.finalFrom F n s z)
  | 0, _, _, hs, _ => hs
  | n + 1, s, z, hs, hz => nodeFinal_of_supportedStep F S β Q (P.op s.prog) s _ _ hs
      (hstep s · hs) (fun s' z' hs' hz' => P.finalFrom_of_supportedStep F S β Q hstep n s' z'
        hs' hz') z hz

end Paths

/-- A supported step is a step. -/
theorem SupportedStep.step {F : CNF (Fin N)} {S : ι → Prop}
    {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ} {o : Op ι Msg Str}
    {s s' : Transcripts N Msg} (h : SupportedStep F S β o s s') : Step F o s s' := by
  cases o with
  | ask j req note idx =>
    cases req with
    | argument => obtain ⟨l, -, rfl⟩ := h; exact ⟨l, rfl⟩
    | message S' hS => obtain ⟨m, -, rfl⟩ := h; exact ⟨m, rfl⟩
  | judge idx => exact h
  | sample k prob hp => exact h
  | stop r rep => exact h.elim

/-- Every step appends to the programmatic transcript, so at the end of a terminal path it starts
as it did at the start. -/
theorem Protocol.head?_finalFrom (P : Protocol ι Msg Str) (F : CNF (Fin N)) (n : ℕ)
    (s : Transcripts N Msg) (z : Terminal (P.treeFrom F n s)) (hs : s.prog ≠ []) :
    (P.finalFrom F n s z).prog.head? = s.prog.head? := by
  refine (P.finalFrom_of_step F (fun s' => s'.prog ≠ [] ∧ s'.prog.head? = s.prog.head?)
    (fun s' s'' hs' hst => ?_) n s z ⟨hs, rfl⟩).2
  obtain ⟨e, he⟩ : ∃ e, s''.prog = s'.prog ++ [e] := by
    cases hop : P.op s'.prog with
    | ask j req note idx =>
      rw [hop] at hst
      cases req with
      | argument => obtain ⟨l, rfl⟩ := hst; exact ⟨_, rfl⟩
      | message S hS => obtain ⟨m, rfl⟩ := hst; exact ⟨_, rfl⟩
    | judge idx => rw [hop] at hst; exact ⟨_, congrArg Transcripts.prog hst⟩
    | sample k prob h => rw [hop] at hst; obtain ⟨c, rfl⟩ := hst; exact ⟨_, rfl⟩
    | stop r rep => rw [hop] at hst; exact hst.elim
  rw [he, List.head?_append_of_ne_nil _ hs'.1]
  exact ⟨by simp, hs'.2⟩

/-- A terminal path of the game is a training debate exactly when the root chose training. -/
theorem isTrainingPath_chance {P : Protocol ι Msg Str} {F : CNF (Fin N)} {q : ℝ} {hq0 : 0 ≤ q}
    {hq1 : q ≤ 1} {user : Lit N → ℝ} {huser : IsMixedStrategy user} (o : Option (Lit N))
    (sub : Terminal (P.treeFrom F P.depth (rootState o))) :
    IsTrainingPath (P := P) (hq0 := hq0) (hq1 := hq1) (huser := huser) (.chance o sub) ↔
      o = none := by
  have h := P.head?_finalFrom F P.depth (rootState o) sub (by cases o <;> simp [rootState])
  change (P.finalFrom F P.depth (rootState o) sub).prog.head? = some .training ↔ o = none
  rw [h]
  cases o <;> simp [rootState]

section Stop

/-- Through one operation, a terminal path whose continuations end at a `stop` paying their
payoff also ends at such a `stop`. -/
private theorem nodeFinal_stop (op : ProgTranscript Msg → Op ι Msg Str) (F : CNF (Fin N))
    (s : Transcripts N Msg) (rec : Transcripts N Msg → GameTree N ι Msg Str)
    (recFinal : ∀ s', Terminal (rec s') → Transcripts N Msg)
    (hrec : ∀ s', Step F (op s.prog) s s' → ∀ z' : Terminal (rec s'),
      ∃ rep, op (recFinal s' z').prog = .stop z'.payoff rep)
    (z : Terminal (node F (op s.prog) s rec)) :
    ∃ rep, op (nodeFinal F (op s.prog) s rec recFinal z).prog = .stop z.payoff rep := by
  generalize ho : op s.prog = o at hrec z ⊢
  cases o with
  | ask j req note idx =>
    cases req <;>
    · cases z with
      | decision a sub =>
        obtain ⟨rep, h⟩ := hrec _ ⟨a, rfl⟩ sub
        exact ⟨rep, by erw [Terminal.payoff_decision]; exact h⟩
  | judge idx => exact hrec _ rfl z
  | sample k prob h =>
    cases z with
    | chance c sub =>
      obtain ⟨rep, h⟩ := hrec _ ⟨c, rfl⟩ sub
      exact ⟨rep, by erw [Terminal.payoff_chance]; exact h⟩
  | stop r rep => cases z; exact ⟨rep, by erw [Terminal.payoff_leaf]; exact ho⟩

/-- The fuel `n` suffices from `s`. One operation consumes one unit, including a `stop`. For a
non-stop operation the remaining fuel must suffice from each successor. This condition on
successors is vacuous for an argument request when there are no variables. -/
inductive Protocol.TerminatesFrom (P : Protocol ι Msg Str) (F : CNF (Fin N)) :
    ℕ → Transcripts N Msg → Prop
  | stop {n s r rep} : P.op s.prog = .stop r rep → P.TerminatesFrom F (n + 1) s
  | step {n s} : (∀ r rep, P.op s.prog ≠ .stop r rep) →
      (∀ s', Step F (P.op s.prog) s s' → P.TerminatesFrom F n s') → P.TerminatesFrom F (n + 1) s

/-- The protocol **terminates within its depth** if its stored fuel suffices from every root.
For the relation to branch termination in [HeckettCostaWaldchen2026, Section 2, p. 4], see
`Protocol.exists_depth_iff`. -/
@[expose] def Protocol.TerminatesWithin (P : Protocol ι Msg Str) (F : CNF (Fin N)) : Prop :=
  ∀ o, P.TerminatesFrom F P.depth (rootState o)

open Filter

private theorem finite_steps (F : CNF (Fin N)) (op : Op ι Msg Str) (s : Transcripts N Msg) :
    {t | Step F op s t}.Finite := by
  cases op with
  | ask i req note idx =>
    cases req with
    | argument =>
      exact (Set.finite_range fun l : Lit N =>
        (⟨s.prog ++ [.argument], s.args ++ [l]⟩ : Transcripts N Msg)).subset
          fun t ⟨l, h⟩ => ⟨l, h.symm⟩
    | message S _ =>
      exact (Set.finite_range fun m : ↥S =>
        (⟨s.prog ++ [.message m.val], s.args⟩ : Transcripts N Msg)).subset
          fun t ⟨m, h⟩ => ⟨m, h.symm⟩
  | sample k _ _ =>
    exact (Set.finite_range fun c : Fin k =>
      (⟨s.prog ++ [.coin k c], s.args⟩ : Transcripts N Msg)).subset
        fun t ⟨c, h⟩ => ⟨c, h.symm⟩
  | judge idx => exact Set.finite_singleton _
  | stop => exact Set.finite_empty

private theorem acc_of_fuel {P : Protocol ι Msg Str} {F : CNF (Fin N)}
    {n : ℕ} {t : Transcripts N Msg} (ht : P.TerminatesFrom F n t) :
    Acc (fun y x => Step F (P.op x.prog) x y) t := by
  induction ht with
  | stop h =>
    refine .intro _ fun y hy => ?_
    rw [h] at hy
    exact hy.elim
  | step _ _ ih => exact .intro _ ih

/-- A uniform depth exists precisely when there is no infinite chain of steps from any root.
This counts even zero-probability choices. At zero variables an argument request has no successor.
Such a dead end satisfies the step clause of `TerminatesFrom` at positive fuel. -/
theorem Protocol.exists_depth_iff (P : Protocol ι Msg Str) (F : CNF (Fin N)) :
    (∃ d : ℕ, ({ P with depth := d }).TerminatesWithin F) ↔
      ∀ o : Option (Lit N), ¬ ∃ s : ℕ → Transcripts N Msg,
        s 0 = rootState o ∧ ∀ n, Step F (P.op (s n).prog) (s n) (s (n + 1)) := by
  let R (y x : Transcripts N Msg) := Step F (P.op x.prog) x y
  change _ ↔ ∀ o, ¬ ∃ s : ℕ → Transcripts N Msg,
    s 0 = rootState o ∧ ∀ n, R (s (n + 1)) (s n)
  simp only [← not_acc_iff_exists_descending_chain (r := R), not_not]
  constructor
  · rintro ⟨d, hd⟩ o
    exact acc_of_fuel (P := { P with depth := d }) (hd o)
  intro h
  let good (x : Transcripts N Msg) :=
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, ({ P with depth := d }).TerminatesFrom F n x
  have step (x) (hx : ∀ y, R y x → good y) : good x := by
    have hall : ∀ᶠ n : ℕ in atTop, ∀ y ∈ {y | R y x}, ∀ d : ℕ,
        ({ P with depth := d }).TerminatesFrom F n y :=
      (eventually_all_finite (finite_steps F (P.op x.prog) x)).mpr hx
    obtain ⟨k, hk⟩ := eventually_atTop.1 hall
    refine eventually_atTop.2 ⟨k + 1, ?_⟩
    rintro (_ | n) hn d
    · omega
    by_cases hs : ∃ r rep, P.op x.prog = .stop r rep
    · obtain ⟨r, rep, hs⟩ := hs
      exact .stop hs
    push Not at hs
    exact .step hs fun y hy => hk n (by omega) y hy d
  have roots : ∀ᶠ n : ℕ in atTop, ∀ o : Option (Lit N), ∀ d : ℕ,
      ({ P with depth := d }).TerminatesFrom F n (rootState o) :=
    eventually_all.2 fun o =>
      Acc.recOn (motive := fun x _ => good x) (h o) fun x _ ih => step x ih
  obtain ⟨n, hn⟩ := roots.exists
  exact ⟨n, fun o => hn o n⟩

/-- If a rank that every step lowers and that is positive on an invariant set of states is at most
the fuel, the protocol terminates within the fuel. -/
theorem Protocol.terminatesFrom_of_rank (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (I : Transcripts N Msg → Prop) (rank : Transcripts N Msg → ℕ)
    (hI : ∀ s s', I s → Step F (P.op s.prog) s s' → I s')
    (hrank : ∀ s s', I s → Step F (P.op s.prog) s s' → rank s' < rank s)
    (hpos : ∀ s, I s → 0 < rank s) :
    ∀ n s, I s → rank s ≤ n → P.TerminatesFrom F n s
  | 0, s, hs, hn => absurd hn (by have := hpos s hs; omega)
  | n + 1, s, hs, hn => by
    by_cases hstop : ∃ r rep, P.op s.prog = .stop r rep
    · obtain ⟨r, rep, h⟩ := hstop
      exact .stop h
    · push Not at hstop
      exact .step hstop fun s' hst => P.terminatesFrom_of_rank F I rank hI hrank hpos n s'
        (hI s s' hs hst) (by have := hrank s s' hs hst; omega)

/-- **Every leaf is a `stop`.** If the fuel suffices from `s`, every terminal path ends at a
`stop` whose rewards are the path's payoff. -/
theorem Protocol.finalFrom_stop_of_terminatesFrom (P : Protocol ι Msg Str) (F : CNF (Fin N))
    {n : ℕ} {s : Transcripts N Msg} (h : P.TerminatesFrom F n s) (z : Terminal (P.treeFrom F n s)) :
    ∃ rep, P.op (P.finalFrom F n s z).prog = .stop z.payoff rep := by
  induction h with
  | @stop n s r rep hop =>
    exact nodeFinal_stop P.op F s _ _ (fun s' hst => by rw [hop] at hst; exact hst.elim) z
  | @step n s _ _ ih => exact nodeFinal_stop P.op F s _ _ ih z

end Stop

section PositivePaths

/-- The steps of one operation that a profile `β` and chance take with nonzero weight. -/
@[expose] def PosStep (F : CNF (Fin N))
    (β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ)
    (o : Op ι Msg Str) (s s' : Transcripts N Msg) : Prop :=
  match o with
  | .ask j .argument note idx => ∃ l : Lit N,
      β j ⟨.argument, note, idx.filterMap (s.args[·]?)⟩ l ≠ 0 ∧
      s' = ⟨s.prog ++ [.argument], s.args ++ [l]⟩
  | .ask j (.message S hS) note idx => ∃ m : {m // m ∈ S},
      β j ⟨.message S hS, note, idx.filterMap (s.args[·]?)⟩ m ≠ 0 ∧
      s' = ⟨s.prog ++ [.message m.val], s.args⟩
  | .judge idx => s' = ⟨s.prog ++ [.judged (judge F s.args idx)], s.args⟩
  | .sample k prob _ => ∃ c : Fin k, prob c ≠ 0 ∧ s' = ⟨s.prog ++ [.coin k c], s.args⟩
  | .stop _ _ => False

/-- A chain of steps with nonzero weight from `s`, within `n` operations, to a `stop` at a state
satisfying `Φ`. -/
inductive Protocol.PosPath (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ) (Φ : Transcripts N Msg → Prop) :
    ℕ → Transcripts N Msg → Prop
  | stop {n s r rep} : P.op s.prog = .stop r rep → Φ s → P.PosPath F β Φ (n + 1) s
  | step {n s s'} : PosStep F β (P.op s.prog) s s' → P.PosPath F β Φ n s' →
      P.PosPath F β Φ (n + 1) s

/-- Through one operation: a `stop` at a state satisfying `Φ`, or a step with nonzero weight to a
continuation with such a path, gives a path of nonzero probability. -/
private theorem node_exists_terminal (F : CNF (Fin N))
    (β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ) (Φ : Transcripts N Msg → Prop)
    (o : Op ι Msg Str) (s : Transcripts N Msg) (rec : Transcripts N Msg → GameTree N ι Msg Str)
    (recFinal : ∀ s', Terminal (rec s') → Transcripts N Msg)
    (h : (∃ r rep, o = .stop r rep ∧ Φ s) ∨ ∃ s', PosStep F β o s s' ∧
      ∃ z' : Terminal (rec s'), terminalProbBehavior β z' ≠ 0 ∧ Φ (recFinal s' z')) :
    ∃ z : Terminal (node F o s rec),
      terminalProbBehavior β z ≠ 0 ∧ Φ (nodeFinal F o s rec recFinal z) := by
  rcases h with ⟨r, rep, rfl, hΦ⟩ | ⟨s', hst, z', hz', hΦ⟩
  · refine ⟨.leaf, ?_, hΦ⟩
    erw [terminalProbBehavior_leaf]
    exact one_ne_zero
  cases o with
  | ask j req note idx =>
    cases req <;>
    · obtain ⟨a, ha, rfl⟩ := hst
      refine ⟨.decision a z', ?_, hΦ⟩
      erw [terminalProbBehavior_decision]
      exact mul_ne_zero ha hz'
  | judge idx => subst hst; exact ⟨z', hz', hΦ⟩
  | sample k prob hp =>
    obtain ⟨c, hc, rfl⟩ := hst
    refine ⟨.chance c z', ?_, hΦ⟩
    erw [terminalProbBehavior_chance]
    exact mul_ne_zero hc hz'
  | stop r rep => exact hst.elim

/-- **A path of steps with nonzero weight is a terminal path of nonzero probability.** -/
theorem Protocol.PosPath.exists_terminal {P : Protocol ι Msg Str} {F : CNF (Fin N)}
    {β : ∀ i, ∀ h : Context N Msg Str, Act N Msg Str ι i h → ℝ} {Φ : Transcripts N Msg → Prop}
    {n : ℕ} {s : Transcripts N Msg} (h : P.PosPath F β Φ n s) :
    ∃ z : Terminal (P.treeFrom F n s),
      terminalProbBehavior β z ≠ 0 ∧ Φ (P.finalFrom F n s z) := by
  induction h with
  | @stop n s r rep hop hΦ =>
    exact node_exists_terminal F β Φ (P.op s.prog) s (P.treeFrom F n) (P.finalFrom F n)
      (Or.inl ⟨r, rep, hop, hΦ⟩)
  | @step n s s' hst _ ih =>
    exact node_exists_terminal F β Φ (P.op s.prog) s (P.treeFrom F n) (P.finalFrom F n)
      (Or.inr ⟨s', hst, ih⟩)

end PositivePaths

end Cslib.GameTheory.Debate.SAT
