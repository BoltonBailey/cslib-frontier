/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Foundations.Data.BitString.ShortWords
public import CslibFrontier.Languages.Probabilistic.Transcript
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# The optimal prover against private coins

Fixing the private coins of a verifier leaves a deterministic program making word requests
(`Cslib.Complexity.WordQueryComp`). A verifier whose coins range over a finite set `R` is thus a
family `F : R → WordQueryComp Unit Bool` of such programs, one for every value of the coins, and a
prover interacting with the verifier interacts with `F r` for a uniformly random `r` that it does
not see. It sees only the messages, so after a history of messages and replies
(`Cslib.Complexity.Interaction.History`) the coin values still in play are those of the programs
that sent exactly the messages of the history; what remains of each of them is
`Cslib.Complexity.Interaction.after`.

The value of a history (`Cslib.Complexity.Interaction.value`) counts the programs that accept on
it, plus, for every next message, the best value over the replies. The best reply cannot depend
on the coins: it is chosen once for all the programs sending that message. Sums and maxima range
over the words of length at most `L` (`Cslib.BitString.shortWords`), which suffices for
a bounded family (`Cslib.Complexity.Interaction.IsBounded`): every program makes at most `D`
requests, every message has length at most `L`, and only the first `L` bits of a reply matter.

For a bounded family, the value of the empty history is the largest number of accepting programs
in expectation over the provers: every prover, randomized and stateful, is accepted on average
over `r` with probability at most the value divided by the number of coin values
(`Cslib.Complexity.Interaction.sum_acceptFrom_le_value`), and the deterministic prover that answers
every history with a best reply (`Cslib.Complexity.Interaction.optimalProver`) attains it
(`Cslib.Complexity.Interaction.sum_acceptFrom_optimalProver`). This is the optimal prover of the
proof of `IP ⊆ PSPACE` [Arora and Barak, Chapter 8][AroraBarak09]
[Sipser, Section 10.4][Sipser2013].

The outcome of a program on a history (`Cslib.Complexity.Interaction.outcome`) is also its run
against the history as a replay (`Cslib.Complexity.Interaction.outcome_eq_replay`), which is how a
deterministic machine evaluates it.

## Main definitions

* `Cslib.Complexity.Interaction.History`, `Cslib.Complexity.Interaction.after`,
  `Cslib.Complexity.Interaction.after_of_mem_support_withTranscript`,
  `Cslib.Complexity.Interaction.outcome`: histories and what remains of a program after them.
* `Cslib.Complexity.Interaction.acceptFrom`: the probability that a prover accepts from a state.
* `Cslib.Complexity.Interaction.value`: the value of a history.
* `Cslib.Complexity.Interaction.IsBounded`: bounds on rounds, messages and the replies read.
* `Cslib.Complexity.Prover.ofHistoryFun`: the deterministic prover answering every message by a
  function of the history and the message.
* `Cslib.Complexity.Interaction.encReplyInput`: the encoding of the input of a computation of a
  reply.
* `Cslib.Complexity.Interaction.optimalProver`: the prover answering with best replies.
* `Cslib.Complexity.Interaction.replay`: a run against a history.

## Main results

* `Cslib.Complexity.Interaction.sum_acceptFrom_le_value`: no prover beats the value.
* `Cslib.Complexity.Interaction.sum_acceptFrom_ofHistoryFun`: a reply function attaining the best
  value attains the value.
* `Cslib.Complexity.Interaction.sum_acceptFrom_optimalProver`: the optimal prover attains it.
* `Cslib.Complexity.Interaction.value_le_card`: the value is at most the number of coin values.
* `Cslib.Complexity.Interaction.outcome_eq_replay`: outcomes are replays.
* `Cslib.Complexity.Interaction.length_encReplyInput_take_le`: length bound on `encReplyInput` for
  a history prefix and message under uniform history and message/reply length bounds.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

@[expose] public section

namespace Cslib.Complexity.Interaction

open Cslib.Probability

variable {α : Type}

/-! ### Histories -/

/-- A history of an interaction: the messages of the verifier, each with the reply of the prover,
in order. -/
abbrev History := List (List Bool × List Bool)

/-- What remains of the program `p` after the history `h`, if `p` sends exactly the messages of
`h` when it receives its replies. -/
def after : WordQueryComp Unit α → History → Option (WordQueryComp Unit α)
  | p, [] => some p
  | .pure _, _ :: _ => none
  | .liftBind q next, (m, y) :: h => if m = q.2 then after (next y) h else none

@[simp] theorem after_nil (p : WordQueryComp Unit α) : after p [] = some p := by
  cases p <;> rfl

@[simp] theorem after_pure_cons (a : α) (x : List Bool × List Bool) (h : History) :
    after (pure a : WordQueryComp Unit α) (x :: h) = none := rfl

theorem after_query_bind_cons (m : List Bool) (next : List Bool → WordQueryComp Unit α)
    (m' y : List Bool) (h : History) :
    after (OracleComp.query ((), m) >>= next) ((m', y) :: h) =
      if m' = m then after (next y) h else none := rfl

/-- What remains after a concatenation is what remains of what remains. -/
theorem after_append (p : WordQueryComp Unit α) (h e : History) :
    after p (h ++ e) = (after p h).bind (after · e) := by
  fun_induction after p h with
  | case1 => simp -- p, []
  | case2 => rfl -- pure, _ :: _
  | case3 _ _ _ _ ih => exact (ite_eq_left rfl).trans ih -- liftBind, message matches
  | case4 _ _ _ _ _ hne => exact ite_eq_right hne -- liftBind, message differs

/-- Replaying a deterministic word-query program along any transcript in the support of its
`withTranscript` run reaches its returned value. -/
theorem after_of_mem_support_withTranscript {State : Type}
    (oracle : (q : Unit × List Bool) → StateT State PMF (List Bool)) :
    ∀ (prog : WordQueryComp Unit α) (s : State) {a : α} {s' : State}
      {tr : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)},
      (a, s', tr) ∈ ((OracleComp.interpret (OracleComp.withTranscript oracle) prog).run
        (s, [])).support →
      after prog (tr.map fun ⟨(_, m), y⟩ => (m, y)).reverse = some (.pure a) := by
  intro prog
  induction prog using PFunctor.FreeM.induction with
  | pure res =>
    intro s a s' tr hmem
    change (a, s', tr) ∈ (PMF.pure (res, s, [])).support at hmem
    have h := (PMF.mem_support_pure_iff _ _).mp hmem
    cases h
    rfl
  | lift_bind q cont ih =>
    obtain ⟨⟨⟩, m⟩ := q
    intro s a s' tr hmem
    change (a, s', tr) ∈ ((OracleComp.interpret (OracleComp.withTranscript oracle)
      (OracleComp.query ((), m) >>= cont)).run (s, [])).support at hmem
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨y, s₁, tr₁⟩, hq, hrest⟩ := hmem
    simp only [StateT.run, OracleComp.withTranscript, PMF.mem_support_map_iff] at hq
    obtain ⟨⟨y', s₁'⟩, _, heq⟩ := hq
    cases heq
    rw [OracleComp.run_interpret_withTranscript_append, PMF.mem_support_map_iff] at hrest
    obtain ⟨⟨a', s'', fresh⟩, hfresh, htr⟩ := hrest
    cases htr
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    change after (OracleComp.query ((), m) >>= cont) _ = _
    rw [after_query_bind_cons, ite_eq_left rfl]
    exact ih y' s₁' hfresh

/-- The outcome of a program after a history: it has finished with a result, it sends a message,
or it does not send the messages of the history. -/
inductive Outcome where
  /-- The program has finished with this result. -/
  | done (result : Bool)
  /-- The program sends this message. -/
  | ask (message : List Bool)
  /-- The program does not send the messages of the history. -/
  | invalid
  deriving DecidableEq

/-- The outcome of `p` after the history `h`. -/
def outcome (p : WordQueryComp Unit Bool) (h : History) : Outcome :=
  match after p h with
  | none => .invalid
  | some (.pure b) => .done b
  | some (.liftBind q _) => .ask q.2

/-- A program that is still in play after a one-step extension sent its message. -/
private theorem outcome_eq_ask_of_after_append_singleton {p : WordQueryComp Unit Bool} {h : History}
    {m y : List Bool} (hp : (after p (h ++ [(m, y)])).isSome) : outcome p h = .ask m := by
  rw [after_append] at hp
  unfold outcome
  rcases hah : after p h with _ | ⟨b⟩ | ⟨q, next⟩ <;> rw [hah] at hp
  · cases hp
  · cases hp
  · by_cases hm : m = q.2 <;> simp [Option.bind, after, hm] at hp ⊢

/-! ### Acceptance against a prover -/

/-- The probability that the prover `P`, from its state `s`, makes what remains of a program
accept; `0` when nothing remains. -/
noncomputable def acceptFrom {Operation : Type} (P : Prover Operation) (s : P.State) :
    Option (WordQueryComp Operation Bool) → ENNReal
  | none => 0
  | some p => ((OracleComp.interpret P.respond p).run s).map Prod.fst true

@[simp] theorem acceptFrom_none {Operation : Type} (P : Prover Operation) (s : P.State) :
    acceptFrom P s none = 0 := rfl

/-- A finished program accepts exactly when its result is `true`. -/
theorem acceptFrom_pure {Operation : Type} (P : Prover Operation) (s : P.State) (b : Bool) :
    acceptFrom P s (some (pure b)) = if b then 1 else 0 := by
  simp only [acceptFrom, interp_norm, pmf_norm, PMF.pure_apply]
  cases b <;> simp

/-- A message is answered by the prover, and what remains continues from its new state. -/
theorem acceptFrom_query_bind (P : Prover Unit) (s : P.State) (m : List Bool)
    (next : List Bool → WordQueryComp Unit Bool) :
    acceptFrom P s (some (OracleComp.query ((), m) >>= next)) =
      ∑' ys : List Bool × P.State, (P.respond ((), m)).run s ys * acceptFrom P ys.2
        (some (next ys.1)) := by
  simp only [acceptFrom, interp_norm, pmf_norm, PMF.bind_apply]

/-! ### The value of a history -/

variable {R : Type} [Fintype R] (F : R → WordQueryComp Unit Bool) (L : ℕ)

open Classical in
/-- The number of coin values whose programs accept after the history `h`. -/
def accepted (h : History) : ℕ :=
  (Finset.univ.filter fun r => outcome (F r) h = .done true).card

/-- The value of the history `h` with `n` rounds to go: the accepting programs, plus, for every
next message of length at most `L`, the best value over the replies of length at most `L`. -/
noncomputable def value : ℕ → History → ℕ
  | 0, h => accepted F h
  | n + 1, h => accepted F h + ∑ m ∈ BitString.shortWords L, (BitString.shortWords L).sup fun y =>
      value n (h ++ [(m, y)])

/-- A family of programs makes at most `D` requests, sends messages of length at most `L`, and
reads only the first `L` bits of each reply. -/
structure IsBounded (D L : ℕ) : Prop where
  /-- Every program has finished after `D` messages. -/
  rounds : ∀ r h m, outcome (F r) h = .ask m → h.length < D
  /-- Every message has length at most `L`. -/
  message : ∀ r h m, outcome (F r) h = .ask m → m.length ≤ L
  /-- Only the first `L` bits of a reply matter. -/
  reply : ∀ r h m y e, outcome (F r) (h ++ (m, y) :: e) = outcome (F r) (h ++ (m, y.take L) :: e)

variable {F L} {D : ℕ}

private theorem accepted_congr {h h' : History}
    (hh : ∀ r, outcome (F r) h = outcome (F r) h') : accepted F h = accepted F h' := by
  simp only [accepted, hh]

/-- The value of a history depends only on the outcomes of its extensions. -/
theorem value_congr {h h' : History}
    (hh : ∀ r e, outcome (F r) (h ++ e) = outcome (F r) (h' ++ e)) (n : ℕ) :
    value F L n h = value F L n h' := by
  induction n generalizing h h' with
  | zero => exact accepted_congr fun r => by simpa using hh r []
  | succ n ih =>
    simp only [value, accepted_congr fun r => by simpa using hh r []]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sup_congr rfl fun y _ => ih ?_)
    intro r e
    simpa only [List.append_assoc, List.singleton_append] using hh r ((m, y) :: e)

/-- Only the first `L` bits of a reply matter to the value. -/
private theorem value_take (hF : IsBounded F D L) (n : ℕ) (h : History) (m y : List Bool) :
    value F L n (h ++ [(m, y)]) = value F L n (h ++ [(m, y.take L)]) :=
  value_congr (fun r e => by
    simpa only [List.append_assoc, List.singleton_append] using hF.reply r h m y e) n

open Classical in
/-- **The value is at most the number of coin values** whose programs follow the history. -/
theorem value_le_card (n : ℕ) (h : History) :
    value F L n h ≤ (Finset.univ.filter fun r => outcome (F r) h ≠ .invalid).card := by
  induction n generalizing h with
  | zero =>
    refine Finset.card_le_card fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr ▸ nofun
  | succ n ih =>
    simp only [value, accepted]
    have hstep (m : List Bool) :
        ((BitString.shortWords L).sup fun y => value F L n (h ++ [(m, y)])) ≤
        (Finset.univ.filter fun r => outcome (F r) h = .ask m).card :=
      Finset.sup_le fun y _ => (ih _).trans (Finset.card_le_card fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact outcome_eq_ask_of_after_append_singleton (y := y)
          (Option.isSome_iff_ne_none.mpr fun hah => hr (by simp [outcome, hah])))
    refine (Nat.add_le_add_left (Finset.sum_le_sum fun m _ => hstep m) _).trans ?_
    rw [← Finset.card_biUnion (fun m _ m' _ hmm' => Finset.disjoint_filter.mpr
      fun r _ hr hr' => hmm' (Outcome.ask.inj (hr.symm.trans hr'))),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun r hr hr' => by
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
        obtain ⟨_, _, hm⟩ := hr'
        exact absurd (hr.symm.trans hm) nofun)]
    refine Finset.card_le_card fun r hr => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hr ⊢
    rcases hr with hr | ⟨m, _, hr⟩ <;> rw [hr] <;> exact nofun

/-! ### No prover beats the value -/

/-- One round of a prover against a program: if the program has finished, it accepts or not; if
it sends a message of length at most `L`, the prover answers and what remains continues. -/
theorem acceptFrom_after_eq (P : Prover Unit) (s : P.State) (p : WordQueryComp Unit Bool)
    (h : History) (hp : ∀ m, outcome p h = .ask m → m.length ≤ L) :
    acceptFrom P s (after p h) = (if outcome p h = .done true then 1 else 0) +
      ∑ m ∈ BitString.shortWords L, ∑' ys : List Bool × P.State,
        (P.respond ((), m)).run s ys * acceptFrom P ys.2 (after p (h ++ [(m, ys.1)])) := by
  simp only [after_append]
  unfold outcome at hp ⊢
  rcases hah : after p h with _ | ⟨b⟩ | ⟨q, next⟩
  · simp
  · change acceptFrom P s (some (pure b)) = _
    rw [acceptFrom_pure]
    cases b <;> simp
  · simp only [hah] at hp
    simp only [reduceCtorEq, ite_false, zero_add, Option.bind_some, after]
    obtain ⟨⟨⟩, m⟩ := q
    have hm : m ∈ BitString.shortWords L := BitString.mem_shortWords.mpr (hp m rfl)
    rw [Finset.sum_eq_single_of_mem m hm fun m' _ hm' => by simp [hm']]
    simp only [ite_true]
    exact acceptFrom_query_bind P s m next

omit [Fintype R] in
/-- With no rounds left (`D ≤ h.length`), a program of a bounded family sends no further message,
so a prover makes it accept exactly when it has already accepted. -/
theorem acceptFrom_after_of_le (hF : IsBounded F D L) (P : Prover Unit) (s : P.State)
    (r : R) {h : History} (hD : D ≤ h.length) :
    acceptFrom P s (after (F r) h) = if outcome (F r) h = .done true then 1 else 0 := by
  unfold outcome
  match hah : after (F r) h with
  | none => simp
  | some (.pure b) =>
    change acceptFrom P s (some (pure b)) = _
    cases b <;> simp [acceptFrom_pure]
  | some (.liftBind q _) =>
    exact absurd (hF.rounds r h q.2 (by rw [outcome, hah])) (not_lt.mpr hD)

private theorem sum_ite_outcome_eq_accepted (h : History) :
    (∑ r : R, if outcome (F r) h = .done true then (1 : ENNReal) else 0) = accepted F h := by
  classical
  rw [accepted, ← Finset.sum_boole]

private theorem sum_acceptFrom_after_eq (hF : IsBounded F D L) (P : Prover Unit) (s : P.State)
    (h : History) :
    ∑ r, acceptFrom P s (after (F r) h) = (accepted F h : ENNReal) +
      ∑ m ∈ BitString.shortWords L, ∑ r, ∑' ys : List Bool × P.State,
        (P.respond ((), m)).run s ys * acceptFrom P ys.2 (after (F r) (h ++ [(m, ys.1)])) := by
  simp only [Finset.sum_congr rfl fun r _ => acceptFrom_after_eq P s (F r) h
    (fun m hm => hF.message r h m hm), Finset.sum_add_distrib, sum_ite_outcome_eq_accepted]
  rw [Finset.sum_comm]

/-- **No prover beats the value**, from any history it is in and any of its states: the
probabilities that `P` makes what remains of the programs accept sum to at most the value, when
the programs have at most `n` rounds to go. -/
private theorem sum_acceptFrom_after_le (hF : IsBounded F D L) (P : Prover Unit) (n : ℕ)
    (h : History) (hn : D ≤ h.length + n) (s : P.State) :
    ∑ r, acceptFrom P s (after (F r) h) ≤ value F L n h := by
  induction n generalizing h s with
  | zero =>
    simp only [value, Finset.sum_congr rfl fun r _ => acceptFrom_after_of_le hF P s r (by omega)]
    exact (sum_ite_outcome_eq_accepted h).le
  | succ n ih =>
    rw [sum_acceptFrom_after_eq hF P s h]
    simp only [value, Nat.cast_add, Nat.cast_sum]
    gcongr with m _
    rw [← Summable.tsum_finsetSum fun r _ => CompleteLattice.summable]
    simp_rw [← Finset.mul_sum]
    refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le ((P.respond ((), m)).run s) fun ys => ?_
    refine (ih (h ++ [(m, ys.1)]) (by simp; omega) ys.2).trans ?_
    rw [value_take hF]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun y => value F L n (h ++ [(m, y)]))
      (BitString.mem_shortWords.mpr (List.length_take_le _ _)))

/-- **No prover beats the value**: for a bounded family, every prover makes the programs accept
with probabilities summing to at most the value of the empty history. -/
theorem sum_acceptFrom_le_value (hF : IsBounded F D L) (P : Prover Unit) :
    ∑ r, acceptFrom P P.init (some (F r)) ≤ value F L D [] := by
  simpa using sum_acceptFrom_after_le hF P D [] (by simp) P.init

/-! ### The optimal prover -/

omit [Fintype R] in
/-- Once `D` messages are exchanged, no program continues. -/
private theorem outcome_append_singleton_invalid (hF : IsBounded F D L) {h : History}
    (hD : D ≤ h.length) (r : R) (x : List Bool × List Bool) :
    outcome (F r) (h ++ [x]) = .invalid := by
  unfold outcome
  rw [after_append]
  rcases hah : after (F r) h with _ | ⟨b⟩ | ⟨q, next⟩
  · simp only [Option.bind_none]
  · simp only [Option.bind_some]
    rfl
  · have hask : outcome (F r) h = .ask q.2 := by unfold outcome; rw [hah]
    have := hF.rounds r h q.2 hask
    lia

/-- With `D ≤ h.length`, the value of `h` is the number of accepting programs, whatever the number
of rounds to go. -/
theorem value_eq_accepted_of_le (hF : IsBounded F D L) {h : History} (hD : D ≤ h.length)
    (n : ℕ) : value F L n h = accepted F h := by
  cases n with
  | zero => rfl
  | succ n =>
    have hz (m : List Bool) :
        (BitString.shortWords L).sup (fun y => value F L n (h ++ [(m, y)])) = 0 := by
      refine Nat.le_zero.mp (Finset.sup_le fun y _ => ?_)
      refine (value_le_card n _).trans ?_
      simp [outcome_append_singleton_invalid hF hD]
    simp only [value, hz, Finset.sum_const_zero, add_zero]

/-- **The value depends only on the rounds that remain** of the `D` allowed. -/
theorem value_eq_of_le (hF : IsBounded F D L) (n : ℕ) :
    ∀ h : History, D ≤ h.length + n → value F L n h = value F L (D - h.length) h := by
  induction n with
  | zero =>
    intro h hn
    rw [Nat.sub_eq_zero_of_le (by lia)]
  | succ n ih =>
    intro h hn
    by_cases hD : D ≤ h.length
    · rw [value_eq_accepted_of_le hF hD, value_eq_accepted_of_le hF hD]
    · obtain ⟨k, hk⟩ : ∃ k, D - h.length = k + 1 := ⟨D - h.length - 1, by lia⟩
      rw [hk]
      simp only [value]
      congr 1
      refine Finset.sum_congr rfl fun m _ => Finset.sup_congr rfl fun y _ => ?_
      rw [ih _ (by simp only [List.length_append, List.length_singleton]; lia)]
      congr 1
      simp only [List.length_append, List.length_singleton]
      lia

section Optimal

variable (F L)

/-- A reply of length at most `L` that is best for the message `m` after the history `h`, with `n`
rounds to go after it. -/
noncomputable def bestReply (n : ℕ) (h : History) (m : List Bool) : List Bool :=
  ((BitString.shortWords L).exists_max_image (fun y => value F L n (h ++ [(m, y)]))
    ⟨[], BitString.nil_mem_shortWords L⟩).choose

/-- A best reply is a short word. -/
theorem bestReply_mem (n : ℕ) (h : History) (m : List Bool) :
    bestReply F L n h m ∈ BitString.shortWords L :=
  ((BitString.shortWords L).exists_max_image (fun y => value F L n (h ++ [(m, y)]))
    ⟨[], BitString.nil_mem_shortWords L⟩).choose_spec.1

/-- The best reply attains the best value. -/
theorem value_bestReply (n : ℕ) (h : History) (m : List Bool) :
    value F L n (h ++ [(m, bestReply F L n h m)]) =
      (BitString.shortWords L).sup fun y => value F L n (h ++ [(m, y)]) :=
  le_antisymm (Finset.le_sup (f := fun y => value F L n (h ++ [(m, y)]))
      (bestReply_mem F L n h m))
    (Finset.sup_le fun y hy =>
      ((BitString.shortWords L).exists_max_image (fun y => value F L n (h ++ [(m, y)]))
        ⟨[], BitString.nil_mem_shortWords L⟩).choose_spec.2 y hy)

open Turing.MultiTapeTM in
/-- The input of a computation of a reply, encoded by its fields: the instance (or advice word),
the history, and the message, in this order, with no tag bits: the bit list is
`delimit (enc a) ++ delimit (encHistory h) ++ m`, where `delimit` is the framing of the first
component of `encProd` and the trailing message `m` is not framed. The history is encoded as the
list of its pairs of message and reply. -/
abbrev encReplyInput {α : Type} (enc : α ↪ List Bool) : α × (History × List Bool) ↪ List Bool :=
  encProd enc (encProd (encList (encProd encBits encBits)) encBits)

open Turing.MultiTapeTM in
/-- Upper bound on the length of `encReplyInput enc (a, h.take k, h[k].1)` when `h` has at most
`L` entries whose messages and replies have length at most `A` and `B`. -/
theorem length_encReplyInput_take_le {α : Type} (enc : α ↪ List Bool) (a : α) {h : History}
    {L A B : ℕ} (hlen : h.length ≤ L) (he : ∀ e ∈ h, e.1.length ≤ A ∧ e.2.length ≤ B)
    (k : Fin h.length) :
    (encReplyInput enc (a, h.take k.val, (h[k.val]).1)).length ≤
      2 * (enc a).length + 1 + 2 * (L * (2 * (2 * A + 1 + B) + 1)) + 1 + A := by
  have hkmem : h[k.val] ∈ h := List.getElem_mem k.isLt
  have hmsg : (h[k.val]).1.length ≤ A := (he _ hkmem).1
  have htake_len : (h.take k.val).length ≤ L :=
    ((List.length_take_le k.val h).trans k.isLt.le).trans hlen
  have hhist : (encList (encProd encBits encBits) (h.take k.val)).length ≤
      L * (2 * (2 * A + 1 + B) + 1) := by
    refine (length_encList_le (encProd encBits encBits) (h.take k.val) fun e hm => ?_).trans
      (Nat.mul_le_mul_right _ htake_len)
    have hm' := he e (List.mem_of_mem_take hm)
    enc_len
  enc_len [encReplyInput]

/-- The deterministic prover answering every message `m` after the history `h` with `g h m`; its
state is the history. -/
noncomputable abbrev _root_.Cslib.Complexity.Prover.ofHistoryFun
    (g : History → List Bool → List Bool) : Prover Unit where
  State := History
  init := []
  respond q h := PMF.pure (g h q.2, h ++ [(q.2, g h q.2)])

variable {F L}

/-- **A reply function attaining the best value attains the value from every history it is in.** -/
private theorem sum_acceptFrom_ofHistoryFun_after (hF : IsBounded F D L)
    (g : History → List Bool → List Bool)
    (hg : ∀ h m, h.length < D → value F L (D - h.length - 1) (h ++ [(m, g h m)]) =
      (BitString.shortWords L).sup fun y => value F L (D - h.length - 1) (h ++ [(m, y)]))
    (n : ℕ) (h : History) (hn : h.length + n = D) :
    ∑ r, acceptFrom (Prover.ofHistoryFun g) h (after (F r) h) = value F L n h := by
  induction n generalizing h with
  | zero =>
    rw [value, Finset.sum_congr rfl fun r _ =>
      acceptFrom_after_of_le hF (Prover.ofHistoryFun g) h r (by lia)]
    exact sum_ite_outcome_eq_accepted h
  | succ n ih =>
    classical
    rw [sum_acceptFrom_after_eq hF (Prover.ofHistoryFun g) h h]
    simp only [value, Nat.cast_add, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hD : D - h.length - 1 = n := by lia
    have hbest := hg h m (by lia)
    rw [hD] at hbest
    simp only [StateT.run, PMF.pure_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_congr rfl fun r _ => tsum_ite_eq _ _, ← hbest]
    exact_mod_cast ih _ (by
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
      lia)

/-- **A reply function attaining the best value attains the value of the empty history**: the
deterministic prover answering by `g` makes the programs accept with probabilities summing to the
value. -/
theorem sum_acceptFrom_ofHistoryFun (hF : IsBounded F D L) (g : History → List Bool → List Bool)
    (hg : ∀ h m, h.length < D → value F L (D - h.length - 1) (h ++ [(m, g h m)]) =
      (BitString.shortWords L).sup fun y => value F L (D - h.length - 1) (h ++ [(m, y)])) :
    ∑ r, acceptFrom (Prover.ofHistoryFun g) (Prover.ofHistoryFun g).init (some (F r)) =
      value F L D [] := by
  have := sum_acceptFrom_ofHistoryFun_after hF g hg D [] (by simp)
  simp only [after_nil] at this
  exact this

variable (F L) in
/-- The optimal prover: its state is the history so far, and it answers every message with a best
reply for the rounds left of `D`. -/
noncomputable def optimalProver (D : ℕ) : Prover Unit :=
  Prover.ofHistoryFun fun h m => bestReply F L (D - h.length - 1) h m

/-- **The optimal prover attains the value**: for a bounded family, it makes the programs accept
with probabilities summing to the value of the empty history. -/
theorem sum_acceptFrom_optimalProver (hF : IsBounded F D L) :
    ∑ r, acceptFrom (optimalProver F L D) (optimalProver F L D).init (some (F r)) =
      value F L D [] :=
  sum_acceptFrom_ofHistoryFun hF _ fun h m _ => value_bestReply F L _ h m

end Optimal

/-! ### Replays -/

/-- The replay monad: a history to answer from, and failure with the message sent when the
history is exhausted, or with `none` when a message does not match the history. -/
abbrev ReplayM := StateT History (Except (Option (List Bool)))

/-- Answer a message from the history. -/
def replayAnswer (q : Unit × List Bool) : ReplayM (List Bool) := fun h =>
  match h with
  | [] => .error (some q.2)
  | (m, y) :: h => if m = q.2 then .ok (y, h) else .error none

/-- Run a program against a history. -/
def replay (p : WordQueryComp Unit α) : ReplayM α := OracleComp.interpret replayAnswer p

/-- The outcome of a replay: the result when it consumed the whole history, the pending message
when it ran out of history, and `invalid` otherwise. -/
def replayOutcome : Except (Option (List Bool)) (Bool × History) → Outcome
  | .ok (b, []) => .done b
  | .ok (_, _ :: _) => .invalid
  | .error (some m) => .ask m
  | .error none => .invalid

/-- **Outcomes are replays.** -/
theorem outcome_eq_replay (p : WordQueryComp Unit Bool) (h : History) :
    outcome p h = replayOutcome ((replay p).run h) := by
  induction p generalizing h with
  | pure b => cases h <;> rfl
  | liftBind q next ih =>
    obtain ⟨⟨⟩, m⟩ := q
    cases h with
    | nil => rfl
    | cons x h =>
      change outcome _ _ = replayOutcome ((replayAnswer ((), m) >>= fun u => replay (next u)).run _)
      rw [StateT.run_bind]
      by_cases hm : x.1 = m <;> simp only [outcome, after, StateT.run, replayAnswer, hm, ↓reduceIte]
      · exact ih x.2 h
      · rfl

end Cslib.Complexity.Interaction
