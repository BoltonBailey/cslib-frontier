/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP.GameTree
public import CslibFrontier.Computability.Complexity.Classes.IP.Simulation
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# `IP ⊆ PSPACE`

Every problem with an interactive proof is decided within polynomial space
(`Cslib.Complexity.IP_subset_PSPACE`) [Arora and Barak, Chapter 8][AroraBarak09]
[Sipser, Section 10.4][Sipser2013].

The model is that of `Cslib.Complexity.IP`. The verifier is strict oracle PPT: one finite fair-coin
oracle machine `M` and one clock `t = c * (n + 1) ^ d`, for instances encoded with `n` bits, realize
it against every stateful prover. So the coins are private and there are at most `t` of them, one
per instruction; the verifier sends at most `t` messages, each shorter than `t`, and reads at most
the first `t` bits of every reply. Provers are arbitrary: randomized, stateful and
computationally unbounded; they see the messages but not the coins. The thresholds are `2 / 3`
and `1 / 3`.

The proof computes the acceptance probability of the optimal prover exactly, as a count of coin
values:

* Fixing the `t` coins of the run leaves programs making word requests
  (`Cslib.Complexity.Interaction.coinFamily`), and acceptance averages over the coins
  (`Cslib.Complexity.Interaction.acceptProb_eq_sum`). The programs form a bounded family
  (`Cslib.Complexity.Interaction.isBounded_coinFamily`), so the value `W` of the empty history
  (`Cslib.Complexity.Interaction.value`) bounds every prover by `W / 2 ^ t`, and the optimal prover
  attains it. With completeness `2 / 3` and soundness `1 / 3`, an instance is a member exactly when
  `2 ^ t < 2 * W` (`Cslib.Complexity.mem_iff_two_pow_lt_value`).
* `W` is the value of a game tree whose messages and replies are coded by the words of length
  `t + 1` containing a `true`, enumerated by a binary counter
  (`Cslib.Complexity.Interaction.image_decodeWord_iterate_firstCode`,
  `Cslib.Complexity.Interaction.gameTree_value_eq`). Its leaf values count the accepting coin
  values, within polynomial space
  (`Cslib.Complexity.Interaction.computableInPolySpace_countAccepts`).
* The explicit-stack evaluator of a game tree with given leaf values
  (`Cslib.Complexity.Interaction.evaluateWith`) runs for `2 ^ ((t + 1) * (2 * t + 1))` evaluator
  iterations (a count of loop iterations, not of machine steps), with at most `t` frames of `O(t)`
  bits each. The machine resource theorem proved here bounds space only: it computes the value
  within polynomial space when the leaf values are within polynomial space, and states no explicit
  exponential bound on machine time
  (`Cslib.Complexity.Interaction.evaluateWith_eq`,
  `Cslib.Complexity.Interaction.computableInPolySpace_evaluateWith`). For the leaf values of the
  verifier after a history (`Cslib.Complexity.Interaction.evalFrom`) it computes the value of the
  history (`Cslib.Complexity.Interaction.evalFrom_eq`,
  `Cslib.Complexity.Interaction.computableInPolySpace_evalFrom`), and from the empty history `W`
  (`Cslib.Complexity.Interaction.evaluate`, `Cslib.Complexity.Interaction.evaluate_eq`,
  `Cslib.Complexity.Interaction.computableInPolySpace_evaluate`).

The converse inclusion `PSPACE ⊆ IP` (`Cslib.Complexity.PSPACE_subset_IP`), and with it
`IP = PSPACE` (`Cslib.Complexity.IP_eq_PSPACE`), is proved downstream in
`CslibFrontier.Computability.Complexity.Classes.IP.Shamir`.

## Main definitions

* `Cslib.Complexity.Interaction.decodeWord`, `Cslib.Complexity.Interaction.firstCode`,
  `Cslib.Complexity.Interaction.lastCode`: the codes of the short words.
* `Cslib.Complexity.Interaction.leafValue`: the leaf values, the accepting programs.
* `Cslib.Complexity.Interaction.evalStepWith`, `Cslib.Complexity.Interaction.evaluateWith`: the
  evaluation of a game tree with given leaf values.
* `Cslib.Complexity.Interaction.shiftFamily`: a family of programs started after a history.
* `Cslib.Complexity.Interaction.evalFrom`, `Cslib.Complexity.Interaction.evaluate`: the evaluation
  with the leaf values of the verifier after a history, and from the empty history.

## Main results

* `Cslib.Complexity.Interaction.image_decodeWord_iterate_firstCode`: the codes enumerate the short
  words.
* `Cslib.Complexity.Interaction.gameTree_value_eq`: the value is the value of the game tree.
* `Cslib.Complexity.Interaction.evaluateWith_eq`: the evaluation computes the value of the game
  tree.
* `Cslib.Complexity.Interaction.computableInPolySpace_evaluateWith`: within polynomial space, given
  the leaf values.
* `Cslib.Complexity.Interaction.value_shiftFamily`: the value of a shifted family.
* `Cslib.Complexity.Interaction.evalFrom_eq`: the evaluation from a history computes its value.
* `Cslib.Complexity.Interaction.computableInPolySpace_evalFrom`: within polynomial space.
* `Cslib.Complexity.Interaction.evaluate_eq`: the evaluation computes the value.
* `Cslib.Complexity.Interaction.computableInPolySpace_evaluate`: within polynomial space.
* `Cslib.Complexity.mem_iff_two_pow_lt_value`: the value decides the problem.
* `Cslib.Complexity.IP_subset_PSPACE`: `IP ⊆ PSPACE`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

@[expose] public section

namespace Cslib.Complexity.Interaction

open Finset
open Cslib.BitString (increment lsbValue)

/-! ### Enumerating the short words -/

/-- The word coded by `u`: what follows its first `true`. -/
def decodeWord (u : List Bool) : List Bool := u.drop (u.idxOf true + 1)

/-- The code of a word `w` of length at most `L` among the words of length `L + 1`: `L - |w|`
zeros, a one, then `w`. -/
def encodeWord (L : ℕ) (w : List Bool) : List Bool :=
  List.replicate (L - w.length) false ++ true :: w

/-- Decoding inverts coding. -/
theorem decodeWord_encodeWord (L : ℕ) (w : List Bool) : decodeWord
    (encodeWord L w) = w := by
  simp [decodeWord, encodeWord, List.idxOf_true_replicate_false_append, List.drop_append]

/-- The code of a word of length at most `L` has length `L + 1`. -/
theorem length_encodeWord {L : ℕ} {w : List Bool} (hw : w.length ≤ L) :
    (encodeWord L w).length = L + 1 := by
  enc_len [encodeWord]

private theorem true_mem_encodeWord (L : ℕ) (w : List Bool) : true ∈ encodeWord L w := by
  simp [encodeWord]

/-- Any word decoded from a code of length `L + 1` has length at most `L`. -/
theorem length_decodeWord_le {L : ℕ} {u : List Bool} (hu : u.length = L + 1) :
    (decodeWord u).length ≤ L := by
  simp only [decodeWord, List.length_drop]
  lia

/-- A word with a `true` is its first `true` preceded by zeros and followed by its decoding. -/
private theorem eq_replicate_append_decodeWord {u : List Bool} (ht : true ∈ u) :
    u = List.replicate (u.idxOf true) false ++ true :: decodeWord u :=
  List.eq_replicate_idxOf_true ht

/-- Coding inverts decoding on the words of length `L + 1` with a `true`. -/
private theorem encodeWord_decodeWord {L : ℕ} {u : List Bool} (hu : u.length = L + 1)
    (ht : true ∈ u) :
    encodeWord L (decodeWord u) = u := by
  have hlen := congrArg List.length (eq_replicate_append_decodeWord ht)
  simp only [List.length_append, List.length_replicate, List.length_cons, hu] at hlen
  have hidx : L - (decodeWord u).length = u.idxOf true := by lia
  rw [encodeWord, hidx, ← eq_replicate_append_decodeWord ht]

variable (L : ℕ)

/-- The first code, `1` in binary. -/
def firstCode : List Bool := true :: List.replicate L false

/-- Whether a code is the last one, all ones. -/
def lastCode (u : List Bool) : Bool := decide (u = List.replicate (L + 1) true)

/-- The number of codes, and of the words of length at most `L`. -/
def codeCount : ℕ := 2 ^ (L + 1) - 1

/-- There is at least one code. -/
theorem codeCount_pos : 0 < codeCount L := by
  have := Nat.one_lt_two_pow (n := L + 1) (by lia)
  simp only [codeCount]
  lia

private theorem iterate_firstCode (i : ℕ) :
    increment^[i] (firstCode L) = increment^[i + 1] (List.replicate (L + 1) false) :=
  (Function.iterate_succ_apply increment i (List.replicate (L + 1) false)).symm

variable {L}

/-- The `i`-th code has value `i + 1` and length `L + 1`. -/
private theorem lsbValue_iterate_firstCode {i : ℕ} (hi : i < codeCount L) :
    lsbValue (increment^[i] (firstCode L)) = i + 1 ∧
      (increment^[i] (firstCode L)).length = L + 1 := by
  rw [iterate_firstCode]
  exact BitString.iterate_increment (L + 1) (i + 1) (by simp only [codeCount] at hi; lia)

/-- The last code is the `codeCount L`-th. -/
private theorem lastCode_iterate_firstCode {i : ℕ} (hi : i < codeCount L) :
    lastCode L (increment^[i] (firstCode L)) = decide (i + 1 = codeCount L) := by
  obtain ⟨hv, hl⟩ := lsbValue_iterate_firstCode hi
  have hall := BitString.lsbValue_replicate_true (L + 1)
  simp only [lastCode, decide_eq_decide]
  exact ⟨fun h => by rw [h] at hv; simp only [codeCount]; omega,
    fun h => BitString.lsbValue_injective (by simp [hl]) (by simp only [codeCount] at h; omega)⟩

private theorem true_mem_iterate_firstCode {i : ℕ} (hi : i < codeCount L) :
    true ∈ increment^[i] (firstCode L) := by
  by_contra h
  have := (lsbValue_iterate_firstCode hi).1
  simp [BitString.lsbValue_eq_zero_of_true_not_mem h] at this

/-- **The codes enumerate the short words**: decoding the first `codeCount L` codes gives every word
of length at most `L` exactly once. -/
theorem image_decodeWord_iterate_firstCode :
    (range (codeCount L)).image (fun i => decodeWord (increment^[i] (firstCode L))) =
      BitString.shortWords L := by
  ext w
  simp only [mem_image, mem_range, BitString.mem_shortWords]
  refine ⟨fun ⟨i, hi, hw⟩ => hw ▸ length_decodeWord_le (lsbValue_iterate_firstCode hi).2,
    fun hw => ?_⟩
  have hlen := length_encodeWord hw
  have hlt := hlen ▸ BitString.lsbValue_lt (encodeWord L w)
  refine ⟨lsbValue (encodeWord L w) - 1, by simp only [codeCount]; lia, ?_⟩
  rw [iterate_firstCode,
    Nat.sub_add_cancel (BitString.lsbValue_pos_of_true_mem (true_mem_encodeWord L w)),
    ← hlen, BitString.iterate_increment_lsbValue, decodeWord_encodeWord]

private theorem injOn_decodeWord_iterate_firstCode :
    Set.InjOn (fun i => decodeWord (increment^[i] (firstCode L))) (range (codeCount L)) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  have hu := encodeWord_decodeWord (lsbValue_iterate_firstCode hi).2 (true_mem_iterate_firstCode hi)
  have hv := encodeWord_decodeWord (lsbValue_iterate_firstCode hj).2 (true_mem_iterate_firstCode hj)
  have := congrArg lsbValue (hu.symm.trans ((congrArg (encodeWord L) h).trans hv))
  rw [(lsbValue_iterate_firstCode hi).1, (lsbValue_iterate_firstCode hj).1] at this
  lia

/-! ### The value as a game tree -/

section GameTree

variable {R : Type} [Fintype R] (F : R → WordQueryComp Unit Bool)

/-- The history coded by a game-tree history of codes, the most recent first. -/
def decodeHistory (hs : List (List Bool × List Bool)) : History :=
  (hs.map fun p => (decodeWord p.1, decodeWord p.2)).reverse

@[simp] theorem decodeHistory_nil : decodeHistory [] = [] := rfl

@[simp] theorem decodeHistory_cons (p : List Bool × List Bool)
    (hs : List (List Bool × List Bool)) :
    decodeHistory (p :: hs) = decodeHistory hs ++ [(decodeWord p.1, decodeWord p.2)] := by
  simp [decodeHistory]

/-- The leaf value of a game-tree history: the number of accepting programs. -/
def leafValue (hs : List (List Bool × List Bool)) : ℕ :=
  accepted F (decodeHistory hs)

/-- **The value is the value of the game tree** of the codes of the short words, with sums capped
at a bound on the number of coin values. -/
theorem gameTree_value_eq {cap : ℕ} (hcap : Fintype.card R ≤ cap) (n : ℕ)
    (hs : List (List Bool × List Bool)) :
    GameTree.value (codeCount L) cap (firstCode L) increment (leafValue F) n hs =
      value F L n (decodeHistory hs) := by
  have hle (n : ℕ) (h : History) : value F L n h ≤ cap :=
    (value_le_card n h).trans ((Finset.card_le_univ _).trans hcap)
  induction n generalizing hs with
  | zero => exact min_eq_right (hle 0 _)
  | succ n ih =>
    rw [GameTree.value, ← min_eq_right (hle (n + 1) (decodeHistory hs)), value]
    congr 2
    rw [← image_decodeWord_iterate_firstCode,
      Finset.sum_image injOn_decodeWord_iterate_firstCode]
    exact Finset.sum_congr rfl fun _ _ => by
      simp [ih, decodeHistory_cons, Finset.sup_image, Function.comp_def]

end GameTree

/-! ### Families started after a history -/

section Shift

variable {R : Type} [Fintype R] (F : R → WordQueryComp Unit Bool) (L : ℕ)

/-- The programs of `F` after the history `h0`; a program that does not follow `h0` is replaced by
one that rejects. -/
def shiftFamily (h0 : History) (r : R) : WordQueryComp Unit Bool :=
  (after (F r) h0).getD (pure false)

omit [Fintype R] in
/-- A shifted program accepts after `e` exactly when the original accepts after `h0 ++ e`. -/
theorem outcome_shiftFamily_eq_done_true_iff (h0 e : History) (r : R) :
    outcome (shiftFamily F h0 r) e = .done true ↔ outcome (F r) (h0 ++ e) = .done true := by
  unfold outcome
  rw [after_append]
  rcases hah : after (F r) h0 with _ | p
  · cases e with
    | nil =>
      simp only [shiftFamily, hah, Option.getD_none, Option.bind_none, after_nil]
      exact iff_of_false (by decide) nofun
    | cons x e =>
      simp only [shiftFamily, hah, Option.getD_none, Option.bind_none, after_pure_cons]
  · simp [shiftFamily, hah]

/-- The accepting programs of a shifted family. -/
theorem accepted_shiftFamily (h0 e : History) :
    accepted (shiftFamily F h0) e = accepted F (h0 ++ e) := by
  classical
  simp only [accepted]
  congr 1
  ext r
  simpa using outcome_shiftFamily_eq_done_true_iff F h0 e r

/-- **The value of a shifted family** is the value after the history. -/
theorem value_shiftFamily (h0 : History) (n : ℕ) (e : History) :
    value (shiftFamily F h0) L n e = value F L n (h0 ++ e) := by
  induction n generalizing e with
  | zero => simp only [value, accepted_shiftFamily]
  | succ n ih =>
    simp only [value, accepted_shiftFamily, ih, List.append_assoc]

end Shift

/-! ### Polynomial-time parts -/

section PolyTime

open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime

/-- Decoding a word is polynomial-time. -/
theorem computableInPolyTime_decodeWord :
    ComputableInPolyTime decodeWord encBits encBits := by
  fun_prop [decodeWord]

/-- Decoding a history is polynomial-time. -/
private theorem computableInPolyTime_decodeHistory :
    ComputableInPolyTime decodeHistory (encList (encPair encBits encBits)) encHistory := by
  have hd := computableInPolyTime_decodeWord
  fun_prop [decodeHistory]

end PolyTime

/-! ### The evaluation -/

section Evaluation

variable {α : Type} (fuel : α → ℕ) (leaf : α → List (List Bool × List Bool) → ℕ)

/-- The states of the evaluation: the instance, the stack and the value being returned. -/
abbrev EvalState (α : Type) := α × List (GameTree.Frame (List Bool)) × Option ℕ

/-- One step of the evaluation of a game tree whose leaf values are `leaf a`, with `fuel a` coins,
rounds and message lengths. -/
def evalStepWith (s : EvalState α) : EvalState α :=
  (s.1, GameTree.step (fuel s.1) (2 ^ fuel s.1) (firstCode (fuel s.1)) BitString.increment
    (lastCode (fuel s.1)) (leaf s.1) s.2)

/-- The number of steps of the evaluation, a bound on `GameTree.time`. -/
def evalTime (a : α) : ℕ := 2 ^ ((fuel a + 1) * (2 * fuel a + 1))

/-- The value computed by the evaluation of the game tree with leaf values `leaf a`. -/
def evaluateWith (a : α) : ℕ :=
  ((evalStepWith fuel leaf)^[evalTime fuel a] (a, [], none)).2.2.getD 0

/-- The evaluation keeps its instance and runs the game-tree evaluator. -/
private theorem iterate_evalStepWith (a : α)
    (st : List (GameTree.Frame (List Bool)) × Option ℕ) (j : ℕ) :
    (evalStepWith fuel leaf)^[j] (a, st) = (a, (GameTree.step (fuel a) (2 ^ fuel a)
      (firstCode (fuel a)) increment (lastCode (fuel a)) (leaf a))^[j] st) := by
  have h : Function.Semiconj (Prod.mk a)
      (GameTree.step (fuel a) (2 ^ fuel a) (firstCode (fuel a)) increment (lastCode (fuel a))
        (leaf a)) (evalStepWith fuel leaf) := fun _ => rfl
  exact (h.iterate_right j st).symm

/-- **The evaluation computes the value of the game tree.** -/
theorem evaluateWith_eq (a : α) : evaluateWith fuel leaf a =
    GameTree.value (codeCount (fuel a)) (2 ^ fuel a) (firstCode (fuel a)) increment
      (leaf a) (fuel a) [] := by
  have htime : GameTree.time (codeCount (fuel a)) (fuel a) ≤ evalTime fuel a := by
    refine (GameTree.time_le _).trans (le_of_eq ?_)
    rw [evalTime, codeCount, Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul]
  rw [evaluateWith, iterate_evalStepWith, GameTree.iterate_step_eval (codeCount_pos _)
    (fun i hi => lastCode_iterate_firstCode hi) htime, Option.getD_some]

/-- The current reply of a frame of the evaluator. -/
private abbrev _root_.Cslib.Complexity.GameTree.Frame.reply {X : Type} (f : GameTree.Frame X) : X :=
  f.2.1

/-- The capped sum over the earlier messages, in a frame of the evaluator. -/
private abbrev _root_.Cslib.Complexity.GameTree.Frame.total {X : Type} (f : GameTree.Frame X) : ℕ :=
  f.2.2.1

/-- The maximum over the earlier replies to the current message, in a frame of the evaluator. -/
private abbrev _root_.Cslib.Complexity.GameTree.Frame.best {X : Type} (f : GameTree.Frame X) : ℕ :=
  f.2.2.2

/-- Returning a value into the stack, with its explicit cases. -/
private def returnStep (L cap : ℕ) (st : List (GameTree.Frame (List Bool))) (v : ℕ) :
    List (GameTree.Frame (List Bool)) × Option ℕ :=
  if st.isEmpty then (st, some v)
  else
    let f : GameTree.Frame (List Bool) := st.headD ([], [], 0, 0)
    if lastCode L f.reply then
      if lastCode L f.1 then (st.tail, some (min cap (f.total + max f.best v)))
      else ((increment f.1, firstCode L, min cap (f.total + max f.best v), 0) :: st.tail, none)
    else ((f.1, increment f.reply, f.total, max f.best v) :: st.tail, none)

/-- A value returned into the stack, by `returnStep`. -/
private theorem step_some_eq (L cap : ℕ) (leaf : List (List Bool × List Bool) → ℕ)
    (st : List (GameTree.Frame (List Bool))) (v : ℕ) :
    GameTree.step L cap (firstCode L) increment (lastCode L) leaf (st, some v) =
      returnStep L cap st v := by
  rcases st with _ | ⟨⟨u, w, sm, ac⟩, st⟩ <;> rfl

/-- Pushing a frame, or returning the leaf value at the maximal depth. -/
def pushStep (L : ℕ) (st : List (GameTree.Frame (List Bool))) (v : ℕ) :
    List (GameTree.Frame (List Bool)) × Option ℕ :=
  if st.length = L then (st, some v) else ((firstCode L, firstCode L, v, 0) :: st, none)

/-- A node without a returned value, by `pushStep`. -/
theorem step_none_eq (L cap : ℕ) (leaf : List (List Bool × List Bool) → ℕ)
    (st : List (GameTree.Frame (List Bool))) :
    GameTree.step L cap (firstCode L) increment (lastCode L) leaf (st, none) =
      pushStep L st (min cap (leaf (GameTree.history st))) := rfl

/-- One step of the evaluation, as a case distinction calling the leaf value once. -/
private theorem evalStepWith_eq (s : EvalState α) : evalStepWith fuel leaf s =
    if s.2.2.isSome then (s.1, returnStep (fuel s.1) (2 ^ fuel s.1) s.2.1 (s.2.2.getD 0))
    else (s.1, pushStep (fuel s.1) s.2.1 (min (2 ^ fuel s.1)
      (leaf s.1 (GameTree.history s.2.1)))) :=
  match s with
  | ⟨_, _, none⟩ => rfl
  | ⟨_, st, some v⟩ => congrArg _ (step_some_eq _ _ _ st v)

end Evaluation

/-! ### The evaluation of the verifier -/

section Verifier

variable {α : Type} (enc : α ↪ List Bool) {k : ℕ} {Control : Type}
  (M : _root_.Turing.MultiTapePTM k Bool Control Unit) (fuel : α → ℕ)

/-- The leaf value of a game-tree history after the history `b.2`: the number of accepting
programs of `fuel b.1` coins on the input `enc b.1`. -/
def leafFrom (b : α × History) (hs : List (List Bool × List Bool)) : ℕ :=
  accepted (coinFamily M (fuel b.1) (enc b.1)) (b.2 ++ decodeHistory hs)

/-- The value of the programs of `M` on `a` after the history `h`, with `fuel a` rounds to go,
computed by the evaluation of the game tree. -/
def evalFrom : α × History → ℕ := evaluateWith (fun b => fuel b.1) (leafFrom enc M fuel)

/-- **The evaluation from a history computes the value of the history.** -/
theorem evalFrom_eq (b : α × History) :
    evalFrom enc M fuel b =
      value (coinFamily M (fuel b.1) (enc b.1)) (fuel b.1) (fuel b.1) b.2 := by
  rw [evalFrom, evaluateWith_eq]
  have hleaf : leafFrom enc M fuel b =
      leafValue (shiftFamily (coinFamily M (fuel b.1) (enc b.1)) b.2) := by
    funext hs
    exact (accepted_shiftFamily _ _ _).symm
  rw [hleaf, gameTree_value_eq _ (by simp), decodeHistory_nil, value_shiftFamily,
    List.append_nil]

/-- The value computed by the evaluation of the verifier: the evaluation from the empty history. -/
def evaluate (a : α) : ℕ := evalFrom enc M fuel (a, [])

/-- **The evaluation computes the value** of the verifier on `a`. -/
theorem evaluate_eq (a : α) :
    evaluate enc M fuel a = value (coinFamily M (fuel a) (enc a)) (fuel a) (fuel a) [] :=
  evalFrom_eq enc M fuel (a, [])

end Verifier

/-! ### The evaluation in polynomial space -/

section Space

open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime

variable {γ : Type} {input : γ ↪ List Bool}

/-- The first code, computed from the number of coins, is polynomial-time. -/
theorem computableInPolyTime_firstCode {count : γ → ℕ}
    (h : ComputableInPolyTime count input encUnary) :
    ComputableInPolyTime (fun x => firstCode (count x)) input encBits :=
  bitsCons (const true) ((bitsReplicate false).comp h)

attribute [local fun_prop] binary_max' binary_min' computableInPolyTime_firstCode

@[local fun_prop] private theorem lastCode_pt {count : γ → ℕ} {word : γ → List Bool}
    (h : ComputableInPolyTime count input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun x => lastCode (count x) (word x)) input encBool :=
  decide_eq' hword ((bitsReplicate true).comp (unary_succ.comp h))

variable {α : Type} (enc : α ↪ List Bool) {k : ℕ} {Control : Type}
  (M : _root_.Turing.MultiTapePTM k Bool Control Unit) (fuel : α → ℕ)

/-- Frames, encoded by their fields. -/
abbrev encFrame : GameTree.Frame (List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encNat encNat))

/-- States of the evaluation, encoded by their fields. -/
abbrev encEvalState : EvalState α ↪ List Bool :=
  encPair enc (encPair (encList encFrame) (encOption encNat))

variable {enc fuel} (hfuel : ComputableInPolyTime fuel enc encUnary)
include hfuel

/-- Returning a value into the stack is polynomial-time. -/
private theorem computableInPolyTime_returnStep :
    ComputableInPolyTime (fun s : EvalState α =>
      (s.1, returnStep (fuel s.1) (2 ^ fuel s.1) s.2.1 (s.2.2.getD 0)))
      (encEvalState enc) (encEvalState enc) := by
  have hinc := ComputableInPolyTime.increment
  fun_prop [returnStep]

/-- Pushing a frame is polynomial-time. -/
private theorem computableInPolyTime_pushStep :
    ComputableInPolyTime (fun p : EvalState α × ℕ =>
      (p.1.1, pushStep (fuel p.1.1) p.1.2.1 p.2))
      (encPair (encEvalState enc) encNat) (encEvalState enc) := by
  have hfuel' : ComputableInPolyTime (fun p : EvalState α × ℕ => fuel p.1.1)
      (encPair (encEvalState enc) encNat) encUnary := hfuel.comp (by fun_prop)
  fun_prop [pushStep]

variable {leaf : α → List (List Bool × List Bool) → ℕ}

/-- **A step of the evaluation within polynomial space**, given the leaf values within polynomial
space. -/
private theorem computableInPolySpace_evalStepWith
    (hleaf : ComputableInPolySpace (fun s : EvalState α =>
      min (2 ^ fuel s.1) (leaf s.1 (GameTree.history s.2.1))) (encEvalState enc) encNat) :
    ComputableInPolySpace (evalStepWith fuel leaf) (encEvalState enc) (encEvalState enc) := by
  have hcond : ComputableInPolyTime (fun s : EvalState α => s.2.2.isSome)
      (encEvalState enc) encBool := by fun_prop
  exact (ComputableInPolySpace.ite (.of_polyTime hcond)
    (.of_polyTime (computableInPolyTime_returnStep hfuel))
    ((ComputableInPolySpace.of_polyTime (computableInPolyTime_pushStep hfuel)).comp
      ((ComputableInPolySpace.of_polyTime id').prod hleaf))).congr fun s =>
    (evalStepWith_eq fuel leaf s).symm

omit hfuel in
/-- The states of the evaluation are of polynomial size. -/
private theorem length_encEvalState_iterate_with_le (a : α) (j : ℕ) :
    (encEvalState enc ((evalStepWith fuel leaf)^[j] (a, [], none))).length ≤
      2 * (enc a).length + 2 * fuel a * (14 * fuel a + 21) + fuel a + 4 := by
  rw [iterate_evalStepWith]
  have hgood := GameTree.good_iterate_step (D := fuel a) (cap := 2 ^ fuel a)
    (first := firstCode (fuel a)) (next := BitString.increment) (last := lastCode (fuel a))
    (leaf := leaf a)
    (P := fun u => u.length = fuel a + 1) (by simp [firstCode])
    (fun u hu => by simpa using hu) j
  set st := (GameTree.step (fuel a) (2 ^ fuel a) (firstCode (fuel a)) BitString.increment
    (lastCode (fuel a)) (leaf a))^[j] ([], none)
  have hframe (f) (hf : f ∈ st.1) : (encFrame f).length ≤ 7 * fuel a + 10 := by
    obtain ⟨hu, hw, hs, ha⟩ := hgood.frames f hf
    have hs' := length_encNat_le_of_le_two_pow hs
    have ha' := length_encNat_le_of_le_two_pow ha
    enc_len [encFrame, hu, hw] at hs' ha' ⊢
  have hret : (encOption encNat st.2).length ≤ fuel a + 2 := by
    rcases hst : st.2 with _ | v
    · simp
    · have := length_encNat_le_of_le_two_pow (hgood.value v hst)
      enc_len
  simp only [encEvalState, length_encPair]
  have hlist2 : 2 * (encList encFrame st.1).length ≤ 2 * fuel a * (14 * fuel a + 21) := by
    calc 2 * (encList encFrame st.1).length
        ≤ 2 * (fuel a * (2 * (7 * fuel a + 10) + 1)) := Nat.mul_le_mul_left 2
          ((length_encList_le encFrame st.1 hframe).trans (Nat.mul_le_mul_right _ hgood.length))
      _ = 2 * fuel a * (14 * fuel a + 21) := by ring
  omega

/-- **The evaluation of a game tree within polynomial space**, given the leaf values within
polynomial space and the number of coins in polynomial time. -/
theorem computableInPolySpace_evaluateWith [Inhabited α]
    (hleaf : ComputableInPolySpace (fun s : EvalState α =>
      min (2 ^ fuel s.1) (leaf s.1 (GameTree.history s.2.1))) (encEvalState enc) encNat) :
    ComputableInPolySpace (evaluateWith fuel leaf) enc encNat := by
  have hn : ComputableInPolyTime (evalTime fuel) enc encNat :=
    binary_two_pow.comp <| unary_mul.comp
      ((unary_add.comp (hfuel.prod (const (encOut := encUnary) 1))).prod
        (unary_add.comp ((unary_mul.comp ((const (encOut := encUnary) 2).prod hfuel)).prod
          (const (encOut := encUnary) 1))))
  have hit := ComputableInPolySpace.iterate hn
    (.of_polyTime (f := fun a : α => ((a, [], none) : EvalState α))
      (encIn := enc) (encOut := encEvalState enc) (by fun_prop))
    (computableInPolySpace_evalStepWith hfuel hleaf)
    (B := fun a => 2 * (enc a).length + 2 * fuel a * (14 * fuel a + 21) + fuel a + 4)
    (by growth_poly) (fun a j _ => length_encEvalState_iterate_with_le a j)
  exact (ComputableInPolySpace.of_polyTime (f := fun s : EvalState α => s.2.2.getD 0)
    (encIn := encEvalState enc) (encOut := encNat) (by fun_prop)).comp hit

/-- **The value of a history within polynomial space**: the evaluation from a history. -/
theorem computableInPolySpace_evalFrom [Finite Control] [Inhabited α] :
    ComputableInPolySpace (evalFrom enc M fuel) (encPair enc encHistory) encNat := by
  have hfuel' : ComputableInPolyTime (fun b : α × History => fuel b.1)
      (encPair enc encHistory) encUnary := hfuel.comp (fst _ _)
  have hcount := computableInPolySpace_countAccepts M enc fuel hfuel
  have hdec := computableInPolyTime_decodeHistory
  have harg : ComputableInPolyTime (fun s : EvalState (α × History) =>
      (s.1.1, s.1.2 ++ decodeHistory (GameTree.history s.2.1)))
      (encEvalState (encPair enc encHistory)) (encPair enc encHistory) := by
    unfold GameTree.history
    fun_prop
  have hcap : ComputableInPolyTime (fun s : EvalState (α × History) => 2 ^ fuel s.1.1)
      (encEvalState (encPair enc encHistory)) encNat :=
    binary_two_pow.comp (hfuel'.comp (fst _ _))
  have hmin : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encPair encNat encNat)
      encNat := by fun_prop
  have hleaf := ((ComputableInPolySpace.of_polyTime hmin).comp
    ((ComputableInPolySpace.of_polyTime hcap).prod (hcount.comp
      (ComputableInPolySpace.of_polyTime harg))))
  exact computableInPolySpace_evaluateWith hfuel' (hleaf.congr fun s => by
    simp only [leafFrom, countAccepts_eq_accepted])

/-- **The evaluation within polynomial space.** -/
theorem computableInPolySpace_evaluate [Finite Control] [Inhabited α] :
    ComputableInPolySpace (evaluate enc M fuel) enc encNat :=
  (computableInPolySpace_evalFrom M hfuel).comp (.of_polyTime (by fun_prop))

end Space

end Cslib.Complexity.Interaction

namespace Cslib.Complexity

open Cslib.Probability Interaction _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {k : ℕ} {Control : Type}

/-- **The value decides an interactive proof.** If the verifier `V` is realized, against every
stateful prover, by the run of the oracle machine `M` under the clock `fuel a`, then a member of the
problem is exactly an instance on which the value of the programs of `fuel a` coins exceeds half the
number of coin values: completeness `2 / 3` and the optimal prover give more than half, soundness
`1 / 3` and the bound on all provers give less. -/
theorem mem_iff_two_pow_lt_value {V : α → WordOracleComp Unit Bool} {A : Set α}
    {M : MultiTapePTM k Bool Control Unit} {fuel : α → ℕ}
    (hV : ∀ a (S : Type) (oracle : Unit × List Bool → StateT S PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encBool <$> V a) s =
      ProbOracleComp.runWith oracle (M.runOracle (fuel a) (enc a)) s)
    (hA : IsInteractiveProof V A (2 / 3) (1 / 3)) (a : α) :
    a ∈ A ↔ 2 ^ fuel a < 2 * value (coinFamily M (fuel a) (enc a)) (fuel a) (fuel a) [] := by
  set t := fuel a
  set W := value (coinFamily M t (enc a)) t t []
  have hbounded := isBounded_coinFamily M t (enc a)
  have hacc (P : Prover Unit) : acceptProb (V a) P =
      (2 ^ t : ENNReal)⁻¹ * ∑ r, acceptFrom P P.init (some (coinFamily M t (enc a) r)) :=
    acceptProb_eq_sum M (by
      simpa only [ProbOracleComp.runWith_eq_run_interpret] using hV a) P
  have hpos : 2 ^ t ≠ 0 := by positivity
  have hupper (P : Prover Unit) : acceptProb (V a) P ≤ (W : ENNReal) / (2 ^ t : ℕ) := by
    rw [hacc, ENNReal.div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_right (sum_acceptFrom_le_value hbounded P) _
  have hopt : acceptProb (V a) (optimalProver (coinFamily M t (enc a)) t t) =
      (W : ENNReal) / (2 ^ t : ℕ) := by
    rw [hacc, ENNReal.div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat,
      sum_acceptFrom_optimalProver hbounded]
  refine ⟨fun ha => ?_, fun hlt => by_contra fun ha => ?_⟩
  · obtain ⟨P, hP⟩ := hA.complete a ha
    have h : ((2 : ℕ) : ENNReal) / (3 : ℕ) ≤ (W : ENNReal) / (2 ^ t : ℕ) := by
      simpa only [Nat.cast_ofNat] using hP.trans (hupper P)
    have := (ENNReal.natCast_div_le_natCast_div_iff (by decide) hpos).mp h
    lia
  · have h : (W : ENNReal) / (2 ^ t : ℕ) ≤ ((1 : ℕ) : ENNReal) / (3 : ℕ) := by
      simpa only [hopt, Nat.cast_one, Nat.cast_ofNat] using
        hA.sound a ha (optimalProver (coinFamily M t (enc a)) t t)
    have := (ENNReal.natCast_div_le_natCast_div_iff hpos (by decide)).mp h
    lia

/-- **`IP ⊆ PSPACE`** [Arora and Barak, Chapter 8][AroraBarak09] [Sipser, Section
10.4][Sipser2013]: a problem with an interactive proof, whose verifier is strict oracle PPT with
private coins, against all randomized stateful provers, is decided within polynomial space. The
decider evaluates the game tree of the optimal prover over the messages and replies no longer than
the clock of the verifier, counting the accepting coin values at its leaves
(`Cslib.Complexity.Interaction.evaluate`), and compares the count with half the number of coin
values (`Cslib.Complexity.mem_iff_two_pow_lt_value`). -/
theorem IP_subset_PSPACE (enc : α ↪ List Bool) : IP enc ⊆ PSPACE enc := by
  rintro A ⟨V, hV, hA⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · exact P_subset_PSPACE ⟨fun _ => false, ComputableInPolyTime.const false,
      fun a => isEmptyElim a⟩
  let _ : Inhabited α := Classical.inhabited_of_nonempty hα
  obtain ⟨_, k, Control, _, M, c, d, hreal⟩ := hV
  set fuel : α → ℕ := fun a => c * ((enc a).length + 1) ^ d
  have hfuel : ComputableInPolyTime fuel enc encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length enc)).of_enc_eq fun a => by simp [fuel]
  refine ⟨fun a => decide (2 ^ fuel a < 2 * evaluate enc M fuel a),
    (ComputableInPolySpace.of_polyTime (encIn := encPair encNat encNat) (encOut := encBool)
      (f := fun p : ℕ × ℕ => decide (p.1 < 2 * p.2)) (by fun_prop)).comp
      ((ComputableInPolySpace.of_polyTime (ComputableInPolyTime.binary_two_pow.comp hfuel)).prod
        (computableInPolySpace_evaluate M hfuel)), fun a => ?_⟩
  simp only [mem_iff_two_pow_lt_value (fun a => hreal a) hA a, evaluate_eq, decide_eq_true_iff,
    fuel]

end Cslib.Complexity
