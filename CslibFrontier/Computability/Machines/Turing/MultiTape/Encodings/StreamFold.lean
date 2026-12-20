/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic

-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.StreamFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FramedCallback
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.SelectTapes
import CslibFrontier.Foundations.Data.Fin.Embedding
import CslibFrontier.Foundations.Data.List.Flatten
import Mathlib.Tactic.Linarith

/-!
# Streaming folds of computable functions

A list encoded as the concatenation of the *tokens* of its elements, each read by a finite-state
input reader, can be folded in one pass over the input. The fold keeps a state, starting with
`init l`; for each element `a` it moves from the state `s` to `next (s, a)` and emits `emit (s, a)`;
at the end it emits `finish` of the final state. The streaming loop holds the current state and
element between calls. The initializer and callbacks also use their own bounded workspace.

## Main definitions

* `Turing.MultiTapeTM.streamState`: the state of the fold after the first `j` elements.
* `Turing.MultiTapeTM.streamEmit`: the words the fold emits.
* `Turing.MultiTapeTM.rawFrameReader`: a two-state input reader that reads one framed word while
  preserving its framing.

## Main results

* `Turing.MultiTapeTM.read_rawFrameReader`: `rawFrameReader` reads a framed word `delimit w` in
  `(delimit w).length` steps while preserving its framing.
* `Turing.MultiTapeTM.transformsTapesAt_streamLoop_encoded`: a typed streaming phase, shared
  by single-pass and multi-pass folds.
* `Turing.MultiTapeTM.transformsTapesAt_streamLoop_encoded_after`: a typed streaming phase
  starting after a prefix on the input tape.
* `Turing.MultiTapeTM.transformsTapesAt_streamLoop_encoded_after_of_round`: the same typed phase
  for any machine satisfying the exact one-round specification.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.streamFold_sum_after`: streaming folds
  after an initialization phase that writes the framed initial state and may move the input head
  past a prefix, with cumulative round costs and peak workspace bounds.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.streamFold_sum`: streaming folds with
  cumulative computation and copying costs, and peak workspace bounds.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.streamFold_pair_sum`: streaming folds whose
  input begins with a framed initial state followed by encoded stream tokens.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.streamFold`: the uniform-round corollary.

The cumulative theorem generalizes Christian Reitwiessner's original encoding-layer proof.
The typed phase shares token decoding, callback adaptation and copying bounds with multi-pass
folds. `streamFold_sum_after` owns the machine and its resource proof once: `streamFold_sum`
computes the initial state from the whole input, `streamFold_pair_sum` reads it from a framed
input prefix, and the uniform-round corollary reuses the complete single-pass construction.
-/

namespace Turing.MultiTapeTM

universe u v

variable {α σ : Type*}

/-! ### Stream state and emitted words -/

/-- The state of a streaming fold after the first `j` elements of `l`. -/
@[expose] public def streamState (init : σ) (next : σ × α → σ) (l : List α) (j : ℕ) : σ :=
  (l.take j).foldl (fun s a => next (s, a)) init

/-- The words emitted by a streaming fold from the state `s` on the list `l`. -/
@[expose] public def streamEmit (next : σ × α → σ) (emit : σ × α → List Bool) :
    σ → List α → List Bool
  | _, [] => []
  | s, a :: l => emit (s, a) ++ streamEmit next emit (next (s, a)) l

/-- Before processing any elements, the streaming fold is in its initial state `init`. -/
@[simp]
public lemma streamState_zero (init : σ) (next : σ × α → σ) (l : List α) :
    streamState init next l 0 = init := rfl

/-- Processing the `j`-th element advances `streamState` by one call to `next`. -/
public lemma streamState_succ (init : σ) (next : σ × α → σ) (l : List α) {j : ℕ}
    (hj : j < l.length) :
    streamState init next l (j + 1) = next (streamState init next l j, l[j]) := by
  rw [streamState, List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

/-- The emitted words, round by round. -/
public lemma streamEmit_eq (next : σ × α → σ) (emit : σ × α → List Bool) (s : σ) (l : List α) :
    streamEmit next emit s l = ((List.range l.length).map fun j =>
      (l[j]?.map fun a => emit (streamState s next l j, a)).getD []).flatten := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [streamEmit, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.flatten_cons]
    rfl

/-- The lengths of the tokens add up to the length of the input. -/
public lemma sum_length_getD (toks : List (List Bool)) :
    ∑ j ∈ Finset.range toks.length, (toks[j]?.getD []).length = toks.flatten.length := by
  induction toks with
  | nil => rfl
  | cons t toks ih => rw [List.length_cons, Finset.sum_range_succ']; simp [ih, Nat.add_comm]

-- upstream: candidate
/-- A streaming fold whose per-element callback emits nothing emits the empty word. -/
@[simp]
public lemma streamEmit_const_nil (next : σ × α → σ) (s : σ) (l : List α) :
    streamEmit next (fun _ => []) s l = [] := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

/-! ### Framed input reader -/

-- upstream: candidate
/-- An input reader that reads one framed word `[true, b₁, …, true, bₖ, false]` from the input
tape while keeping its framing, stopping immediately after the closing `false` (including on the
empty frame `[false]`). -/
@[expose] public def rawFrameReader : InputReader Bool Bool where
  q₀ := false
  step
    | false, true => (some true, some true)
    | false, false => (none, some false)
    | true, b => (some false, some b)

-- upstream: candidate
/-- `rawFrameReader` reads `delimit w` from the start of `delimit w ++ rest` in `(delimit w).length`
steps, keeping the framing intact. -/
public theorem read_rawFrameReader (w rest : List Bool) :
    rawFrameReader.read false (delimit w ++ rest) = (delimit w, (delimit w).length) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [delimit_cons, List.cons_append, List.cons_append,
      rawFrameReader.read_cons_of_some (q' := true) _ rfl,
      rawFrameReader.read_cons_of_some (q' := false) _ rfl, ih]
    simp [rawFrameReader, Nat.add_assoc]

/-! ### Typed streaming phases -/

-- upstream: candidate
/-- A typed streaming phase starting after an input prefix `pre`, parameterized by a machine that
satisfies the exact one-round specification. -/
public theorem transformsTapesAt_streamLoop_encoded_after_of_round {α : Type u} {σ : Type v}
    {Q SE SN SR : Type*} {K : ℕ}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {E : MultiTapeTM K Bool SE} {Nm : MultiTapeTM K Bool SN} {V N : Fin K}
    (r : InputReader Bool Q)
    (round : MultiTapeTM K Bool SR)
    (roundSpec : ∀ (x : List Bool) (p₀ : Fin (x.length + 2)) (hp₀ : p₀.val ≠ 0)
      (v : List Bool) {emit next : List Bool} {tE sE tN sN : ℕ},
      TransformsTapes E
        (fun _ ws => ws = Function.update (fun _ => []) V
          (v ++ (r.read r.q₀ (x.drop (p₀.val - 1))).1))
        (fun _ ws ws' em => ws' = ws ∧ em = emit) tE sE →
      TransformsTapes Nm
        (fun _ ws => ws = Function.update (fun _ => []) V
          (v ++ (r.read r.q₀ (x.drop (p₀.val - 1))).1))
        (fun _ ws ws' em => ws' = Function.update ws N next ∧ em = []) tN sN →
      let rd := r.read r.q₀ (x.drop (p₀.val - 1))
      TransformsTapesAt round
        (fun input p ws => input = x ∧ p.val = p₀.val ∧
          ws = Function.update (fun _ => []) V v)
        (fun _ _ _ p' ws' em => p'.val = p₀.val + rd.2 ∧
          ws' = Function.update (fun _ => []) V next ∧ em = emit)
        (v.length + 1 + ((rd.2 + 1) + ((v ++ rd.1).length + 2)) +
          (tE + (tN + (3 * ((v ++ rd.1).length + 1) + ((3 * next.length + 10) +
            3 * (next.length + 1))))))
        ((v ++ rd.1).length + 2 + (K - 1) +
          (sE + (sN + (((v ++ rd.1).length + 1 + K) + ((4 * next.length + K + 15) +
            (next.length + 1 + K)))))))
    (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (pre : List Bool) (s : σ) (l : List α) (next : σ × α → σ) (emit : σ × α → List Bool)
    {tE sE tN sN : σ × α → ℕ}
    (hE : ∀ p, TransformsTapes E
      (fun _ ws => ws = Function.update (fun _ => []) V (encProd encS encA p))
      (fun _ ws ws' em => ws' = ws ∧ em = emit p) (tE p) (sE p))
    (hN : ∀ p, TransformsTapes Nm
      (fun _ ws => ws = Function.update (fun _ => []) V (encProd encS encA p))
      (fun _ ws ws' em => ws' = Function.update ws N (delimit (encS (next p))) ∧ em = [])
      (tN p) (sN p))
    {roundCost : ℕ → ℕ} {sMax lMax : ℕ}
    (hcost : ∀ j (hj : j < l.length),
      tE (streamState s next l j, l[j]) + tN (streamState s next l j, l[j]) +
        12 * ((encS (streamState s next l j)).length +
          (encS (streamState s next l (j + 1))).length + (encA l[j]).length) + 32 ≤ roundCost j)
    (hspace : ∀ j (hj : j < l.length),
      sE (streamState s next l j, l[j]) + sN (streamState s next l j, l[j]) ≤ sMax)
    (hstate : ∀ j ≤ l.length, (encS (streamState s next l j)).length ≤ lMax)
    (helem : ∀ j (hj : j < l.length), (encA l[j]).length ≤ lMax) :
    TransformsTapesAt (whileInput round)
      (fun input p ws => input = pre ++ l.flatMap tok ∧ p.val = 1 + pre.length ∧
        ws = Function.update (fun _ => []) V (delimit (encS s)))
      (fun input _ _ p' ws' em => input = pre ++ l.flatMap tok ∧
        p'.val = 1 + (pre ++ l.flatMap tok).length ∧
        ws' = Function.update (fun _ => []) V (delimit (encS (streamState s next l l.length))) ∧
        em = streamEmit next emit s l)
      ((l.flatMap tok).length + (∑ j ∈ Finset.range l.length, roundCost j) + 1)
      (2 * K * (sMax + 16 * lMax + 4 * K + 26) + K) := by
  let st := streamState s next l
  let toks := l.map tok
  let cont (j : ℕ) : List Bool := (l[j]?.map encA).getD []
  let es (j : ℕ) : List Bool := (l[j]?.map fun a => emit (st j, a)).getD []
  let lift (f : σ × α → ℕ) (j : ℕ) : ℕ := (l[j]?.map fun a => f (st j, a)).getD 0
  have hlen : toks.length = l.length := List.length_map ..
  have hcont (j : ℕ) (hj : j < l.length) : cont j = encA l[j] := by
    simp [cont, List.getElem?_eq_getElem hj]
  have hlift (f : σ × α → ℕ) (j : ℕ) (hj : j < l.length) : lift f j = f (st j, l[j]) := by
    simp [lift, List.getElem?_eq_getElem hj]
  have htoks : ∀ t ∈ toks, t ≠ [] := by
    rintro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    exact htok a
  have hread' : ∀ j (hj : j < toks.length), r.read r.q₀ (toks.flatten.drop
      ((toks.take j).flatten).length) = (cont j, toks[j].length) := by
    intro j hj
    -- vendored: crei's `drop_flatten_take` is `List.drop_flatten_take` here
    rw [List.drop_flatten_take toks hj]
    simp [toks, hcont j (by omega), hread]
  have hE' : ∀ j < toks.length, TransformsTapes E
      (fun _ ws => ws = Function.update (fun _ => []) V (delimit (encS (st j)) ++ cont j))
      (fun _ ws ws' em => ws' = ws ∧ em = es j) (lift tE j) (lift sE j) := by
    intro j hj
    have hj' : j < l.length := by omega
    simpa [encProd_apply, hcont j hj', es, List.getElem?_eq_getElem hj', lift] using hE (st j, l[j])
  have hN' : ∀ j < toks.length, TransformsTapes Nm
      (fun _ ws => ws = Function.update (fun _ => []) V (delimit (encS (st j)) ++ cont j))
      (fun _ ws ws' em => ws' = Function.update ws N (delimit (encS (st (j + 1)))) ∧ em = [])
      (lift tN j) (lift sN j) := by
    intro j hj
    have hj' : j < l.length := by omega
    simpa [encProd_apply, hcont j hj', lift, List.getElem?_eq_getElem hj', st,
      streamState_succ s next l hj'] using hN (st j, l[j])
  have h := transformsTapesAt_streamLoop_after_of_round (r := r)
    (round := round) (roundSpec := roundSpec) pre toks htoks cont
    (fun j => delimit (encS (st j))) es hread' hE' hN'
    (sR := sMax + 16 * lMax + 4 * K + 26) ?_
  · refine h.imp
      (fun _ _ _ h => by simpa only [toks, st, streamState_zero, List.flatMap_def] using h)
      ?_ ?_ le_rfl
    · intro input p ws p' ws' em _ hpost
      simpa only [hlen, toks, st, es, List.flatMap_def, streamEmit_eq] using hpost
    · have hs := Finset.sum_le_sum (s := Finset.range toks.length) fun j hj =>
        (show streamRoundTime toks cont
          (fun j => delimit (encS (st j))) (lift tE) (lift tN) j + 1 ≤
          (toks[j]?.getD []).length + roundCost j from ?_)
      · simp only [Finset.sum_add_distrib] at hs ⊢
        rw [sum_length_getD] at hs
        simpa only [hlen, toks, ← List.flatMap_def] using Nat.add_le_add_right hs 1
      · have hj' : j < l.length := by simpa only [Finset.mem_range, hlen] using hj
        have hc := hcost j hj'
        simp only [streamRoundTime, hlift _ j hj', hcont j hj', List.length_append, length_delimit]
        lia
  · intro j hj
    have hj' : j < l.length := by omega
    have hs := hspace j hj'
    have h₀ := hstate j hj'.le
    have h₁ := hstate (j + 1) hj'
    have ha := helem j hj'
    simp only [hlift _ j hj', hcont j hj', List.length_append, length_delimit]
    lia

-- upstream: candidate
/-- A typed streaming phase starting after an input prefix `pre`. -/
public theorem transformsTapesAt_streamLoop_encoded_after {α : Type u} {σ : Type v}
    {Q SE SN : Type*} {K : ℕ}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {E : MultiTapeTM K Bool SE} {Nm : MultiTapeTM K Bool SN} {V N F : Fin K}
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (hVN : V ≠ N) (hVF : V ≠ F) (hNF : N ≠ F)
    (pre : List Bool) (s : σ) (l : List α) (next : σ × α → σ) (emit : σ × α → List Bool)
    {tE sE tN sN : σ × α → ℕ}
    (hE : ∀ p, TransformsTapes E
      (fun _ ws => ws = Function.update (fun _ => []) V (encProd encS encA p))
      (fun _ ws ws' em => ws' = ws ∧ em = emit p) (tE p) (sE p))
    (hN : ∀ p, TransformsTapes Nm
      (fun _ ws => ws = Function.update (fun _ => []) V (encProd encS encA p))
      (fun _ ws ws' em => ws' = Function.update ws N (delimit (encS (next p))) ∧ em = [])
      (tN p) (sN p))
    {roundCost : ℕ → ℕ} {sMax lMax : ℕ}
    (hcost : ∀ j (hj : j < l.length),
      tE (streamState s next l j, l[j]) + tN (streamState s next l j, l[j]) +
        12 * ((encS (streamState s next l j)).length +
          (encS (streamState s next l (j + 1))).length + (encA l[j]).length) + 32 ≤ roundCost j)
    (hspace : ∀ j (hj : j < l.length),
      sE (streamState s next l j, l[j]) + sN (streamState s next l j, l[j]) ≤ sMax)
    (hstate : ∀ j ≤ l.length, (encS (streamState s next l j)).length ≤ lMax)
    (helem : ∀ j (hj : j < l.length), (encA l[j]).length ≤ lMax) :
    TransformsTapesAt (whileInput (streamRound r E Nm V N F hVN hVF hNF))
      (fun input p ws => input = pre ++ l.flatMap tok ∧ p.val = 1 + pre.length ∧
        ws = Function.update (fun _ => []) V (delimit (encS s)))
      (fun input _ _ p' ws' em => input = pre ++ l.flatMap tok ∧
        p'.val = 1 + (pre ++ l.flatMap tok).length ∧
        ws' = Function.update (fun _ => []) V (delimit (encS (streamState s next l l.length))) ∧
        em = streamEmit next emit s l)
      ((l.flatMap tok).length + (∑ j ∈ Finset.range l.length, roundCost j) + 1)
      (2 * K * (sMax + 16 * lMax + 4 * K + 26) + K) :=
  transformsTapesAt_streamLoop_encoded_after_of_round
    (round := streamRound r E Nm V N F hVN hVF hNF)
    (roundSpec := transformsTapesAt_streamRound (r := r) hVN hVF hNF)
    r tok htok hread pre s l next emit hE hN hcost hspace hstate helem

-- upstream: candidate
/-- A typed streaming phase on selected tapes. The state is framed, each token is decoded once,
and the callbacks receive the ordinary pair encoding. `roundCost` charges callback time and
copying of the current state, next state and decoded element. The phase leaves its final state
on tape `V` and the input cursor just past the last token, so another phase can consume them. -/
public theorem transformsTapesAt_streamLoop_encoded {α : Type u} {σ : Type v}
    {Q SE SN : Type*} {K : ℕ}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {E : MultiTapeTM K Bool SE} {Nm : MultiTapeTM K Bool SN} {V N F : Fin K}
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (hVN : V ≠ N) (hVF : V ≠ F) (hNF : N ≠ F)
    (s : σ) (l : List α) (next : σ × α → σ) (emit : σ × α → List Bool)
    {tE sE tN sN : σ × α → ℕ}
    (hE : ∀ p, TransformsTapes E
      (fun _ ws => ws = Function.update (fun _ => []) V (encProd encS encA p))
      (fun _ ws ws' em => ws' = ws ∧ em = emit p) (tE p) (sE p))
    (hN : ∀ p, TransformsTapes Nm
      (fun _ ws => ws = Function.update (fun _ => []) V (encProd encS encA p))
      (fun _ ws ws' em => ws' = Function.update ws N (delimit (encS (next p))) ∧ em = [])
      (tN p) (sN p))
    {roundCost : ℕ → ℕ} {sMax lMax : ℕ}
    (hcost : ∀ j (hj : j < l.length),
      tE (streamState s next l j, l[j]) + tN (streamState s next l j, l[j]) +
        12 * ((encS (streamState s next l j)).length +
          (encS (streamState s next l (j + 1))).length + (encA l[j]).length) + 32 ≤ roundCost j)
    (hspace : ∀ j (hj : j < l.length),
      sE (streamState s next l j, l[j]) + sN (streamState s next l j, l[j]) ≤ sMax)
    (hstate : ∀ j ≤ l.length, (encS (streamState s next l j)).length ≤ lMax)
    (helem : ∀ j (hj : j < l.length), (encA l[j]).length ≤ lMax) :
    TransformsTapesAt (whileInput (streamRound r E Nm V N F hVN hVF hNF))
      (fun input p ws => input = l.flatMap tok ∧ p.val = 1 ∧
        ws = Function.update (fun _ => []) V (delimit (encS s)))
      (fun input _ _ p' ws' em => input = l.flatMap tok ∧ p'.val = 1 + (l.flatMap tok).length ∧
        ws' = Function.update (fun _ => []) V (delimit (encS (streamState s next l l.length))) ∧
        em = streamEmit next emit s l)
      ((l.flatMap tok).length + (∑ j ∈ Finset.range l.length, roundCost j) + 1)
      (2 * K * (sMax + 16 * lMax + 4 * K + 26) + K) := by
  simpa using transformsTapesAt_streamLoop_encoded_after r tok htok hread hVN hVF hNF [] s l
    next emit hE hN hcost hspace hstate helem

/-! ### Computability of streaming folds -/

-- upstream: candidate
/-- **Streaming folds after an initialization phase.** The input `encIn x` is a prefix `pre x`
followed by the concatenated non-empty tokens `tok a` of the elements `elems x`, from each of which
the finite-state reader `r` reads `encA a`. On any selection `e` of tapes, the initializer `I e`
starts at the start of the input on blank tapes, writes the framed initial state
`delimit (encS (init x))` to the selected tape `e (Fin.last kI)`, emits nothing and moves the input
head just past `pre x`, in time `tI x` and space `sI x` plus one cell for each unselected tape. If
`next`, `emit` and `finish` are computable, and `g x` is encoded by the words emitted by the
fold over `elems x` followed by `finish` of its final state, then `g` is computable. The
loop reads the tokens at the input cursor. The time bound sums the
initialization, the actual round costs `roundCost` (each round's computation, current and next
states, decoded element storage and control), finalization, input scanning and cleanup. Workspace
adds the initialization's to the peak callback workspace `sMax` and the stored-word bound `lMax`;
output is emitted directly and does not count as workspace. -/
public theorem ComputableInTimeAndSpace.streamFold_sum_after {α : Type u} {σ : Type v}
    {γ ε φ ω : Type*}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encE : ε ↪ List Bool} {encF : φ ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : ω ↪ List Bool} {Q : Type} [Finite Q]
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (pre : γ → List Bool) (elems : γ → List α)
    (hL : ∀ x, encIn x = pre x ++ (elems x).flatMap tok)
    {init : γ → σ} {next : σ × α → σ} {emit : σ × α → ε} {finish : σ → φ} {g : γ → ω}
    {kI : ℕ} {SI : Type} [Finite SI]
    (I : ∀ {K : ℕ}, (Fin (kI + 1) ↪ Fin K) → MultiTapeTM K Bool SI)
    {tI sI : γ → ℕ} {tN sN tE sE : σ × α → ℕ} {tF sF : σ → ℕ}
    (hinit : ∀ {K : ℕ} (e : Fin (kI + 1) ↪ Fin K) (x : γ), TransformsTapesAt (I e)
      (fun inp p ws => inp = encIn x ∧ p.val = 1 ∧ ws = fun _ => [])
      (fun _ _ _ p' ws' em => p'.val = 1 + (pre x).length ∧
        ws' = Function.update (fun _ => []) (e (Fin.last kI)) (delimit (encS (init x))) ∧ em = [])
      (tI x) (sI x + (K - (kI + 1))))
    (hnext : ComputableInTimeAndSpace next (encProd encS encA) encS tN sN)
    (hemit : ComputableInTimeAndSpace emit (encProd encS encA) encE tE sE)
    (hfinish : ComputableInTimeAndSpace finish encS encF tF sF)
    (hg : ∀ x, encOut (g x) = streamEmit next (fun p => encE (emit p)) (init x) (elems x) ++
      encF (finish (streamState (init x) next (elems x) (elems x).length)))
    {roundCost : γ → ℕ → ℕ} {sMax lMax : γ → ℕ}
    (hcost : ∀ x j (hj : j < (elems x).length),
      tN (streamState (init x) next (elems x) j, (elems x)[j]) +
        tE (streamState (init x) next (elems x) j, (elems x)[j]) +
        (encS (streamState (init x) next (elems x) j)).length +
        (encS (streamState (init x) next (elems x) (j + 1))).length +
        (encA (elems x)[j]).length + 1 ≤ roundCost x j)
    (hsMax : ∀ x j (hj : j < (elems x).length),
      sN (streamState (init x) next (elems x) j, (elems x)[j]) +
        sE (streamState (init x) next (elems x) j, (elems x)[j]) ≤ sMax x)
    (hS : ∀ x, ∀ j ≤ (elems x).length,
      (encS (streamState (init x) next (elems x) j)).length ≤ lMax x)
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ lMax x) :
    ∃ c, ComputableInTimeAndSpace g encIn encOut
      (fun x => c * (tI x + tF (streamState (init x) next (elems x) (elems x).length) +
        (encIn x).length + (∑ j ∈ Finset.range (elems x).length, roundCost x j) + lMax x + 1))
      (fun x => c * (sI x + sF (streamState (init x) next (elems x) (elems x).length) + sMax x +
        lMax x + 1)) := by
  have hsplit {a u v : ℕ} : a * (u + v + 1) ≤ a * (u + 1) + a * (v + 1) := by
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨cn, kN, SN, _, tmN, htmN⟩ := Internal.NormalForm.bigO (Internal.delimitOutput hnext)
  have htmN (a) := (htmN a).mono (t' := cn * (tN a + 1) + cn * ((encS (next a)).length + 1))
    (s' := cn * (sN a + 1) + cn * ((encS (next a)).length + 1)) hsplit hsplit
  obtain ⟨ce, _, kE, SE, _, tmE, htmE⟩ := Internal.NormalForm.exactBounds hemit
  obtain ⟨cf, kF, SF, _, tmF, htmF⟩ := Internal.NormalForm.bigO (Internal.undelimitInput hfinish)
  have htmF (a) := (htmF a).mono (t' := cf * (tF a + 1) + cf * ((encS a).length + 1))
    (s' := cf * (sF a + 1) + cf * ((encS a).length + 1)) hsplit hsplit
  let C := cn + ce + cf + 1
  have htime (x j) (hj : j < (elems x).length) :
      let p := (streamState (init x) next (elems x) j, (elems x)[j])
      cn * (tN p + 1) + ce * (tE p + 1) + (encS p.1).length +
        (encS (streamState (init x) next (elems x) (j + 1))).length + (encA p.2).length + 1 ≤
          C * roundCost x j := by
    dsimp only
    have hb := hcost x j hj
    have hn := Nat.mul_le_mul_left cn hb
    have he := Nat.mul_le_mul_left ce hb
    dsimp only [C]
    nlinarith [Nat.zero_le (cf * roundCost x j)]
  have hspace (x j) (hj : j < (elems x).length) :
      let p := (streamState (init x) next (elems x) j, (elems x)[j])
      cn * (sN p + 1) + ce * (sE p + 1) ≤ C * (sMax x + 1) := by
    dsimp only
    have hb := hsMax x j hj
    dsimp only [C]
    nlinarith [Nat.mul_le_mul_left cn hb, Nat.mul_le_mul_left ce hb]
  suffices raw : ∃ c, ComputableTidilyInTimeAndSpace g encIn encOut
      (fun x => c * (tI x + cf * (tF (streamState (init x) next (elems x) (elems x).length) + 1) +
        (encIn x).length + (∑ j ∈ Finset.range (elems x).length, C * roundCost x j) + lMax x + 1))
      (fun x => c * (sI x + cf * (sF (streamState (init x) next (elems x) (elems x).length) + 1) +
        C * (sMax x + 1) + lMax x + 1)) by
    obtain ⟨c, h⟩ := raw
    refine ⟨c * (C + cf + 2), h.computableInTimeAndSpace.mono (fun x => ?_) (fun x => ?_)⟩ <;>
      rw [Nat.mul_assoc] <;> apply Nat.mul_le_mul_left
    · rw [← Finset.mul_sum]
      generalize tI x = a, tF (streamState (init x) next (elems x) (elems x).length) = b,
        (encIn x).length = m, ∑ j ∈ Finset.range (elems x).length, roundCost x j = r, lMax x = l
      nlinarith
    · generalize sI x = a, sF (streamState (init x) next (elems x) (elems x).length) = b,
        sMax x = m, lMax x = l
      nlinarith
  let roundCost := fun x j => C * roundCost x j
  let sMax := fun x => C * (sMax x + 1)
  let tF := fun p => cf * (tF p + 1)
  let sF := fun p => cf * (sF p + 1)
  -- the tapes: those of the machines, then the state `V`, the next state `N` and a flag `F`
  obtain ⟨M, hM⟩ : ∃ M, M = kI + kE + kN + kF + 8 := ⟨_, rfl⟩
  let V : Fin (M + 3) := ⟨M, by omega⟩
  let N : Fin (M + 3) := ⟨M + 1, by omega⟩
  let F : Fin (M + 3) := ⟨M + 2, by omega⟩
  have ⟨hVN, hVF, hNF⟩ : V ≠ N ∧ V ≠ F ∧ N ≠ F := by simp [V, N, F, Fin.ext_iff]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := M + 3) (by omega) (Fin.last kI) V
  obtain ⟨eE, hE⟩ := TransformsTapes.exists_extendTapes_self (K := M + 3)
    (tmE.inputFromWord true) (by omega) V fun a => (htmE a).inputFromWord true
  obtain ⟨eN, hN⟩ := TransformsTapes.exists_extendTapes_pair (K := M + 3)
    (tmN.onWords true) (by simp [Fin.ext_iff]) (by omega) hVN fun a => (htmN a).onWords true
  obtain ⟨eF, hF⟩ := TransformsTapes.exists_extendTapes_self (K := M + 3)
    (tmF.inputFromWord true) (by omega) V fun a => (htmF a).inputFromWord true
  let timeFactor := cn + cf + 80
  let spaceFactor := 2 * (M + 3) * (cn + 14 * M + 95) + cf + 10 * M + 64
  refine ⟨max timeFactor spaceFactor, _, _, inferInstance,
    streamTM r (I eI) ((tmE.inputFromWord true).extendTapes eE)
      ((tmN.onWords true).extendTapes eN) ((tmF.inputFromWord true).extendTapes eF)
      V N F hVN hVF hNF, fun x => ?_⟩
  set l := elems x with hl
  set n := l.length with hn
  let st := streamState (init x) next l
  set L := lMax x with hLdef
  have hSj (j : ℕ) (hj : j ≤ n) : (encS (st j)).length ≤ L := hS x j hj
  have hI := hinit eI x
  rw [heI] at hI
  have hloop := transformsTapesAt_streamLoop_encoded_after r tok htok hread hVN hVF hNF (pre x)
    (init x) l next (fun p => encE (emit p)) hE hN
    (roundCost := fun j => (cn + 60) * roundCost x j)
    (sMax := sMax x + (cn + 10 * M + 40) * (L + 1)) (lMax := L) ?_ ?_ (hS x) (hA x)
  · simp only [← Finset.mul_sum] at hloop
    rw [← hL x] at hloop
    have h := computesTidily_streamTM_after (r := r) hVN hVF hNF (encIn x) (pre x)
      (delimit (encS (init x))) (delimit (encS (st n)))
      (streamEmit next (fun p => encE (emit p)) (init x) l) (encF (finish (st n)))
      hI hloop (hF (st n))
    rw [hg x]
    have hSn : (encS (st n)).length ≤ L := hSj n le_rfl
    refine h.mono ?_ ?_
    · let T := tI x + tF (st n) + (encIn x).length +
        (∑ j ∈ Finset.range n, roundCost x j) + L + 1
      have hscan : (l.flatMap tok).length ≤ (encIn x).length := by simp [hL x, hl]
      have hsum : (∑ j ∈ Finset.range n, roundCost x j) ≤ T := by dsimp only [T]; omega
      have hword : (encS (st n)).length + 1 ≤ T := by dsimp only [T]; omega
      apply le_trans _ (Nat.mul_le_mul_right T (le_max_left timeFactor spaceFactor))
      simp only [length_delimit]
      dsimp only [timeFactor]
      have hfixed : tI x + tF (st n) + (l.flatMap tok).length + (encIn x).length +
          6 * (encS (st n)).length + 13 ≤ 20 * T := by dsimp only [T]; omega
      dsimp only [tF] at hfixed
      nlinarith only [Nat.mul_le_mul_left (cn + 60) hsum, Nat.mul_le_mul_left cf hword, hfixed]
    · let S := sI x + sF (st n) + sMax x + L + 1
      have hword : (encS (st n)).length + 1 ≤ S := by dsimp only [S]; omega
      have hcap : L + 1 ≤ S := by dsimp only [S]; omega
      have htapes : M + 3 ≤ (M + 3) * S := Nat.le_mul_of_pos_right _ (by dsimp only [S]; omega)
      have hloopSpace : sMax x + (cn + 10 * M + 40) * (L + 1) + 16 * L + 4 * (M + 3) + 26 ≤
          (cn + 14 * M + 95) * S := by
        nlinarith only [Nat.mul_le_mul_left (cn + 10 * M + 40) hcap, htapes, hcap,
          show sMax x ≤ S by dsimp only [S]; omega]
      apply le_trans _ (Nat.mul_le_mul_right S (le_max_right timeFactor spaceFactor))
      simp only [encDelimited_apply, length_delimit]
      dsimp only [spaceFactor]
      have hfixed : sI x + sF (st n) + 1 ≤ S := by dsimp only [S]; omega
      dsimp only [sF] at hfixed
      nlinarith only [Nat.mul_le_mul_left (2 * (M + 3)) hloopSpace,
        Nat.mul_le_mul_left cf hword, htapes, hword, hcap,
        Nat.sub_le (M + 3) (kI + 1), Nat.sub_le (M + 3) (kF + 2),
        show kF ≤ M by omega, hfixed]
  · intro j hj
    have ht := htime x j hj
    have hnext : next (st j, l[j]) = st (j + 1) := (streamState_succ _ _ _ hj).symm
    have hsize : (encS (st (j + 1))).length + 1 ≤ roundCost x j := by lia
    have hm := Nat.mul_le_mul_left cn hsize
    dsimp only [st, l] at hnext hm ⊢
    simp only [encDelimited_apply, hnext, length_delimit]
    dsimp only at ht
    dsimp only [roundCost] at hm ⊢
    generalize cn * (tN (streamState (init x) next (elems x) j, (elems x)[j]) + 1) = tn at ht ⊢
    generalize ce * (tE (streamState (init x) next (elems x) j, (elems x)[j]) + 1) = te at ht ⊢
    generalize C * _ = R at ht hm ⊢
    linarith only [ht, hm]
  · intro j hj
    have h₀ := hSj j hj.le
    have h₁ := hSj (j + 1) hj
    have ha := hA x j hj
    have hs := hspace x j hj
    have hnext : next (st j, l[j]) = st (j + 1) := (streamState_succ _ _ _ hj).symm
    have hm := Nat.mul_le_mul_left cn (Nat.add_le_add_right h₁ 1)
    dsimp only [st, l] at hnext hm h₀ h₁ ⊢
    simp only [← hLdef] at ha
    simp only [encDelimited_apply, hnext, length_delimit,
      encProd_apply, List.length_append]
    have : kE ≤ M := by omega
    have : kN ≤ M := by omega
    have : M + 3 - (kE + 2) ≤ M + 1 := by omega
    have : M + 3 - (kN + 1 + 2) ≤ M := by omega
    have := Nat.zero_le (M * L)
    dsimp only at hs
    dsimp only [sMax] at ⊢
    linarith

-- upstream: candidate
-- vendored: generalize the original proof to sum actual round costs; the machine and resource
-- proof are shared with `streamFold_sum_after`.
/-- **Streaming folds with cumulative round costs.** The input `x` is encoded by concatenating the
non-empty tokens `tok a` of the elements `elems x`, from each of which the finite-state reader `r`
reads `encA a`. If `init`, `next`, `emit` and `finish` are computable, and `g x` is encoded
by the words emitted by the fold over `elems x` followed by `finish` of its final state, then `g`
is computable. The time bound sums `roundCost`, including each round's computation, current
and next states, decoded element storage and control. Initialization, finalization, input scanning
and cleanup are charged separately. `sMax` and `lMax` bound peak callback workspace and stored
words; output is emitted directly and does not count as workspace. -/
public theorem ComputableInTimeAndSpace.streamFold_sum {α : Type u} {σ : Type v}
    {γ ε φ ω : Type*}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encE : ε ↪ List Bool} {encF : φ ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : ω ↪ List Bool} {Q : Type} [Finite Q]
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (elems : γ → List α) (hL : ∀ x, encIn x = (elems x).flatMap tok)
    {init : γ → σ} {next : σ × α → σ} {emit : σ × α → ε} {finish : σ → φ} {g : γ → ω}
    {tI sI : γ → ℕ} {tN sN tE sE : σ × α → ℕ} {tF sF : σ → ℕ}
    (hinit : ComputableInTimeAndSpace init encIn encS tI sI)
    (hnext : ComputableInTimeAndSpace next (encProd encS encA) encS tN sN)
    (hemit : ComputableInTimeAndSpace emit (encProd encS encA) encE tE sE)
    (hfinish : ComputableInTimeAndSpace finish encS encF tF sF)
    (hg : ∀ x, encOut (g x) = streamEmit next (fun p => encE (emit p)) (init x) (elems x) ++
      encF (finish (streamState (init x) next (elems x) (elems x).length)))
    {roundCost : γ → ℕ → ℕ} {sMax lMax : γ → ℕ}
    (hcost : ∀ x j (hj : j < (elems x).length),
      tN (streamState (init x) next (elems x) j, (elems x)[j]) +
        tE (streamState (init x) next (elems x) j, (elems x)[j]) +
        (encS (streamState (init x) next (elems x) j)).length +
        (encS (streamState (init x) next (elems x) (j + 1))).length +
        (encA (elems x)[j]).length + 1 ≤ roundCost x j)
    (hsMax : ∀ x j (hj : j < (elems x).length),
      sN (streamState (init x) next (elems x) j, (elems x)[j]) +
        sE (streamState (init x) next (elems x) j, (elems x)[j]) ≤ sMax x)
    (hS : ∀ x, ∀ j ≤ (elems x).length,
      (encS (streamState (init x) next (elems x) j)).length ≤ lMax x)
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ lMax x) :
    ∃ c, ComputableInTimeAndSpace g encIn encOut
      (fun x => c * (tI x + tF (streamState (init x) next (elems x) (elems x).length) +
        (encIn x).length + (∑ j ∈ Finset.range (elems x).length, roundCost x j) + lMax x + 1))
      (fun x => c * (sI x + sF (streamState (init x) next (elems x) (elems x).length) + sMax x +
        lMax x + 1)) := by
  obtain ⟨ci, kI, SI, _, tmI, htmI⟩ := Internal.NormalForm.bigO (Internal.delimitOutput hinit)
  obtain ⟨C, hC⟩ : ∃ C, C = ci + 6 := ⟨_, rfl⟩
  have hsum := streamFold_sum_after r tok htok hread (fun _ => []) elems hL
    (fun e => tmI.outputToWord.extendTapes e) (tI := fun x => ci * (tI x + 1) + C * (lMax x + 1))
    (sI := fun x => ci * (sI x + 1) + C * (lMax x + 1) + kI) (fun e x => ?_)
    hnext hemit hfinish hg hcost hsMax hS hA
  · obtain ⟨c, h⟩ := hsum
    refine ⟨c * (ci + C + kI + 1), h.mono (fun x => ?_) (fun x => ?_)⟩ <;> rw [Nat.mul_assoc] <;>
      refine Nat.mul_le_mul_left c ?_
    · generalize tI x = a, tF (streamState (init x) next (elems x) (elems x).length) = b,
        (encIn x).length = e, ∑ j ∈ Finset.range (elems x).length, roundCost x j = s, lMax x = L
      nlinarith [Nat.mul_le_mul_left ci (show a + 1 ≤ a + b + e + s + L + 1 by omega),
        Nat.mul_le_mul_left C (show L + 1 ≤ a + b + e + s + L + 1 by omega),
        Nat.zero_le (kI * (a + b + e + s + L + 1))]
    · generalize sI x = a, sF (streamState (init x) next (elems x) (elems x).length) = b,
        sMax x = s, lMax x = L
      nlinarith [Nat.mul_le_mul_left ci (show a + 1 ≤ a + b + s + L + 1 by omega),
        Nat.mul_le_mul_left C (show L + 1 ≤ a + b + s + L + 1 by omega),
        Nat.mul_le_mul_left kI (show 1 ≤ a + b + s + L + 1 by omega)]
  · have h₀ : (encS (init x)).length + 1 ≤ lMax x + 1 :=
      Nat.succ_le_succ (hS x 0 (Nat.zero_le _))
    have h₁ := Nat.mul_le_mul_left ci h₀
    refine ((htmI x).outputToWord_onTape rfl).transformsTapesAt_eq.imp (fun _ _ _ h => h)
      (fun _ _ _ _ _ _ _ ⟨_, hp, hws, he⟩ => ⟨hp, by simpa using hws, he⟩) ?_ ?_ <;>
    · simp only [encDelimited_apply, length_delimit, hC]
      nlinarith

-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: derived from `streamFold_sum` to share the machine and resource proof.
/-- **Streaming folds are computable.** The input `x` is encoded by concatenating the non-
empty tokens `tok a` of the elements `elems x`, from each of which the finite-state reader `r`
reads `encA a`. If `init`, `next`, `emit` and `finish` are computable, and `g x` is encoded
by the words emitted by the fold over `elems x` followed by `finish` of its final state, then `g`
is computable. Its time is linear in the input plus the rounds. Workspace uses peak bounds
on states, elements and callbacks. The bounds `tMax`, `sMax` and `lMax` bound the time and space
of a round and the lengths of the states and elements. -/
public theorem ComputableInTimeAndSpace.streamFold {α : Type u} {σ : Type v}
    {γ ε φ ω : Type*}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encE : ε ↪ List Bool} {encF : φ ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : ω ↪ List Bool} {Q : Type} [Finite Q]
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (elems : γ → List α) (hL : ∀ x, encIn x = (elems x).flatMap tok)
    {init : γ → σ} {next : σ × α → σ} {emit : σ × α → ε} {finish : σ → φ} {g : γ → ω}
    {tI sI : γ → ℕ} {tN sN tE sE : σ × α → ℕ} {tF sF : σ → ℕ}
    (hinit : ComputableInTimeAndSpace init encIn encS tI sI)
    (hnext : ComputableInTimeAndSpace next (encProd encS encA) encS tN sN)
    (hemit : ComputableInTimeAndSpace emit (encProd encS encA) encE tE sE)
    (hfinish : ComputableInTimeAndSpace finish encS encF tF sF)
    (hg : ∀ x, encOut (g x) = streamEmit next (fun p => encE (emit p)) (init x) (elems x) ++
      encF (finish (streamState (init x) next (elems x) (elems x).length)))
    {tMax sMax lMax : γ → ℕ}
    (htMax : ∀ x j (hj : j < (elems x).length),
      tN (streamState (init x) next (elems x) j, (elems x)[j]) +
        tE (streamState (init x) next (elems x) j, (elems x)[j]) ≤ tMax x)
    (hsMax : ∀ x j (hj : j < (elems x).length),
      sN (streamState (init x) next (elems x) j, (elems x)[j]) +
        sE (streamState (init x) next (elems x) j, (elems x)[j]) ≤ sMax x)
    (hS : ∀ x, ∀ j ≤ (elems x).length,
      (encS (streamState (init x) next (elems x) j)).length ≤ lMax x)
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ lMax x) :
    ∃ c, ComputableInTimeAndSpace g encIn encOut
      (fun x => c * (tI x + tF (streamState (init x) next (elems x) (elems x).length) +
        (encIn x).length + (elems x).length * (tMax x + lMax x + 1) + lMax x + 1))
      (fun x => c * (sI x + sF (streamState (init x) next (elems x) (elems x).length) + sMax x +
        lMax x + 1)) := by
  obtain ⟨c, h⟩ := streamFold_sum r tok htok hread elems hL hinit hnext hemit hfinish hg
    (roundCost := fun x _ => tMax x + 3 * lMax x + 1) (sMax := sMax) (lMax := lMax)
    (fun x j hj => by
      have ht := htMax x j hj
      have h₀ := hS x j hj.le
      have h₁ := hS x (j + 1) hj
      have ha := hA x j hj
      lia) hsMax hS hA
  refine ⟨c * 3, h.mono (fun x => ?_) (fun x => ?_)⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left c
    nlinarith
  · rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left c
    lia

-- upstream: candidate
/-- **Streaming folds from a framed initial state prefix.** When `encIn x` consists of the framed
initial state `delimit (encS (init x))` followed directly by the concatenated tokens of `elems x`
(for example, on `encProd encS encBits` or `encProd encS encUnary`), `appendRead rawFrameReader V`
copies the framed initial state onto tape `V` and leaves the input cursor at the start of the
token stream, so the tokens are streamed directly from the input tape without copying the remainder
of the input onto work tapes. -/
public theorem ComputableInTimeAndSpace.streamFold_pair_sum {α : Type u} {σ : Type v}
    {γ ε φ ω : Type*}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encE : ε ↪ List Bool} {encF : φ ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : ω ↪ List Bool} {Q : Type} [Finite Q]
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (init : γ → σ) (elems : γ → List α)
    (hL : ∀ x, encIn x = delimit (encS (init x)) ++ (elems x).flatMap tok)
    {next : σ × α → σ} {emit : σ × α → ε} {finish : σ → φ} {g : γ → ω}
    {tN sN tE sE : σ × α → ℕ} {tF sF : σ → ℕ}
    (hnext : ComputableInTimeAndSpace next (encProd encS encA) encS tN sN)
    (hemit : ComputableInTimeAndSpace emit (encProd encS encA) encE tE sE)
    (hfinish : ComputableInTimeAndSpace finish encS encF tF sF)
    (hg : ∀ x, encOut (g x) = streamEmit next (fun p => encE (emit p)) (init x) (elems x) ++
      encF (finish (streamState (init x) next (elems x) (elems x).length)))
    {roundCost : γ → ℕ → ℕ} {sMax lMax : γ → ℕ}
    (hcost : ∀ x j (hj : j < (elems x).length),
      tN (streamState (init x) next (elems x) j, (elems x)[j]) +
        tE (streamState (init x) next (elems x) j, (elems x)[j]) +
        (encS (streamState (init x) next (elems x) j)).length +
        (encS (streamState (init x) next (elems x) (j + 1))).length +
        (encA (elems x)[j]).length + 1 ≤ roundCost x j)
    (hsMax : ∀ x j (hj : j < (elems x).length),
      sN (streamState (init x) next (elems x) j, (elems x)[j]) +
        sE (streamState (init x) next (elems x) j, (elems x)[j]) ≤ sMax x)
    (hS : ∀ x, ∀ j ≤ (elems x).length,
      (encS (streamState (init x) next (elems x) j)).length ≤ lMax x)
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ lMax x) :
    ∃ c, ComputableInTimeAndSpace g encIn encOut
      (fun x => c * (tF (streamState (init x) next (elems x) (elems x).length) +
        (encIn x).length + (∑ j ∈ Finset.range (elems x).length, roundCost x j) + lMax x + 1))
      (fun x => c * (sF (streamState (init x) next (elems x) (elems x).length) + sMax x +
        lMax x + 1)) := by
  -- the framed initial state is read from the input prefix, leaving the cursor on the tokens
  have hsum := streamFold_sum_after r tok htok hread (fun x => delimit (encS (init x))) elems
    hL (kI := 0) (fun e => appendRead rawFrameReader (e (Fin.last 0)))
    (tI := fun x => 2 * (delimit (encS (init x))).length + 4)
    (sI := fun x => (delimit (encS (init x))).length + 2) (fun e x => ?_)
    hnext hemit hfinish hg hcost hsMax hS hA
  · obtain ⟨c, h⟩ := hsum
    refine ⟨c * 5, h.mono (fun x => ?_) (fun x => ?_)⟩
    · have hpre : (delimit (encS (init x))).length ≤ (encIn x).length := by
        rw [hL x, List.length_append]
        omega
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c (by omega)
    · have h₀ : (encS (init x)).length ≤ lMax x := hS x 0 (Nat.zero_le _)
      simp only [length_delimit]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c (by omega)
  · have hread_init : rawFrameReader.read rawFrameReader.q₀ ((encIn x).drop 0) =
        (delimit (encS (init x)), (delimit (encS (init x))).length) := by
      rw [List.drop_zero, hL x]
      exact read_rawFrameReader (encS (init x)) ((elems x).flatMap tok)
    have hraw := transformsTapesAt_appendRead rawFrameReader (e (Fin.last 0)) (encIn x) 1
      (by simp) []
    simp only [Fin.val_one, Nat.sub_self, hread_init, List.length_nil, List.nil_append] at hraw
    refine hraw.imp (fun _ _ ws ⟨hin, hp, hws⟩ => ⟨hin, hp, by simp [hws]⟩) ?_ (by omega) le_rfl
    rintro _ _ ws p' ws' em ⟨_, _, rfl⟩ ⟨hp', hws', hem⟩
    exact ⟨hp', hws', hem⟩

end Turing.MultiTapeTM
