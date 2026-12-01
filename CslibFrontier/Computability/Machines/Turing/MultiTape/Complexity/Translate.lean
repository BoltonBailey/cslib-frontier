/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.MultiPass
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-!
# Folds behind a finite-state translator

A translator reads bits and emits, for each bit, at most one event, with a finite state in between.
A fold over the events of a word is a fold over its bits, whose state also holds the state of the
translator: each bit steps the translator and, if it emits an event, steps the inner fold. This
turns a fold over a convenient encoding into a fold over another one, at the cost of a constant
amount of state, so it applies to streaming and multi-pass folds alike.

## Main definitions

* `Turing.MultiTapeTM.Translator`: finite-state translators from bits to events.
* `Turing.MultiTapeTM.Translator.lift`: the step of a fold on bits from one on events.

## Main results

* `Turing.MultiTapeTM.Translator.foldl_lift`: the lifted fold folds over the events.
* `Turing.MultiTapeTM.ComputableInO.lift`: the lifted step is computable.
-/

namespace Turing.MultiTapeTM

/-- A translator from bits to events: from each state, a bit leads to a state and at most one
event. -/
public structure Translator (Q E : Type*) where
  /-- The initial state. -/
  q₀ : Q
  /-- The next state and the emitted event, if any. -/
  step : Q → Bool → Q × Option E

namespace Translator

variable {Q E σ : Type*} (tr : Translator Q E)

/-- The state and the events after reading `w` from the state `q`. -/
@[expose] public def run : Q → List Bool → Q × List E
  | q, [] => (q, [])
  | q, b :: w => ((run (tr.step q b).1 w).1, (tr.step q b).2.toList ++ (run (tr.step q b).1 w).2)

/-- The events of `w`. -/
@[expose] public def events (w : List Bool) : List E := (tr.run tr.q₀ w).2

/-- The step of a fold on bits from the step `next` of a fold on events: step the translator and,
if it emits an event, the fold. -/
@[expose] public def lift (next : σ × E → σ) (p : (Q × σ) × Bool) : Q × σ :=
  ((tr.step p.1.1 p.2).1, (tr.step p.1.1 p.2).2.elim p.1.2 fun e => next (p.1.2, e))

/-- **The lifted fold** folds over the events, and ends in the state of the translator. -/
public theorem foldl_lift (next : σ × E → σ) (q : Q) (s : σ) (w : List Bool) :
    w.foldl (fun p b => tr.lift next (p, b)) (q, s) =
      ((tr.run q w).1, (tr.run q w).2.foldl (fun s e => next (s, e)) s) := by
  induction w generalizing q s with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons, lift, ih, run]
    cases (tr.step q b).2 <;> simp

public lemma run_append (q : Q) (u v : List Bool) :
    tr.run q (u ++ v) =
      ((tr.run (tr.run q u).1 v).1, (tr.run q u).2 ++ (tr.run (tr.run q u).1 v).2) := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => simp [run, ih]

/-- The events of a prefix are a prefix of the events. -/
public lemma run_take (q : Q) (w : List Bool) (k : ℕ) :
    (tr.run q w).2.take (tr.run q (w.take k)).2.length = (tr.run q (w.take k)).2 := by
  conv_lhs => rw [← List.take_append_drop k w, run_append]
  simp

/-- The bit at position `k` emits the next event, if any. -/
public lemma run_take_succ (q : Q) (w : List Bool) {k : ℕ} (hk : k < w.length) :
    tr.run q (w.take (k + 1)) = ((tr.step (tr.run q (w.take k)).1 w[k]).1,
      (tr.run q (w.take k)).2 ++ (tr.step (tr.run q (w.take k)).1 w[k]).2.toList) := by
  rw [List.take_succ_eq_append_getElem hk, run_append]
  simp [run]

/-- The lifted fold after `k` bits: the state of the translator, and the inner fold after the
events of the first `k` bits. -/
public lemma streamState_lift (next : σ × E → σ) (q : Q) (s : σ) (w : List Bool) (k : ℕ) :
    streamState (q, s) (tr.lift next) w k = ((tr.run q (w.take k)).1,
      streamState s next (tr.run q w).2 (tr.run q (w.take k)).2.length) := by
  rw [streamState, foldl_lift, streamState, run_take]

/-- The passes of the lifted fold, which restart the translator, are those of the inner fold on
the events. -/
public lemma passState_lift (init : σ) (next : σ × E → σ) (passEnd : σ → σ) (w : List Bool)
    (i : ℕ) : passState (tr.q₀, init) (tr.lift next) (fun p => (tr.q₀, passEnd p.2)) w i =
      (tr.q₀, passState init next passEnd (tr.events w) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [passState, ih, streamState_lift, List.take_length, passState]
    rfl

/-- A bound on the events holds for the event of every bit, if any: the event of bit `k` is the
event after those of the first `k` bits. -/
public lemma elim_le (q : Q) (w : List Bool) {k : ℕ} (hk : k < w.length) (F : ℕ → E → ℕ)
    {m : ℕ} (hF : ∀ j (hj : j < (tr.run q w).2.length), F j (tr.run q w).2[j] ≤ m) :
    (tr.step (tr.run q (w.take k)).1 w[k]).2.elim 0 (F (tr.run q (w.take k)).2.length) ≤ m := by
  cases he : (tr.step (tr.run q (w.take k)).1 w[k]).2 with
  | none => exact Nat.zero_le _
  | some e =>
    have h := tr.run_take q w (k + 1)
    rw [tr.run_take_succ q w hk, he] at h
    have hj : (tr.run q (w.take k)).2.length < (tr.run q w).2.length := by
      have := congrArg List.length h
      enc_len [List.length_take, Option.toList_some, List.length_singleton] at this
    have heq := congrArg (·[(tr.run q (w.take k)).2.length]?) h
    simp only [List.getElem?_take, List.length_append, Option.toList_some, List.length_singleton,
      Nat.lt_succ_self, ↓reduceIte, List.getElem?_eq_getElem hj,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_singleton] at heq
    simpa [Option.some.inj heq] using hF _ hj

/-- The length of the events of a prefix. -/
public lemma length_run_take_le (q : Q) (w : List Bool) (k : ℕ) :
    (tr.run q (w.take k)).2.length ≤ (tr.run q w).2.length :=
  tr.run_take q w k ▸ List.length_take_le' _ _

end Translator

namespace ComputableInO

variable {Q E σ : Type} [Finite Q] [Inhabited E] {encQ : Q ↪ List Bool}
  {encE : E ↪ List Bool} {encS : σ ↪ List Bool} {next : σ × E → σ} {T S : σ × E → ℕ}

/-- **The lifted step is computable**, within the bounds of the inner step on the emitted
event, if any, plus the length of its input. -/
public theorem lift (tr : Translator Q E)
    (h : ComputableInO next (encPair encS encE) encS T S) :
    ComputableInO (tr.lift next) (encPair (encPair encQ encS) encBool) (encPair encQ encS)
      (fun p => (encPair (encPair encQ encS) encBool p).length +
        (tr.step p.1.1 p.2).2.elim 0 fun e => T (p.1.2, e))
      (fun p => (encPair (encPair encQ encS) encBool p).length +
        (tr.step p.1.1 p.2).2.elim 0 fun e => S (p.1.2, e)) := by
  have hl (p : (Q × σ) × Bool) : (encPair encQ encBool (p.1.1, p.2)).length ≤
      (encPair (encPair encQ encS) encBool p).length := by
    enc_len [List.length_singleton]
  have h₁ := fst (encPair encQ encS) encBool
  have hqb := (fst' h₁).prod (snd (encPair encQ encS) encBool)
  have hstate := ((ComputableInDegree.of_finite (encIn := encPair encQ encBool)
    (encMid := encQ) fun qb : Q × Bool => (tr.step qb.1 qb.2).1).inO_one).comp hqb
  have hsome := ((ComputableInDegree.of_finite (encIn := encPair encQ encBool)
    (encMid := encBool) fun qb : Q × Bool => (tr.step qb.1 qb.2).2.isSome).inO_one).comp hqb
  have hevent := ((ComputableInDegree.of_finite (encIn := encPair encQ encBool)
    (encMid := encE) fun qb : Q × Bool => (tr.step qb.1 qb.2).2.getD default).inO_one).comp hqb
  have hs := snd' h₁
  refine ((hstate.prod (hsome.ite (h.comp (hs.prod hevent)) hs)).of_enc_eq
    (g := tr.lift next) fun p => ?_).mono 20 (fun p => ?_) fun p => ?_
  · simp only [Function.comp_apply, Translator.lift]
    cases (tr.step p.1.1 p.2).2 <;> rfl
  all_goals
    have := hl p
    cases h : (tr.step p.1.1 p.2).2 <;> simp only [Function.comp_apply, h] <;> simp <;> omega

end ComputableInO

/-! ### Bounds -/

/-- A round of the fold on bits, against the bounds of the fold on events. -/
lemma round_le (cQ K t l : ℕ) :
    2 * K * (t + (4 * cQ + 4 * l + 6) + 1) + (4 * cQ + 4 * l + 6) + 1 ≤
      (2 * K + 1) * (4 * cQ + 7) * (t + l + 1) := by
  have h1 : t + (4 * cQ + 4 * l + 6) + 1 ≤ (4 * cQ + 7) * (t + l + 1) := by nlinarith
  rw [Nat.mul_assoc]
  nlinarith

/-- The time of the fold on bits. -/
lemma time_le (c cI cF cQ K TI TF t l N P li le : ℕ) (hP : 1 ≤ P) (hli : li ≤ l)
    (hle : le ≤ 2 * cQ + 1 + l) :
    c * (cI * (TI + (li + li) + 1) + cF * (le + TF + 1) +
      P * (N + (N + 1) * (2 * K * (t + (4 * cQ + 4 * l + 6) + 1) + (4 * cQ + 4 * l + 6) + 1))) ≤
    c * (3 * cI + cF * (2 * cQ + 3) + (2 * K + 1) * (4 * cQ + 7) + 1) *
      (TI + TF + P * (N + (N + 1) * (t + l + 1))) := by
  set G := (2 * K + 1) * (4 * cQ + 7)
  set W := P * (N + (N + 1) * (t + l + 1))
  have hG : 1 ≤ G := Nat.mul_pos (by omega) (by omega)
  have hX : t + l + 1 ≤ W := by
    calc t + l + 1 ≤ (N + 1) * (t + l + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ N + (N + 1) * (t + l + 1) := by omega
      _ ≤ W := Nat.le_mul_of_pos_left _ hP
  have hR : P * (N + (N + 1) * (2 * K * (t + (4 * cQ + 4 * l + 6) + 1) + (4 * cQ + 4 * l + 6) + 1))
      ≤ G * W := by
    calc _ ≤ P * (G * N + (N + 1) * (G * (t + l + 1))) := by
          gcongr
          · exact Nat.le_mul_of_pos_left _ hG
          · exact round_le cQ K t l
      _ = G * W := by ring
  have hleW : le + 1 ≤ (2 * cQ + 3) * W := by nlinarith
  refine le_trans (Nat.mul_le_mul_left c ?_) (le_of_eq (Nat.mul_assoc _ _ _).symm)
  calc _ ≤ cI * TI + 2 * cI * W + (cF * TF + cF * ((2 * cQ + 3) * W)) + G * W := by nlinarith
    _ ≤ _ := by ring_nf; omega

/-- The space of the fold on bits. -/
lemma space_le (c cI cF cQ K SI SF s l li le : ℕ) (hli : li ≤ l) (hle : le ≤ 2 * cQ + 1 + l) :
    c * (cI * (SI + (li + li) + 1) + cF * (le + SF + 1) + 2 * K * (s + (4 * cQ + 4 * l + 6) + 1) +
      (4 * cQ + 4 * l + 6) + 1) ≤
    c * (3 * cI + cF * (2 * cQ + 3) + (2 * K + 1) * (4 * cQ + 7) + 1) * (SI + SF + s + l + 1) := by
  have hR := round_le cQ K s l
  have hleS : le + 1 ≤ (2 * cQ + 3) * (s + l + 1) := by nlinarith
  refine le_trans (Nat.mul_le_mul_left c ?_) (le_of_eq (Nat.mul_assoc _ _ _).symm)
  calc _ ≤ cI * SI + 2 * cI * (s + l + 1) + (cF * SF + cF * ((2 * cQ + 3) * (s + l + 1))) +
        (2 * K + 1) * (4 * cQ + 7) * (s + l + 1) := by nlinarith
    _ ≤ _ := by ring_nf; omega

/-- Reads one bit and emits it. -/
def bitReader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩

open Translator in
/-- **Multi-pass folds behind a translator.** A multi-pass fold over the events that the
translator `tr` emits on the encoded input is computable on the encoded input itself, from
parts computable within the given bounds. Each pass reads every bit, so its time is the length of
the input times the bounds on a round; the space is that of the fold on the events. The bounds
`tMax`, `sMax` and `lMax` bound the time and space of a round and of the end of a pass, and the
lengths of the states. -/
public theorem ComputableTidilyInTimeAndSpace.multiPassFold_translate {Q E σ γ ε' φ ω : Type}
    [Finite Q] [Inhabited E] {encQ : Q ↪ List Bool} {encE : E ↪ List Bool}
    {encS : σ ↪ List Bool} {encE' : ε' ↪ List Bool} {encF : φ ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : ω ↪ List Bool} (tr : Translator Q E)
    {init : γ → σ} {next : σ × E → σ} {passEmit : σ → ε'} {passEnd : σ → σ} {cont : σ → Bool}
    {finish : σ → φ} {g : γ → ω} {passes : γ → ℕ} {TI SI : γ → ℕ} {T S : σ × E → ℕ}
    {TPE SPE TPN SPN TC SC TF SF : σ → ℕ}
    (hinit : ComputableInO init encIn encS TI SI)
    (hnext : ComputableInO next (encPair encS encE) encS T S)
    (hpassEmit : ComputableInO passEmit encS encE' TPE SPE)
    (hpassEnd : ComputableInO passEnd encS encS TPN SPN)
    (hcont : ComputableInO cont encS encBool TC SC)
    (hfinish : ComputableInO finish encS encF TF SF)
    (hpasses : ∀ x, ∀ i ≤ passes x,
      cont (passState (init x) next passEnd (tr.events (encIn x)) (i + 1)) = decide (i < passes x))
    (hg : ∀ x, encOut (g x) = ((List.range (passes x + 1)).map fun i =>
      encE' (passEmit (streamState (passState (init x) next passEnd (tr.events (encIn x)) i)
        next (tr.events (encIn x)) (tr.events (encIn x)).length))).flatten ++
      encF (finish (passState (init x) next passEnd (tr.events (encIn x)) (passes x + 1))))
    {tMax sMax lMax : γ → ℕ}
    (htMax : ∀ x, ∀ i ≤ passes x, ∀ j (hj : j < (tr.events (encIn x)).length),
      T (streamState (passState (init x) next passEnd (tr.events (encIn x)) i) next
        (tr.events (encIn x)) j, (tr.events (encIn x))[j]) ≤ tMax x)
    (hsMax : ∀ x, ∀ i ≤ passes x, ∀ j (hj : j < (tr.events (encIn x)).length),
      S (streamState (passState (init x) next passEnd (tr.events (encIn x)) i) next
        (tr.events (encIn x)) j, (tr.events (encIn x))[j]) ≤ sMax x)
    (htEnd : ∀ x, ∀ i ≤ passes x,
      TPE (streamState (passState (init x) next passEnd (tr.events (encIn x)) i) next
          (tr.events (encIn x)) (tr.events (encIn x)).length) +
        TPN (streamState (passState (init x) next passEnd (tr.events (encIn x)) i) next
          (tr.events (encIn x)) (tr.events (encIn x)).length) +
        TC (passState (init x) next passEnd (tr.events (encIn x)) (i + 1)) ≤ tMax x)
    (hsEnd : ∀ x, ∀ i ≤ passes x,
      SPE (streamState (passState (init x) next passEnd (tr.events (encIn x)) i) next
          (tr.events (encIn x)) (tr.events (encIn x)).length) +
        SPN (streamState (passState (init x) next passEnd (tr.events (encIn x)) i) next
          (tr.events (encIn x)) (tr.events (encIn x)).length) +
        SC (passState (init x) next passEnd (tr.events (encIn x)) (i + 1)) ≤ sMax x)
    (hS : ∀ x, ∀ i ≤ passes x, ∀ j ≤ (tr.events (encIn x)).length,
      (encS (streamState (passState (init x) next passEnd (tr.events (encIn x)) i) next
        (tr.events (encIn x)) j)).length ≤ lMax x)
    (hSlast : ∀ x, (encS (passState (init x) next passEnd (tr.events (encIn x))
      (passes x + 1))).length ≤ lMax x) :
    ∃ c, ComputableTidilyInTimeAndSpace g encIn encOut
      (fun x => c * (TI x + TF (passState (init x) next passEnd (tr.events (encIn x))
        (passes x + 1)) + (passes x + 1) * ((encIn x).length +
          ((encIn x).length + 1) * (tMax x + lMax x + 1))))
      (fun x => c * (SI x + SF (passState (init x) next passEnd (tr.events (encIn x))
        (passes x + 1)) + sMax x + lMax x + 1)) := by
  obtain ⟨cQ, hcQ⟩ : ∃ cQ, ∀ q, (encQ q).length ≤ cQ :=
    (isEmpty_or_nonempty Q).elim (fun _ => ⟨0, isEmptyElim⟩) fun _ =>
      (Finite.exists_max fun q => (encQ q).length).elim fun _ hq => ⟨_, hq⟩
  -- the parts on the states with the translator
  have hpre : ComputableInO (fun s : σ => (tr.q₀, s)) encS (encPair encQ encS)
      (fun s => (encS s).length + (encS s).length)
      (fun s => (encS s).length + (encS s).length) :=
    ComputableInO.append (enc₂ := encS) (f₂ := id) (g := fun s => (tr.q₀, s))
      (encOut := encPair encQ encS)
      (.of_linear (.const (encMid := encDelimited encQ) tr.q₀)) (.of_linear (.of_eq fun _ => rfl))
      fun s => by simp
  have hsnd := ComputableInO.snd encQ encS
  obtain ⟨cI, hI : ComputableTidilyInTimeAndSpace (fun x => (tr.q₀, init x)) encIn
    (encPair encQ encS) _ _, -⟩ := Internal.NormalForm.inO (hpre.comp hinit)
  obtain ⟨cN, hN, -⟩ := Internal.NormalForm.inO (ComputableInO.lift (encQ := encQ) tr hnext)
  obtain ⟨cE, hE⟩ := Internal.NormalForm.linear <| ComputableInDegree.const (α := (Q × σ) × Bool)
    (encIn := encPair (encPair encQ encS) encBool) (encMid := encBits) []
  obtain ⟨cPE, hPE : ComputableTidilyInTimeAndSpace (fun p : Q × σ => passEmit p.2)
    (encPair encQ encS) encE' _ _, -⟩ := Internal.NormalForm.inO (hpassEmit.comp hsnd)
  obtain ⟨cPN, hPN : ComputableTidilyInTimeAndSpace (fun p : Q × σ => (tr.q₀, passEnd p.2))
    (encPair encQ encS) (encPair encQ encS) _ _, -⟩ :=
    Internal.NormalForm.inO (hpre.comp (hpassEnd.comp hsnd))
  obtain ⟨cC, hC : ComputableTidilyInTimeAndSpace (fun p : Q × σ => cont p.2)
    (encPair encQ encS) encBool _ _, -⟩ := Internal.NormalForm.inO (hcont.comp hsnd)
  obtain ⟨cF, hF : ComputableTidilyInTimeAndSpace (fun p : Q × σ => finish p.2)
    (encPair encQ encS) encF _ _, -⟩ := Internal.NormalForm.inO (hfinish.comp hsnd)
  -- the bounds of the fold on bits
  set K := cN + cE + cPE + cPN + cC + 1 with hK
  let B (x : γ) : ℕ := 4 * cQ + 4 * lMax x + 6
  -- the states of the passes, and the bounds on them
  have hps (x : γ) (i : ℕ) (hi : i ≤ passes x + 1) :
      (encS (passState (init x) next passEnd (tr.events (encIn x)) i)).length ≤ lMax x :=
    (Nat.lt_or_eq_of_le hi).elim (fun hi => hS x i (by omega) 0 (Nat.zero_le _))
      (fun h => h ▸ hSlast x)
  have hlen (x : γ) (q : Q) (s : σ) (hs : (encS s).length ≤ lMax x) :
      (encPair encQ encS (q, s)).length ≤ 2 * cQ + 1 + lMax x := by
    have := hcQ q
    enc_len
  let st (x : γ) (i j : ℕ) : σ :=
    streamState (passState (init x) next passEnd (tr.events (encIn x)) i) next
      (tr.events (encIn x)) j
  have hround_bound {F : σ × E → ℕ} {fMax : γ → ℕ}
      (hfMax : ∀ x, ∀ i ≤ passes x, ∀ j (hj : j < (tr.events (encIn x)).length),
        F (st x i j, (tr.events (encIn x))[j]) ≤ fMax x)
      (x : γ) (i : ℕ) (hi : i ≤ passes x) (j : ℕ) (hj : j < (encIn x).length) :
      let qj := (tr.run tr.q₀ ((encIn x).take j)).1
      let sj := st x i (tr.run tr.q₀ ((encIn x).take j)).2.length
      cN * ((encPair (encPair encQ encS) encBool ((qj, sj), (encIn x)[j])).length +
          (tr.step qj (encIn x)[j]).2.elim 0 (fun e => F (sj, e)) + 1) +
        cE * ((encPair (encPair encQ encS) encBool ((qj, sj), (encIn x)[j])).length + 1) ≤
      2 * K * (fMax x + B x + 1) := by
    dsimp only [B]
    have he := tr.elim_le tr.q₀ (encIn x) hj (fun jj e => F (st x i jj, e)) (hfMax x i hi)
    have hl := hlen x (tr.run tr.q₀ ((encIn x).take j)).1
      (st x i (tr.run tr.q₀ ((encIn x).take j)).2.length)
      (hS x i hi _ (tr.length_run_take_le tr.q₀ (encIn x) j))
    beta_reduce at he ⊢
    simp only [length_encPair, encBool_apply, List.length_singleton] at hl he ⊢
    exact (Nat.add_le_add
      (Nat.mul_le_mul_left cN (m := fMax x + (4 * cQ + 4 * lMax x + 6) + 1) (by omega))
      (Nat.mul_le_mul_left cE (m := fMax x + (4 * cQ + 4 * lMax x + 6) + 1) (by omega))).trans
      ((Nat.add_mul _ _ _).symm.trans_le (Nat.mul_le_mul_right _ (by omega)))
  have hend_bound {FPE FPN FC : σ → ℕ} {fMax : γ → ℕ}
      (hfEnd : ∀ x, ∀ i ≤ passes x,
        FPE (st x i (tr.events (encIn x)).length) + FPN (st x i (tr.events (encIn x)).length) +
          FC (passState (init x) next passEnd (tr.events (encIn x)) (i + 1)) ≤ fMax x)
      (x : γ) (i : ℕ) (hi : i ≤ passes x) :
      let sEnd := st x i (tr.events (encIn x)).length
      let sNext := passState (init x) next passEnd (tr.events (encIn x)) (i + 1)
      cPE * ((encPair encQ encS ((tr.run tr.q₀ (encIn x)).1, sEnd)).length + FPE sEnd + 1) +
        cPN * ((encPair encQ encS ((tr.run tr.q₀ (encIn x)).1, sEnd)).length +
          FPN sEnd + ((encS sNext).length + (encS sNext).length) + 1) +
        cC * ((encPair encQ encS (tr.q₀, sNext)).length + FC sNext + 1) ≤
      2 * K * (fMax x + B x + 1) := by
    intro sEnd sNext
    dsimp only [B]
    have h₀ := hlen x (tr.run tr.q₀ (encIn x)).1 sEnd (hS x i hi _ le_rfl)
    have h₂ : (encS sNext).length ≤ lMax x := hps x (i + 1) (by omega)
    have h₁ := hlen x tr.q₀ sNext h₂
    have he : FPE sEnd + FPN sEnd + FC sNext ≤ fMax x := hfEnd x i hi
    refine (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left cPE (m := fMax x + (4 * cQ + 4 * lMax x + 6) + 1) (by omega))
      (Nat.mul_le_mul_left cPN (m := fMax x + (4 * cQ + 4 * lMax x + 6) + 1) (by omega)))
      (Nat.mul_le_mul_left cC (m := fMax x + (4 * cQ + 4 * lMax x + 6) + 1) (by omega))).trans ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨c, h⟩ := ComputableTidilyInTimeAndSpace.multiPassFold (r := bitReader)
    (tok := fun b => [b]) (encA := encBool) (fun _ => List.cons_ne_nil _ _)
    (fun a rest => by simp [bitReader, InputReader.read]) (fun x => encIn x) (fun x => by simp)
    hI hN hE hPE hPN hC hF (passes := passes) (g := g) (encOut := encOut)
    (fun x i hi => by simpa only [Translator.passState_lift] using hpasses x i hi)
    (fun x => by
      simp only [hg x, Translator.passState_lift, Translator.streamState_lift, List.take_length,
        Translator.events, encBits_apply, streamEmit_const_nil, List.nil_append])
    (tMax := fun x => 2 * K * (tMax x + B x + 1)) (sMax := fun x => 2 * K * (sMax x + B x + 1))
    (lMax := B)
    (fun x i hi j hj => by
      simpa only [Translator.passState_lift, Translator.streamState_lift, st, Translator.events]
        using hround_bound htMax x i hi j hj)
    (fun x i hi j hj => by
      simpa only [Translator.passState_lift, Translator.streamState_lift, st, Translator.events]
        using hround_bound hsMax x i hi j hj)
    (fun x i hi => by
      simpa only [Translator.passState_lift, Translator.streamState_lift, List.take_length, st,
        Translator.events, passState, Function.comp_apply] using hend_bound htEnd x i hi)
    (fun x i hi => by
      simpa only [Translator.passState_lift, Translator.streamState_lift, List.take_length, st,
        Translator.events, passState, Function.comp_apply] using hend_bound hsEnd x i hi)
    (fun x i hi j _ => by
      simpa only [Translator.passState_lift, Translator.streamState_lift, Translator.events, B]
        using (hlen x (tr.run tr.q₀ ((encIn x).take j)).1 _
          (hS x i hi _ (tr.length_run_take_le tr.q₀ (encIn x) j))).trans (by omega))
    (fun x => by
      simpa only [Translator.passState_lift, B] using (hlen x tr.q₀ _ (hSlast x)).trans (by omega))
    (fun _ _ _ => by simp [B])
  refine ⟨c * (3 * cI + cF * (2 * cQ + 3) + (2 * K + 1) * (4 * cQ + 7) + 1),
    h.mono (fun x => Translator.passState_lift .. ▸ time_le c cI cF cQ K _ _ _ _ _ _ _ _
        (by omega) (hps x 0 (Nat.zero_le _)) (hlen x tr.q₀ _ (hps x _ le_rfl)))
      (fun x => Translator.passState_lift .. ▸ space_le c cI cF cQ K _ _ _ _ _ _
        (hps x 0 (Nat.zero_le _)) (hlen x tr.q₀ _ (hps x _ le_rfl)))⟩

end Turing.MultiTapeTM
