/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Signed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Sum
import CslibFrontier.Tactic.Degree

/-!
# Indexed replay for signed universal descriptions

A fixed table is replayed by tagging the number of local transition occurrences and
using ordinary deterministic table lookup in either forward or reverse order. A running
deterministic transition accepts only index zero, a binary request permits either index,
and an early halt permits only zero padding.

## Main definitions

* `Turing.MultiTapeTM.Universal.Signed.indexedTick`: execute one indexed signed transition.
* `Turing.MultiTapeTM.Universal.Signed.indexedReplay`: replay a word of indices of the
  advertised step-clock length.

## Main results

* `Turing.MultiTapeTM.Universal.Signed.indexedTick_eq`: the table dispatch agrees with
  the original signed move.
* `Turing.MultiTapeTM.Universal.Signed.indexedTick_degree`: a native single-step multitape
  implementation with cubic time and linear encoded output size.
* `Turing.MultiTapeTM.Universal.Signed.sum_indexedReplay`: the indexed witness sum equals
  the signed path count at its simulated clock. The map variant also preserves reweightings
  of the terminal signs that send zero to zero.
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

/-- Encode the transition multiplicity of `k` in `d` as `some 1`, `some 2`, or `none`. -/
@[expose] def arityTag (d : Desc) (k : Key) : Option ℕ :=
  match actions d k with
  | [_] => some 1
  | [_, _] => some 2
  | _ => none

/-- Replace a transition entry's output symbol with the local transition multiplicity tag. -/
@[expose] def tagEntry (d : Desc) (e : Key × Act) : Key × Act :=
  (e.1, { e.2 with output := arityTag d e.1 })

/-- Rewrite `d`'s table so each entry outputs the multiplicity tag of its key. -/
@[expose] def arityTable (d : Desc) : Desc :=
  { d with table := d.table.map (tagEntry d) }

/-- Select forward (`false`) or reversed (`true`) table order to dispatch binary choices. -/
@[expose] def replayTable (d : Desc) (b : Bool) : Desc :=
  if b then { d with table := d.table.reverse } else d

private theorem arityTable_tag (d : Desc) (x : List ℕ) (s : SCfg) (q : ℕ)
    (hq : s.state = some q) :
    (Universal.step (arityTable d) x s).2 = arityTag d (s.key x q) := by
  let pred (e : Key × Act) := decide (e.1 = s.key x q)
  simp only [Universal.step, hq, arityTable, List.find?_map, Function.comp_def, tagEntry]
  change (match (d.table.find? pred).map (tagEntry d) with
    | none => ({ s with state := none }, none)
    | some e => (e.2.apply x s, e.2.output)).2 = _
  cases he : d.table.find? pred with
  | none =>
    have hs : d.table.filter pred = [] :=
      List.head?_eq_none_iff.mp ((List.head?_filter).trans he)
    have ha : actions d (s.key x q) = [] := by
      unfold actions
      change (d.table.filter pred).map Prod.snd = []
      rw [hs, List.map_nil]
    simp [arityTag, ha]
  | some e =>
    have hk : e.1 = s.key x q := by
      simpa only [pred, decide_eq_true_eq] using List.find?_some he
    simp [tagEntry, hk]

private theorem step_head_action (d : Desc) (x : List ℕ) (s : SCfg) (q : ℕ)
    (hq : s.state = some q) (a : Act) (ha : (actions d (s.key x q)).head? = some a) :
    Universal.step d x s = (a.apply x s, a.output) := by
  rw [Universal.step, hq]
  simp only [actions, List.head?_map, List.head?_filter] at ha
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp ha
  simp only [he]

private theorem actions_replayTable (d : Desc) (b : Bool) (k : Key) :
    actions (replayTable d b) k = if b then (actions d k).reverse else actions d k := by
  cases b <;> simp [actions, replayTable, List.map_reverse]

/-- Apply one deterministic `Universal.step` transition and append any emitted output symbol. -/
@[expose] def appliedTick (d : Desc) (x : List ℕ) (s : State) : State :=
  let ret := Universal.step d x s.cfg
  ⟨ret.1, s.output ++ ret.2.toList⟩

/-- Check whether replay bit `b` is admitted for multiplicity tag `tag`. -/
@[expose] def allowedIndex (tag : Option ℕ) (b : Bool) : Bool :=
  decide (some 2 = tag) || (decide (some 1 = tag) && !b)

/-- Simulate one step for an indexed witness bit. A running deterministic step requires
zero. A request reads the bit as an occurrence index. -/
@[expose] def indexedTick (d : Desc) (x : List ℕ) (s : State) (b : Bool) : Sum SignType State :=
  if s.cfg.state.isSome then
    if allowedIndex (Universal.step (arityTable d) x s.cfg).2 b then
      .inr (appliedTick (replayTable d b) x s)
    else .inl .zero
  else .inl (verdict s.output)

/-- The compiled step agrees with the signed transition table on the two padded indices. -/
theorem indexedTick_eq (d : Desc) (x : List ℕ) (s : State) (b : Bool) :
    indexedTick d x s b =
      match move d x s with
      | .halt sign => .inl sign
      | .step r => if b then .inl .zero else .inr r
      | .request r₀ r₁ => .inr (if b then r₁ else r₀) := by
  cases hq : s.cfg.state with
  | none => simp [indexedTick, move, hq]
  | some q =>
    have apply_eq (a : Act) (h : (actions (replayTable d b) (s.cfg.key x q)).head? = some a) :
        appliedTick (replayTable d b) x s = advance x s a := by
      simp [appliedTick, advance, step_head_action _ _ _ _ hq _ h]
    rw [indexedTick, move, hq, arityTable_tag _ _ _ _ hq]
    rcases hm : actions d (s.cfg.key x q) with _ | ⟨first, _ | ⟨second, _ | ⟨a, as⟩⟩⟩
    · simp [allowedIndex, arityTag, hm]
    · cases hb : b
      · have hp := apply_eq first (by simp [actions_replayTable, hm, hb])
        rw [hb] at hp
        simp [allowedIndex, arityTag, hm, hp]
      · simp [allowedIndex, arityTag, hm]
    · cases hb : b
      · have hp := apply_eq first (by simp [actions_replayTable, hm, hb])
        rw [hb] at hp
        simp [allowedIndex, arityTag, hm, hp]
      · have hp := apply_eq second (by simp [actions_replayTable, hm, hb])
        rw [hb] at hp
        simp [allowedIndex, arityTag, hm, hp]
    · simp [allowedIndex, arityTag, hm]

private theorem step_degree :
    ComputableInDegree (fun c : Ctx => Universal.step c.desc c.input c.cfg) eCtx
      (encProd eCfg eSym) 3 1 := by
  let len (c : Ctx) := (eCtx c).length
  refine step_inO.computableInDegree ?_ DegreeBounded.self (by decide)
  have hcfg (c : Ctx) : c.cfg.workTapes.length + (encNat c.cfg.inputPos).length ≤ len c := by
    have ht := length_le_length_encList eTape c.cfg.workTapes
    simp only [len, eCtx, length_encProd, eCfg_apply, Ctx.cfg] at *
    omega
  have hdesc (c : Ctx) : c.desc.table.length + (eDesc c.desc).length ≤ len c := by
    have ht := length_le_length_encList (encProd eKey eAct) c.desc.table
    simp only [len, eCtx, length_encProd, eDesc_apply, Ctx.desc] at *
    omega
  have hlist (c : Ctx) : (encList encUnary c.input).length ≤ len c := by
    simp only [len, eCtx, length_encProd, Ctx.input]
    omega
  have hviews : DegreeBounded len (fun c => c.cfg.workTapes.length + c.desc.table.length + 1) 1 :=
    ⟨2, fun c => by
      have hh := hcfg c
      have hd := hdesc c
      simp only [pow_one]
      omega⟩
  have hg : DegreeBounded len (fun c => (eDesc c.desc).length + 1) 1 :=
    ⟨1, fun c => by have := hdesc c; simp only [pow_one, Nat.one_mul]; omega⟩
  have hl : DegreeBounded len (fun c => len c + 1) 1 := DegreeBounded.self.add_const 1
  have hn : DegreeBounded len (fun c => (encList encUnary c.input).length + 1) 1 :=
    ⟨1, fun c => by have := hlist c; simp only [pow_one, Nat.one_mul]; omega⟩
  have hp : DegreeBounded len (fun c => (encNat c.cfg.inputPos).length + 1) 1 :=
    ⟨1, fun c => by have := hcfg c; simp only [pow_one, Nat.one_mul]; omega⟩
  change DegreeBounded len (fun c => stepTime c) 3
  simpa only [stepTime, pow_two] using (((hviews.mul hg).mul hl).add (hn.mul (hp.mul hp)))

/-- A framed tape configuration followed by a list of unary-encoded output symbols. -/
enc_structure eState : State where cfg : eCfg, output : (encList encUnary)

/-- The current private input tape, simulation state, and one indexed replay bit. -/
structure TickInput where
  /-- The current job as symbols on the input tape. -/
  input : List ℕ
  /-- The state of the private simulator. -/
  current : State
  /-- Index of the transition occurrence. -/
  bit : Bool

/-- Frame the list of unary-encoded input symbols and the state, then append the replay bit. -/
enc_structure eTickInput : TickInput where
  input : (encList encUnary), current : eState, bit : encBool

private theorem step_onInput_degree (d : Desc) :
    ComputableInDegree (fun p : TickInput => Universal.step d p.input p.current.cfg)
      eTickInput (encProd eCfg eSym) 3 1 := by
  have harg : ComputableInDegree (fun p : TickInput => ((d, p.input), p.current.cfg))
      eTickInput eCtx 1 1 := by
    degree
  exact (step_degree.comp harg).mono (by decide) (by decide)

private theorem apply_onInput_degree (d : Desc) :
    ComputableInDegree (fun p : TickInput => appliedTick d p.input p.current) eTickInput eState
      3 1 := by
  have ha := step_onInput_degree d
  have hs : ComputableInDegree (fun p : TickInput => p.current.output) eTickInput
      (encList encUnary) 1 1 := by
    degree
  have hn := ((ComputableInDegree.optionToList encUnary).comp
    ((ComputableInDegree.snd eCfg eSym).comp ha))
  have hf := (ComputableInDegree.fst eCfg eSym).comp ha
  have hnext := hf.prod (ComputableInDegree.listAppend_le hs hn
    (d := 3) (e := 1) (by decide) (by decide))
  exact (hnext.of_enc_eq (fun _ => rfl)).mono (by decide) (by decide)

private theorem equalsConstant_degree {α : Type} [DecidableEq α] (enc : α ↪ List Bool) (a : α) :
    ComputableInDegree (fun b : α => decide (a = b)) enc encBool 2 0 :=
  ((ComputableInDegree.eq enc).comp
    ((ComputableInDegree.const a).prod ComputableInDegree.id')).mono (by decide) (by decide)

/-- Computing the terminal sign `verdict` takes quadratic time and constant output size. -/
theorem verdict_degree :
    ComputableInDegree verdict (encList encUnary) encSign 2 0 := by
  have hpos := equalsConstant_degree (encList encUnary) [1]
  have hneg := equalsConstant_degree (encList encUnary) [0]
  have h : ComputableInDegree (fun out : List ℕ =>
      if decide ([1] = out) then SignType.pos
      else if decide ([0] = out) then SignType.neg else SignType.zero)
      (encList encUnary) encSign 2 0 :=
    ComputableInDegree.ite_le hpos (ComputableInDegree.const SignType.pos)
      (ComputableInDegree.ite_le hneg (ComputableInDegree.const SignType.neg)
        (ComputableInDegree.const SignType.zero) (d := 2) (e := 0) (by decide) (by decide))
      (by decide) (by decide)
  refine h.of_enc_eq fun out => ?_
  rcases out with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rfl
  · by_cases h₁ : a = 1 <;> by_cases h₀ : a = 0 <;>
      simp_all [verdict, eq_comm]
  · simp [verdict]

/-- Checking whether a replay bit matches the multiplicity tag takes quadratic time and constant
output size. -/
theorem allowedIndex_degree :
    ComputableInDegree (fun p : Option ℕ × Bool => allowedIndex p.1 p.2)
      (encProd eSym encBool) encBool 2 0 := by
  have htwo := (equalsConstant_degree eSym (some 2)).comp (ComputableInDegree.fst eSym encBool)
  have hone := (equalsConstant_degree eSym (some 1)).comp (ComputableInDegree.fst eSym encBool)
  have hb := ComputableInDegree.snd eSym encBool
  have hg := ComputableInDegree.of_finite
    (encIn := encProd encBool (encProd encBool encBool)) (encMid := encBool)
    (fun p : Bool × Bool × Bool => p.1 || (p.2.1 && !p.2.2))
  exact (hg.comp (htwo.prod (hone.prod hb))).mono (by decide) (by decide)

/-- A private replay tick is realized by a deterministic multitape machine in cubic time
and linear encoded output size for its explicit state, input and bit. -/
theorem indexedTick_degree (d : Desc) :
    ComputableInDegree (fun p : TickInput => indexedTick d p.input p.current p.bit)
      eTickInput (encSum encSign eState) 3 1 := by
  have hp : ComputableInDegree (fun p : TickInput => p.bit) eTickInput encBool 1 1 := by degree
  have hc : ComputableInDegree (fun p : TickInput => p.current.cfg.state) eTickInput eSym 1 1 :=
    by degree
  have ho : ComputableInDegree (fun p : TickInput => p.current.output) eTickInput
      (encList encUnary) 1 1 := by degree
  have hlive := (ComputableInDegree.isSome encUnary).comp hc
  have htag := (ComputableInDegree.snd eCfg eSym).comp (step_onInput_degree (arityTable d))
  have hallow := allowedIndex_degree.comp (htag.prod hp)
  have happly := ComputableInDegree.ite_le hp (apply_onInput_degree (replayTable d true))
    (apply_onInput_degree (replayTable d false)) (d := 3) (e := 1) (by decide) (by decide)
  have hbranch := (ComputableInDegree.inr encSign eState).comp happly
  have hhalt := (ComputableInDegree.inl encSign eState).comp (verdict_degree.comp ho)
  have habort := ComputableInDegree.const (encIn := eTickInput)
    (encMid := encSum encSign eState) (Sum.inl SignType.zero)
  have hrun := ComputableInDegree.ite_le hallow hbranch habort (d := 3) (e := 1)
    (by decide) (by decide)
  refine (ComputableInDegree.ite_le hlive hrun hhalt (by decide) (by decide)).of_enc_eq fun p => ?_
  by_cases hstate : p.current.cfg.state.isSome
  · cases hbit : p.bit <;> simp [indexedTick, hstate, hbit]
  · simp [indexedTick, hstate]

open Turing.SignedReplay

/-- Replay one bit for each step of the advertised clock. Deterministic steps and
the padded suffix after a halt both require zero bits. -/
@[expose] def indexedReplay (d : Desc) (x : List ℕ) (s : State) : List Bool → ℤ
  | [] => (indexedTick d x s false).elim (fun sign : SignType => (sign : ℤ)) (fun _ => 0)
  | b :: bs =>
    match indexedTick d x s b with
    | .inl sign => if (b :: bs).all (!·) then (sign : ℤ) else 0
    | .inr next => indexedReplay d x next bs

private theorem all_not_ofFn {t : ℕ} (bits : Fin t → Bool) :
    (List.ofFn bits).all (!·) = true ↔ bits = fun _ => false := by
  simp [List.all_eq_true, funext_iff]

/-- Any weighting of the terminal signs that sends zero to zero has the same indexed
witness sum as its reweighted signed transition system. -/
theorem sum_indexedReplay_map (d : Desc) (x : List ℕ) (s : State) (t : ℕ)
    (f : ℤ → ℤ) (g : SignType → SignType) (hf : ∀ a : SignType, f (a : ℤ) = (g a : ℤ))
    (hzero : f 0 = 0) :
    ∑ bits : Fin t → Bool, f (indexedReplay d x s (List.ofFn bits)) =
      count (fun z => match move d x z with | .halt sign => .halt (g sign) | m => m) t s := by
  induction t generalizing s with
  | zero =>
    cases hm : move d x s <;> simp [indexedReplay, indexedTick_eq, hm, count, hf, hzero]
  | succ t ih =>
    cases hm : move d x s with
    | halt sign =>
      have he (bits : Fin (t + 1) → Bool) :
          f (indexedReplay d x s (List.ofFn bits)) = padded bits (g sign) := by
        rw [List.ofFn_succ, indexedReplay, indexedTick_eq, hm]
        change f (if (bits 0 :: List.ofFn fun i : Fin t => bits i.succ).all (!·)
          then (sign : ℤ) else 0) = padded bits (g sign)
        rw [← List.ofFn_succ (f := bits), padded]
        by_cases hb : bits = fun _ => false
        · rw [ite_eq_left ((all_not_ofFn bits).mpr hb), ite_eq_left hb, hf]
        · rw [ite_eq_right (fun h => hb ((all_not_ofFn bits).mp h)), ite_eq_right hb, hzero]
      simp only [he, sum_padded, count, hm]
    | step _ | request _ _ =>
      rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
        List.ofFn_succ, indexedReplay, indexedTick_eq, hm, Fintype.sum_bool, count]
      simp [ih, hzero, add_comm]

/-- The indexed verifier recovers the signed count at its simulated clock.
Deterministic steps, early halts and duplicate private transitions retain their exact weights. -/
theorem sum_indexedReplay (d : Desc) (x : List ℕ) (s : State) (t : ℕ) :
    ∑ bits : Fin t → Bool, indexedReplay d x s (List.ofFn bits) = count (move d x) t s := by
  let move' (z : State) : Move State := match move d x z with | .halt a => .halt (id a) | m => m
  have he : move' = move d x := by
    funext z
    unfold move'
    cases move d x z <;> rfl
  have h := sum_indexedReplay_map d x s t id id (fun _ => rfl) rfl
  change (∑ bits : Fin t → Bool, indexedReplay d x s (List.ofFn bits)) = count move' t s at h
  simpa only [he] using h

end Turing.MultiTapeTM.Universal.Signed
