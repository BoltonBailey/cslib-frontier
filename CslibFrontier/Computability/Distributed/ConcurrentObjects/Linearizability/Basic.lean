/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.History
public import CslibFrontier.Foundations.Data.List.FilterPos
public import Cslib.Foundations.Relation.Basic

/-!
# Real-time precedence, sequential specifications, and linearizability

Operation positions, real-time precedence `<_H`, sequential specifications (`SeqSpec`),
Herlihy–Wing linearizability (`IsLinearizable`), and sequential consistency
(`IsSequentiallyConsistent`; [HerlihyWing1990], §§2.1–2.2, §3.3, pp. 467–472; amended L2 of
[SelaHerlihyPetrank2021], §4, Definition 4.1, p. 6). Re-exports the foundational history and
subhistory-projection layer from `Linearizability.History`.

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.History.nthProcPos`,
  `Cslib.Distributed.ConcurrentObjects.History.invPos`,
  `Cslib.Distributed.ConcurrentObjects.History.respPos`,
  `Cslib.Distributed.ConcurrentObjects.History.IsCompletedOp`,
  `Cslib.Distributed.ConcurrentObjects.History.prec`: operation event positions and the irreflexive
  real-time precedence partial order `<_H` ([HerlihyWing1990], §2.2, p. 468).
* `Cslib.Distributed.ConcurrentObjects.SeqSpec`,
  `Cslib.Distributed.ConcurrentObjects.SeqSpec.ofMachine`,
  `Cslib.Distributed.ConcurrentObjects.SeqSpec.IsTotalOp`,
  `Cslib.Distributed.ConcurrentObjects.History.IsLegal`: prefix-closed single-object sequential
  specifications, deterministic state-machine specifications, total operations, and legal sequential
  histories ([HerlihyWing1990], §2.1, p. 468).
* `Cslib.Distributed.ConcurrentObjects.IsLinearizable`,
  `Cslib.Distributed.ConcurrentObjects.IsSequentiallyConsistent`: Herlihy–Wing linearizability
  ([HerlihyWing1990], §2.2, p. 469; amended L2 of [SelaHerlihyPetrank2021], §4, Definition 4.1,
  p. 6) and sequential consistency (extending [HerlihyWing1990], §3.3, p. 472 to incomplete
  histories via `History.IsExtension` and `History.complete`).

## Main results

* `Cslib.Distributed.ConcurrentObjects.History.prec_irrefl`,
  `Cslib.Distributed.ConcurrentObjects.History.prec_trans`,
  `Cslib.Distributed.ConcurrentObjects.History.isIntervalOrder_prec_completed`: `<_H` is a strict
  partial order and forms a `Relation.IsIntervalOrder` on completed operations.
* `Cslib.Distributed.ConcurrentObjects.IsLinearizable.isSequentiallyConsistent`: every linearizable
  history is sequentially consistent (after [HerlihyWing1990], §3.3, p. 472).

## References

* [M. P. Herlihy, J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
* [G. Sela, M. Herlihy, E. Petrank, *Brief Announcement: Linearizability: A
  Typo*][SelaHerlihyPetrank2021]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

open Relation
open Cslib.ForMathlib.List (nthFilterPos nthFilterPos_isSome_iff nthFilterPos_strictMono)

namespace History

variable {P Obj : Type*} {Op Resp : Obj → Type*}

/-! ### Operation positions and real-time precedence `<_H` -/

/-- Position in `H` of the `n`-th event belonging to process `p` (`none` if `p` has at most `n`
events in `H`). -/
@[expose]
def nthProcPos [DecidableEq P] (p : P) (H : History P Op Resp) (n : ℕ) : Option ℕ :=
  nthFilterPos (fun e => decide (e.proc = p)) H n

/-- Position in `H` of the invocation event of operation `e = (proc, idx)`. -/
@[expose]
def invPos [DecidableEq P] (H : History P Op Resp) (e : OpId P) : Option ℕ :=
  nthProcPos e.proc H (2 * e.idx)

/-- Position in `H` of the matching response event of operation `e = (proc, idx)`. -/
@[expose]
def respPos [DecidableEq P] (H : History P Op Resp) (e : OpId P) : Option ℕ :=
  nthProcPos e.proc H (2 * e.idx + 1)

/-- `e` is a *completed operation* in `H` when its matching response is present in `H`
(`2 * e.idx + 1 < (H | e.proc).length`). -/
@[expose]
def IsCompletedOp [DecidableEq P] (H : History P Op Resp) (e : OpId P) : Prop :=
  (respPos H e).isSome = true

/-- **Real-time precedence `e₀ <_H e₁`** ([HerlihyWing1990], §2.2, p. 468): the response of `e₀`
strictly precedes the invocation of `e₁` in `H`. -/
@[expose]
def prec [DecidableEq P] (H : History P Op Resp) (e₀ e₁ : OpId P) : Prop :=
  ∃ r i, respPos H e₀ = some r ∧ invPos H e₁ = some i ∧ r < i

/-- `e` is completed in `H` iff `2 * e.idx + 1 < (H | e.proc).length`. -/
theorem isCompletedOp_iff_lt_length [DecidableEq P] (H : History P Op Resp) (e : OpId P) :
    IsCompletedOp H e ↔ 2 * e.idx + 1 < (procSubhistory H e.proc).length := by
  dsimp only [IsCompletedOp, respPos, nthProcPos, procSubhistory]
  exact nthFilterPos_isSome_iff _ H _

/-- Equivalent histories have the same set of completed operations. -/
theorem Equivalent.isCompletedOp_iff [DecidableEq P] {H₁ H₂ : History P Op Resp}
    (heq : Equivalent H₁ H₂) (e : OpId P) :
    IsCompletedOp H₁ e ↔ IsCompletedOp H₂ e := by
  rw [isCompletedOp_iff_lt_length, isCompletedOp_iff_lt_length, heq e.proc]

/-- Every operation with a response at index `r` has an earlier invocation at some index `i < r`. -/
theorem invPos_of_respPos [DecidableEq P] {H : History P Op Resp} {e : OpId P} {r : ℕ}
    (hr : respPos H e = some r) : ∃ i, invPos H e = some i ∧ i < r := by
  have hr_flt :
      nthFilterPos (fun ev => decide (ev.proc = e.proc)) H (2 * e.idx + 1) = some r :=
    hr
  have hlen : 2 * e.idx + 1 < (H.filter fun ev => decide (ev.proc = e.proc)).length :=
    (nthFilterPos_isSome_iff _ H _).mp (by rw [hr_flt]; rfl)
  obtain ⟨i, hi_flt⟩ := Option.isSome_iff_exists.mp
    ((nthFilterPos_isSome_iff (fun ev => decide (ev.proc = e.proc)) H (2 * e.idx)).mpr
      (by omega))
  exact ⟨i, hi_flt, nthFilterPos_strictMono (by omega) hi_flt hr_flt⟩

/-- Real-time precedence `<_H` is irreflexive ([HerlihyWing1990], §2.2, p. 468). -/
theorem prec_irrefl [DecidableEq P] (H : History P Op Resp) (e : OpId P) : ¬ prec H e e := by
  rintro ⟨r, i, hr, hi, hlt⟩
  have hir := nthFilterPos_strictMono (by omega : 2 * e.idx < 2 * e.idx + 1) hi hr
  omega

/-- Real-time precedence `<_H` is transitive ([HerlihyWing1990], §2.2, p. 468). -/
theorem prec_trans [DecidableEq P] {H : History P Op Resp} {e₀ e₁ e₂ : OpId P}
    (h₀₁ : prec H e₀ e₁) (h₁₂ : prec H e₁ e₂) : prec H e₀ e₂ := by
  obtain ⟨r₀, i₁, hr₀, hi₁, hlt₀⟩ := h₀₁
  obtain ⟨r₁, i₂, hr₁, hi₂, hlt₁⟩ := h₁₂
  have hir₁ : i₁ < r₁ :=
    nthFilterPos_strictMono (by omega : 2 * e₁.idx < 2 * e₁.idx + 1) hi₁ hr₁
  exact ⟨r₀, i₂, hr₀, hi₂, by omega⟩

/-- On the subtype of completed operations of `H`, real-time precedence `<_H` forms a
`Relation.IsIntervalOrder` (`Cslib.Foundations.Relation.Defs`). -/
theorem isIntervalOrder_prec_completed [DecidableEq P] (H : History P Op Resp) :
    IsIntervalOrder (fun a b : { e : OpId P // IsCompletedOp H e } => prec H a.val b.val) := by
  refine ⟨{ irrefl := fun a => prec_irrefl H a.val
            trans := fun _ _ _ => prec_trans }, ?_⟩
  rintro ⟨a₁, _⟩ ⟨b₁, _⟩ ⟨a₂, _⟩ ⟨b₂, _⟩ ⟨⟨r₁, i₁, hr₁, hi₁, h₁⟩, ⟨r₂, i₂, hr₂, hi₂, h₂⟩⟩
  by_cases hcmp : r₁ < i₂
  · exact Or.inl ⟨r₁, i₂, hr₁, hi₂, hcmp⟩
  · exact Or.inr ⟨r₂, i₁, hr₂, hi₁, by omega⟩

/-- Completed operations of the same process are ordered in `<_H` by their invocation index. -/
theorem prec_of_same_proc_lt [DecidableEq P] {H : History P Op Resp} {e₀ e₁ : OpId P}
    (hp : e₀.proc = e₁.proc) (hidx : e₀.idx < e₁.idx)
    (hc₀ : IsCompletedOp H e₀) (hc₁ : IsCompletedOp H e₁) : prec H e₀ e₁ := by
  obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp hc₀
  obtain ⟨r₁, hr₁⟩ := Option.isSome_iff_exists.mp hc₁
  obtain ⟨i₁, hi₁, _⟩ := invPos_of_respPos hr₁
  refine ⟨r₀, i₁, hr₀, hi₁, ?_⟩
  dsimp only [respPos, invPos, nthProcPos] at hr₀ hi₁
  rw [← hp] at hi₁
  exact nthFilterPos_strictMono (by omega : 2 * e₀.idx + 1 < 2 * e₁.idx) hr₀ hi₁

end History

/-! ### Sequential specification, legality, linearizability, and sequential consistency -/

/-- A *sequential specification* for object `x : Obj` ([HerlihyWing1990], §2.1, p. 468): a
nonempty, prefix-closed set of single-object sequential histories on `x`. -/
structure SeqSpec (P : Type*) {Obj : Type*} (Op Resp : Obj → Type*) (x : Obj) where
  /-- Set of allowed single-object sequential histories for `x`. -/
  allowed : Set (History P Op Resp)
  /-- The empty history is allowed. -/
  nil_mem : [] ∈ allowed
  /-- Every allowed history contains only events for object `x`. -/
  obj_eq : ∀ {H}, H ∈ allowed → ∀ e ∈ H, e.obj = x
  /-- Every allowed history is sequential. -/
  isSequential : ∀ {H}, H ∈ allowed → History.IsSequential H
  /-- Prefix-closure ([HerlihyWing1990], §2.1, p. 468). -/
  prefix_closed : ∀ {H₁ H₂}, H₁ <+: H₂ → H₂ ∈ allowed → H₁ ∈ allowed

namespace SeqSpec

variable {P Obj : Type*} {Op Resp : Obj → Type*}

/-- Evaluate a single-object sequential history on `x` against a deterministic state machine
`(s, step)`, permitting an optional trailing pending invocation so the resulting set is event-wise
prefix-closed. -/
@[expose]
def evalMachine {State : Type*} (x : Obj) (step : State → Op x → State × Resp x) :
    State → History P Op Resp → Prop
  | _, [] => True
  | _, [.inv _ y _] => y = x
  | s, .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest =>
    ∃ (hx₁ : y₁ = x) (hx₂ : y₂ = x),
      p₁ = p₂ ∧ (step s (hx₁ ▸ op)).2 = (hx₂ ▸ res) ∧
        evalMachine x step (step s (hx₁ ▸ op)).1 rest
  | _, _ => False

private theorem evalMachine_obj_eq {State : Type*} {x : Obj}
    {step : State → Op x → State × Resp x} {s : State} {H : History P Op Resp}
    (h : evalMachine x step s H) : ∀ e ∈ H, e.obj = x := by
  match H with
  | [] =>
    intro _ hm
    exact False.elim (List.not_mem_nil hm)
  | [.inv _ _ _] =>
    intro e hm
    rw [List.mem_singleton.mp hm]
    exact h
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim h
  | .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest =>
    obtain ⟨rfl, rfl, _, _, hrest⟩ := h
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · rcases List.mem_cons.mp hm' with rfl | hm''
      · rfl
      · exact evalMachine_obj_eq hrest e hm''

private theorem evalMachine_isSequential {State : Type*} {x : Obj}
    {step : State → Op x → State × Resp x} {s : State} {H : History P Op Resp}
    (h : evalMachine x step s H) : History.IsSequential H := by
  match H with
  | [] | [.inv _ _ _] => trivial
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim h
  | .inv _ _ _ :: .resp _ _ _ :: _ =>
    obtain ⟨rfl, rfl, hp, _, hrest⟩ := h
    exact ⟨hp, rfl, evalMachine_isSequential hrest⟩

private theorem evalMachine_prefix_closed {State : Type*} {x : Obj}
    {step : State → Op x → State × Resp x} {s : State} {H₁ H₂ : History P Op Resp}
    (hpre : H₁ <+: H₂) (h : evalMachine x step s H₂) : evalMachine x step s H₁ := by
  match H₁ with
  | [] => trivial
  | [e₁] =>
    obtain ⟨t, rfl⟩ := hpre
    cases e₁ with
    | resp _ _ _ => cases t <;> exact False.elim h
    | inv _ _ _ =>
      cases t with
      | nil => exact h
      | cons e₂ _ =>
        cases e₂ with
        | inv _ _ _ => exact False.elim h
        | resp _ _ _ => exact h.1
  | e₁ :: e₂ :: rest₁ =>
    obtain ⟨t, ht⟩ := hpre
    simp only [List.cons_append] at ht
    rcases H₂ with _ | ⟨a, _ | ⟨b, rest₂⟩⟩
    · nomatch ht
    · injection ht with _ htail
      nomatch htail
    · injection ht with ha htail
      injection htail with hb hrest
      subst ha hb
      cases e₁ with
      | resp _ _ _ => exact False.elim h
      | inv _ _ _ =>
        cases e₂ with
        | inv _ _ _ => exact False.elim h
        | resp _ _ _ =>
          obtain ⟨rfl, rfl, hp, hres, hrest₂⟩ := h
          exact ⟨rfl, rfl, hp, hres, evalMachine_prefix_closed ⟨t, hrest⟩ hrest₂⟩

/-- Construct a `SeqSpec` for object `x` from a deterministic sequential state machine
`(init, step)`. -/
def ofMachine {State : Type*} (x : Obj) (init : State)
    (step : State → Op x → State × Resp x) : SeqSpec P Op Resp x where
  allowed := { H | evalMachine x step init H }
  nil_mem := trivial
  obj_eq := evalMachine_obj_eq
  isSequential := evalMachine_isSequential
  prefix_closed := evalMachine_prefix_closed

@[simp]
theorem mem_ofMachine_allowed {State : Type*} (x : Obj) (init : State)
    (step : State → Op x → State × Resp x) (H : History P Op Resp) :
    H ∈ (ofMachine x init step).allowed ↔ evalMachine x step init H :=
  Iff.rfl

/-- An operation `op : Op x` is *total* for `spec` ([HerlihyWing1990], §2.1, p. 468 & §3.2,
Theorem 2, p. 471) if every complete legal history of `x` can be extended by `op` for any invoking
process `p` with some valid response `res`. -/
@[expose]
def IsTotalOp {x : Obj} (spec : SeqSpec P Op Resp x) (op : Op x) : Prop :=
  ∀ S : History P Op Resp, S ∈ spec.allowed → S.length % 2 = 0 →
    ∀ p : P, ∃ res : Resp x, S ++ [.inv p x op, .resp p x res] ∈ spec.allowed

private theorem evalMachine_append_pair {State : Type*} (x : Obj)
    (step : State → Op x → State × Resp x) (op : Op x) (p : P) :
    ∀ (st : State) (L : History P Op Resp), evalMachine x step st L → L.length % 2 = 0 →
      ∃ res : Resp x, evalMachine x step st (L ++ [.inv p x op, .resp p x res])
  | st, [], _, _ => ⟨(step st op).2, rfl, rfl, rfl, rfl, trivial⟩
  | _, [.inv _ _ _], _, hev => by
    simp only [List.length_singleton] at hev
    omega
  | _, [.resp _ _ _], hL, _
  | _, .inv _ _ _ :: .inv _ _ _ :: _, hL, _
  | _, .resp _ _ _ :: _ :: _, hL, _ => False.elim hL
  | st, .inv _ _ op₁ :: .resp _ _ _ :: rest, hL, hev => by
    obtain ⟨hx₁, hx₂, hp, hres₁, hrest⟩ := hL
    cases hx₁
    cases hx₂
    simp only [List.length_cons] at hev
    obtain ⟨res, hres⟩ := evalMachine_append_pair _ step op p (step st op₁).1 rest hrest (by omega)
    exact ⟨res, rfl, rfl, hp, hres₁, hres⟩

/-- Every operation of a deterministic total state machine `SeqSpec.ofMachine` is total. -/
theorem isTotalOp_ofMachine {State : Type*} (x : Obj) (init : State)
    (step : State → Op x → State × Resp x) (op : Op x) :
    (ofMachine (P := P) (Resp := Resp) x init step).IsTotalOp op :=
  fun S hS hev p => evalMachine_append_pair x step op p init S hS hev

end SeqSpec

/-- A sequential history `S` is *legal* with respect to `spec` if for every object `x`,
`History.objSubhistory S x` belongs to `(spec x).allowed` ([HerlihyWing1990], §2.1, p. 468). -/
@[expose]
def History.IsLegal {P Obj : Type*} {Op Resp : Obj → Type*} [DecidableEq Obj]
    (spec : ∀ x, SeqSpec P Op Resp x) (S : History P Op Resp) : Prop :=
  ∀ x, History.objSubhistory S x ∈ (spec x).allowed

/-- **Linearizability** ([HerlihyWing1990], §2.2, p. 469, with the amended L2 condition of
[SelaHerlihyPetrank2021], §4, Definition 4.1, p. 6): history `H` can be extended by appending zero
or more responses to a well-formed history `H'` such that:
* **L1:** `complete(H')` is equivalent to some legal sequential history `S`, and
* **L2:** real-time precedence `<_H` (`History.prec H`) on all operations completed in `H'`
  (`History.IsCompletedOp H'`, equivalently `<_{H'} ⊆ <_S` by `History.prec_append_resp_iff`) is
  preserved by `<_S`.

Unlike the literal printed L2 in [HerlihyWing1990] (which restricts `<_H` to operations already
completed in `H` and fails locality and nonblocking; see [SelaHerlihyPetrank2021], §§3.2–3.3,
pp. 5–6), `History.prec H e₀ e₁` sees invocations `e₁` pending in `H` and `IsLinearizable` enforces
precedence across all operations completed in the extension `H'`. -/
@[expose]
def IsLinearizable {P Obj : Type*} {Op Resp : Obj → Type*} [DecidableEq P] [DecidableEq Obj]
    (spec : ∀ x, SeqSpec P Op Resp x) (H : History P Op Resp) : Prop :=
  ∃ H' : History P Op Resp, History.IsExtension H H' ∧
    ∃ S : History P Op Resp, History.IsSequential S ∧ History.IsLegal spec S ∧
      History.Equivalent (History.complete H') S ∧
      ∀ e₀ e₁, History.IsCompletedOp H' e₀ → History.IsCompletedOp H' e₁ →
        History.prec H e₀ e₁ → History.prec S e₀ e₁

/-- **Sequential consistency** (extending [HerlihyWing1990], §3.3, p. 472 to incomplete histories
via `History.IsExtension` and `History.complete` in parallel with `IsLinearizable`, coinciding with
§3.3 on complete histories): history `H` can be extended by appending zero or more responses to a
well-formed history `H'` such that `complete(H')` is equivalent to some legal sequential history `S`
(preserving per-process program order without requiring cross-process real-time precedence
`<_H ⊆ <_S`). -/
@[expose]
def IsSequentiallyConsistent {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] [DecidableEq Obj]
    (spec : ∀ x, SeqSpec P Op Resp x) (H : History P Op Resp) : Prop :=
  ∃ H' : History P Op Resp, History.IsExtension H H' ∧
    ∃ S : History P Op Resp, History.IsSequential S ∧ History.IsLegal spec S ∧
      History.Equivalent (History.complete H') S

/-- Every linearizable history is sequentially consistent (after [HerlihyWing1990], §3.3,
p. 472). -/
theorem IsLinearizable.isSequentiallyConsistent {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] [DecidableEq Obj] {spec : ∀ x, SeqSpec P Op Resp x}
    {H : History P Op Resp} (h : IsLinearizable spec H) :
    IsSequentiallyConsistent spec H := by
  obtain ⟨H', hExt, S, hSeq, hLeg, hEq, _⟩ := h
  exact ⟨H', hExt, S, hSeq, hLeg, hEq⟩

end Cslib.Distributed.ConcurrentObjects
