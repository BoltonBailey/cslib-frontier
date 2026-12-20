/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Per-object operation lifting and projection positions

Internal infrastructure relating operations and event positions in a multi-object concurrent
history `M` to those in a single-object projection `History.objSubhistory M x` (`M | x`), used by
`Linearizability.Locality` to prove Herlihy–Wing Theorem 1 (Locality).

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.liftOp`,
  `Cslib.Distributed.ConcurrentObjects.localOpOf`: lifting a per-object operation identifier
  from `M | x` to its global `OpId P` in `M`, and mapping a global completed operation of `M` to
  its local `OpId P` in its target object's subhistory.

## Main results

* `Cslib.Distributed.ConcurrentObjects.isCompletedOp_liftOp`,
  `Cslib.Distributed.ConcurrentObjects.prec_objSubhistory_iff`,
  `Cslib.Distributed.ConcurrentObjects.prec_objSubhistory_of_prec_liftOp`: completion preservation
  and real-time precedence transfer across `liftOp`.
* `Cslib.Distributed.ConcurrentObjects.exists_complete_proc_calls`,
  `Cslib.Distributed.ConcurrentObjects.isCompletedOp_iff_lt_pCalls`,
  `Cslib.Distributed.ConcurrentObjects.liftOp_localOpOf`,
  `Cslib.Distributed.ConcurrentObjects.exists_liftOp_eq_of_isCompletedOp_objSubhistory`:
  per-process completed-call decomposition and correspondence between completed operations of `M`
  and completed operations of its per-object subhistories `M | x`.
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

open Cslib.ForMathlib.List (nthFilterPos nthFilterPos_append_left nthFilterPos_cons_of_false
  nthFilterPos_inj nthFilterPos_isSome_iff nthFilterPos_lt_length nthFilterPos_nil
  nthFilterPos_of_append_lt)

variable {P Obj : Type*} {Op Resp : Obj → Type*}

/-- Position in `L` of the `n`-th event whose object is `x`. -/
private def nthObjPos [DecidableEq Obj] (x : Obj) (L : History P Op Resp) (n : ℕ) : Option ℕ :=
  nthFilterPos (fun e => decide (e.obj = x)) L n

/-- Number of events on object `x` strictly preceding index `pos` in `M`. -/
private def objProjPos [DecidableEq Obj] (x : Obj) (M : History P Op Resp) (pos : ℕ) : ℕ :=
  (History.objSubhistory (M.take pos) x).length

private theorem objProjPos_cons_succ [DecidableEq Obj] (x : Obj) (e : Event P Op Resp)
    (rest : History P Op Resp) (pos : ℕ) :
    objProjPos x (e :: rest) (pos + 1) =
      if e.obj = x then objProjPos x rest pos + 1 else objProjPos x rest pos := by
  simp only [objProjPos, List.take_succ_cons, History.objSubhistory_cons]
  split_ifs <;> simp only [List.length_cons]

/-- Projected positions on object `x` preserve and reflect index order when `M[pos₁]` targets `x`.
-/
private theorem objProjPos_lt_iff [DecidableEq Obj] (x : Obj) {M : History P Op Resp}
    {pos₁ pos₂ : ℕ} (h₁ : pos₁ < M.length) (hobj : M[pos₁]?.map Event.obj = some x) :
    objProjPos x M pos₁ < objProjPos x M pos₂ ↔ pos₁ < pos₂ := by
  constructor
  · intro hlt
    by_contra hge
    have hpre : M.take pos₂ <+: M.take pos₁ := List.take_prefix_take_left (Nat.le_of_not_lt hge)
    have hlen : objProjPos x M pos₂ ≤ objProjPos x M pos₁ :=
      (hpre.filter (fun e : Event P Op Resp => decide (e.obj = x))).length_le
    exact Nat.not_lt_of_ge hlen hlt
  · intro hlt
    have hobj' : M[pos₁].obj = x := by
      simpa [List.getElem?_eq_getElem h₁] using hobj
    have hpre : M.take (pos₁ + 1) <+: M.take pos₂ := List.take_prefix_take_left hlt
    have hlen : objProjPos x M (pos₁ + 1) ≤ objProjPos x M pos₂ :=
      (hpre.filter (fun e : Event P Op Resp => decide (e.obj = x))).length_le
    have hstep : objProjPos x M (pos₁ + 1) = objProjPos x M pos₁ + 1 := by
      simp only [objProjPos, List.take_succ_eq_append_getElem h₁, History.objSubhistory_append,
        History.objSubhistory_cons, History.objSubhistory_nil, hobj', ↓reduceIte,
        List.length_append, List.length_singleton]
    have hlt' : objProjPos x M pos₁ < objProjPos x M (pos₁ + 1) := hstep ▸ Nat.lt_succ_self _
    exact Nat.lt_of_lt_of_le hlt' hlen

/-- `nthObjPos x L n` is `some` iff `n < (L | x).length`. -/
private theorem nthObjPos_isSome_iff [DecidableEq Obj] (x : Obj) (L : History P Op Resp) (n : ℕ) :
    (nthObjPos x L n).isSome = true ↔ n < (History.objSubhistory L x).length :=
  nthFilterPos_isSome_iff (fun e : Event P Op Resp => decide (e.obj = x)) L n

/-- Bounds and object projection at `nthObjPos x L n = some m`. -/
private theorem nthObjPos_lt_length [DecidableEq Obj] {x : Obj} {L : History P Op Resp}
    {n m : ℕ} (h : nthObjPos x L n = some m) : m < L.length ∧ L[m]?.map Event.obj = some x := by
  obtain ⟨hlt, _, hpr⟩ := nthFilterPos_lt_length h
  rw [List.getElem?_eq_getElem hlt] at hpr ⊢
  exact ⟨hlt, congrArg some (of_decide_eq_true (Option.some.inj hpr))⟩

/-- In a sequential history, the `(2 * k_x + 1)`-th event on object `x` sits at an odd index
`2 * k + 1` paired with the `(2 * k_x)`-th event on `x` at `2 * k`. -/
private theorem nthObjPos_pair_of_isSequential [DecidableEq Obj] {x : Obj}
    {L : History P Op Resp} (hseq : History.IsSequential L) {k_x m : ℕ}
    (h : nthObjPos x L (2 * k_x + 1) = some m) :
    ∃ k : ℕ, m = 2 * k + 1 ∧ nthObjPos x L (2 * k_x) = some (2 * k) := by
  dsimp only [nthObjPos] at h ⊢
  match L with
  | [] => simp only [nthFilterPos_nil, reduceCtorEq] at h
  | [.inv _ y _] =>
    simp only [nthFilterPos, Event.obj_inv, Option.map_none] at h
    split_ifs at h
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim hseq
  | .inv p₁ x₁ op :: .resp p₂ x₂ res :: rest =>
    obtain ⟨rfl, rfl, hrest⟩ := hseq
    by_cases hxx : x₁ = x
    · cases k_x with
      | zero =>
        simp only [Nat.zero_add, nthFilterPos, Event.obj_inv, Event.obj_resp,
          hxx, decide_true, ↓reduceIte, Option.map_some, Option.some.injEq] at h
        exact ⟨0, h.symm, by
          simp only [Nat.mul_zero, nthFilterPos, Event.obj_inv, hxx, decide_true, ↓reduceIte]⟩
      | succ k_x' =>
        have hstep₁ : 2 * (k_x' + 1) + 1 = (2 * k_x' + 1) + 1 + 1 := by omega
        have hstep₀ : 2 * (k_x' + 1) = 2 * k_x' + 1 + 1 := by omega
        rw [hstep₁] at h
        simp only [nthFilterPos, Event.obj_inv, Event.obj_resp, hxx, decide_true, ↓reduceIte,
          Option.map_eq_some_iff] at h
        obtain ⟨_, ⟨m', hm', rfl⟩, rfl⟩ := h
        obtain ⟨k', rfl, hk₀⟩ := nthObjPos_pair_of_isSequential hrest hm'
        refine ⟨k' + 1, by omega, ?_⟩
        rw [hstep₀]
        simp only [nthFilterPos, Event.obj_inv, Event.obj_resp, hxx, decide_true, ↓reduceIte,
          show nthFilterPos _ rest _ = _ from hk₀, Option.map_some]
        exact congrArg some (by omega)
    · have hf : decide (x₁ = x) = false := decide_eq_false hxx
      rw [nthFilterPos_cons_of_false (pred := fun e : Event P Op Resp => decide (e.obj = x))
          (a := .inv p₁ x₁ op) _ _ hf,
        nthFilterPos_cons_of_false (pred := fun e : Event P Op Resp => decide (e.obj = x))
          (a := .resp p₁ x₁ res) _ _ hf] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, ⟨m', hm', rfl⟩, rfl⟩ := h
      obtain ⟨k', rfl, hk₀⟩ := nthObjPos_pair_of_isSequential hrest hm'
      refine ⟨k' + 1, by omega, ?_⟩
      rw [nthFilterPos_cons_of_false (pred := fun e : Event P Op Resp => decide (e.obj = x))
          (a := .inv p₁ x₁ op) _ _ hf,
        nthFilterPos_cons_of_false (pred := fun e : Event P Op Resp => decide (e.obj = x))
          (a := .resp p₁ x₁ res) _ _ hf, show nthFilterPos _ rest _ = _ from hk₀,
        Option.map_some, Option.map_some]
      exact congrArg some (by omega)

/-- Object event positions in `complete L` agree with those in `L` for any sequential history `L`.
-/
private theorem nthObjPos_complete_eq [DecidableEq P] [DecidableEq Obj] {x : Obj}
    {L : History P Op Resp} (hseq : History.IsSequential L) {n m : ℕ}
    (h : nthObjPos x (History.complete L) n = some m) :
    nthObjPos x L n = some m := by
  obtain ⟨T, hT, -⟩ := History.exists_eq_complete_append hseq
  rw [hT]
  exact (nthFilterPos_append_left T
    ((nthObjPos_isSome_iff x _ n).mp (Option.isSome_iff_exists.mpr ⟨m, h⟩))).trans h

/-- Composing `nthObjPos` on `M | p` with `nthProcPos` on `M` locates the exact event on object `x`
and its projected position in `M | x`. -/
private theorem nthProcPos_objSubhistory_eq [DecidableEq P] [DecidableEq Obj]
    {p : P} {x : Obj} :
    ∀ {M : History P Op Resp} {n_x n pos : ℕ},
      nthObjPos x (History.procSubhistory M p) n_x = some n →
      History.nthProcPos p M n = some pos →
      M[pos]?.map Event.obj = some x ∧
        History.nthProcPos p (History.objSubhistory M x) n_x = some (objProjPos x M pos)
  | [], _, _, _, hobj, _ => by
    simp only [History.procSubhistory_nil, nthObjPos, nthFilterPos_nil, reduceCtorEq] at hobj
  | e :: rest, n_x, n, pos, hobj, hproc => by
    dsimp only [nthObjPos, History.nthProcPos] at hobj hproc ⊢
    by_cases hep : e.proc = p
    · simp only [History.procSubhistory_cons, hep, ↓reduceIte] at hobj
      by_cases hex : e.obj = x
      · cases n_x with
        | zero =>
          simp only [nthFilterPos, hex, decide_true, ↓reduceIte, Option.some.injEq] at hobj
          subst hobj
          simp only [nthFilterPos, hep, decide_true, ↓reduceIte, Option.some.injEq] at hproc
          subst hproc
          simp only [List.getElem?_cons_zero, Option.map_some, hex, History.objSubhistory_cons,
            ↓reduceIte, nthFilterPos, hep, decide_true, objProjPos, List.take_zero,
            History.objSubhistory_nil, List.length_nil, and_self]
        | succ n_x' =>
          simp only [nthFilterPos, hex, decide_true, ↓reduceIte,
            Option.map_eq_some_iff] at hobj
          obtain ⟨n', hn', rfl⟩ := hobj
          simp only [nthFilterPos, hep, decide_true, ↓reduceIte,
            Option.map_eq_some_iff] at hproc
          obtain ⟨pos', hpos', rfl⟩ := hproc
          obtain ⟨hm_obj, hm_pos⟩ := nthProcPos_objSubhistory_eq hn' hpos'
          simp only [List.getElem?_cons_succ, hm_obj, History.objSubhistory_cons, hex, ↓reduceIte,
            nthFilterPos, hep, decide_true, objProjPos_cons_succ,
            show nthFilterPos _ _ _ = _ from hm_pos, Option.map_some, and_self]
      · rw [nthFilterPos_cons_of_false (pred := fun a : Event P Op Resp => decide (a.obj = x))
          _ _ (decide_eq_false hex), Option.map_eq_some_iff] at hobj
        obtain ⟨n', hn', rfl⟩ := hobj
        simp only [nthFilterPos, hep, decide_true, ↓reduceIte, Option.map_eq_some_iff] at hproc
        obtain ⟨pos', hpos', rfl⟩ := hproc
        obtain ⟨hm_obj, hm_pos⟩ := nthProcPos_objSubhistory_eq hn' hpos'
        simp only [List.getElem?_cons_succ, hm_obj, History.objSubhistory_cons, hex, ↓reduceIte,
          objProjPos_cons_succ, show nthFilterPos _ _ _ = _ from hm_pos, and_self]
    · have hpF : decide (e.proc = p) = false := decide_eq_false hep
      simp only [History.procSubhistory_cons, hep, ↓reduceIte] at hobj
      rw [nthFilterPos_cons_of_false (pred := fun a : Event P Op Resp => decide (a.proc = p))
        _ _ hpF, Option.map_eq_some_iff] at hproc
      obtain ⟨pos', hpos', rfl⟩ := hproc
      obtain ⟨hm_obj, hm_pos⟩ := nthProcPos_objSubhistory_eq hobj hpos'
      by_cases hex : e.obj = x
      · simp only [List.getElem?_cons_succ, hm_obj, History.objSubhistory_cons, hex, ↓reduceIte,
          nthFilterPos_cons_of_false (pred := fun a : Event P Op Resp => decide (a.proc = p))
            _ _ hpF,
          objProjPos_cons_succ, show nthFilterPos _ _ _ = _ from hm_pos, Option.map_some,
          and_self]
      · simp only [List.getElem?_cons_succ, hm_obj, History.objSubhistory_cons, hex, ↓reduceIte,
          objProjPos_cons_succ, show nthFilterPos _ _ _ = _ from hm_pos, and_self]

/-- Lift a local operation identifier `e_x` of `M | x` to its global `OpId P` in `M`, computed from
`complete (M | e_x.proc)` so equivalent completions induce the identical lift. -/
def liftOp [DecidableEq P] [DecidableEq Obj] (M : History P Op Resp) (x : Obj)
    (e_x : OpId P) : OpId P :=
  match nthObjPos x (History.complete (History.procSubhistory M e_x.proc)) (2 * e_x.idx) with
  | some n => ⟨e_x.proc, n / 2⟩
  | none => e_x

/-- Equivalent complete histories induce identical `liftOp` maps. -/
private theorem liftOp_eq_of_equivalent_complete [DecidableEq P] [DecidableEq Obj]
    {M₁ M₂ : History P Op Resp} (heq : History.Equivalent (History.complete M₁) M₂)
    (hseq₂ : History.IsSequential M₂) (hwf₁ : History.WellFormed M₁) (x : Obj) (e_x : OpId P) :
    liftOp M₁ x e_x = liftOp M₂ x e_x := by
  have hev₂ := History.even_length_of_equivalent_complete hwf₁ hseq₂ heq
  have hcomp_M₂ : History.complete (History.procSubhistory M₂ e_x.proc) =
      History.procSubhistory M₂ e_x.proc := by
    rw [← History.procSubhistory_complete,
      History.complete_eq_self_of_isSequential_even hseq₂ hev₂]
  have hp := heq e_x.proc
  rw [History.procSubhistory_complete] at hp
  dsimp only [liftOp]
  rw [hcomp_M₂, hp]

/-- Specification of `liftOp M x e_x` for a completed operation `e_x` of `M | x`: the lifted
operation is completed in `M`, has the same process, and its invocation and response positions
project via `objProjPos` to those of `e_x` in `M | x`. -/
private theorem liftOp_spec [DecidableEq P] [DecidableEq Obj] {M : History P Op Resp}
    (hwf : History.WellFormed M) {x : Obj} {e_x : OpId P}
    (hc : History.IsCompletedOp (History.objSubhistory M x) e_x) :
    History.IsCompletedOp M (liftOp M x e_x) ∧
      (liftOp M x e_x).proc = e_x.proc ∧
      (∃ i, History.invPos M (liftOp M x e_x) = some i ∧ M[i]?.map Event.obj = some x ∧
        History.invPos (History.objSubhistory M x) e_x = some (objProjPos x M i)) ∧
      (∃ r, History.respPos M (liftOp M x e_x) = some r ∧ M[r]?.map Event.obj = some x ∧
        History.respPos (History.objSubhistory M x) e_x = some (objProjPos x M r)) := by
  have hlen_x : 2 * e_x.idx + 1 <
      (History.objSubhistory (History.procSubhistory M e_x.proc) x).length := by
    rw [← History.procSubhistory_objSubhistory_comm]
    exact (History.isCompletedOp_iff_lt_length _ _).mp hc
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ((nthObjPos_isSome_iff x _ _).mpr hlen_x)
  obtain ⟨k, rfl, hk₀⟩ := nthObjPos_pair_of_isSequential (hwf e_x.proc) hm
  have hk₀_comp :
      nthObjPos x (History.complete (History.procSubhistory M e_x.proc)) (2 * e_x.idx) =
        some (2 * k) := by
    obtain ⟨T, hT, hT₁⟩ := History.exists_eq_complete_append (hwf e_x.proc)
    have hlt := (nthObjPos_lt_length hm).1
    rw [hT] at hk₀ hlt
    rw [List.length_append] at hlt
    exact nthFilterPos_of_append_lt hk₀ (by omega)
  have hlift : liftOp M x e_x = ⟨e_x.proc, k⟩ := by
    dsimp only [liftOp]
    rw [hk₀_comp]
    ext
    · rfl
    · dsimp only
      omega
  rw [hlift]
  obtain ⟨hm_lt, _⟩ := nthObjPos_lt_length hm
  have hc_M : History.IsCompletedOp M ⟨e_x.proc, k⟩ :=
    (History.isCompletedOp_iff_lt_length M ⟨e_x.proc, k⟩).mpr hm_lt
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc_M
  obtain ⟨i, hi, _⟩ := History.invPos_of_respPos hr
  obtain ⟨hi_obj, hi_proj⟩ := nthProcPos_objSubhistory_eq hk₀ hi
  obtain ⟨hr_obj, hr_proj⟩ := nthProcPos_objSubhistory_eq hm hr
  exact ⟨hc_M, rfl, ⟨i, hi, hi_obj, hi_proj⟩, ⟨r, hr, hr_obj, hr_proj⟩⟩

/-- Lifting a completed operation of `M | x` yields a completed operation of `M`. -/
theorem isCompletedOp_liftOp [DecidableEq P] [DecidableEq Obj] {M : History P Op Resp}
    (hwf : History.WellFormed M) {x : Obj} {e_x : OpId P}
    (hc : History.IsCompletedOp (History.objSubhistory M x) e_x) :
    History.IsCompletedOp M (liftOp M x e_x) :=
  (liftOp_spec hwf hc).1

/-- `liftOp M x` is injective on completed operations of `M | x`. -/
private theorem liftOp_inj_of_isCompletedOp [DecidableEq P] [DecidableEq Obj]
    {M : History P Op Resp} (hwf : History.WellFormed M) {x : Obj} {u₁ u₂ : OpId P}
    (hc₁ : History.IsCompletedOp (History.objSubhistory M x) u₁)
    (hc₂ : History.IsCompletedOp (History.objSubhistory M x) u₂)
    (heq : liftOp M x u₁ = liftOp M x u₂) : u₁ = u₂ := by
  obtain ⟨_, hp₁, ⟨i₁, hi₁, _, hproj₁⟩, _⟩ := liftOp_spec hwf hc₁
  obtain ⟨_, hp₂, ⟨i₂, hi₂, _, hproj₂⟩, _⟩ := liftOp_spec hwf hc₂
  have hp_eq : u₁.proc = u₂.proc := hp₁.symm.trans ((congrArg OpId.proc heq).trans hp₂)
  rw [heq, hi₂] at hi₁
  injection hi₁ with hi_eq
  subst hi_eq
  dsimp only [History.invPos, History.nthProcPos] at hproj₁ hproj₂
  rw [hp_eq] at hproj₁
  have h2eq := nthFilterPos_inj hproj₁ hproj₂
  ext
  · exact hp_eq
  · omega

/-- Real-time precedence in `M | x` agrees with real-time precedence of the lifted operations in
`M`. -/
theorem prec_objSubhistory_iff [DecidableEq P] [DecidableEq Obj] {M : History P Op Resp}
    (hwf : History.WellFormed M) {x : Obj} {e₀ e₁ : OpId P}
    (hc₀ : History.IsCompletedOp (History.objSubhistory M x) e₀)
    (hc₁ : History.IsCompletedOp (History.objSubhistory M x) e₁) :
    History.prec (History.objSubhistory M x) e₀ e₁ ↔
      History.prec M (liftOp M x e₀) (liftOp M x e₁) := by
  obtain ⟨_, _, _, ⟨r, hr, hr_obj, hr_proj⟩⟩ := liftOp_spec hwf hc₀
  obtain ⟨_, _, ⟨i, hi, _, hi_proj⟩, _⟩ := liftOp_spec hwf hc₁
  obtain ⟨hr_lt, _⟩ := History.nthProcPos_lt_length hr
  have hlt_iff := objProjPos_lt_iff x (pos₂ := i) hr_lt hr_obj
  constructor
  · rintro ⟨rx, ix, hrx, hix, hlt⟩
    rw [hr_proj] at hrx
    rw [hi_proj] at hix
    injection hrx with hrx'
    injection hix with hix'
    subst hrx' hix'
    exact ⟨r, i, hr, hi, hlt_iff.mp hlt⟩
  · rintro ⟨r', i', hr', hi', hlt⟩
    rw [hr] at hr'
    rw [hi] at hi'
    injection hr' with hr''
    injection hi' with hi''
    subst hr'' hi''
    exact ⟨objProjPos x M r, objProjPos x M i, hr_proj, hi_proj, hlt_iff.mpr hlt⟩

/-- Transfer real-time precedence in an equivalent sequential history `S` on lifted operations back
to the per-object subhistory `S | x`. -/
theorem prec_objSubhistory_of_prec_liftOp [DecidableEq P] [DecidableEq Obj]
    {M S : History P Op Resp} (hwf : History.WellFormed M) (hseqS : History.IsSequential S)
    (heqS : History.Equivalent (History.complete M) S) {x : Obj} {e₀ e₁ : OpId P}
    (hc₀ : History.IsCompletedOp (History.objSubhistory M x) e₀)
    (hc₁ : History.IsCompletedOp (History.objSubhistory M x) e₁)
    (hS : History.prec S (liftOp M x e₀) (liftOp M x e₁)) :
    History.prec (History.objSubhistory S x) e₀ e₁ := by
  rw [liftOp_eq_of_equivalent_complete heqS hseqS hwf x e₀,
    liftOp_eq_of_equivalent_complete heqS hseqS hwf x e₁] at hS
  have h_eq_x : History.Equivalent
      (History.complete (History.objSubhistory M x)) (History.objSubhistory S x) := by
    rw [History.complete_objSubhistory hwf x]
    exact heqS.objSubhistory x
  have hwfS : History.WellFormed S := by
    obtain ⟨cs, rfl⟩ := History.exists_calls_of_isSequential_even hseqS
      (History.even_length_of_equivalent_complete hwf hseqS heqS)
    exact History.wellFormed_flatMap_toEvents cs
  exact (prec_objSubhistory_iff hwfS
    ((History.isCompletedOp_iff_of_equivalent_complete (hwf.objSubhistory x) h_eq_x e₀).mp hc₀)
    ((History.isCompletedOp_iff_of_equivalent_complete (hwf.objSubhistory x) h_eq_x e₁).mp
      hc₁)).mpr hS

/-- Number of calls in `calls` targeting object `x`. -/
private def countObjCalls [DecidableEq Obj] (x : Obj) (calls : List (OpCall P Op Resp)) : ℕ :=
  (calls.filter fun c => decide (c.obj = x)).length

/-- Object-filtered positions of the invocation and response of `calls[k]` in
`calls.flatMap OpCall.toEvents`. -/
private theorem nthObjPos_flatMap_toEvents [DecidableEq Obj] (calls : List (OpCall P Op Resp))
    (k : ℕ) (hk : k < calls.length) :
    nthObjPos calls[k].obj (calls.flatMap OpCall.toEvents)
        (2 * countObjCalls calls[k].obj (calls.take k)) = some (2 * k) ∧
      nthObjPos calls[k].obj (calls.flatMap OpCall.toEvents)
        (2 * countObjCalls calls[k].obj (calls.take k) + 1) = some (2 * k + 1) :=
  nthFilterPos_flatMap_toEvents
    (fun c => decide (c.obj = calls[k].obj))
    (fun e => decide (e.obj = calls[k].obj))
    (fun _ => rfl) (fun _ => rfl) calls k hk (decide_eq_true rfl)

/-- The even index `2 * k` of a sequential process subhistory whose completion is
`cs.flatMap OpCall.toEvents` holds the invocation of `cs[k]`. -/
private theorem procSubhistory_getElem?_even_of_complete [DecidableEq P]
    {M : History P Op Resp} {p : P}
    (hseq : History.IsSequential (M.procSubhistory p)) {cs : List (OpCall P Op Resp)}
    (hcomp : History.complete (M.procSubhistory p) = cs.flatMap OpCall.toEvents) {k : ℕ}
    (hk : k < cs.length) :
    (M.procSubhistory p)[2 * k]? = some (.inv cs[k].proc cs[k].obj cs[k].op) := by
  obtain ⟨T, hT, -⟩ := History.exists_eq_complete_append hseq
  rw [hT, hcomp,
    List.getElem?_append_left (History.length_flatMap_toEvents cs ▸ Nat.mul_lt_mul_of_pos_left hk
      Nat.zero_lt_two),
    flatMap_toEvents_getElem?_even cs k hk]

/-- Every process subhistory of a well-formed history `M` completes to the expansion of a list of
calls all invoked by that process. -/
theorem exists_complete_proc_calls [DecidableEq P] {M : History P Op Resp}
    (hwf : History.WellFormed M) (p : P) :
    ∃ cs : List (OpCall P Op Resp),
      History.complete (History.procSubhistory M p) = cs.flatMap OpCall.toEvents ∧
      ∀ c ∈ cs, c.proc = p := by
  obtain ⟨hseq_cp, hev_cp⟩ := History.complete_isSequential (hwf p)
  obtain ⟨cs, hcs⟩ := History.exists_calls_of_isSequential_even hseq_cp hev_cp
  refine ⟨cs, hcs, fun c hc => ?_⟩
  have hinv_mem : Event.inv c.proc c.obj c.op ∈ cs.flatMap OpCall.toEvents :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩
  rw [← hcs] at hinv_mem
  exact of_decide_eq_true (List.mem_filter.mp (History.mem_of_mem_complete hinv_mem)).2

/-- Given per-process completed calls `pCalls` for a well-formed history `M`, an operation `e` is
completed in `M` iff `e.idx < (pCalls e.proc).length`. -/
theorem isCompletedOp_iff_lt_pCalls [DecidableEq P] {M : History P Op Resp}
    (hwf : History.WellFormed M) {pCalls : P → List (OpCall P Op Resp)}
    (hpCalls_eq : ∀ p, History.complete (History.procSubhistory M p) =
      (pCalls p).flatMap OpCall.toEvents) (e : OpId P) :
    History.IsCompletedOp M e ↔ e.idx < (pCalls e.proc).length := by
  rw [← History.isCompletedOp_complete_iff hwf, History.isCompletedOp_iff_lt_length,
    History.procSubhistory_complete, hpCalls_eq e.proc, History.length_flatMap_toEvents]
  omega

/-- Local operation identifier of a completed operation `a` within its target object's subhistory,
given per-process completed calls `pCalls`. -/
def localOpOf [DecidableEq P] [DecidableEq Obj] {M : History P Op Resp}
    (hwf : History.WellFormed M) {pCalls : P → List (OpCall P Op Resp)}
    (hpCalls_eq : ∀ p, History.complete (History.procSubhistory M p) =
      (pCalls p).flatMap OpCall.toEvents)
    (a : { e : OpId P // History.IsCompletedOp M e }) : OpId P :=
  let hk : a.val.idx < (pCalls a.val.proc).length :=
    (isCompletedOp_iff_lt_pCalls hwf hpCalls_eq a.val).mp a.property
  ⟨a.val.proc, countObjCalls ((pCalls a.val.proc)[a.val.idx]'hk).obj
    ((pCalls a.val.proc).take a.val.idx)⟩

/-- Lifting `localOpOf` recovers the global completed operation and witnesses completion in its
object subhistory. -/
theorem liftOp_localOpOf [DecidableEq P] [DecidableEq Obj] {M : History P Op Resp}
    (hwf : History.WellFormed M) {pCalls : P → List (OpCall P Op Resp)}
    (hpCalls_eq : ∀ p, History.complete (History.procSubhistory M p) =
      (pCalls p).flatMap OpCall.toEvents)
    (a : { e : OpId P // History.IsCompletedOp M e }) :
    let hk := (isCompletedOp_iff_lt_pCalls hwf hpCalls_eq a.val).mp a.property
    let obj := ((pCalls a.val.proc)[a.val.idx]'hk).obj
    liftOp M obj (localOpOf hwf hpCalls_eq a) = a.val ∧
      History.IsCompletedOp (History.objSubhistory M obj) (localOpOf hwf hpCalls_eq a) := by
  have hk := (isCompletedOp_iff_lt_pCalls hwf hpCalls_eq a.val).mp a.property
  obtain ⟨hno_even, hno_odd⟩ := nthObjPos_flatMap_toEvents (pCalls a.val.proc) a.val.idx hk
  rw [← hpCalls_eq a.val.proc] at hno_even hno_odd
  refine ⟨?_, ?_⟩
  · dsimp only [liftOp, localOpOf]
    rw [hno_even]
    ext
    · rfl
    · dsimp only
      omega
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp a.property
    obtain ⟨_, hr_proj⟩ :=
      nthProcPos_objSubhistory_eq (nthObjPos_complete_eq (hwf a.val.proc) hno_odd) hr
    dsimp only [History.IsCompletedOp, History.respPos, localOpOf]
    rw [hr_proj]
    rfl

/-- Every completed operation `e` of `M | x` is `localOpOf` of its lifted global operation in `M`.
-/
theorem exists_liftOp_eq_of_isCompletedOp_objSubhistory [DecidableEq P] [DecidableEq Obj]
    {M : History P Op Resp} (hwf : History.WellFormed M) {pCalls : P → List (OpCall P Op Resp)}
    (hpCalls_eq : ∀ p, History.complete (History.procSubhistory M p) =
      (pCalls p).flatMap OpCall.toEvents)
    {x : Obj} {e : OpId P} (hc : History.IsCompletedOp (History.objSubhistory M x) e) :
    ∃ a : { e : OpId P // History.IsCompletedOp M e },
      a.val = liftOp M x e ∧
      ((pCalls a.val.proc)[a.val.idx]'((isCompletedOp_iff_lt_pCalls hwf hpCalls_eq a.val).mp
        a.property)).obj = x ∧
      localOpOf hwf hpCalls_eq a = e := by
  obtain ⟨hc_M, _, ⟨i, hi, hi_obj, _⟩, _⟩ := liftOp_spec hwf hc
  let a : { e : OpId P // History.IsCompletedOp M e } := ⟨liftOp M x e, hc_M⟩
  have hax : ((pCalls a.val.proc)[a.val.idx]'((isCompletedOp_iff_lt_pCalls hwf hpCalls_eq a.val).mp
      a.property)).obj = x := by
    rw [History.nthProcPos_getElem? hi, procSubhistory_getElem?_even_of_complete
      (hwf a.val.proc) (hpCalls_eq a.val.proc)
      ((isCompletedOp_iff_lt_pCalls hwf hpCalls_eq a.val).mp a.property),
      Option.map_some, Event.obj_inv, Option.some.injEq] at hi_obj
    exact hi_obj
  obtain ⟨hlift, hc_loc⟩ := liftOp_localOpOf hwf hpCalls_eq a
  rw [hax] at hlift hc_loc
  exact ⟨a, rfl, hax, liftOp_inj_of_isCompletedOp hwf hc_loc hc hlift⟩

end Cslib.Distributed.ConcurrentObjects
