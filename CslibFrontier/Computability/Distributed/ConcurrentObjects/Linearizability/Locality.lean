/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.ObjLift
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Relation.TopologicalOrder
import Mathlib.Data.Set.Finite.Basic

/-!
# Interval-order cycle collapse and Herlihy–Wing Theorem 1 (Locality)

Algebraic interval-order acyclicity (`acyclic_sup_of_isIntervalOrder`), finite topological
reconstruction, and **Herlihy–Wing Theorem 1** (`isLinearizable_iff_forall_obj`, compositionality /
locality of linearizability across typed concurrent objects; [HerlihyWing1990], §3.1, Theorem 1,
pp. 470–471; [SelaHerlihyPetrank2021], §5.2, Theorem 5.1, pp. 7–9).

## Main results

* `Cslib.Distributed.ConcurrentObjects.History.prec_append_resp_iff`: appending response events does
  not alter real-time precedence `<_H` on operations completed in `H ++ R`.
* `Cslib.Distributed.ConcurrentObjects.acyclic_sup_of_isIntervalOrder`: algebraic interval-order
  cycle-collapse theorem showing the union of per-object strict orders with a compatible interval
  order is `Relation.Acyclic`.
* `Cslib.Distributed.ConcurrentObjects.History.finite_isCompletedOp`,
  `Cslib.Distributed.ConcurrentObjects.History.exists_sequential_of_acyclic`: finiteness of
  completed operations and topological reconstruction of a sequential history from any acyclic
  extension of program order.
* `Cslib.Distributed.ConcurrentObjects.IsLinearizable.objSubhistory`,
  `Cslib.Distributed.ConcurrentObjects.isLinearizable_iff_forall_obj`: **Herlihy–Wing Theorem 1
  (Locality)** — a well-formed history `H` is linearizable if and only if for every object `x`, its
  object subhistory `History.objSubhistory H x` is linearizable.

## References

* [M. P. Herlihy, J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
* [G. Sela, M. Herlihy, E. Petrank, *Brief Announcement: Linearizability: A
  Typo*][SelaHerlihyPetrank2021]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

open Relation
open Cslib.ForMathlib.List (filter_getElem_count_take map_eq_of_strictMono_surj)
open Cslib.ForMathlib.Relation.Acyclic (exists_topological_list)

/-- Appending response events does not alter `<_H` on operations completed in `H ++ R`. -/
theorem History.prec_append_resp_iff {P Obj : Type*} {Op Resp : Obj → Type*} [DecidableEq P]
    {H R : History P Op Resp} (hwf : History.WellFormed H) (hresp : History.IsRespList R)
    (hwf_ext : History.WellFormed (H ++ R)) {e₀ e₁ : OpId P}
    (hc₁ : History.IsCompletedOp (H ++ R) e₁) :
    History.prec (H ++ R) e₀ e₁ ↔ History.prec H e₀ e₁ := by
  have hinv_in_H : 2 * e₁.idx < (History.procSubhistory H e₁.proc).length := by
    have hlen : 2 * e₁.idx + 1 < (History.procSubhistory (H ++ R) e₁.proc).length :=
      (History.isCompletedOp_iff_lt_length _ _).mp hc₁
    rw [History.procSubhistory_append, List.length_append] at hlen
    have hseq_ext := hwf_ext e₁.proc
    rw [History.procSubhistory_append] at hseq_ext
    rcases History.isRespList_le_one_of_isSequential (R := History.procSubhistory R e₁.proc)
      (hwf e₁.proc) (hresp.filter _) hseq_ext with hnil | ⟨_, _, _, _, _, _, hR⟩
    · rw [hnil, List.length_nil] at hlen
      omega
    · rw [hR, List.length_singleton] at hlen
      omega
  have hinv_eq : History.invPos (H ++ R) e₁ = History.invPos H e₁ :=
    History.nthProcPos_append_left R hinv_in_H
  constructor
  · rintro ⟨r, i, hr, hi, hri⟩
    rw [hinv_eq] at hi
    obtain ⟨hi_lt, _⟩ := History.nthProcPos_lt_length hi
    exact ⟨r, i, History.nthProcPos_of_append_lt hr (by omega), hi, hri⟩
  · rintro ⟨r, i, hr, hi, hri⟩
    have hr_in : 2 * e₀.idx + 1 < (History.procSubhistory H e₀.proc).length :=
      (History.nthProcPos_isSome_iff e₀.proc H (2 * e₀.idx + 1)).mp
        (Option.isSome_iff_exists.mpr ⟨r, hr⟩)
    refine ⟨r, i, ?_, ?_, hri⟩
    · rw [History.respPos, History.nthProcPos_append_left R hr_in]
      exact hr
    · rw [hinv_eq]
      exact hi

/-! ### Interval-order acyclicity -/

/-- **Algebraic interval-order cycle collapse** (core of [HerlihyWing1990], §3.1, Theorem 1,
p. 471): if `rt` is a `Relation.IsIntervalOrder` on `α`, `loc` only relates elements of the same
object (`obj a = obj b`), `loc` is a strict order (irreflexive and transitive), and `rt` restricted
to same-object pairs is contained in `loc`, then `loc ⊔ rt` is `Relation.Acyclic`. -/
theorem acyclic_sup_of_isIntervalOrder {α Obj : Type*} (obj : α → Obj)
    (loc rt : α → α → Prop)
    (hrt : IsIntervalOrder rt)
    (hloc_irrefl : ∀ a, ¬ loc a a)
    (hloc_trans : ∀ {a b c}, loc a b → loc b c → loc a c)
    (hloc_obj : ∀ {a b}, loc a b → obj a = obj b)
    (hrt_sub_loc : ∀ {a b}, obj a = obj b → rt a b → loc a b) :
    Acyclic (loc ⊔ rt) := by
  have hmid : ∀ {a b c d}, rt a b → loc b c → rt c d → rt a d := by
    intro a b c d hab hbc hcd
    rcases hrt.2 a b c d ⟨hab, hcd⟩ with had | hcb
    · exact had
    · exact False.elim (hloc_irrefl b (hloc_trans hbc (hrt_sub_loc (hloc_obj hbc).symm hcb)))
  have hrefl_trans : ∀ {a b c}, ReflGen loc a b → ReflGen loc b c → ReflGen loc a c := by
    intro a b c h₁ h₂
    cases h₁ with
    | refl => exact h₂
    | single h₁ =>
      cases h₂ with
      | refl => exact ReflGen.single h₁
      | single h₂ => exact ReflGen.single (hloc_trans h₁ h₂)
  have hcollapse : ∀ {x y}, TransGen (loc ⊔ rt) x y →
      loc x y ∨ ∃ u v, ReflGen loc x u ∧ rt u v ∧ ReflGen loc v y := by
    intro x y hxy
    induction hxy with
    | single hstep =>
      rcases hstep with hl | hr
      · exact Or.inl hl
      · exact Or.inr ⟨x, _, ReflGen.refl, hr, ReflGen.refl⟩
    | tail _ hstep ih =>
      rcases ih with hl | ⟨u, v, hxu, huv, hvy⟩
      · rcases hstep with hl₂ | hr₂
        · exact Or.inl (hloc_trans hl hl₂)
        · exact Or.inr ⟨_, _, ReflGen.single hl, hr₂, ReflGen.refl⟩
      · rcases hstep with hl₂ | hr₂
        · exact Or.inr ⟨u, v, hxu, huv, hrefl_trans hvy (ReflGen.single hl₂)⟩
        · cases hvy with
          | refl => exact Or.inr ⟨u, _, hxu, hrt.1.trans _ _ _ huv hr₂, ReflGen.refl⟩
          | single hv => exact Or.inr ⟨u, _, hxu, hmid huv hv hr₂, ReflGen.refl⟩
  refine ⟨fun x hxx => ?_⟩
  rcases hcollapse hxx with hl | ⟨u, v, hxu, huv, hvx⟩
  · exact hloc_irrefl x hl
  · cases hrefl_trans hvx hxu with
    | refl => exact hrt.1.irrefl u huv
    | single hvu => exact hloc_irrefl v (hloc_trans hvu (hrt_sub_loc (hloc_obj hvu).symm huv))

/-! ### Herlihy–Wing Theorem 1 (Locality) -/

/-- Restricting a linearizable history `H` to any single object `x` preserves linearizability
("only if" direction of [HerlihyWing1990], §3.1, Theorem 1, p. 470; [SelaHerlihyPetrank2021], §5.2,
Theorem 5.1, p. 7). -/
theorem IsLinearizable.objSubhistory {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] [DecidableEq Obj] {spec : ∀ x, SeqSpec P Op Resp x}
    {H : History P Op Resp} (hlin : IsLinearizable spec H) (x : Obj) :
    IsLinearizable spec (History.objSubhistory H x) := by
  obtain ⟨H', ⟨R, hresp, rfl, hwf'⟩, S, hseqS, hlegS, heqS, hprecS⟩ := hlin
  have hwfH : History.WellFormed H := hwf'.of_append_left
  let R_x := History.objSubhistory R x
  have hresp_x : History.IsRespList R_x := hresp.filter _
  have hwf'_x : History.WellFormed (History.objSubhistory H x ++ R_x) := by
    rw [← History.objSubhistory_append]
    exact hwf'.objSubhistory x
  refine ⟨History.objSubhistory H x ++ R_x, ⟨R_x, hresp_x, rfl, hwf'_x⟩,
    History.objSubhistory S x, History.isSequential_objSubhistory hseqS x, ?_, ?_, ?_⟩
  · intro y
    by_cases hxy : x = y
    · subst hxy
      rw [History.objSubhistory_idem]
      exact hlegS x
    · rw [History.objSubhistory_of_ne S hxy]
      exact (spec y).nil_mem
  · rw [← History.objSubhistory_append, History.complete_objSubhistory hwf' x]
    exact heqS.objSubhistory x
  · intro e₀ e₁ hc₀ hc₁ hprec_x
    rw [← History.objSubhistory_append] at hc₀ hc₁
    have h₁ : History.prec (History.objSubhistory (H ++ R) x) e₀ e₁ := by
      rw [History.objSubhistory_append] at hc₁ ⊢
      exact (History.prec_append_resp_iff (hwfH.objSubhistory x) hresp_x hwf'_x hc₁).mpr hprec_x
    have h₂ : History.prec (H ++ R) (liftOp (H ++ R) x e₀) (liftOp (H ++ R) x e₁) :=
      (prec_objSubhistory_iff hwf' hc₀ hc₁).mp h₁
    have hc₀_HR := isCompletedOp_liftOp hwf' hc₀
    have hc₁_HR := isCompletedOp_liftOp hwf' hc₁
    have h₄ : History.prec S (liftOp (H ++ R) x e₀) (liftOp (H ++ R) x e₁) :=
      hprecS _ _ hc₀_HR hc₁_HR
        ((History.prec_append_resp_iff hwfH hresp hwf' hc₁_HR).mp h₂)
    exact prec_objSubhistory_of_prec_liftOp hwf' hseqS heqS hc₀ hc₁ h₄

private theorem objSubhistory_flatMap_of_nodup {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq Obj] {l : List Obj} (hnd : l.Nodup)
    (f : Obj → History P Op Resp) (hobj : ∀ y ∈ l, ∀ e ∈ f y, e.obj = y) (x : Obj) :
    History.objSubhistory (l.flatMap f) x = if x ∈ l then f x else [] := by
  rw [History.objSubhistory, List.filter_flatMap]
  change (l.flatMap fun y => History.objSubhistory (f y) x) = _
  rw [List.flatMap_eq_if_mem_of_eq_nil hnd _ x (fun y hy hne =>
    History.objSubhistory_eq_nil_of_forall_ne fun e he => by
      rw [hobj y hy e he]
      exact hne)]
  split_ifs with hx
  · exact History.objSubhistory_eq_self_of_forall_obj (hobj x hx)
  · rfl

private theorem procSubhistory_flatMap_eq_single {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] [DecidableEq Obj]
    {l : List Obj} (hnd : l.Nodup) (f : Obj → History P Op Resp) (p : P) (x₀ : Obj)
    (hother : ∀ y ∈ l, y ≠ x₀ → History.procSubhistory (f y) p = []) :
    History.procSubhistory (l.flatMap f) p =
      if x₀ ∈ l then History.procSubhistory (f x₀) p else [] := by
  rw [History.procSubhistory, List.filter_flatMap]
  exact List.flatMap_eq_if_mem_of_eq_nil hnd (fun y => History.procSubhistory (f y) p) x₀ hother

private theorem exists_normalized_obj_linearization {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] [DecidableEq Obj] {spec : ∀ x, SeqSpec P Op Resp x}
    {H : History P Op Resp} (hwf : History.WellFormed H)
    (hall : ∀ x, IsLinearizable spec (History.objSubhistory H x)) (x : Obj) :
    ∃ (Rx Sx : History P Op Resp),
      History.IsRespList Rx ∧
      (∀ e ∈ Rx, e.obj = x) ∧
      (x ∉ H.map Event.obj → Rx = []) ∧
      History.WellFormed (History.objSubhistory H x ++ Rx) ∧
      History.IsSequential Sx ∧
      Sx ∈ (spec x).allowed ∧
      History.Equivalent (History.complete (History.objSubhistory H x ++ Rx)) Sx ∧
      (∀ e₀ e₁, History.IsCompletedOp (History.objSubhistory H x ++ Rx) e₀ →
        History.IsCompletedOp (History.objSubhistory H x ++ Rx) e₁ →
        History.prec (History.objSubhistory H x) e₀ e₁ → History.prec Sx e₀ e₁) := by
  by_cases hx_mem : x ∈ H.map Event.obj
  · obtain ⟨H'_x, ⟨Rx, hresp_x, rfl, hwf'_x⟩, Sx, hseq_x, hleg_x, heq_x, hprec_x⟩ := hall x
    have hRx_obj : ∀ e ∈ Rx, e.obj = x := by
      intro e he
      have hp_mem : e ∈ History.procSubhistory Rx e.proc :=
        List.mem_filter.mpr ⟨he, decide_eq_true rfl⟩
      have hseq_ext := hwf'_x e.proc
      rw [History.procSubhistory_append] at hseq_ext
      rcases History.isRespList_le_one_of_isSequential (R := History.procSubhistory Rx e.proc)
        ((hwf.objSubhistory x) e.proc) (hresp_x.filter _) hseq_ext with
        hnil | ⟨_, q, y, op, _, hL, hR⟩
      · rw [hnil] at hp_mem
        exact False.elim (List.not_mem_nil hp_mem)
      · rw [hR, List.mem_singleton] at hp_mem
        have hmem_p :
            Event.inv q y op ∈ History.procSubhistory (History.objSubhistory H x) e.proc := by
          rw [hL]
          exact List.mem_append_right _ List.mem_cons_self
        have hyx : y = x :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hmem_p).1).2
        rw [hp_mem, Event.obj_resp, hyx]
    have hSx_obj : ∀ e ∈ Sx, e.obj = x := by
      intro e he
      have hp_mem : e ∈ History.procSubhistory Sx e.proc :=
        List.mem_filter.mpr ⟨he, decide_eq_true rfl⟩
      rw [← heq_x e.proc] at hp_mem
      rcases List.mem_append.mp (History.mem_of_mem_complete (List.mem_filter.mp hp_mem).1) with
        hH | hR
      · exact of_decide_eq_true (List.mem_filter.mp hH).2
      · exact hRx_obj e hR
    have hSx_allowed : Sx ∈ (spec x).allowed := by
      have h := hleg_x x
      rwa [History.objSubhistory_eq_self_of_forall_obj hSx_obj] at h
    exact ⟨Rx, Sx, hresp_x, hRx_obj, fun hnot => absurd hx_mem hnot,
      hwf'_x, hseq_x, hSx_allowed, heq_x, hprec_x⟩
  · have hHx_nil : History.objSubhistory H x = [] :=
      History.objSubhistory_eq_nil_of_forall_ne fun e he h =>
        hx_mem (List.mem_map.mpr ⟨e, he, h⟩)
    refine ⟨[], [], fun _ hm => False.elim (List.not_mem_nil hm),
      fun _ hm => False.elim (List.not_mem_nil hm), fun _ => rfl, ?_, trivial,
      (spec x).nil_mem, ?_, ?_⟩
    · rw [hHx_nil, List.nil_append]
      exact History.wellFormed_nil
    · rw [hHx_nil, List.nil_append, History.complete_nil]
      exact History.Equivalent.refl []
    · intro e₀ _ hc₀ _ _
      rw [hHx_nil, List.nil_append, History.isCompletedOp_iff_lt_length,
        History.procSubhistory_nil, List.length_nil] at hc₀
      omega

private theorem wellFormed_append_flatMap_resp {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] [DecidableEq Obj] {H : History P Op Resp} (hwf : History.WellFormed H)
    {objs : List Obj} (hobjs_nd : objs.Nodup) (Rx : Obj → History P Op Resp)
    (hRx_resp : ∀ x, History.IsRespList (Rx x))
    (hRx_obj : ∀ x, ∀ e ∈ Rx x, e.obj = x)
    (hwf_x : ∀ x, History.WellFormed (History.objSubhistory H x ++ Rx x)) :
    History.WellFormed (H ++ objs.flatMap Rx) := by
  intro p
  rw [History.procSubhistory_append]
  have hp_seq := hwf p
  have hRx_even_nil : ∀ y, (History.objSubhistory (History.procSubhistory H p) y).length % 2 = 0 →
      History.procSubhistory (Rx y) p = [] := by
    intro y hev_y
    have hev_hy : (History.procSubhistory (History.objSubhistory H y) p).length % 2 = 0 := by
      rwa [History.procSubhistory_objSubhistory_comm]
    have hseq_ext := hwf_x y p
    rw [History.procSubhistory_append] at hseq_ext
    exact History.isRespList_eq_nil_of_isSequential_even ((hwf.objSubhistory y) p) hev_hy
      ((hRx_resp y).filter _) hseq_ext
  rcases History.isSequential_decomp hp_seq with ⟨cs, hcs⟩ | ⟨cs, q, x₀, op, hcs⟩
  · have hall_y : ∀ y, History.procSubhistory (Rx y) p = [] := fun y =>
      hRx_even_nil y (by
        rw [hcs, History.objSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]
        omega)
    have hflat_nil : ∀ l : List Obj, History.procSubhistory (l.flatMap Rx) p = [] := by
      intro l
      induction l with
      | nil => exact History.procSubhistory_nil p
      | cons y ys ih =>
        rw [List.flatMap_cons, History.procSubhistory_append, hall_y y, List.nil_append, ih]
    rw [hflat_nil objs, List.append_nil]
    exact hp_seq
  · have hqp : q = p := by
      have hmem : Event.inv q x₀ op ∈ History.procSubhistory H p := by
        rw [hcs]
        exact List.mem_append_right _ List.mem_cons_self
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    subst hqp
    have hother : ∀ y ∈ objs, y ≠ x₀ → History.procSubhistory (Rx y) q = [] := by
      intro y _ hyx₀
      apply hRx_even_nil y
      rw [hcs, History.objSubhistory_append, History.objSubhistory_flatMap_toEvents,
        History.objSubhistory_cons, Event.obj_inv]
      simp only [Ne.symm hyx₀, ↓reduceIte, History.objSubhistory_nil, List.append_nil,
        History.length_flatMap_toEvents]
      omega
    rw [procSubhistory_flatMap_eq_single hobjs_nd Rx q x₀ hother]
    by_cases hx₀ : x₀ ∈ objs
    · simp only [hx₀, ↓reduceIte]
      have hseq_ext := hwf_x x₀ q
      rw [History.procSubhistory_append] at hseq_ext
      rcases History.isRespList_le_one_of_isSequential (R := History.procSubhistory (Rx x₀) q)
        ((hwf.objSubhistory x₀) q) ((hRx_resp x₀).filter _) hseq_ext with
        hnil | ⟨_, q', y', _, res, _, hR_eq⟩
      · rw [hnil, List.append_nil]
        exact hp_seq
      · have hmem_p : Event.resp q' y' res ∈ History.procSubhistory (Rx x₀) q := by
          rw [hR_eq]
          exact List.mem_cons_self
        have hq' : q' = q := of_decide_eq_true (List.mem_filter.mp hmem_p).2
        have hy' : y' = x₀ := hRx_obj x₀ _ (List.mem_filter.mp hmem_p).1
        subst hq' hy'
        rw [hR_eq, hcs]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          History.isSequential_append_pair (History.isSequential_flatMap_toEvents cs)
            (History.length_flatMap_toEvents cs ▸ Nat.mul_mod_right 2 cs.length) q' y' op res
    · simp only [hx₀, ↓reduceIte, List.append_nil]
      exact hp_seq

/-- A complete sequential history is determined by its process subhistories and its real-time
order: if `cs₁` and `cs₂` give equivalent sequential histories and every precedence of the first
holds in the second, then `cs₁ = cs₂`. -/
private theorem eq_of_equivalent_of_prec {P Obj : Type*} {Op Resp : Obj → Type*} [DecidableEq P]
    {cs₁ cs₂ : List (OpCall P Op Resp)}
    (heq : History.Equivalent (cs₁.flatMap OpCall.toEvents) (cs₂.flatMap OpCall.toEvents))
    (hprec : ∀ e₀ e₁, History.IsCompletedOp (cs₁.flatMap OpCall.toEvents) e₀ →
      History.IsCompletedOp (cs₁.flatMap OpCall.toEvents) e₁ →
      History.prec (cs₁.flatMap OpCall.toEvents) e₀ e₁ →
      History.prec (cs₂.flatMap OpCall.toEvents) e₀ e₁) :
    cs₁ = cs₂ := by
  have hfilt : ∀ p, cs₁.filter (fun c => decide (c.proc = p)) =
      cs₂.filter (fun c => decide (c.proc = p)) := fun p =>
    flatMap_toEvents_injective (by simpa only [History.procSubhistory_flatMap_toEvents] using heq p)
  have hex : ∀ {l l' : List (OpCall P Op Resp)},
      (∀ p, l.filter (fun c => decide (c.proc = p)) = l'.filter (fun c => decide (c.proc = p))) →
      ∀ j (hj : j < l.length), ∃ k, ∃ hk : k < l'.length, opIdAt l' k hk = opIdAt l j hj :=
    fun hf j hj => exists_opIdAt_of_lt_countProcCalls _ _ (by
      rw [countProcCalls, ← hf]
      exact (List.getElem?_eq_some_iff.mp (filter_proc_getElem?_opIdAt _ j hj)).1)
  choose pos hpos hpos_eq using hex hfilt
  have hcompl : ∀ (l : List (OpCall P Op Resp)) j hj,
      History.IsCompletedOp (l.flatMap OpCall.toEvents) (opIdAt l j hj) := fun l j hj => by
    rw [History.IsCompletedOp, (invPos_respPos_opIdAt l j hj).2]
    rfl
  have hmap := (map_eq_of_strictMono_surj (src := List.finRange cs₁.length) (dst := cs₂)
    (fun j => pos j j.isLt) (fun j => cs₁[j]) ?_ ?_ ?_).2
  · simpa [← List.ofFn_eq_map] using hmap
  · rintro ⟨j, hj⟩ _
    refine ⟨hpos j hj, Option.some.inj ?_⟩
    rw [Fin.getElem_fin, ← filter_proc_getElem?_opIdAt cs₁ j hj,
      ← filter_proc_getElem?_opIdAt cs₂ (pos j hj) (hpos j hj), hpos_eq, hfilt]
  · intro i j hi hj hij
    simp only [List.getElem_finRange, Fin.cast_mk] at hij ⊢
    rw [← prec_flatMap_toEvents_opIdAt_iff cs₂ (hpos _ _) (hpos _ _), hpos_eq, hpos_eq]
    exact hprec _ _ (hcompl ..) (hcompl ..) ((prec_flatMap_toEvents_opIdAt_iff cs₁ _ _).mpr hij)
  · intro k hk
    obtain ⟨j, hj, hop⟩ := hex (fun p => (hfilt p).symm) k hk
    exact ⟨⟨j, hj⟩, List.mem_finRange _,
      opIdAt_injective _ _ ((hpos_eq j hj).trans hop)⟩

/-- Every finite history has only finitely many completed operations. -/
theorem History.finite_isCompletedOp {P Obj : Type*} {Op Resp : Obj → Type*} [DecidableEq P]
    (H : History P Op Resp) : Finite { e : OpId P // History.IsCompletedOp H e } := by
  refine Set.Finite.to_subtype (s := { e | History.IsCompletedOp H e }) <|
    (List.finite_toSet ((H.map Event.proc).flatMap fun p =>
      (List.range H.length).map (OpId.mk p))).subset fun e he => ?_
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨hr_lt, hr_proc⟩ := History.nthProcPos_lt_length hr
  have hlen := (History.isCompletedOp_iff_lt_length H e).mp he
  have hle := List.length_filter_le (fun ev => decide (ev.proc = e.proc)) H
  rw [List.getElem?_eq_getElem hr_lt, Option.map_some, Option.some.injEq] at hr_proc
  dsimp only [History.procSubhistory] at hlen
  simp only [Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨e.proc, ⟨_, List.getElem_mem hr_lt, hr_proc⟩, e.idx,
    Nat.lt_of_lt_of_le (by omega) hle, rfl⟩

/-- Reconstruct a completed sequential history from a topological enumeration of an acyclic
extension of per-process program order on the completed operations of a well-formed history `H'`. -/
theorem History.exists_sequential_of_acyclic {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] {H' : History P Op Resp} (hwf' : History.WellFormed H')
    (rel : { e : OpId P // History.IsCompletedOp H' e } →
      { e : OpId P // History.IsCompletedOp H' e } → Prop)
    (hacyc : Acyclic rel)
    (hprog : ∀ a b : { e : OpId P // History.IsCompletedOp H' e },
      a.val.proc = b.val.proc → a.val.idx < b.val.idx → rel a b) :
    ∃ calls : List (OpCall P Op Resp),
      History.Equivalent (History.complete H') (calls.flatMap OpCall.toEvents) ∧
      ∀ a b : { e : OpId P // History.IsCompletedOp H' e },
        rel a b → History.prec (calls.flatMap OpCall.toEvents) a.val b.val := by
  choose pCalls hpCalls_eq hpCalls_proc using exists_complete_proc_calls hwf'
  let α := { e : OpId P // History.IsCompletedOp H' e }
  have hcomp_op_iff := isCompletedOp_iff_lt_pCalls hwf' hpCalls_eq
  let callOf : α → OpCall P Op Resp := fun a =>
    (pCalls a.val.proc)[a.val.idx]'((hcomp_op_iff a.val).mp a.property)
  have hcallOf_proc (a : α) : (callOf a).proc = a.val.proc :=
    hpCalls_proc a.val.proc (callOf a) (List.getElem_mem _)
  have : Finite α := History.finite_isCompletedOp H'
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨order, hnd, hmem, hpw_tg⟩ := exists_topological_list hacyc Finset.univ
  have hord_mem (a : α) : a ∈ order := (hmem a).mpr (Finset.mem_univ a)
  have hpw : order.Pairwise fun a b => a ≠ b ∧ ¬ rel b a :=
    (hnd.and hpw_tg).imp fun ⟨hne, h⟩ => ⟨hne, fun hba => h (.single hba)⟩
  let calls := order.map callOf
  have hord_proc (p : P) :
      (order.filter fun a => decide (a.val.proc = p)).map (fun a => a.val.idx) =
        List.range (pCalls p).length ∧
      (order.filter fun a => decide (a.val.proc = p)).map callOf = pCalls p := by
    let ord_p := order.filter fun a => decide (a.val.proc = p)
    have hproc_mem {a : α} (ha : a ∈ ord_p) : a.val.proc = p :=
      of_decide_eq_true (List.mem_filter.mp ha).2
    refine map_eq_of_strictMono_surj (src := ord_p) (dst := pCalls p)
      (fun a => a.val.idx) callOf ?_ ?_ fun k hk =>
        ⟨⟨⟨p, k⟩, (hcomp_op_iff ⟨p, k⟩).mpr hk⟩,
          List.mem_filter.mpr ⟨hord_mem _, decide_eq_true rfl⟩, rfl⟩
    · intro a ha
      have hap := hproc_mem ha
      refine ⟨hap ▸ (hcomp_op_iff a.val).mp a.property, ?_⟩
      cases hap
      rfl
    · intro i j hi hj hij
      obtain ⟨hne_ij, hback⟩ := List.pairwise_iff_getElem.mp (hpw.filter _) i j hi hj hij
      rcases lt_trichotomy ord_p[i].val.idx ord_p[j].val.idx with hlt | heq | hgt
      · exact hlt
      · exact absurd (Subtype.ext (OpId.ext
          ((hproc_mem (List.getElem_mem hi)).trans (hproc_mem (List.getElem_mem hj)).symm) heq))
          hne_ij
      · exact absurd (hprog ord_p[j] ord_p[i]
          ((hproc_mem (List.getElem_mem hj)).trans (hproc_mem (List.getElem_mem hi)).symm) hgt)
          hback
  have heq_S : History.Equivalent (History.complete H') (calls.flatMap OpCall.toEvents) :=
    fun p => by
      rw [History.procSubhistory_complete, hpCalls_eq p, History.procSubhistory_flatMap_toEvents]
      simpa only [calls, List.filter_map, Function.comp_def, hcallOf_proc] using
        congrArg (List.flatMap OpCall.toEvents) (hord_proc p).2.symm
  have hopIdAt_order (j : ℕ) (hj : j < order.length) :
      opIdAt calls j ((List.length_map (f := callOf)).symm ▸ hj) = order[j].val := by
    obtain ⟨hlt_f, hget_f⟩ := filter_getElem_count_take
      (fun a : α => decide (a.val.proc = order[j].val.proc)) order j hj (decide_eq_true rfl)
    have hidx := List.getElem_of_eq (hord_proc order[j].val.proc).1 (by simpa using hlt_f)
    simp only [List.getElem_map, List.getElem_range] at hidx
    rw [hget_f] at hidx
    exact OpId.ext (by simp only [opIdAt, calls, List.getElem_map, hcallOf_proc]) <| by
      simpa only [opIdAt, calls, List.getElem_map, hcallOf_proc, countProcCalls, ← List.map_take,
        List.filter_map, List.length_map, Function.comp_def] using hidx.symm
  refine ⟨calls, heq_S, fun a b hab => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hord_mem a)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hord_mem b)
  rw [← hopIdAt_order i hi, ← hopIdAt_order j hj, prec_flatMap_toEvents_opIdAt_iff]
  rcases lt_trichotomy i j with h | rfl | h
  · exact h
  · exact (hacyc.irrefl _ (.single hab)).elim
  · exact ((List.pairwise_iff_getElem.mp hpw j i hj hi h).2 hab).elim

/-- **Herlihy–Wing Theorem 1 (Locality / Compositionality of Linearizability)**
([HerlihyWing1990], §3.1, Theorem 1, pp. 470–471; amended L2 proof of [SelaHerlihyPetrank2021],
§5.2, Theorem 5.1, pp. 7–9): a well-formed concurrent history `H` over typed objects `Obj` is
linearizable if and only if for every object `x : Obj`, its object subhistory
`History.objSubhistory H x` (`H | x`) is linearizable. -/
theorem isLinearizable_iff_forall_obj {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] [DecidableEq Obj] (spec : ∀ x, SeqSpec P Op Resp x)
    {H : History P Op Resp} (hwf : History.WellFormed H) :
    IsLinearizable spec H ↔ ∀ x, IsLinearizable spec (History.objSubhistory H x) := by
  refine ⟨fun hlin x => hlin.objSubhistory x, fun hall => ?_⟩
  choose Rx Sx hRx_resp hRx_obj hRx_out hwf_x hSx_seq hSx_leg heq_x hprec_x using
    exists_normalized_obj_linearization hwf hall
  let objs := (H.map Event.obj).dedup
  have hobjs_nd : objs.Nodup := List.nodup_dedup _
  let R := objs.flatMap Rx
  let H' := H ++ R
  have hR_resp : History.IsRespList R := fun e hm => by
    obtain ⟨x, _, hex⟩ := List.mem_flatMap.mp hm
    exact hRx_resp x e hex
  have hH'_obj : ∀ x, History.objSubhistory H' x = History.objSubhistory H x ++ Rx x := by
    intro x
    simp only [H', R, History.objSubhistory_append,
      objSubhistory_flatMap_of_nodup hobjs_nd Rx (fun y _ => hRx_obj y) x]
    by_cases hx : x ∈ objs
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte,
        (hRx_out x (fun hm => hx (List.mem_dedup.mpr hm))).symm]
  have hwf' : History.WellFormed H' :=
    wellFormed_append_flatMap_resp hwf hobjs_nd Rx hRx_resp hRx_obj hwf_x
  choose pCalls hpCalls_eq _ using exists_complete_proc_calls hwf'
  let α := { e : OpId P // History.IsCompletedOp H' e }
  let objOf : α → Obj := fun a =>
    ((pCalls a.val.proc)[a.val.idx]'((isCompletedOp_iff_lt_pCalls hwf' hpCalls_eq a.val).mp
      a.property)).obj
  let localOp : α → OpId P := localOpOf hwf' hpCalls_eq
  let rt : α → α → Prop := fun a b => History.prec H' a.val b.val
  let loc : α → α → Prop := fun a b =>
    objOf a = objOf b ∧ History.prec (Sx (objOf a)) (localOp a) (localOp b)
  have hacyc : Acyclic (loc ⊔ rt) := by
    refine acyclic_sup_of_isIntervalOrder objOf loc rt
      (History.isIntervalOrder_prec_completed H')
      (fun _ h => History.prec_irrefl _ _ h.2)
      (fun hab hbc => ⟨hab.1.trans hbc.1, History.prec_trans hab.2 (hab.1 ▸ hbc.2)⟩)
      (fun hab => hab.1)
      (fun {a b} hobj hrt => ⟨hobj, ?_⟩)
    obtain ⟨hlift_a, hc_ax⟩ := liftOp_localOpOf hwf' hpCalls_eq a
    obtain ⟨hlift_b, hc_bx⟩ := liftOp_localOpOf hwf' hpCalls_eq b
    dsimp only [objOf, localOp] at hobj ⊢
    rw [← hobj] at hlift_b hc_bx
    have hpr_H'x : History.prec (History.objSubhistory H' (objOf a)) (localOp a) (localOp b) := by
      refine (prec_objSubhistory_iff hwf' hc_ax hc_bx).mpr ?_
      rwa [hlift_a, hlift_b]
    rw [hH'_obj] at hpr_H'x hc_ax hc_bx
    exact hprec_x (objOf a) (localOp a) (localOp b) hc_ax hc_bx
      ((History.prec_append_resp_iff (hwf.objSubhistory (objOf a)) (hRx_resp _)
        (hwf_x _) hc_bx).mp hpr_H'x)
  obtain ⟨calls, heq_S, hprec_S⟩ := History.exists_sequential_of_acyclic hwf'
    (loc ⊔ rt) hacyc fun a b hp hidx =>
      Or.inr (History.prec_of_same_proc_lt hp hidx a.property b.property)
  let S := calls.flatMap OpCall.toEvents
  have hS_leg : History.IsLegal spec S := by
    intro x
    obtain ⟨cs, hcs⟩ := History.exists_calls_of_isSequential_even (hSx_seq x)
      (History.even_length_of_equivalent_complete (hwf_x x) (hSx_seq x) (heq_x x))
    have hSx_eq : History.objSubhistory S x =
        (calls.filter fun c => decide (c.obj = x)).flatMap OpCall.toEvents :=
      History.objSubhistory_flatMap_toEvents calls x
    have hequiv : History.Equivalent (Sx x) (History.objSubhistory S x) :=
      (heq_x x).symm.trans (by
        rw [← hH'_obj, History.complete_objSubhistory hwf' x]
        exact heq_S.objSubhistory x)
    have hc_H'x : ∀ e, History.IsCompletedOp (Sx x) e →
        History.IsCompletedOp (History.objSubhistory H' x) e := fun e hc => by
      rw [hH'_obj]
      exact (History.isCompletedOp_iff_of_equivalent_complete (hwf_x x) (heq_x x) e).mpr hc
    rw [hSx_eq, hcs] at hequiv
    rw [hSx_eq, ← eq_of_equivalent_of_prec hequiv, ← hcs]
    · exact hSx_leg x
    intro e₀ e₁ hc₀ hc₁ hpr
    rw [← hcs] at hc₀ hc₁ hpr
    obtain ⟨a₀, ha₀, hx₀, hl₀⟩ :=
      exists_liftOp_eq_of_isCompletedOp_objSubhistory hwf' hpCalls_eq (hc_H'x e₀ hc₀)
    obtain ⟨a₁, ha₁, hx₁, hl₁⟩ :=
      exists_liftOp_eq_of_isCompletedOp_objSubhistory hwf' hpCalls_eq (hc_H'x e₁ hc₁)
    have hS := hprec_S a₀ a₁ (Or.inl ⟨hx₀.trans hx₁.symm, by
      dsimp only [objOf, localOp]
      rw [hl₀, hl₁, hx₀]
      exact hpr⟩)
    rw [ha₀, ha₁] at hS
    rw [← hSx_eq]
    exact prec_objSubhistory_of_prec_liftOp hwf' (History.isSequential_flatMap_toEvents calls)
      heq_S (hc_H'x e₀ hc₀) (hc_H'x e₁ hc₁) hS
  refine ⟨H', ⟨R, hR_resp, rfl, hwf'⟩, S, History.isSequential_flatMap_toEvents calls, hS_leg,
    heq_S, fun e₀ e₁ hc₀ hc₁ hpr_H => ?_⟩
  exact hprec_S ⟨e₀, hc₀⟩ ⟨e₁, hc₁⟩
    (Or.inr ((History.prec_append_resp_iff hwf hR_resp hwf' hc₁).mpr hpr_H))

end Cslib.Distributed.ConcurrentObjects
