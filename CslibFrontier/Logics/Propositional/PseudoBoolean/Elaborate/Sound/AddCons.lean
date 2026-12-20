/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Invariant
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Propagation
import Batteries.Data.Array.QSort

/-!
# Soundness of variable registration, constraint insertion, and fresh propagation

Proves `freshSlack_eq`, `litCode_spec`, `propagateFresh_spec`, and `codes_pushCons_spec`.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab.Sound

open PBConstr

/-! ### Fresh slack and variable registration -/

@[local simp, local grind =]
private theorem byteArray_get!_push (b : ByteArray) (j : ℕ) (v : UInt8) :
    (b.push v).get! j = if j = b.size then v else b.get! j := by
  cases b
  simp [ByteArray.get!, ByteArray.push, ByteArray.size]

private theorem forIn_ite_yield {α β : Type} (p : α → β → Prop) [∀ a b, Decidable (p a b)]
    (f : α → β → β) (L : List α) (init : β) :
    forIn (m := Id) L init (fun a b =>
      if p a b then pure (.yield (f a b)) else pure (.yield b)) =
    pure (L.foldl (fun b a => if p a b then f a b else b) init) := by
  have h : (fun a b => if p a b then (pure (.yield (f a b)) : Id (ForInStep β))
      else pure (.yield b)) =
      fun a b => pure (.yield (if p a b then f a b else b)) :=
    funext fun a => funext fun b => by split <;> rfl
  rw [h, List.forIn_pure_yield_eq_foldl]

theorem freshSlack_eq {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {r : CRec} {pc : PBConstr}
    (hal : ((stored s.lits s.coeffs r).map fun p => (p.1, dec s.vars p.2)).Perm (posTerms pc))
    (hlt : ∀ ℓ ∈ scodes s.lits r, ℓ < 2 * s.vars.size) (hd : r.degree = pc.degree) :
    s.freshSlack r.start r.size r.degree = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc := by
  unfold EState.freshSlack
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_yield, pure_bind,
    show [r.start:r.start + r.size].size = r.size by simp [Std.Legacy.Range.size],
    List.range'_eq_map_range, List.foldl_map]
  rw [slack_posTerms, hd]
  have hperm := (hal.filter (fun t => !falsified (tlits s.vars s.asg.trail s.qhead) t)).map (·.1)
  unfold coeffSum
  rw [← hperm.sum_nat, List.filter_map, List.map_map]
  have key : ∀ (L : List ℕ) (init : ℤ), (∀ k ∈ L, s.lits[r.start + k]! < 2 * s.vars.size) →
      L.foldl (fun acc k =>
        if (!(litVal s.asg.value s.lits[r.start + k]! == 2 &&
            decide (s.asg.tpos[s.lits[r.start + k]! / 2]! < s.qhead))) = true then
          acc + ((s.coeffs[r.start + k]! : ℕ) : ℤ) else acc) init =
      init + ((((L.map fun k => (s.coeffs[r.start + k]!, s.lits[r.start + k]!)).filter
        ((fun t => !falsified (tlits s.vars s.asg.trail s.qhead) t) ∘
          fun p => (p.1, dec s.vars p.2))).map
        ((fun x => x.1) ∘ fun p => (p.1, dec s.vars p.2))).sum : ℕ) := by
    intro L init hL
    induction L generalizing init with
    | nil => simp
    | cons k L ih =>
      have hk := hL k List.mem_cons_self
      simp only [List.foldl_cons, List.map_cons, List.filter_cons, Function.comp_apply]
      rw [ih _ fun k' hk' => hL k' (List.mem_cons_of_mem _ hk'), falseProc h.asg hk,
        ← falsified_dec h.nodup h.asg.trail_lt hk s.qhead s.coeffs[r.start + k]!]
      by_cases hf : falsified (tlits s.vars s.asg.trail s.qhead)
          (s.coeffs[r.start + k]!, dec s.vars s.lits[r.start + k]!) = true
      · simp [hf]
      · simp [hf]
        omega
  simp only [stored]
  rw [key (List.range r.size) _ fun k hk => hlt _ (mem_seg (List.mem_range.1 hk))]
  change -(pc.degree : ℤ) + _ = _
  omega

private theorem rep_ext {vars vars' lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr}
    (hr : Rep vars lits coeffs r pc) (h : vars.toList <+: vars'.toList) :
    Rep vars' lits coeffs r pc where
  degree := hr.degree
  lt ℓ hℓ := lt_of_lt_of_le (hr.lt ℓ hℓ) (Nat.mul_le_mul_left 2 (by simpa using h.length_le))
  codes := by
    rw [List.map_congr_left fun ℓ hℓ => dec_ext h (hr.lt ℓ hℓ)]
    exact hr.codes
  terms hc := by
    rw [List.map_congr_left fun p hp => by rw [dec_ext h (hr.lt _ (mem_scodes hp))]]
    exact hr.terms hc
  clause := hr.clause

private theorem push2_empty (a : Array (Array ℕ)) (ℓ : ℕ) :
    ((a.push #[]).push #[])[ℓ]! = if ℓ < a.size then a[ℓ]! else #[] := by
  by_cases hℓ : ℓ < a.size
  · simp [hℓ, show ℓ ≠ a.size + 1 by omega, show ℓ ≠ a.size by omega]
  · simp only [getElem!_push, Array.size_push, hℓ, ↓reduceIte]
    split_ifs <;> first | rfl | exact getElem!_neg a ℓ hℓ

/-- Registering new variables keeps the invariants, the trail, and all non-variable fields. -/
structure VarsExt (s s' : EState) (G : ℕ → Option PBConstr) : Prop where
  frame : ∃ varIdx vars value reason tpos watches occ,
    s' = { s with varIdx, vars, asg := ⟨value, reason, tpos, s.asg.trail⟩, watches, occ }
  core : InvCore s' G
  slack : SlackOk s' G
  vars_pre : s.vars.toList <+: s'.vars.toList
  asg_ext : AsgExt s.asg s'.asg

private theorem VarsExt.refl {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) : VarsExt s s G :=
  ⟨⟨_, _, _, _, _, _, _, rfl⟩, h, hs, List.prefix_refl _, AsgExt.refl _⟩

private theorem VarsExt.trans {s s₁ s₂ : EState} {G : ℕ → Option PBConstr}
    (h1 : VarsExt s s₁ G) (h2 : VarsExt s₁ s₂ G) : VarsExt s s₂ G := by
  obtain ⟨_, _, _, _, _, _, _, e1⟩ := h1.frame
  obtain ⟨_, _, _, _, _, _, _, e2⟩ := h2.frame
  exact ⟨⟨_, _, _, _, _, _, _, by rw [e2, e1]⟩, h2.core, h2.slack,
    h1.vars_pre.trans h2.vars_pre, h1.asg_ext.trans h2.asg_ext⟩

theorem VarsExt.static_eq {s s' : EState} {G : ℕ → Option PBConstr}
    (h : VarsExt s s' G) :
    s'.cons = s.cons ∧ s'.asg.trail = s.asg.trail ∧ s'.rootReason = s.rootReason ∧
      s'.rootLen = s.rootLen ∧ s'.rootConflict = s.rootConflict ∧ s'.dirty = s.dirty ∧
      s'.roots = s.roots := by
  obtain ⟨_, _, _, _, _, _, _, e⟩ := h.frame
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pushing an unassigned fresh variable extends `AsgOk` by one variable. -/
private theorem AsgOk.push_var {n : ℕ} {a : Asg} (hasg : AsgOk n a) :
    AsgOk (n + 1) ⟨(a.value.push 0).push 0, a.reason.push 0, a.tpos.push 0, a.trail⟩ where
  value_size := by grind [ByteArray.size_push, hasg.value_size]
  reason_size := by simp [hasg.reason_size]
  tpos_size := by simp [hasg.tpos_size]
  trail_lt m hm := by grind [hasg.trail_lt m hm]
  nodup := hasg.nodup
  value_eq ℓ hℓ := by
    by_cases h1 : ℓ < 2 * n
    · simp [hasg.value_size, show ℓ ≠ 2 * n + 1 by omega, show ℓ ≠ 2 * n by omega,
        hasg.value_eq ℓ h1]
    · have hl : ℓ ∉ a.trail := fun hm => by grind [hasg.trail_lt ℓ hm]
      have hl' : ℓ ^^^ 1 ∉ a.trail := fun hm => by grind [hasg.trail_lt _ hm]
      rcases (show ℓ = 2 * n ∨ ℓ = 2 * n + 1 by omega) with rfl | rfl <;>
        simp [hasg.value_size, hl, hl']
  tpos_eq k hk := by
    dsimp only at hk ⊢
    have := hasg.trail_lt _ (Array.getElem_mem hk)
    simp [hasg.tpos_size, show a.trail[k] / 2 ≠ n by omega, hasg.tpos_eq k hk]

theorem litCode_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (l : Literal ℕ) :
    let r := s.litCode l
    VarsExt s r.1 G ∧ r.2 < 2 * r.1.vars.size ∧ dec r.1.vars r.2 = l := by
  obtain ⟨x, b⟩ := l
  obtain ⟨varIdx, vars, cons, cpos, alive, lits, coeffs, watches, occ, roots,
    ⟨value, reason, tpos, trail⟩, qhead, slack, rootReason, rootLen, rootConflict, dirty, seen⟩ := s
  dsimp only [EState.litCode]
  split
  · rename_i i hi
    obtain ⟨hlt, hx⟩ := h.idx_some _ _ hi
    dsimp only at hlt hx ⊢
    exact ⟨VarsExt.refl h hs, by split <;> omega, by cases b <;> simp [dec, hx, Nat.add_div]⟩
  · rename_i hn
    have hasg := h.asg
    dsimp only at hasg hn
    have hxv : x ∉ vars.toList := fun hm => by
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hm
      have := h.idx_mem j (by simpa using hj)
      simp [getElem!_pos vars j (by simpa using hj), show vars[j] = x from hjx, hn] at this
    have hpre : vars.toList <+: (vars.push x).toList := by simp
    refine ⟨⟨⟨_, _, _, _, _, _, _, rfl⟩, ?_, ?_, hpre, ?_⟩,
      by split <;> simp only [Array.size_push] <;> omega, by cases b <;> simp [dec, Nat.add_div]⟩
    · exact { h with
        nodup := (Array.toList_push ..).symm ▸ List.nodup_append.2 ⟨h.nodup, List.nodup_singleton x,
          fun _ hy _ hz he => hxv ((he.trans (List.mem_singleton.1 hz)) ▸ hy)⟩
        idx_some := fun y i hy => by
          rw [Std.HashMap.getElem?_insert] at hy
          split at hy
          · rename_i heq
            cases hy
            simp [beq_iff_eq.1 heq]
          · obtain ⟨h1, h2⟩ := h.idx_some y i hy
            dsimp only at h1 h2
            exact ⟨by grind, by simp [Nat.ne_of_lt h1, h2]⟩
        idx_mem := fun i hi => by
          by_cases hin : i = vars.size
          · simp [hin]
          · have hlt : i < vars.size := by grind
            have hne : (x == vars[i]!) = false := by
              rw [getElem!_pos vars i hlt, beq_eq_false_iff_ne]
              exact fun he => hxv (he ▸ by simp)
            simp [hin, Std.HashMap.getElem?_insert, hne, h.idx_mem i hlt]
        asg := by simpa only [Array.size_push] using hasg.push_var
        watches_size := by grind [h.watches_size]
        occ_size := by grind [h.occ_size]
        rep := fun c pc hc => rep_ext (h.rep c pc hc) hpre
        occ_even := fun ℓ => by
          simp only [push2_empty]
          split <;> first | exact h.occ_even ℓ | rfl
        occ_name := fun ℓ p hp => by
          simp only [push2_empty] at hp
          split at hp <;> first | exact h.occ_name ℓ p hp | simp [pairsL] at hp
        occ_exact := fun c pc hc hreg ℓ => by
          simp only [push2_empty]
          split
          · exact h.occ_exact c pc hc hreg ℓ
          · rename_i hℓ
            have hnil : (stored lits coeffs cons[c]!).filter (·.2 == ℓ) = [] :=
              List.filter_eq_nil_iff.2 fun q hq => by
                have := (h.rep c pc hc).lt _ (mem_scodes hq)
                grind [h.occ_size]
            simp [wsum, psum, pairsL, hnil]
        watch_name := fun ℓ c hc => by
          simp only [push2_empty] at hc
          split at hc <;> first | exact h.watch_name ℓ c hc | simp at hc
        watch_count := fun c pc hc hcl ℓ => by
          simp only [push2_empty]
          split <;> first | exact h.watch_count c pc hc hcl ℓ | simp }
    · exact slackOk_iff.2 fun c pc hc hreg =>
        (slackOk_iff.1 hs c pc hc hreg).trans
          (congrArg (VeriPB.slack · pc) (tlits_ext hpre hasg.trail_lt qhead).symm)
    · exact asgExt_iff.2
        ⟨List.prefix_refl _, fun m hm => by grind [hasg.reason_size, hasg.trail_lt m hm]⟩

/-- One step of the loop of `codes`. -/
private def codesStep (t : ℕ × Literal ℕ) (st : EState × Array (ℕ × ℕ)) :
    EState × Array (ℕ × ℕ) :=
  if t.1 > 0 then ((st.1.litCode t.2).1, st.2.push (t.1, (st.1.litCode t.2).2)) else st

private theorem codes_eq (s : EState) (c : PBConstr) :
    s.codes c = ((c.terms.foldl (fun st t => codesStep t st) (s, #[])).1,
      (c.terms.foldl (fun st t => codesStep t st) (s, #[])).2.qsort fun a b => a.1 > b.1) := by
  unfold EState.codes
  simp only [Id.run]
  rw [forIn_ite_yield (p := fun (t : ℕ × Literal ℕ) (_ : EState × Array (ℕ × ℕ)) => t.1 > 0)]
  rfl

/-- The invariant of the loop of `codes`, after the terms `done`. -/
private def CodesInv (s : EState) (G : ℕ → Option PBConstr) (done : List (ℕ × Literal ℕ))
    (st : EState × Array (ℕ × ℕ)) : Prop :=
  VarsExt s st.1 G ∧ (st.2.toList.map fun p => (p.1, dec st.1.vars p.2)) = done ∧
  ∀ p ∈ st.2, p.2 < 2 * st.1.vars.size

private theorem codesInv_step {s : EState} {G : ℕ → Option PBConstr}
    {done : List (ℕ × Literal ℕ)} {st : EState × Array (ℕ × ℕ)} (hI : CodesInv s G done st)
    (t : ℕ × Literal ℕ) :
    CodesInv s G (done ++ [t].filter fun t => 0 < t.1) (codesStep t st) := by
  obtain ⟨hv, hmap, hlt⟩ := hI
  unfold codesStep
  by_cases ht : 0 < t.1
  · simp only [show t.1 > 0 from ht, ↓reduceIte]
    obtain ⟨hv', hlt', hdec'⟩ := litCode_spec hv.core hv.slack t.2
    refine ⟨hv.trans hv', ?_, fun p hp => ?_⟩
    · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, hdec',
        List.filter_cons, ht, decide_true, ↓reduceIte, List.filter_nil]
      rw [← hmap]
      exact congrArg (· ++ _) (List.map_congr_left fun p hp => by
        rw [dec_ext hv'.vars_pre (hlt p (by simpa using hp))])
    · rcases Array.mem_push.1 hp with hp | rfl
      · dsimp only
        exact lt_of_lt_of_le (hlt p hp)
          (Nat.mul_le_mul_left 2 (by simpa using hv'.vars_pre.length_le))
      · exact hlt'
  · simp only [show ¬t.1 > 0 from ht, ↓reduceIte]
    exact ⟨hv, by simp [hmap, ht], hlt⟩

private theorem codes_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (c : PBConstr) :
    let r := s.codes c
    VarsExt s r.1 G ∧ (r.2.toList.map fun p => (p.1, dec r.1.vars p.2)).Perm (posTerms c) ∧
    ∀ p ∈ r.2, p.2 < 2 * r.1.vars.size := by
  have hloop : ∀ (L done : List (ℕ × Literal ℕ)) (st : EState × Array (ℕ × ℕ)),
      CodesInv s G done st → CodesInv s G (done ++ L.filter fun t => 0 < t.1)
        (L.foldl (fun st t => codesStep t st) st) := by
    intro L done st hI
    induction L generalizing done st with
    | nil => simpa using hI
    | cons t L ih =>
      simpa [List.append_assoc, ← List.filter_append] using ih _ _ (codesInv_step hI t)
  obtain ⟨hv, hmap, hlt⟩ := hloop c.terms [] (s, #[]) ⟨VarsExt.refl h hs, rfl, by simp⟩
  rw [codes_eq]
  refine ⟨hv, ?_, fun p hp => hlt p (Array.mem_qsort.1 hp)⟩
  simp only [List.nil_append] at hmap
  rw [posTerms, ← hmap]
  exact (Array.perm_iff_toList_perm.1 Array.qsort_perm).map _

/-! ### Pushing a constraint record -/

/-- The occurrence lists after `pushCons` registers the terms `L` of the constraint `i`. -/
private def occFold (i : ℕ) (L : List (ℕ × ℕ)) (o : Array (Array ℕ)) : Array (Array ℕ) :=
  L.foldl (fun o a => o.modify a.2 fun x => (x.push i).push a.1) o

private theorem occFold_size (i : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (o : Array (Array ℕ)), (occFold i L o).size = o.size
  | [], _ => rfl
  | a :: L, o => by
    simp only [occFold, List.foldl_cons] at *
    rw [show List.foldl _ _ L = occFold i L _ from rfl, occFold_size i L]
    simp

private theorem occFold_get (i : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (o : Array (Array ℕ)), (∀ a ∈ L, a.2 < o.size) → ∀ ℓ : ℕ,
      (occFold i L o)[ℓ]!.toList =
        o[ℓ]!.toList ++ flatL ((L.filter (·.2 == ℓ)).map fun a => (i, a.1))
  | [], _, _, ℓ => by simp [occFold, flatL]
  | a :: L, o, hL, ℓ => by
    have hrest := occFold_get i L (o.modify a.2 fun x => (x.push i).push a.1)
      (fun b hb => by simpa using hL b (List.mem_cons_of_mem _ hb)) ℓ
    simp only [occFold, List.foldl_cons] at hrest ⊢
    rw [hrest, getElem!_modify]
    by_cases hal : a.2 = ℓ
    · have ha := hL a List.mem_cons_self
      subst hal
      simp [ha, flatL]
    · simp [hal]

private theorem fold_lits : ∀ (L : List (ℕ × ℕ)) (b : EState),
    L.foldl (fun b a => { b with lits := b.lits.push a.2, coeffs := b.coeffs.push a.1 }) b =
      { b with lits := b.lits ++ (L.map Prod.snd).toArray,
               coeffs := b.coeffs ++ (L.map Prod.fst).toArray }
  | [], b => by simp
  | a :: L, b => by
    rw [List.foldl_cons, fold_lits L]
    simp

private theorem fold_occ (i : ℕ) : ∀ (L : List (ℕ × ℕ)) (b : EState),
    L.foldl (fun b a => { b with occ := b.occ.modify a.2 fun x => (x.push i).push a.1 }) b =
      { b with occ := occFold i L b.occ }
  | [], b => rfl
  | a :: L, b => by
    rw [List.foldl_cons, fold_occ i L]
    rfl

private theorem pushCons_eq (s : EState) (ts : Array (ℕ × ℕ)) (d : ℕ) (s0 : ℤ) (cl : Bool)
    (hh : Hint) : s.pushCons ts d s0 cl hh =
      ({ s with cons := s.cons.push (CRec.mk s.lits.size ts.size d s0 cl hh)
                cpos := s.cpos.push s.lits.size
                alive := EState.setPush s.alive s.cons.size 1
                lits := s.lits ++ (ts.toList.map Prod.snd).toArray
                coeffs := s.coeffs ++ (ts.toList.map Prod.fst).toArray
                slack := s.slack.push 0
                rootReason := EState.setPush s.rootReason s.cons.size 0
                occ := if (!cl && decide (0 < d)) = true then
                    occFold s.cons.size ts.toList s.occ else s.occ }, s.cons.size) := by
  unfold EState.pushCons
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, pure_bind, ← Array.foldl_toList,
    fold_lits, fold_occ]
  split <;> rfl

private theorem setPush_get (b : ByteArray) {i : ℕ} (j : ℕ) (v : UInt8) (hi : i ≤ b.size) :
    (EState.setPush b i v).get! j = if j = i then v else b.get! j := by
  unfold EState.setPush
  split <;> grind

private theorem le_setPush_size (b : ByteArray) {i : ℕ} (v : UInt8) (hi : i ≤ b.size) :
    i + 1 ≤ (EState.setPush b i v).size := by
  unfold EState.setPush
  split <;> simp <;> omega

@[local simp, local grind =]
private theorem getElem!_append {α : Type} [Inhabited α] (a b : Array α) (k : ℕ) :
    (a ++ b)[k]! = if k < a.size then a[k]! else b[k - a.size]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  by_cases hk : k < a.size
  · simp [hk, Array.getElem?_append_left]
  · simp [hk, Array.getElem?_append_right (Nat.le_of_not_lt hk)]

private theorem stored_new (s : EState) (ts : Array (ℕ × ℕ)) (r : CRec)
    (hst : r.start = s.lits.size) (hsz : r.size = ts.size) (hc : s.coeffs.size = s.lits.size) :
    stored (s.lits ++ (ts.toList.map Prod.snd).toArray)
      (s.coeffs ++ (ts.toList.map Prod.fst).toArray) r = ts.toList ∧
    scodes (s.lits ++ (ts.toList.map Prod.snd).toArray) r = ts.toList.map Prod.snd := by
  have hst' : stored (s.lits ++ (ts.toList.map Prod.snd).toArray)
      (s.coeffs ++ (ts.toList.map Prod.fst).toArray) r = ts.toList := by
    apply List.ext_getElem (by simp [stored, hsz])
    intro k h1 h2
    simp only [stored, List.getElem_map, List.getElem_range, hst, getElem!_append, hc,
      Nat.not_lt.2 (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
    have hk : k < ts.size := by simpa [stored, hsz] using h1
    simp [hk]
  refine ⟨hst', ?_⟩
  rw [scodes_eq_map_stored _ (s.coeffs ++ (ts.toList.map Prod.fst).toArray) r, hst']

/-- The postcondition of `pushCons`: the new record takes index `s.cons.size`, only the constraint
and occurrence arrays change, the structural invariant holds for the updated database, and the
occurrence lists have only the new record's pairs appended. -/
private structure PushOut (s : EState) (G : ℕ → Option PBConstr) (ts : Array (ℕ × ℕ))
    (pc : PBConstr) (d : ℕ) (s0 : ℤ) (cl : Bool) (hh : Hint) (r : EState × ℕ) : Prop where
  idx : r.2 = s.cons.size
  frame : ∃ alive lits coeffs slack rootReason occ,
    r.1 = { s with cons := s.cons.push (CRec.mk s.lits.size ts.size d s0 cl hh)
                   cpos := s.cpos.push s.lits.size
                   alive, lits, coeffs, slack, rootReason, occ }
  core : InvCore r.1 (Function.update G s.cons.size (some pc))
  slack_old : ∀ c, c < s.cons.size → r.1.slack[c]! = s.slack[c]!
  stored_perm : ((stored r.1.lits r.1.coeffs r.1.cons[r.2]!).map
    fun p => (p.1, dec s.vars p.2)).Perm (posTerms pc)
  not_watched : ∀ ℓ : ℕ, r.2 ∉ r.1.watches[ℓ]!
  rr_old : ∀ j, j ≠ s.cons.size → r.1.rootReason.get! j = s.rootReason.get! j
  occ_ext : ∀ ℓ : ℕ, ∃ B : List (ℕ × ℕ), r.1.occ[ℓ]!.toList = s.occ[ℓ]!.toList ++ flatL B ∧
    (∀ p ∈ B, p.1 = s.cons.size) ∧
    B.length = if (!cl && decide (0 < d)) = true then (ts.toList.filter (·.2 == ℓ)).length
      else 0

private theorem PushOut.rec_eq {s : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint} {r : EState × ℕ}
    (hp : PushOut s G ts pc d s0 cl hh r) :
    r.1.cons[s.cons.size]! = ⟨s.lits.size, ts.size, d, s0, cl, hh⟩ := by
  obtain ⟨_, _, _, _, _, _, e⟩ := hp.frame
  rw [e, getElem!_push]
  simp

private theorem PushOut.cons_push {s : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint} {r : EState × ℕ}
    (hp : PushOut s G ts pc d s0 cl hh r) :
    r.1.cons = s.cons.push r.1.cons[s.cons.size]! := by
  obtain ⟨_, _, _, _, _, _, e⟩ := hp.frame
  rw [hp.rec_eq, e]

private theorem PushOut.static_eq {s : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint} {r : EState × ℕ}
    (hp : PushOut s G ts pc d s0 cl hh r) :
    r.1.vars = s.vars ∧ r.1.asg = s.asg ∧ r.1.roots = s.roots ∧ r.1.dirty = s.dirty ∧
      r.1.rootLen = s.rootLen ∧ r.1.rootConflict = s.rootConflict := by
  obtain ⟨_, _, _, _, _, _, e⟩ := hp.frame
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After a constraint is pushed, the slack counters of the others are still right. -/
private theorem PushOut.slack_but {s : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint} {r : EState × ℕ}
    (hp : PushOut s G ts pc d s0 cl hh r) (h : InvCore s G) (hs : SlackOk s G) :
    SlackOkBut r.1 (Function.update G s.cons.size (some pc)) s.cons.size := by
  obtain ⟨_, _, _, _, _, _, e⟩ := hp.frame
  refine slackOkBut_iff.2 fun c pc' hc hreg hne => ?_
  have hG : G c = some pc' := by simpa [Function.update, hne] using hc
  have hlt : c < s.cons.size := (h.live_pos hG).2
  have hcc : r.1.cons[c]! = s.cons[c]! := by simp [e, show c ≠ s.cons.size by omega]
  rw [hp.slack_old c hlt, slackOk_iff.1 hs c pc' hG (hcc ▸ hreg), e]

/-- Appending a new record at the end of `cons`, `cpos`, and `lits` preserves layout. -/
private theorem InvCore.layout_push {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (ts : Array (ℕ × ℕ)) (d : ℕ) (s0 : ℤ) (cl : Bool) (hh : Hint) :
    let cons' := s.cons.push (CRec.mk s.lits.size ts.size d s0 cl hh)
    let cpos' := s.cpos.push s.lits.size
    let lits' := s.lits ++ (ts.toList.map Prod.snd).toArray
    ∀ c, 1 ≤ c → c < cons'.size → cons'[c]!.start = cpos'[c]! ∧
      cons'[c]!.start + cons'[c]!.size =
        if c + 1 < cons'.size then cpos'[c + 1]! else lits'.size := by
  intro cons' cpos' lits' c h1 h2
  by_cases hc : c = s.cons.size
  · subst hc
    simp only [cons', cpos', lits', getElem!_push, Array.size_push, h.cpos_size]
    simp
  · have hc' : c < s.cons.size := by grind
    obtain ⟨l1, l2⟩ := h.layout c h1 hc'
    refine ⟨by simp [cons', cpos', hc, h.cpos_size, l1], ?_⟩
    simp only [cons', cpos', lits', Array.size_push, getElem!_push, hc, ↓reduceIte, h.cpos_size, l2]
    split_ifs <;> omega

/-- Appending terms preserves `stored` and `scodes` for every pre-existing live constraint. -/
private theorem stored_append_old {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {c : ℕ} {pc : PBConstr} (hc : G c = some pc) (ls cs : Array ℕ) :
    stored (s.lits ++ ls) (s.coeffs ++ cs) s.cons[c]! = stored s.lits s.coeffs s.cons[c]! ∧
      scodes (s.lits ++ ls) s.cons[c]! = scodes s.lits s.cons[c]! := by
  obtain ⟨h1, h2⟩ := h.live_pos hc
  have hend := range_end h.layout _ c rfl h1 h2
  exact stored_congr fun k _ _ => by grind [h.coeffs_size]

/-- Pushing a new record preserves `Rep` for all live constraints and establishes it for the new
record. -/
private theorem Rep.of_push {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {ts : Array (ℕ × ℕ)} {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint}
    (hts : (ts.toList.map fun p => (p.1, dec s.vars p.2)).Perm (posTerms pc))
    (hlt : ∀ p ∈ ts, p.2 < 2 * s.vars.size) (hd : d = pc.degree)
    (hcl : cl = true → 0 < pc.degree ∧ 2 ≤ ts.size ∧ (coeffSum pc.terms : ℤ) - pc.degree ≤ s0) :
    let cons' := s.cons.push (CRec.mk s.lits.size ts.size d s0 cl hh)
    let lits' := s.lits ++ (ts.toList.map Prod.snd).toArray
    let coeffs' := s.coeffs ++ (ts.toList.map Prod.fst).toArray
    ∀ c pc', Function.update G s.cons.size (some pc) c = some pc' →
      Rep s.vars lits' coeffs' cons'[c]! pc' := by
  intro cons' lits' coeffs' c pc' hc
  have hnew := stored_new s ts ⟨s.lits.size, ts.size, d, s0, cl, hh⟩ rfl rfl h.coeffs_size
  by_cases hci : c = s.cons.size
  · subst hci
    simp only [Function.update_self, Option.some.injEq] at hc
    subst hc
    simp only [cons', lits', coeffs', getElem!_push, ↓reduceIte]
    exact ⟨hd, fun ℓ hℓ => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hnew.2 ▸ hℓ)
        exact hlt q (by simpa using hq),
      by simpa [hnew.2, List.map_map, Function.comp_def] using hts.map Prod.snd,
      fun _ => hnew.1.symm ▸ hts, hcl⟩
  · simp only [Function.update, hci, dite_false] at hc
    obtain ⟨e1, e2⟩ := stored_append_old h hc _ _
    simpa [cons', hci] using rep_congr (h.rep c pc' hc) e1 e2

/-- Occurrence-list invariants after `pushCons` appends the new record's pairs. -/
private theorem pushCons_occ_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {ts : Array (ℕ × ℕ)} {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint}
    (hlt : ∀ p ∈ ts, p.2 < 2 * s.vars.size) :
    let cons' := s.cons.push (CRec.mk s.lits.size ts.size d s0 cl hh)
    let alive' := EState.setPush s.alive s.cons.size 1
    let lits' := s.lits ++ (ts.toList.map Prod.snd).toArray
    let coeffs' := s.coeffs ++ (ts.toList.map Prod.fst).toArray
    let occ' := if (!cl && decide (0 < d)) = true then occFold s.cons.size ts.toList s.occ
      else s.occ
    let B (ℓ : ℕ) : List (ℕ × ℕ) := if (!cl && decide (0 < d)) = true then
      (ts.toList.filter (·.2 == ℓ)).map (fun a => (s.cons.size, a.1)) else []
    (∀ ℓ : ℕ, occ'[ℓ]!.toList = s.occ[ℓ]!.toList ++ flatL (B ℓ)) ∧
    (∀ ℓ, ∀ p ∈ B ℓ, p.1 = s.cons.size) ∧
    (∀ ℓ : ℕ, occ'[ℓ]!.size % 2 = 0) ∧
    (∀ ℓ : ℕ, ∀ p ∈ pairsL occ'[ℓ]!.toList, p.1 < cons'.size ∧
      (alive'.get! p.1 ≠ 0 → reg cons'[p.1]! = true)) ∧
    (∀ c pc', Function.update G s.cons.size (some pc) c = some pc' → reg cons'[c]! = true →
      ∀ ℓ : ℕ, wsum c occ'[ℓ]! =
        (((stored lits' coeffs' cons'[c]!).filter (·.2 == ℓ)).map (·.1)).sum) := by
  intro cons' alive' lits' coeffs' occ' B
  have hB1 : ∀ ℓ p, p ∈ B ℓ → p.1 = s.cons.size := fun ℓ p hp => by
    simp only [B] at hp
    split at hp
    · exact (List.mem_map.1 hp).choose_spec.2 ▸ rfl
    · cases hp
  have hoccL : ∀ ℓ : ℕ, occ'[ℓ]!.toList = s.occ[ℓ]!.toList ++ flatL (B ℓ) := fun ℓ => by
    simp only [occ', B]
    split
    · exact occFold_get _ _ _ (fun a ha => h.occ_size ▸ hlt a (by simpa using ha)) ℓ
    · simp [flatL]
  have hnew := stored_new s ts ⟨s.lits.size, ts.size, d, s0, cl, hh⟩ rfl rfl h.coeffs_size
  refine ⟨hoccL, hB1, fun ℓ => by grind [Array.length_toList, hoccL ℓ, length_flatL, h.occ_even ℓ],
    ?_, ?_⟩
  · intro ℓ p hp
    rw [hoccL ℓ, pairsL_append _ (by simpa using h.occ_even ℓ)] at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨h1, h2⟩ := h.occ_name ℓ p hp
      refine ⟨by grind, fun ha => ?_⟩
      rw [setPush_get _ _ _ h.alive_size, ite_eq_right (by omega)] at ha
      simpa [cons', show p.1 ≠ s.cons.size by omega] using h2 ha
    · simp only [B] at hp
      split at hp
      · rename_i hreg
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
        exact ⟨by simp [cons'], fun _ => by simpa [cons', reg] using hreg⟩
      · cases hp
  · intro c pc' hc hreg ℓ
    rw [wsum_append (hoccL ℓ) (by simpa using h.occ_even ℓ)]
    by_cases hci : c = s.cons.size
    · subst hci
      simp only [cons', lits', coeffs', getElem!_push, ↓reduceIte, reg] at hreg ⊢
      rw [hnew.1, psum, List.filter_eq_nil_iff.2 fun q hq => by
        simpa [beq_iff_eq] using Nat.ne_of_lt (h.occ_name ℓ q hq).1]
      simp [B, psum, hreg, List.filter_map, Function.comp_def]
    · simp only [Function.update, hci, dite_false] at hc
      simp only [cons', getElem!_push, hci, ↓reduceIte] at hreg ⊢
      rw [(stored_append_old h hc _ _).1, ← h.occ_exact c pc' hc hreg ℓ]
      simp [wsum, psum, (List.filter_eq_nil_iff (l := B ℓ) (p := (·.1 == c))).2
        fun q hq => by grind [hB1 ℓ q hq]]

private theorem pushCons_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {ts : Array (ℕ × ℕ)} {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint}
    (hts : (ts.toList.map fun p => (p.1, dec s.vars p.2)).Perm (posTerms pc))
    (hlt : ∀ p ∈ ts, p.2 < 2 * s.vars.size) (hd : d = pc.degree)
    (hcl : cl = true → 0 < pc.degree ∧ 2 ≤ ts.size ∧ (coeffSum pc.terms : ℤ) - pc.degree ≤ s0) :
    PushOut s G ts pc d s0 cl hh (s.pushCons ts d s0 cl hh) := by
  rw [pushCons_eq]
  have hnew := stored_new s ts ⟨s.lits.size, ts.size, d, s0, cl, hh⟩ rfl rfl h.coeffs_size
  obtain ⟨hoccL, hB1, hoe, hon, hox⟩ := pushCons_occ_inv (pc := pc) (s0 := s0) (hh := hh) h hlt
  refine ⟨rfl, ⟨_, _, _, _, _, _, rfl⟩, ?_,
    fun c hc => by simp [h.slack_size, show c ≠ s.cons.size by omega],
    by simpa [hnew.1] using hts,
    fun ℓ hm => Nat.ne_of_lt (h.watch_name ℓ _ hm).1 rfl,
    fun j hj => by rw [setPush_get _ _ _ h.rr_size, ite_eq_right hj],
    fun ℓ => ⟨_, hoccL ℓ, hB1 ℓ, by split <;> simp⟩⟩
  exact { h with
    occ_size := by split <;> simp [occFold_size, h.occ_size]
    cons_pos := by simp
    cpos_size := by simp [h.cpos_size]
    slack_size := by simp [h.slack_size]
    alive_size := by simpa only [Array.size_push] using le_setPush_size s.alive 1 h.alive_size
    rr_size := by simpa only [Array.size_push] using le_setPush_size s.rootReason 0 h.rr_size
    coeffs_size := by simp [h.coeffs_size]
    layout := h.layout_push ts d s0 cl hh
    alive0 := by
      rw [setPush_get _ _ _ h.alive_size, ite_eq_right (Nat.ne_of_lt h.cons_pos)]
      exact h.alive0
    live := fun c => by
      rw [Function.update_apply, setPush_get _ _ _ h.alive_size]
      by_cases hc : c = s.cons.size
      · subst hc
        simp
      · simp only [hc, ↓reduceIte, Array.size_push, h.live c]
        exact and_congr_left' (by omega)
    rep := Rep.of_push h hts hlt hd hcl
    occ_even := hoe
    occ_name := hon
    occ_exact := hox
    watch_name := fun ℓ c hc =>
      let ⟨h1, h2⟩ := h.watch_name ℓ c hc
      ⟨by grind, by simpa [Nat.ne_of_lt h1] using h2⟩
    watch_count := fun c pc' hc hcl' ℓ => by
      by_cases hci : c = s.cons.size
      · subst hci
        simp [Array.count_eq_zero_of_not_mem fun hm => Nat.ne_of_lt (h.watch_name ℓ _ hm).1 rfl]
      · simp only [Function.update, hci, dite_false] at hc
        obtain ⟨h1, h2⟩ := h.live_pos hc
        simp only [getElem!_push, hci, ↓reduceIte] at hcl' ⊢
        have hsz2 := ((h.rep c pc' hc).clause hcl').2.1
        have he := range_end h.layout _ c rfl h1 h2
        simpa [show s.cons[c]!.start < s.lits.size by omega,
          show s.cons[c]!.start + 1 < s.lits.size by omega] using h.watch_count c pc' hc hcl' ℓ
    roots := fun i hi =>
      let ⟨h1, h2⟩ := h.roots i hi
      ⟨by grind, by simpa [Nat.ne_of_lt h1] using h2⟩ }

/-! ### Initial check and propagation of a fresh constraint -/

/-- One step of the loop of `checkFresh` choosing the watches of a clause, on its term array. -/
private def cfStep (V : ByteArray) (p : ℕ) (st : Array ℕ × ℕ) (k : ℕ) : Array ℕ × ℕ :=
  if (decide (st.2 < 2) && litVal V st.1[p + k]! != 2) = true then
    (st.1.swapIfInBounds (p + st.2) (p + k), st.2 + 1) else st

private theorem cf_forIn (p : ℕ) (l : List ℕ) (st : EState × ℕ) :
    forIn (m := Id) l st (fun k (st : EState × ℕ) =>
      if (decide (st.2 < 2) && litVal st.1.asg.value st.1.lits[p + k]! != 2) = true then
        pure (ForInStep.yield
          ({ st.1 with lits := st.1.lits.swapIfInBounds (p + st.2) (p + k) }, st.2 + 1))
      else pure (ForInStep.yield (st.1, st.2))) =
      pure ({ st.1 with lits := (l.foldl (cfStep st.1.asg.value p) (st.1.lits, st.2)).1 },
        (l.foldl (cfStep st.1.asg.value p) (st.1.lits, st.2)).2) := by
  rw [forIn_ite_yield]
  congr 1
  induction l generalizing st with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldl_cons, cfStep]
    split_ifs <;> simpa using ih _

/-- The invariant of the watch-selection loop of `checkFresh` after `k` positions, from the term
array `L0`: only positions `[p, p + k)` moved, and among themselves; the first `j` hold literals
that are not false, and if `j < 2` the others are false. -/
private structure CfInv (V : ByteArray) (L0 : Array ℕ) (p k : ℕ) (st : Array ℕ × ℕ) :
    Prop where
  size : st.1.size = L0.size
  out : ∀ q, (q < p ∨ p + k ≤ q) → st.1[q]! = L0[q]!
  perm : (seg st.1 p k).Perm (seg L0 p k)
  jle : st.2 ≤ k ∧ st.2 ≤ 2
  nf : ∀ t, t < st.2 → litVal V st.1[p + t]! ≠ 2
  fl : st.2 < 2 → ∀ t, st.2 ≤ t → t < k → litVal V st.1[p + t]! = 2

private theorem cfInv_step {V : ByteArray} {L0 : Array ℕ} {p k : ℕ} {st : Array ℕ × ℕ}
    (hk : p + k < L0.size) (hI : CfInv V L0 p k st) :
    CfInv V L0 p (k + 1) (cfStep V p st k) := by
  obtain ⟨L, j⟩ := st
  obtain ⟨hsz, hout, hperm, ⟨hjk, hj2⟩, hnf, hfl⟩ := hI
  dsimp only at hsz hout hperm hjk hj2 hnf hfl
  have hpk : (seg L p (k + 1)).Perm (seg L0 p (k + 1)) := by
    rw [seg_succ, seg_succ, hout _ (Or.inr le_rfl)]
    exact hperm.append_right _
  unfold cfStep
  by_cases hc : (decide (j < 2) && litVal V L[p + k]! != 2) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨hj, hnk⟩ := hc
    refine ⟨by simp [hsz], fun q hq => by grind [hout q (by omega)],
      (seg_swap (lits := L) (p := p) (n := k + 1) (x := j) (y := k)
        (by omega) (by omega) (by omega)).trans hpk,
      ⟨by omega, by omega⟩, fun t ht => by
        by_cases htj : t = j
        · grind
        · grind [hnf t (by omega)],
      fun hj1 t ht1 ht2 => by
        obtain rfl : j = 0 := by omega
        by_cases htk : t = k
        · grind [hfl (by omega) 0 le_rfl (by omega)]
        · grind [hfl (by omega) t (by omega) (by omega)]⟩
  · rw [ite_eq_right hc]
    refine ⟨hsz, fun q hq => hout q (by omega), hpk, ⟨by omega, hj2⟩, hnf, fun hj t ht1 ht2 => ?_⟩
    by_cases htk : t = k
    · subst htk
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and,
        Decidable.not_not] at hc
      exact hc hj
    · exact hfl hj t ht1 (by omega)

private theorem cfInv_fold {V : ByteArray} {L0 : Array ℕ} {p : ℕ} :
    ∀ k, p + k ≤ L0.size →
      CfInv V L0 p k ((List.range k).foldl (cfStep V p) (L0, 0))
  | 0, _ => ⟨rfl, fun _ _ => rfl, List.Perm.refl _, ⟨le_refl _, Nat.zero_le 2⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact cfInv_step (by omega) (cfInv_fold k (by omega))

/-- Building `PropOut` from a state `s1` sharing `s`'s static fields, assignment, and occurrence
lists, optionally advancing the assignment along forced propagations. -/
private theorem propOut_of_step {s s1 : EState} {G : ℕ → Option PBConstr} {cf : Option ℕ}
    {a' : Asg}
    (hfr : ∃ lits watches slack, s1 = { s with lits, watches, slack })
    (hI : InvCore s1 G) (hS : SlackOk s1 G) (hap : AsgProgress s.vars G s.asg a')
    (hcf : ConflOk s.vars G a'.trail cf) : PropOut s G ({ s1 with asg := a' }, cf) := by
  obtain ⟨lits, watches, slack, rfl⟩ := hfr
  obtain ⟨hI', hS'⟩ := InvCore.asg_ext hI hS hap.ok hap.ext
  exact ⟨⟨_, _, _, _, _, _, rfl⟩, hI', hS', hap.ext, hap.chain, OccFiltered.refl _ _, hcf⟩

/-- Clause branch of `checkFresh_spec`: watch selection, conflict detection, and unit forcing. -/
private theorem checkFresh_clause {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    {X : ℤ} {L : Array ℕ} {j : ℕ}
    (h : InvCore s G) (hs : SlackOkBut s G i) (hG : G i = some pc)
    (hcl : s.cons[i]!.clause = true) (hw : ∀ ℓ : ℕ, i ∉ s.watches[ℓ]!)
    (hanti : VeriPB.slack (tlits s.vars s.asg.trail s.asg.trail.size) pc ≤ X)
    (hF : CfInv s.asg.value s.lits s.cons[i]!.start s.cons[i]!.size (L, j)) :
    let s1 : EState := { s with
      lits := L
      watches := (s.watches.modify L[s.cons[i]!.start]! (·.push i)).modify
        L[s.cons[i]!.start + 1]! (·.push i) }
    PropOut s G (if X < 0 then (s1, some i)
      else if (j == 1 && litVal s.asg.value L[s.cons[i]!.start]! == 0) = true then
        ({ s1 with asg := s.asg.assign L[s.cons[i]!.start]! i }, none)
      else (s1, none)) := by
  intro s1
  obtain ⟨hLsz, hLout, hLperm, hjle, hLnf, hLfl⟩ := hF
  dsimp only at hLsz hLout hLperm hjle hLnf hLfl
  obtain ⟨_, hsz2, _⟩ := (h.rep i pc hG).clause hcl
  have hpL := lits_perm_live h h.rep hG hcl hLperm hLout
  have hrepL := hpL.rep i pc hG
  have hw0 : L[s.cons[i]!.start]! < 2 * s.vars.size :=
    hrepL.lt _ (by
      simpa using mem_seg (L := L) (p := s.cons[i]!.start) (k := s.cons[i]!.size) (t := 0)
        (by omega))
  have hL : InvCore { s with lits := L } G := {
    h with
    coeffs_size := h.coeffs_size.trans hLsz.symm
    layout := fun c h1 h2 => by simpa [hLsz] using h.layout c h1 h2
    rep := hpL.rep
    occ_exact := fun c pc' hc hreg ℓ => by
      dsimp only
      rw [hpL.stored_nonclause c pc' hc (reg_clause_false hreg)]
      exact h.occ_exact c pc' hc hreg ℓ
    watch_count := fun c pc' hc hcl' ℓ => by
      by_cases hci : c = i
      · subst hci
        simp [Array.count_eq_zero_of_not_mem (hw ℓ)]
      · obtain ⟨ew0, ew1⟩ := hpL.watches_other c pc' hc hcl' hci
        simpa [ew0, ew1] using h.watch_count c pc' hc hcl' ℓ }
  have hinv : InvCore s1 G := hL.watch_new hG hcl hw
  have hslk : SlackOk s1 G := (hs.of_not_reg (reg_of_clause hcl)).of_eq
  by_cases hX0 : X < 0
  · rw [ite_eq_left hX0]
    exact propOut_of_step ⟨_, _, _, rfl⟩ hinv hslk (AsgProgress.refl h.asg)
      (ConflOk.some hG (by omega))
  rw [ite_eq_right hX0]
  by_cases hu : (j == 1 && litVal s.asg.value L[s.cons[i]!.start]! == 0) = true
  · rw [ite_eq_left hu]
    obtain ⟨hj1, h0⟩ : j = 1 ∧ litVal s.asg.value L[s.cons[i]!.start]! = 0 := by
      simpa [Bool.and_eq_true, beq_iff_eq] using hu
    have hf : (scodes L s.cons[i]!).filter (fun ℓ => s.asg.value.get! ℓ != 2) =
        [L[s.cons[i]!.start]!] := by
      rw [scodes_filter (by omega) fun k' h1 h2 => by
        simpa [litVal] using hLfl (by omega) k' (by omega) h2]
      have hnf0 : litVal s.asg.value L[s.cons[i]!.start]! ≠ 2 := by simpa using hLnf 0 (by omega)
      simp [show (s.asg.value.get! L[s.cons[i]!.start]! != 2) = true by simpa [litVal] using hnf0]
    exact propOut_of_step ⟨_, _, _, rfl⟩ hinv hslk
      (AsgProgress.assign h.asg hw0 h0 hG (forces_iff.2 ⟨h.asg.not_mem_of_zero h.nodup hw0 h0,
        slack_one h.nodup h.asg hrepL hf (hrepL.clause hcl).1⟩)) ConflOk.none
  · rw [ite_eq_right hu]
    exact propOut_of_step ⟨_, _, _, rfl⟩ hinv hslk (AsgProgress.refl h.asg) ConflOk.none

private theorem checkFresh_spec {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (h : InvCore s G) (hs : SlackOkBut s G i) (hG : G i = some pc)
    (hal : ((stored s.lits s.coeffs s.cons[i]!).map fun p => (p.1, dec s.vars p.2)).Perm
      (posTerms pc))
    (hw : ∀ ℓ : ℕ, i ∉ s.watches[ℓ]!) : PropOut s G (s.checkFresh i) := by
  have hl := h.live_pos hG
  have hrep := h.rep i pc hG
  have hsl := freshSlack_eq h hal hrep.lt hrep.degree
  have hanti :=
    slack_anti (tlits_take_sub (vars := s.vars) (trail := s.asg.trail) (k := s.qhead)) pc
  unfold EState.checkFresh
  simp only [Id.run]
  rw [hsl]
  generalize hX : VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc = X at hanti ⊢
  split
  · rename_i hcl
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', cf_forIn, pure_bind,
      show [:s.cons[i]!.size].size = s.cons[i]!.size by simp [Std.Legacy.Range.size],
      ← List.range_eq_range']
    have hF := cfInv_fold (V := s.asg.value) (L0 := s.lits) (p := s.cons[i]!.start)
      s.cons[i]!.size (range_end h.layout _ i rfl hl.1 hl.2)
    generalize List.foldl (cfStep s.asg.value s.cons[i]!.start) (s.lits, 0)
      (List.range s.cons[i]!.size) = F at hF ⊢
    obtain ⟨L, j⟩ := F
    exact checkFresh_clause h hs hG hcl hw hanti hF
  · rename_i hcl
    have hcl' : s.cons[i]!.clause = false := by simpa using hcl
    have hinv : InvCore { s with slack := s.slack.set! i X } G :=
      { h with slack_size := by simp [h.slack_size] }
    have hslk := hX ▸ hs.set hG (h.slack_size ▸ hl.2)
    split
    · rename_i hneg
      exact propOut_of_step ⟨_, _, _, rfl⟩ hinv hslk (AsgProgress.refl h.asg)
        (ConflOk.some hG (by omega))
    · exact propOut_of_step ⟨_, _, _, rfl⟩ hinv hslk
        (propagatePB_spec (G := G) (sl := X) h.nodup h.asg hrep hcl' hG (by omega)) ConflOk.none

/-- **Propagating a new constraint** from scratch, then the database, keeps the invariant. -/
theorem propagateFresh_spec {s : EState} {G : ℕ → Option PBConstr} {i : ℕ}
    {pc : PBConstr} (h : InvCore s G) (hs : SlackOkBut s G i) (hG : G i = some pc)
    (hal : ((stored s.lits s.coeffs s.cons[i]!).map fun p => (p.1, dec s.vars p.2)).Perm
      (posTerms pc))
    (hw : ∀ ℓ : ℕ, i ∉ s.watches[ℓ]!) : PropOut s G (s.propagateFresh i) := by
  have h4 := checkFresh_spec h hs hG hal hw
  unfold EState.propagateFresh
  rcases hq : s.checkFresh i with ⟨s₄, cf⟩
  rw [hq] at h4
  cases cf with
  | some k => exact h4
  | none => exact h4.trans (propagate_spec h4.core h4.slack)

/-! ### Combined `codes` + `pushCons` contract -/

/-- The occurrence lists after a constraint is pushed and propagation has run: the old pairs, of
which only those of dead constraints may be gone, then the pairs of the pushed constraint. -/
private theorem occ_split {s₂ s₃ X : EState} {G : ℕ → Option PBConstr} (hI₂ : InvCore s₂ G)
    {ts : Array (ℕ × ℕ)} {d : ℕ}
    (hocc₃ : ∀ ℓ : ℕ, ∃ B : List (ℕ × ℕ), s₃.occ[ℓ]!.toList = s₂.occ[ℓ]!.toList ++ flatL B ∧
      (∀ p ∈ B, p.1 = s₂.cons.size) ∧
      B.length = if (!false && decide (0 < d)) = true then (ts.toList.filter (·.2 == ℓ)).length
        else 0)
    (hal : s₃.alive.get! s₂.cons.size ≠ 0) (hX : OccFiltered s₃.alive s₃.occ X.occ) :
    ∀ ℓ : ℕ, ∃ PA PB : List (ℕ × ℕ), X.occ[ℓ]!.toList = flatL (PA ++ PB) ∧
      (∀ p ∈ PA, p.1 ≠ s₂.cons.size) ∧ (∀ p ∈ PB, p.1 = s₂.cons.size) ∧
      PB.length = if 0 < d then (ts.toList.filter (·.2 == ℓ)).length else 0 := fun ℓ => by
  obtain ⟨B, h1, h2, h3⟩ := hocc₃ ℓ
  have hP : ∀ p ∈ pairsL s₂.occ[ℓ]!.toList, p.1 ≠ s₂.cons.size := fun p hp =>
    Nat.ne_of_lt (hI₂.occ_name ℓ p hp).1
  have h3' : B.length = if 0 < d then (ts.toList.filter (·.2 == ℓ)).length else 0 := by
    rw [h3]
    simp
  have hs3 : s₃.occ[ℓ]!.toList = flatL (pairsL s₂.occ[ℓ]!.toList ++ B) := by
    rw [h1, flatL_append, flatL_pairsL _ ((Array.length_toList).symm ▸ hI₂.occ_even ℓ)]
  rcases occFiltered_iff.1 hX ℓ with hx | hx
  · exact ⟨_, B, by rw [hx, hs3], hP, h2, h3'⟩
  · refine ⟨(pairsL s₂.occ[ℓ]!.toList).filter fun p => s₃.alive.get! p.1 != 0, B, ?_,
      fun p hp => hP p (List.mem_of_mem_filter hp), h2, h3'⟩
    rw [hx, hs3, pairsL_flatL, List.filter_append]
    congr 2
    exact List.filter_eq_self.2 fun p hp => by
      rw [h2 p hp]
      simpa using hal

/-- The postcondition of encoding (`codes`) and pushing (`pushCons`) a constraint `pc`,
re-indexed directly to `s.cons.size` for `add_spec` and `rupHints_spec`. -/
structure AddedCons (s s₂ : EState) (G : ℕ → Option PBConstr) (ts : Array (ℕ × ℕ))
    (pc : PBConstr) (cl : Bool) (hh : Hint) (i : ℕ) : Prop where
  idx : i = s.cons.size
  vars_pre : s.vars.toList <+: s₂.vars.toList
  asg_ext : AsgExt s.asg s₂.asg
  trail_eq : s₂.asg.trail = s.asg.trail
  cons_push : s₂.cons = s.cons.push s₂.cons[s.cons.size]!
  rec_fields : s₂.cons[s.cons.size]!.degree = pc.degree ∧ s₂.cons[s.cons.size]!.clause = cl ∧
    s₂.cons[s.cons.size]!.hint = hh
  core : InvCore s₂ (Function.update G s.cons.size (some pc))
  slack_but : SlackOkBut s₂ (Function.update G s.cons.size (some pc)) s.cons.size
  stored_perm : ((stored s₂.lits s₂.coeffs s₂.cons[s.cons.size]!).map
    fun p => (p.1, dec s₂.vars p.2)).Perm (posTerms pc)
  not_watched : ∀ ℓ : ℕ, s.cons.size ∉ s₂.watches[ℓ]!
  rr_old : ∀ j, j ≠ s.cons.size → s₂.rootReason.get! j = s.rootReason.get! j
  static : s₂.roots = s.roots ∧ s₂.dirty = s.dirty ∧ s₂.rootLen = s.rootLen ∧
    s₂.rootConflict = s.rootConflict
  terms_lt : ∀ p ∈ ts, p.2 < 2 * s₂.vars.size
  occ_split : ∀ {X : EState}, cl = false → OccFiltered s₂.alive s₂.occ X.occ →
    ∀ ℓ : ℕ, ∃ PA PB : List (ℕ × ℕ), X.occ[ℓ]!.toList = flatL (PA ++ PB) ∧
      (∀ p ∈ PA, p.1 ≠ s.cons.size) ∧ (∀ p ∈ PB, p.1 = s.cons.size) ∧
      PB.length = if 0 < pc.degree then (ts.toList.filter (·.2 == ℓ)).length else 0

theorem codes_pushCons_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (pc : PBConstr) (s0 : Array (ℕ × ℕ) → ℤ) (cl : Array (ℕ × ℕ) → Bool)
    (hh : Hint)
    (hcl : ∀ {vars : Array ℕ} {ts : Array (ℕ × ℕ)},
      (ts.toList.map fun p => (p.1, dec vars p.2)).Perm (posTerms pc) → cl ts = true →
      0 < pc.degree ∧ 2 ≤ ts.size ∧ (coeffSum pc.terms : ℤ) - pc.degree ≤ s0 ts) :
    let cd := s.codes pc
    let r := cd.1.pushCons cd.2 pc.degree (s0 cd.2) (cl cd.2) hh
    AddedCons s r.1 G cd.2 pc (cl cd.2) hh r.2 := by
  have hcodes := codes_spec h hs pc
  rcases hcd : s.codes pc with ⟨s₁, ts⟩
  rw [hcd] at hcodes
  dsimp only at hcodes ⊢
  obtain ⟨hv, hperm, hlt⟩ := hcodes
  obtain ⟨hcs, htr1, hrr1, hrl1, hrc1, hd1, ho1⟩ := hv.static_eq
  have hpush := pushCons_spec (hh := hh) hv.core hperm hlt rfl (hcl hperm)
  rcases hpc : s₁.pushCons ts pc.degree (s0 ts) (cl ts) hh with ⟨s₂, i⟩
  rw [hpc] at hpush
  dsimp only at hpush ⊢
  have hi : i = s.cons.size := hpush.idx.trans (congrArg Array.size hcs)
  have hrec := hcs ▸ hpush.rec_eq
  obtain ⟨hv21, ha21, ho21, hd21, hrl21, hrc21⟩ := hpush.static_eq
  have hI₂ : InvCore s₂ (Function.update G s.cons.size (some pc)) := hcs ▸ hpush.core
  refine ⟨hi, hv21 ▸ hv.vars_pre, ha21 ▸ hv.asg_ext, by rw [ha21, htr1], hcs ▸ hpush.cons_push,
    hrec ▸ ⟨rfl, rfl, rfl⟩, hI₂, hcs ▸ hpush.slack_but hv.core hv.slack,
    hv21 ▸ hi ▸ hpush.stored_perm, hi ▸ hpush.not_watched,
    fun j hj => by rw [hpush.rr_old j (hcs.symm ▸ hj), hrr1],
    ⟨ho21.trans ho1, hd21.trans hd1, hrl21.trans hrl1, hrc21.trans hrc1⟩,
    fun p hp => hv21 ▸ hlt p hp, fun {X} hclf hX =>
      hcs ▸ occ_split (X := X) hv.core (by simpa [hclf] using hpush.occ_ext)
        (hcs.symm ▸ ((hI₂.live _).1 (by simp)).2) hX⟩

end Cslib.Logic.PL.VeriPB.Elab.Sound

end
