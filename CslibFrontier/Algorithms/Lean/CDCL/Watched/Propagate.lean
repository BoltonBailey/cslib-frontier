/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Watched.Core

/-! # Watched-literal unit propagation

Visiting watch lists and draining the propagation queue for `WExec`: `WExec.ProcInv`, watcher
transitions (`putBack`, `skip`, `keep`, `drop`, `move`, `unit`, `conflict_clause`, `restore_inv`),
and the executable propagation loops `WExec.processFrom` and `WExec.processQueue`.
-/

public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Algorithms.WordRAM.ClauseCode (litCode litCode_injective)

variable {φ : CNF ℕ}

/-- The invariant while visiting the watch list of `t.negate`, with watchers `L` pending. -/
structure WExec.ProcInv (S : WExec φ) (t : Literal ℕ) (L : List Watcher) : Prop where
  exec : S.exec.Inv
  sound : ∀ e ∈ S.store.clauses, ∃ c, (e.1, c) ∈ S.exec.db ∧ ∀ l, l ∈ e.2.toList ↔ l ∈ c
  nodup : ∀ e ∈ S.store.clauses, e.2.toList.Nodup
  long : ∀ e ∈ S.store.clauses, 2 ≤ e.2.size
  covers : ∀ e ∈ S.exec.db, 2 ≤ e.2.dedup.length →
    ∃ e' ∈ S.store.clauses, e'.1 = e.1 ∧ ∀ l, l ∈ e'.2.toList ↔ l ∈ e.2
  listed : ∀ (k : ℕ) (hk : k < S.store.clauses.size), ∀ w ∈ S.store.clauses[k].2.toList.take 2,
    k ∈ clauseIds (watchList S.store.watches (litCode w)) ∨
      (w = t.negate ∧ k ∈ clauseIds L)
  blocker_mem : ∀ i, ∀ x ∈ watchList S.store.watches i,
    ∃ (hk : x.clause < S.store.clauses.size), x.blocker ∈ S.store.clauses[x.clause].2.toList
  pending : ∀ x ∈ L,
    ∃ (hk : x.clause < S.store.clauses.size), x.blocker ∈ S.store.clauses[x.clause].2.toList
  visited : ∀ k ∈ clauseIds (watchList S.store.watches (litCode t.negate)),
    ∀ (hk : k < S.store.clauses.size), ∃ b ∈ S.store.clauses[k].2.toList, b ∈ Trail.lits S.M
  covered : ∀ e ∈ S.store.clauses, ∀ w₁ w₂ rest, e.2.toList = w₁ :: w₂ :: rest →
    Processed S.M S.queue w₁.negate → Processed S.M S.queue w₂.negate →
    ∃ b ∈ e.2.toList, Supported S.M b w₁ w₂
  short_mem : ∀ e ∈ S.short, e ∈ S.exec.db
  short_covers : ∀ e ∈ S.exec.db, e.2.dedup.length < 2 → e ∈ S.short
  queue_nodup : S.queue.Nodup
  queue_trail : ∀ x ∈ S.queue, x ∈ Trail.lits S.M
  queue_above : ∀ x ∈ S.queue, ∀ N d M₀, S.M = N ++ ⟨d, true⟩ :: M₀ → x ∉ Trail.lits M₀
  t_mem : t ∈ S.queue
  t_head : S.exec.tr.lit S.qhead = t
  order : S.opts.vsids = true → S.OrderInv
  assign : S.assign.Agrees S.M
  occurs : ∀ v, S.occurs.assigned v = true ↔ v ∈ S.exec.clauses.vars

/-- Starting to process `t`: its negation's watch list is emptied and becomes the list to visit. -/
@[expose] def WExec.start (S : WExec φ) (t : Literal ℕ) : WExec φ :=
  { S with
    store := { S.store with watches := setWatch S.store.watches (negKey t) #[] }
    stats := S.stats.propagation }

theorem WExec.start_procInv {S : WExec φ} (h : S.Inv) {t : Literal ℕ} (ht : t ∈ S.queue)
    (hth : S.exec.tr.lit S.qhead = t) :
    (S.start t).ProcInv t (watchList S.store.watches (litCode t.negate)) :=
  ⟨h.exec, h.store.sound, h.store.nodup, h.store.long, h.store.covers,
    fun k hk w hw => by
      simp only [WExec.start, ← litCode_negate, watchList_setWatch]
      exact if hw' : w = t.negate then .inr ⟨hw', hw' ▸ h.store.listed k hk w hw⟩
        else .inl (by
          simpa only [litCode_injective.ne hw', ↓reduceIte] using h.store.listed k hk w hw),
    fun i x hx => by
      simp only [WExec.start, ← litCode_negate, watchList_setWatch] at hx
      split at hx
      · simp [unpackWatchers] at hx
      · exact h.store.blocker_mem i x hx,
    fun _ => h.store.blocker_mem _ _,
    fun _ hk => by simp [WExec.start, ← litCode_negate, unpackWatchers] at hk,
    h.store.covered, h.short_mem, h.short_covers, h.queue_nodup, h.queue_trail, h.queue_above,
    ht, hth, h.order, h.assign, h.occurs⟩

/-- Finishing the processing of `t`: the head moves past it. -/
@[expose] def WExec.finish (S : WExec φ) (_t : Literal ℕ) : WExec φ :=
  { S with qhead := S.qhead + 1 }

/-- Finishing the head of the queue removes it. -/
theorem WExec.queue_finish {S : WExec φ} {t : Literal ℕ} (ht : t ∈ S.queue)
    (hth : S.exec.tr.lit S.qhead = t) : (S.finish t).queue = S.queue.erase t := by
  rw [WExec.queue_of_lt (WExec.lt_of_mem_queue ht), hth, List.erase_cons_head]
  rfl

theorem WExec.finish_inv {S : WExec φ} {t : Literal ℕ} (h : S.ProcInv t []) :
    (S.finish t).Inv ∧ (S.finish t).measure < S.measure := by
  have hfq := WExec.queue_finish h.t_mem h.t_head
  have hsupp {k} (hk : k < S.store.clauses.size) {w₁ w₂ rest}
      (hc : S.store.clauses[k].2.toList = w₁ :: w₂ :: rest) (hwt : w₁.negate = t ∨ w₂.negate = t) :
      ∃ b ∈ S.store.clauses[k].2.toList, Supported S.M b w₁ w₂ := by
    have hw : t.negate ∈ S.store.clauses[k].2.toList.take 2 := by
      rcases hwt with rfl | rfl <;> simp [hc, negate_negate]
    obtain ⟨b, hb, hbM⟩ := h.visited k ((h.listed k hk t.negate hw).resolve_right (by simp)) hk
    exact ⟨b, hb, hbM, fun N d M₀ hN h₁ h₂ =>
      absurd (by rcases hwt with rfl | rfl <;> assumption) (h.queue_above t h.t_mem N d M₀ hN)⟩
  refine ⟨⟨h.exec, ⟨h.sound, h.nodup, h.long, h.covers,
    fun k hk w hw => (h.listed k hk w hw).resolve_right (by simp), h.blocker_mem,
    fun e he w₁ w₂ rest hc h₁ h₂ => by
      rw [hfq] at h₁ h₂
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 he
      exact if h₁t : w₁.negate = t then hsupp hk hc (.inl h₁t)
        else if h₂t : w₂.negate = t then hsupp hk hc (.inr h₂t)
        else h.covered _ he w₁ w₂ rest hc
          ⟨h₁.1, fun hq => h₁.2 ((List.mem_erase_of_ne h₁t).2 hq)⟩
          ⟨h₂.1, fun hq => h₂.2 ((List.mem_erase_of_ne h₂t).2 hq)⟩⟩,
    h.short_mem, h.short_covers, hfq ▸ h.queue_nodup.erase t,
    fun x hx => h.queue_trail x (List.mem_of_mem_erase (hfq ▸ hx)),
    fun x hx => h.queue_above x (List.mem_of_mem_erase (hfq ▸ hx)),
    h.order, h.assign, h.occurs⟩, ?_⟩
  have := List.length_erase_of_mem h.t_mem
  have := List.length_pos_of_mem h.t_mem
  change rank φ.vars S.exec.state * (nvars φ + 2) + (S.finish t).queue.length < _
  rw [hfq, WExec.measure]
  omega

theorem otherWatch_spec {u w₁ w₂ : Literal ℕ} (hne : w₁ ≠ w₂) :
    (w₁ = u → otherWatch u w₁ w₂ = w₂) ∧ (w₂ = u → otherWatch u w₁ w₂ = w₁) :=
  ⟨fun h => by simp [otherWatch, h], fun h => by simp [otherWatch, h ▸ hne]⟩

theorem otherWatch_mem {u w₁ w₂ : Literal ℕ} {rest : Clause ℕ} :
    otherWatch u w₁ w₂ ∈ w₁ :: w₂ :: rest := by
  unfold otherWatch
  split <;> simp

private theorem otherWatch_pair {u w₁ w₂ : Literal ℕ} (hne : w₁ ≠ w₂) (hu : w₁ = u ∨ w₂ = u) :
    otherWatch u w₁ w₂ ≠ u ∧ [otherWatch u w₁ w₂, u].Perm [w₁, w₂] := by
  rcases hu with rfl | rfl
  · simp [otherWatch, hne.symm, List.Perm.swap]
  · simp [otherWatch, hne]

/-- Putting a watcher `(k, b)` back on the watch list of `t.negate`. -/
@[expose] def WExec.putBack (S : WExec φ) (t : Literal ℕ) (k b : ℕ) : WExec φ :=
  { S with store := { S.store with watches := addWatch S.store.watches (negKey t) k b } }

/-- **Putting back** the watcher `w` just visited, or one of the same clause, with a blocker of
the clause when the clause has a true literal. -/
theorem WExec.ProcInv.putBack {S : WExec φ} {t : Literal ℕ} {w : Watcher} {L : List Watcher}
    (h : S.ProcInv t (w :: L)) (k b : ℕ) (hx : k = w.clause)
    (hmem : ∃ (hk : k < S.store.clauses.size), litOfKey b ∈ S.store.clauses[k].2.toList)
    (htrue : ∀ (hk : k < S.store.clauses.size),
      ∃ b ∈ S.store.clauses[k].2.toList, b ∈ Trail.lits S.M) :
    (S.putBack t k b).ProcInv t L := by
  refine ⟨h.exec, h.sound, h.nodup, h.long, h.covers, fun k' hk' w' hw' => ?_,
    fun i y hy => (mem_watchList_addWatch hy).elim (· ▸ hmem) (h.blocker_mem i y),
    fun y hy => h.pending y (List.mem_cons_of_mem _ hy), fun k' hk'' hk' => ?_, h.covered,
    h.short_mem, h.short_covers, h.queue_nodup, h.queue_trail, h.queue_above, h.t_mem, h.t_head,
    h.order, h.assign, h.occurs⟩
  · simp only [WExec.putBack, ← litCode_negate, watchList_addWatch]
    rcases h.listed k' hk' w' hw' with hl | ⟨rfl, hL⟩
    · split
      · exact .inl (List.mem_cons_of_mem _ (‹_› ▸ hl))
      · exact .inl hl
    · exact (List.mem_cons.1 hL).elim (· ▸ .inl (by simp [hx])) (fun hL => .inr ⟨rfl, hL⟩)
  · simp only [WExec.putBack, ← litCode_negate, watchList_addWatch, ↓reduceIte, List.map_cons,
      List.mem_cons] at hk''
    rcases hk'' with rfl | hm
    · exact htrue hk'
    · exact h.visited k' hm hk'

/-- A stored clause has two watched literals. -/
theorem WExec.ProcInv.exists_cons {S : WExec φ} {t : Literal ℕ} {L : List Watcher}
    (h : S.ProcInv t L) {k : ℕ} (hk : k < S.store.clauses.size) :
    ∃ w₁ w₂ rest, S.store.clauses[k].2.toList = w₁ :: w₂ :: rest := by
  have : 2 ≤ S.store.clauses[k].2.toList.length := by simpa using h.long _ (Array.getElem_mem hk)
  match hc : S.store.clauses[k].2.toList, this with
  | w₁ :: w₂ :: rest, _ => exact ⟨w₁, w₂, rest, rfl⟩

/-- **Skipping** a watcher whose blocker is true: it goes back on the watch list. -/
theorem WExec.ProcInv.skip {S : WExec φ} {t : Literal ℕ} {k b : ℕ} {L : List Watcher}
    (h : S.ProcInv t (⟨k, litOfKey b⟩ :: L))
    (hv : VisitSpec S.store S.M t.negate ⟨k, litOfKey b⟩ .skip) :
    (S.putBack t k b).ProcInv t L :=
  h.putBack k b rfl (h.pending _ List.mem_cons_self) fun _ =>
    let ⟨_, hb⟩ := h.pending _ List.mem_cons_self
    ⟨litOfKey b, hb, hv⟩

/-- **Keeping** a clause whose other watched literal is true, with that literal as blocker. -/
theorem WExec.ProcInv.keep {S : WExec φ} {t : Literal ℕ} {w : Watcher} {L : List Watcher}
    {b : Literal ℕ} (h : S.ProcInv t (w :: L)) (hv : VisitSpec S.store S.M t.negate w (.keep b)) :
    (S.putBack t w.clause (litCode b)).ProcInv t L := by
  obtain ⟨hk, w₁, w₂, rest, hc, -, rfl, hb⟩ := hv
  exact h.putBack _ _ rfl ⟨hk, (litOfKey_litCode _).symm ▸ hc ▸ otherWatch_mem⟩ fun _ =>
    ⟨_, hc ▸ otherWatch_mem, hb⟩

/-- **Dropping** a watcher whose clause no longer watches the literal. -/
theorem WExec.ProcInv.drop {S : WExec φ} {t : Literal ℕ} {w : Watcher} {L : List Watcher}
    (h : S.ProcInv t (w :: L)) (hv : VisitSpec S.store S.M t.negate w .drop) :
    S.ProcInv t L :=
  ⟨h.exec, h.sound, h.nodup, h.long, h.covers, fun k' hk' w' hw' =>
    (h.listed k' hk' w' hw').elim .inl fun ⟨hw, hL⟩ => (List.mem_cons.1 hL).elim
      (fun hkk => by
        subst hw hkk
        obtain ⟨w₁, w₂, rest, hc⟩ := h.exists_cons hk'
        obtain ⟨h₁, h₂⟩ := hv hk' w₁ w₂ rest hc
        simp [hc, Ne.symm h₁, Ne.symm h₂] at hw')
      fun hL => .inr ⟨hw, hL⟩,
    h.blocker_mem, fun y hy => h.pending y (List.mem_cons_of_mem _ hy), h.visited, h.covered,
    h.short_mem, h.short_covers, h.queue_nodup, h.queue_trail, h.queue_above, h.t_mem, h.t_head,
    h.order, h.assign, h.occurs⟩

/-- Putting `u` in place of `x` at position `i`, then `x` in front, permutes `u :: rest`. -/
theorem perm_cons_set {α : Type} {rest : List α} {i : ℕ} {x u : α} (h : rest[i]? = some x) :
    (x :: rest.set i u).Perm (u :: rest) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 h
  have hr : rest = rest.take i ++ x :: rest.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i rest, List.drop_eq_getElem_cons hi, hx]
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]
  conv_rhs => rw [hr]
  exact (List.perm_middle.cons x).trans
    ((List.Perm.swap u x _).trans (List.perm_middle.symm.cons u))

/-- The clause of a store after `WatchStore.moveTo`: the literals of its array, as a list. -/
theorem toList_moveTo {a : Array (Literal ℕ)} {w₁ w₂ o x u : Literal ℕ} {rest : Clause ℕ}
    {i : ℕ} (ha : a.toList = w₁ :: w₂ :: rest) :
    (((a.setIfInBounds 0 o).setIfInBounds 1 x).setIfInBounds (i + 2) u).toList =
      o :: x :: rest.set i u := by
  simp [Array.toList_setIfInBounds, ha]

private theorem WExec.ProcInv.clause_ne {S : WExec φ} {t : Literal ℕ} {L : List Watcher}
    (h : S.ProcInv t L) {k : ℕ} (hk : k < S.store.clauses.size) {w₁ w₂ : Literal ℕ}
    {rest : Clause ℕ} (hc : S.store.clauses[k].2.toList = w₁ :: w₂ :: rest) :
    (w₁ :: w₂ :: rest).Nodup ∧ w₁ ≠ w₂ := by
  have hnd := hc ▸ h.nodup _ (Array.getElem_mem hk)
  exact ⟨hnd, fun he => (List.nodup_cons.1 hnd).1 (he ▸ List.mem_cons_self)⟩

private theorem WExec.ProcInv.neg_neg_mem {S : WExec φ} {t : Literal ℕ} {L : List Watcher}
    (h : S.ProcInv t L) : t.negate.negate ∈ Trail.lits S.M := by
  rw [negate_negate]
  exact h.queue_trail t h.t_mem

private theorem false_of_mem_clause {M : Trail} {u w₁ w₂ : Literal ℕ} {rest : Clause ℕ}
    (hne : w₁ ≠ w₂) (hu : w₁ = u ∨ w₂ = u) (huf : u.negate ∈ Trail.lits M)
    (hrest : ∀ y ∈ rest, y.negate ∈ Trail.lits M) {y : Literal ℕ} (hy : y ∈ w₁ :: w₂ :: rest)
    (hyo : y ≠ otherWatch u w₁ w₂) : y.negate ∈ Trail.lits M := by
  have hp := (otherWatch_pair hne hu).2.append_right rest
  rcases List.mem_cons.1 (hp.mem_iff.2 hy) with rfl | hy
  · exact absurd rfl hyo
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact huf
    · exact hrest y hy

private theorem clauses_moveTo_eq {S : WatchStore} {k i : ℕ} {w₁ w₂ o x u : Literal ℕ}
    {rest : Clause ℕ} (hk : k < S.clauses.size) (hc : S.clauses[k].2.toList = w₁ :: w₂ :: rest)
    (hxi : rest[i]? = some x) :
    (S.moveTo k (i + 2) (litCode o) (litCode x) (litCode u)).clauses =
      S.clauses.modify k fun e =>
        (e.1, ((e.2.setIfInBounds 0 o).setIfInBounds 1 x).setIfInBounds (i + 2) u) := by
  rw [WatchStore.clauses_moveTo]
  · simp only [litOfKey_litCode]
  · intro hk'
    have hi := (List.getElem?_eq_some_iff.1 hxi).1
    have hlen := S.getElem_clauses hk' ▸ congrArg List.length hc
    simp only [decodeClause, Array.toList_map, List.length_map, Array.length_toList,
      Array.size_pop, List.length_cons] at hlen
    omega

/-- **Moving** a watch to a literal that is not false. -/
theorem WExec.ProcInv.move {S : WExec φ} {t : Literal ℕ} {w : Watcher} {L : List Watcher}
    {j : ℕ} {x b : Literal ℕ} (h : S.ProcInv t (w :: L))
    (hv : VisitSpec S.store S.M t.negate w (.move j x b)) :
    ({ S with store := S.store.moveTo w.clause j (litCode b) (litCode x) (litCode t.negate) } :
      WExec φ).ProcInv t L := by
  obtain ⟨hk, w₁, w₂, rest, i, hc, hu, rfl, hxi, hxf, rfl⟩ := hv
  set k := w.clause
  set o := otherWatch t.negate w₁ w₂
  set f := fun e : ℕ × Array (Literal ℕ) =>
    (e.1, ((e.2.setIfInBounds 0 o).setIfInBounds 1 x).setIfInBounds (i + 2) t.negate)
  set C' := S.store.clauses.modify k f
  have hcl : (S.store.moveTo k (i + 2) (litCode o) (litCode x) (litCode t.negate)).clauses = C' :=
    clauses_moveTo_eq hk hc hxi
  obtain ⟨hou, hpair⟩ := otherWatch_pair (h.clause_ne hk hc).2 hu
  have hxu : x ≠ t.negate := fun h' => hxf (h' ▸ h.neg_neg_mem)
  have hnewl : (f S.store.clauses[k]).2.toList = o :: x :: rest.set i t.negate := toList_moveTo hc
  have hsize : C'.size = S.store.clauses.size := Array.size_modify
  have hnew (hk' : k < C'.size) : C'[k] = f S.store.clauses[k] := by
    simp only [C', Array.getElem_modify, ↓reduceIte]
  have hpall {i'} (hi : i' < C'.size) : C'[i'].1 = (S.store.clauses[i']'(hsize ▸ hi)).1 ∧
      C'[i'].2.toList.Perm (S.store.clauses[i']'(hsize ▸ hi)).2.toList := by
    by_cases hik : i' = k
    · subst hik
      exact ⟨by rw [hnew], hnew _ ▸ hnewl ▸ hc ▸
        ((perm_cons_set hxi).cons o).trans (hpair.append_right rest)⟩
    · simp only [C', Array.getElem_modify, Ne.symm hik, ↓reduceIte, List.Perm.refl, and_self]
  refine ⟨h.exec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.short_mem, h.short_covers,
    h.queue_nodup, h.queue_trail, h.queue_above, h.t_mem, h.t_head, h.order, h.assign, h.occurs⟩ <;>
    rw [hcl]
  · exact fun _ he => let ⟨i', hi', h'⟩ := Array.mem_iff_getElem.1 he
      let ⟨c, hcdb, hceq⟩ := h.sound _ (Array.getElem_mem (hsize ▸ hi'))
      ⟨c, h' ▸ (hpall hi').1 ▸ hcdb, fun l => (h' ▸ (hpall hi').2).mem_iff.trans (hceq l)⟩
  · exact fun _ he => let ⟨i', hi', h'⟩ := Array.mem_iff_getElem.1 he
      h' ▸ (hpall hi').2.nodup_iff.2 (h.nodup _ (Array.getElem_mem (hsize ▸ hi')))
  · exact fun _ he => let ⟨i', hi', h'⟩ := Array.mem_iff_getElem.1 he
      h' ▸ (Array.length_toList.symm.trans ((hpall hi').2.length_eq.trans Array.length_toList)) ▸
        h.long _ (Array.getElem_mem (hsize ▸ hi'))
  · exact fun e he hlen => let ⟨e', he', hid, heq⟩ := h.covers e he hlen
      let ⟨i', hi, h'⟩ := Array.mem_iff_getElem.1 he'
      ⟨_, Array.getElem_mem (hsize.symm ▸ hi), (hpall (hsize.symm ▸ hi)).1.trans (h' ▸ hid),
        fun l => (hpall (hsize.symm ▸ hi)).2.mem_iff.trans (h' ▸ heq l)⟩
  · intro k' hk' w' hw
    by_cases hkk : k' = k
    · subst hkk
      rcases (by simpa [hnew, hnewl] using hw : w' = o ∨ w' = x) with rfl | rfl
      · exact .inl (mem_clauseIds_addWatch
          ((h.listed _ (hsize ▸ hk') _ (hc ▸ hpair.mem_iff.1 List.mem_cons_self)).resolve_right
            fun ⟨hw', _⟩ => hou hw'))
      · exact .inl (mem_clauseIds_addWatch_self _ _ _ _)
    · simp only [C', Array.getElem_modify, Ne.symm hkk, ↓reduceIte] at hw
      exact (h.listed k' (hsize ▸ hk') w' hw).elim (fun hl => .inl (mem_clauseIds_addWatch hl))
        fun ⟨hw', hL⟩ => .inr ⟨hw', (List.mem_cons.1 hL).resolve_left hkk⟩
  · exact fun i' y hy => (mem_watchList_addWatch hy).elim
      (· ▸ ⟨hsize.symm ▸ hk, by simp [hnew, hnewl]⟩)
      fun hy => let ⟨hy', hb⟩ := h.blocker_mem i' y hy
        ⟨hsize.symm ▸ hy', (hpall (hsize.symm ▸ hy')).2.mem_iff.2 hb⟩
  · exact fun y hy => let ⟨hy', hb⟩ := h.pending y (List.mem_cons_of_mem _ hy)
      ⟨hsize.symm ▸ hy', (hpall (hsize.symm ▸ hy')).2.mem_iff.2 hb⟩
  · exact fun k' hk' hk'' =>
      let ⟨b, hb, hbM⟩ := h.visited k'
        (by simpa only [WatchStore.moveTo, watchList_addWatch,
          litCode_injective.ne hxu.symm, ↓reduceIte] using hk') (hsize ▸ hk'')
      ⟨b, (hpall hk'').2.mem_iff.2 hb, hbM⟩
  · intro _ he v₁ v₂ rest' hc' h₁ h₂
    obtain ⟨i', hi', rfl⟩ := Array.mem_iff_getElem.1 he
    by_cases hik : i' = k
    · subst hik
      rw [hnew, hnewl, List.cons.injEq, List.cons.injEq] at hc'
      exact absurd (hc'.2.1 ▸ h₂.1) hxf
    · simp only [C', Array.getElem_modify, Ne.symm hik, ↓reduceIte] at hc' ⊢
      exact h.covered _ (Array.getElem_mem _) v₁ v₂ rest' hc' h₁ h₂

/-- **UnitPropagate** during processing: add `l` with reason `id` to the trail and queue it. -/
@[expose] def WExec.propagateUnit (S : WExec φ) (l : Literal ℕ) (id : ℕ) : WExec φ :=
  let sz := S.exec.tr.size
  { S with
    exec := S.exec.propagate (id, []) l, assign := S.assign.assign l
    vpos := S.vpos.setIfInBounds l.1 sz }

/-- **A unit clause**: propagate and queue its other watched literal, keeping its watcher with
that literal as blocker. -/
theorem WExec.ProcInv.unit {S : WExec φ} {t l : Literal ℕ} {id : ℕ} {w : Watcher}
    {L : List Watcher} (h : S.ProcInv t (w :: L))
    (hv : VisitSpec S.store S.M t.negate w (.unit l id)) :
    ((S.propagateUnit l id).putBack t w.clause (litCode l)).ProcInv t L ∧
      ((S.propagateUnit l id).putBack t w.clause (litCode l)).measure < S.measure := by
  obtain ⟨hk, w₁, w₂, rest, hid, hc, hu, rfl, hl, hln, hrest⟩ := hv
  set o := otherWatch t.negate w₁ w₂
  obtain ⟨c, hcdb, hceq⟩ := h.sound _ (Array.getElem_mem hk)
  have hspec := Exec.propagate_spec h.exec (hid ▸ hcdb) ((hc ▸ hceq _).1 otherWatch_mem)
    (not_mem_vars_of_undef hl hln)
    (fun y hy => false_of_mem_clause (h.clause_ne hk hc).2 hu h.neg_neg_mem hrest
      ((hc ▸ hceq y).2 hy))
  have hM : (S.propagateUnit o id).M = ⟨o, false⟩ :: S.M := by
    simp only [WExec.M, WExec.propagateUnit, Exec.trail_propagate, XTrail.trail_cons,
      XEntry.entry_implied]
  have hlt := WExec.lt_of_mem_queue h.t_mem
  have hq' : (S.propagateUnit o id).queue = S.queue ++ [o] :=
    WExec.queue_push (by omega) (.implied o id) rfl rfl
  have hproc {x} (hx : Processed (S.propagateUnit o id).M (S.propagateUnit o id).queue x) :
      Processed S.M S.queue x :=
    ⟨(List.mem_cons.1 (show x ∈ Trail.lits (⟨o, false⟩ :: S.M) from hM ▸ hx.1)).resolve_left
        fun h' => hx.2 (hq' ▸ List.mem_append_right _ (List.mem_singleton.2 h')),
      fun h' => hx.2 (hq' ▸ List.mem_append_left _ h')⟩
  have h' : (S.propagateUnit o id).ProcInv t (w :: L) :=
    ⟨hspec.1, h.sound, h.nodup, h.long, h.covers, h.listed, h.blocker_mem, h.pending,
      fun k' hk' hk'' => let ⟨b, hb, hbM⟩ := h.visited k' hk' hk''
        ⟨b, hb, hM ▸ List.mem_cons_of_mem _ hbM⟩,
      fun e he v₁ v₂ rest' hc' h₁ h₂ =>
        let ⟨b, hb, hs⟩ := h.covered e he v₁ v₂ rest' hc' (hproc h₁) (hproc h₂)
        ⟨b, hb, hM ▸ hs.cons _⟩,
      h.short_mem, h.short_covers,
      hq' ▸ (List.perm_append_singleton o S.queue).nodup_iff.2
        (List.nodup_cons.2 ⟨fun hq => hl (h.queue_trail _ hq), h.queue_nodup⟩),
      fun x hx => (List.mem_append.1 (hq' ▸ hx)).elim
        (fun hx => hM ▸ List.mem_cons_of_mem _ (h.queue_trail x hx))
        (fun hx => hM ▸ List.mem_singleton.1 hx ▸ List.mem_cons_self),
      fun x hx N d M₀ hN => match N, hM ▸ hN with
        | _ :: N, hN => (List.mem_append.1 (hq' ▸ hx)).elim
            (fun hx => h.queue_above x hx N d M₀ (List.cons.inj hN).2)
            (fun hx => List.mem_singleton.1 hx ▸ fun hxM₀ =>
              hl ((List.cons.inj hN).2 ▸ lits_below hxM₀)),
      hq' ▸ List.mem_append_left _ h.t_mem, by
        change (S.exec.tr.push _ _).lit S.qhead = t
        rw [← ATrail.entry_lit, ATrail.entry_push_lt _ hlt, ATrail.entry_lit]
        exact h.t_head,
      fun hv => (h.order hv).extend rfl rfl rfl fun _ hv => hM ▸ List.mem_cons_of_mem _ hv,
      hM ▸ h.assign.cons (not_mem_vars_of_undef hl hln) false, h.occurs⟩
  have homem : o ∈ S.store.clauses[w.clause].2.toList := hc ▸ otherWatch_mem
  refine ⟨h'.putBack w.clause (litCode o) rfl ⟨hk, (litOfKey_litCode o).symm ▸ homem⟩
    fun _ => ⟨o, homem, hM ▸ List.mem_cons_self⟩, ?_⟩
  have hmul : (rank φ.vars (S.exec.propagate (id, c) o).state + 1) * (nvars φ + 2) ≤
      rank φ.vars S.exec.state * (nvars φ + 2) := Nat.mul_le_mul_right (nvars φ + 2) hspec.2
  rw [Nat.add_one_mul] at hmul
  change rank φ.vars (S.exec.propagate (id, c) o).state * (nvars φ + 2) +
      (S.propagateUnit o id).queue.length < _
  rw [hq', List.length_append, List.length_singleton, WExec.measure]
  omega

/-- **A conflict**: the clause numbered `id` is in the database, named by the log, and falsified. -/
theorem WExec.ProcInv.conflict_clause {S : WExec φ} {t : Literal ℕ} {w : Watcher}
    {L : List Watcher} {id : ℕ} (h : S.ProcInv t (w :: L))
    (hv : VisitSpec S.store S.M t.negate w (.conflict id)) :
    ∃ c, (id, c) ∈ S.exec.db ∧ S.exec.log.clause? id = some c ∧ Trail.Falsifies S.M c := by
  obtain ⟨hk, w₁, w₂, rest, hid, hc, hu, hoth, hrest⟩ := hv
  obtain ⟨c, hcdb, hceq⟩ := h.sound _ (Array.getElem_mem hk)
  exact ⟨c, hid ▸ hcdb, h.exec.db_log (id, c) (hid ▸ hcdb), fun y hy =>
    if hyo : y = otherWatch t.negate w₁ w₂ then hyo ▸ hoth
    else false_of_mem_clause (h.clause_ne hk hc).2 hu h.neg_neg_mem hrest
      ((hc ▸ hceq y).2 hy) hyo⟩

/-- **The state `S` with its parts** held unpacked during queue processing. -/
@[expose] def WExec.withParts (S : WExec φ) (codes : Array (Array ℕ)) (watches : Watches)
    (tr : ATrail) (A : Assign) (vpos : Array ℕ) (q p : ℕ) : WExec φ :=
  { S with
    store := ⟨codes, watches⟩, exec := { S.exec with tr := tr }, assign := A, vpos := vpos
    qhead := q, stats := { S.stats with propagations := p } }

/-- The result of visiting a watch list from `S₀.withParts codes watches tr A vpos q p`. -/
inductive ProcResult (φ : CNF ℕ) (S₀ : WExec φ) (q p m c : ℕ) (t : Literal ℕ) : Type
  /-- Every watcher on the list was visited: the parts of the state and the recycled buffer. -/
  | done (codes : Array (Array ℕ)) (watches : Watches) (tr : ATrail) (A : Assign)
      (vpos wbuf : Array ℕ)
      (h : (S₀.withParts codes watches tr A vpos q p).ProcInv t [])
      (hm : (S₀.withParts codes watches tr A vpos q p).measure ≤ m)
      (hc : (S₀.withParts codes watches tr A vpos q p).stats.conflicts = c)
  /-- A clause of the database is false. -/
  | conflict (S : WExec φ) (h : S.Inv) (e : ℕ × Clause ℕ) (he : e ∈ S.exec.db)
      (hconf : Trail.Falsifies S.M e.2) (hm : S.measure ≤ m) (hc : S.stats.conflicts = c)

/-- The state `S` with `kept` as the watch list of `t.negate`. -/
@[expose] def WExec.withKept (S : WExec φ) (t : Literal ℕ) (kept : Array ℕ) : WExec φ :=
  { S with store := { S.store with watches := setWatch S.store.watches (negKey t) kept } }

/-- **Restoring the watch list of `t.negate` after a conflict**. -/
theorem WExec.ProcInv.restore_inv {S : WExec φ} {t : Literal ℕ} {kept rest : Array ℕ}
    (h : (S.withKept t kept).ProcInv t (unpackWatchers rest.toList.reverse))
    (he : rest.size % 2 = 0) :
    (S.withKept t (kept ++ rest)).Inv ∧
      (S.withKept t (kept ++ rest)).measure = (S.withKept t kept).measure := by
  have hW : ∀ i, watchList (S.withKept t (kept ++ rest)).store.watches i =
      if i = negKey t then
        unpackWatchers rest.toList.reverse ++ watchList (S.withKept t kept).store.watches i
      else watchList (S.withKept t kept).store.watches i := fun i => by
    simp only [WExec.withKept, watchList_setWatch]
    split
    · rw [Array.toList_append, List.reverse_append, unpackWatchers_append _ (by simpa using he)]
    · rfl
  refine ⟨⟨h.exec, ⟨h.sound, h.nodup, h.long, h.covers, fun k' hk' w hw => ?_, fun i y hy => ?_,
    h.covered⟩, h.short_mem, h.short_covers, h.queue_nodup, h.queue_trail, h.queue_above,
    h.order, h.assign, h.occurs⟩, rfl⟩
  · rw [hW]
    rcases h.listed k' hk' w hw with hl | ⟨rfl, hL⟩
    · split
      · rw [clauseIds, List.map_append]
        exact List.mem_append_right _ hl
      · exact hl
    · simp only [litCode_negate, ↓reduceIte, clauseIds, List.map_append]
      exact List.mem_append_left _ hL
  · rw [hW] at hy
    split at hy
    · exact (List.mem_append.1 hy).elim (h.pending y) (h.blocker_mem _ y)
    · exact h.blocker_mem i y hy

private theorem WExec.Inv.withWbuf {S : WExec φ} (h : S.Inv) (wbuf : Array ℕ) :
    ({ S with wbuf := wbuf } : WExec φ).Inv :=
  ⟨h.exec, h.store, h.short_mem, h.short_covers, h.queue_nodup, h.queue_trail, h.queue_above,
    h.order, h.assign, h.occurs⟩

private theorem unpackWatchers_take_add_two {ws : Array ℕ} {n : ℕ} (hn : n + 2 ≤ ws.size) :
    unpackWatchers (ws.toList.take (n + 2)).reverse =
      ⟨ws[n], litOfKey ws[n + 1]⟩ :: unpackWatchers (ws.toList.take n).reverse := by
  have h1 : n < ws.toList.length := Array.length_toList ▸ Nat.lt_of_add_right_lt hn
  have h2 : n + 1 < ws.toList.length := Array.length_toList ▸ Nat.lt_of_succ_le hn
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h2,
    List.getElem?_eq_getElem h1]
  simp

private theorem unpackWatchers_extract (ws : Array ℕ) {m : ℕ} (hm : m ≤ ws.size) :
    unpackWatchers (ws.extract (m % 2) m).toList.reverse =
      unpackWatchers (ws.toList.take m).reverse := by
  have he : ((ws.toList.take m).drop (m % 2)).reverse.length % 2 = 0 := by
    simp only [List.length_reverse, List.length_drop, List.length_take, Array.length_toList]
    omega
  have hle : ((ws.toList.take m).take (m % 2)).reverse.length ≤ 1 := by
    simp only [List.length_reverse, List.length_take, Array.length_toList]
    omega
  conv_rhs => rw [← List.take_append_drop (m % 2) (ws.toList.take m)]
  rw [List.reverse_append, unpackWatchers_append _ he, unpackWatchers_of_length_le_one hle,
    List.append_nil, Array.toList_extract, List.extract_eq_take_drop, List.drop_take]

private theorem WExec.visitSpec_of {S : WExec φ} {t : Literal ℕ} {u k b : ℕ} {v : KeyVisit}
    (hu : u = litCode t.negate) (hA : S.assign.Agrees S.M)
    (hv : visitCodes S.store.codes S.assign u k b = v) :
    VisitSpec S.store S.M t.negate ⟨k, litOfKey b⟩ v.lits := by
  subst hu
  rw [← hv]
  exact S.store.visit_spec hA t.negate k b

private theorem WExec.processFrom_done {t : Literal ℕ} {u n : ℕ} {ws kept : Array ℕ}
    {S : WExec φ} {codes : Array (Array ℕ)} {watches : Watches} {tr : ATrail} {A : Assign}
    {vpos : Array ℕ} {q p : ℕ} (hu : u = litCode t.negate) (hn : n ≤ 1)
    (h : ((S.withParts codes watches tr A vpos q p).withKept t kept).ProcInv t
      (unpackWatchers (ws.toList.take n).reverse)) :
    (S.withParts codes (setWatch watches u kept) tr A vpos q p).ProcInv t [] := by
  have hlen : (ws.toList.take n).reverse.length ≤ 1 := by
    simp only [List.length_reverse, List.length_take]
    omega
  rw [unpackWatchers_of_length_le_one hlen] at h
  simpa only [hu.trans (litCode_negate t), WExec.withParts, WExec.withKept] using h

private theorem WExec.withKept_putBack (S : WExec φ) (t : Literal ℕ) (kept : Array ℕ) (k b : ℕ) :
    (S.withKept t kept).putBack t k b = S.withKept t ((kept.push k).push b) := by
  simp only [WExec.withKept, WExec.putBack, addWatch_setWatch]

/-- **Visiting a watch list**, the array `ws` read backwards from position `n`, two numbers per
watcher, from a state of measure at most `m` with `c` conflicts. -/
@[expose]
def WExec.processFrom {t : Literal ℕ} (u : ℕ) (hu : u = litCode t.negate)
    (m c : ℕ) : (n : ℕ) → (ws kept : Array ℕ) → (S : WExec φ) →
    (codes : Array (Array ℕ)) → (watches : Watches) →
    (tr : ATrail) → (A : Assign) → (vpos : Array ℕ) → (q p : ℕ) → n ≤ ws.size →
    ((S.withParts codes watches tr A vpos q p).withKept t kept).ProcInv t
      (unpackWatchers (ws.toList.take n).reverse) →
    (S.withParts codes watches tr A vpos q p).measure ≤ m →
    (S.withParts codes watches tr A vpos q p).stats.conflicts = c →
    ProcResult φ S q p m c t
  | 0, ws, kept, S, codes, watches, tr, A, vpos, q, p, _, h, hm, hc =>
    .done codes (setWatch watches u kept) tr A vpos (ATrail.popN ws.size ws)
      (by exact WExec.processFrom_done hu (by omega) h) hm hc
  | 1, ws, kept, S, codes, watches, tr, A, vpos, q, p, _, h, hm, hc =>
    .done codes (setWatch watches u kept) tr A vpos (ATrail.popN ws.size ws)
      (by exact WExec.processFrom_done hu le_rfl h) hm hc
  | n + 2, ws, kept, S, codes, watches, tr, A, vpos, q, p, hn, h₀, hm, hc =>
    let k := ws[n]
    let b := ws[n + 1]
    have h : ((S.withParts codes watches tr A vpos q p).withKept t kept).ProcInv t
        (⟨k, litOfKey b⟩ :: unpackWatchers (ws.toList.take n).reverse) := by
      exact unpackWatchers_take_add_two hn ▸ h₀
    have hn' : n ≤ ws.size := by omega
    match hv : visitCodes codes A u k b with
    | .skip =>
      WExec.processFrom u hu m c n ws ((kept.push k).push b) S codes watches tr A vpos q p hn'
        (by exact (S.withParts codes watches tr A vpos q p).withKept_putBack t kept k b ▸
          h.skip (WExec.visitSpec_of hu h.assign hv)) hm hc
    | .keep b' =>
      WExec.processFrom u hu m c n ws ((kept.push k).push b') S codes watches tr A vpos q p hn'
        (by
          have h' := h.keep (WExec.visitSpec_of hu h.assign hv)
          rw [litCode_litOfKey, WExec.withKept_putBack] at h'
          exact h') hm hc
    | .move j x b' =>
      WExec.processFrom u hu m c n ws kept S (moveClause codes k j b' x u)
        (addWatch watches x k b') tr A vpos q p hn' (by
          have hs := WExec.visitSpec_of hu h.assign hv
          have hx : x ≠ negKey t := fun hxt => by
            obtain ⟨-, -, -, -, -, -, -, -, -, hxf, -⟩ := hs
            exact hxf (hxt ▸ litOfKey_negKey t ▸ h.neg_neg_mem)
          have h' := h.move hs
          simp only [litCode_litOfKey, ← hu, WExec.withKept, WatchStore.moveTo,
            addWatch_setWatch_comm _ (Ne.symm hx)] at h'
          exact h') hm hc
    | .unit l id =>
      let sz := tr.size
      let vpos' := vpos.setIfInBounds (l / 2) sz
      let tr' := tr.push l (id + 1)
      let A' := A.assignKey l
      have heq : (((S.withParts codes watches tr A vpos q p).withKept t kept).propagateUnit
            (litOfKey l) id).putBack t k (litCode (litOfKey l)) =
          (S.withParts codes watches tr' A' vpos' q p).withKept t ((kept.push k).push l) := by
        simp only [WExec.withParts, WExec.withKept, WExec.propagateUnit, Exec.propagate,
          WExec.putBack, litCode_litOfKey, addWatch_setWatch, tr', A', vpos', sz,
          Assign.assignKey_eq]
        rfl
      WExec.processFrom u hu m c n ws ((kept.push k).push l) S codes watches tr' A' vpos' q p hn'
        (by exact heq ▸ (h.unit (WExec.visitSpec_of hu h.assign hv)).1)
        (by exact (heq ▸ (h.unit (WExec.visitSpec_of hu h.assign hv)).2).le.trans hm) hc
    | .conflict id =>
      have hcc : ∃ c', (id, c') ∈ S.exec.db ∧ S.exec.log.clause? id = some c' ∧
          Trail.Falsifies (S.withParts codes watches tr A vpos q p).M c' := by
        exact h.conflict_clause (WExec.visitSpec_of hu h.assign hv)
      match hcl₀ : S.exec.log.clause? id with
      | some cl =>
        let rest := ws.extract ((n + 2) % 2) (n + 2)
        let kept' := kept ++ rest
        let wbuf' := ATrail.popN ws.size ws
        let Sc := { S.withParts codes (setWatch watches u kept') tr A vpos q p with wbuf := wbuf' }
        have hSc : { (S.withParts codes watches tr A vpos q p).withKept t kept' with
            wbuf := wbuf' } = Sc := by
          simp only [Sc, hu.trans (litCode_negate t), WExec.withParts, WExec.withKept]
        have hr := WExec.ProcInv.restore_inv (S := S.withParts codes watches tr A vpos q p)
          (t := t) (kept := kept) (rest := rest)
          (by exact unpackWatchers_extract ws hn ▸ h₀) (by
            simp only [rest, Array.size_extract]
            omega)
        have hcl' : (id, cl) ∈ S.exec.db ∧
            Trail.Falsifies (S.withParts codes watches tr A vpos q p).M cl :=
          let ⟨_, hc', hlog, hf⟩ := hcc
          Option.some.inj (hlog.symm.trans hcl₀) ▸ ⟨hc', hf⟩
        .conflict Sc (by exact hSc ▸ hr.1.withWbuf wbuf') (id, cl) hcl'.1 hcl'.2
          (hSc ▸ hr.2.le.trans hm) (hSc ▸ hc)
      | none =>
        False.elim (let ⟨_, _, hlog, _⟩ := hcc
          Option.some_ne_none _ (hlog.symm.trans hcl₀))
    | .drop =>
      WExec.processFrom u hu m c n ws kept S codes watches tr A vpos q p hn'
        (by exact h.drop (WExec.visitSpec_of hu h.assign hv)) hm hc

/-- The result of processing the queue from a state of measure at most `m` with `c` conflicts. -/
inductive QueueResult (φ : CNF ℕ) (m c : ℕ) : Type
  /-- The literals processed, with no conflict. -/
  | stop (T : WExec φ) (hT : T.Inv) (hm : T.measure < m) (hc : T.stats.conflicts = c)
  /-- A clause of the database is false. -/
  | conflict (T : WExec φ) (hT : T.Inv) (e : ℕ × Clause ℕ) (he : e ∈ T.exec.db)
      (hconf : Trail.Falsifies T.M e.2) (hm : T.measure ≤ m) (hc : T.stats.conflicts = c)

/-- **Processing the queue**, from `S₀.withParts codes watches tr A vpos q p` with `q < tr.size`. -/
@[expose] def WExec.processQueue (S₀ : WExec φ) (m c : ℕ) :
    (fuel : ℕ) → (codes : Array (Array ℕ)) → (watches : Watches) → (tr : ATrail) →
    (A : Assign) → (vpos wbuf : Array ℕ) → (q p : ℕ) → q < tr.size →
    (S₀.withParts codes watches tr A vpos q p).Inv →
    (S₀.withParts codes watches tr A vpos q p).measure ≤ m →
    (S₀.withParts codes watches tr A vpos q p).stats.conflicts = c → QueueResult φ m c
  | fuel, codes, watches, tr, A, vpos, wbuf, q, p, hq, hS, hm, hc =>
    let raw := tr.lits.getD q 0
    let u := negKeyOf raw
    have hu_neg : u = negKey (tr.lit q) := negKeyOf_eq raw
    have hu : u = litCode (tr.lit q).negate := hu_neg.trans (litCode_negate _).symm
    let ws := watches.getD u #[]
    let watches₀ := setWatch watches u #[]
    let kept₀ := ATrail.popN wbuf.size wbuf
    have hS₀ : S₀.withParts codes watches₀ tr A vpos q (p + 1) =
        (S₀.withParts codes watches tr A vpos q p).start (tr.lit q) := by
      simp only [watches₀, hu_neg, WExec.withParts, WExec.start, Stats.propagation]
    match WExec.processFrom (t := tr.lit q) u hu m c ws.size ws kept₀ S₀ codes watches₀ tr A
        vpos q (p + 1) le_rfl
        (by
          rw [List.take_of_length_le (by simp), hS₀]
          have hk : ((S₀.withParts codes watches tr A vpos q p).start (tr.lit q)).withKept
              (tr.lit q) kept₀ = (S₀.withParts codes watches tr A vpos q p).start (tr.lit q) := by
            simp only [kept₀, ATrail.popN_size, WExec.withKept, WExec.start, setWatch_setWatch]
          rw [hk]
          have hp := WExec.start_procInv hS (t := tr.lit q)
            ((WExec.queue_of_lt (S := S₀.withParts codes watches tr A vpos q p) hq).symm ▸
              List.mem_cons_self) rfl
          rwa [watchList, litCode_negate, ← hu_neg] at hp)
        (hS₀ ▸ hm) (hS₀ ▸ hc)
    with
    | .done codes' watches' tr' A' vpos' wbuf' h hm' hc' =>
      have hfin := WExec.finish_inv h
      have hlt : (S₀.withParts codes' watches' tr' A' vpos' (q + 1) (p + 1)).measure < m :=
        lt_of_lt_of_le hfin.2 hm'
      match fuel with
      | fuel + 1 =>
        if hq' : q + 1 < tr'.size then
          WExec.processQueue S₀ m c fuel codes' watches' tr' A' vpos' wbuf' (q + 1) (p + 1) hq'
            hfin.1 hlt.le hc'
        else
          .stop { S₀.withParts codes' watches' tr' A' vpos' (q + 1) (p + 1) with wbuf := wbuf' }
            (by exact hfin.1.withWbuf wbuf') hlt hc'
      | 0 =>
        .stop { S₀.withParts codes' watches' tr' A' vpos' (q + 1) (p + 1) with wbuf := wbuf' }
          (by exact hfin.1.withWbuf wbuf') hlt hc'
    | .conflict T hT e he hconf hm' hc' => .conflict T hT e he hconf hm' hc'

end Cslib.Algorithms.Lean.CDCL
