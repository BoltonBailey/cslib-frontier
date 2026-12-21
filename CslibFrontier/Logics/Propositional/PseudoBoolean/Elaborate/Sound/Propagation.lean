/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Invariant

/-!
# Soundness of the propagation loops (`pbLoop`, `watchLoop`, `propLoop`)

Proves `propagate_spec` (combined propagation loop invariant and conflict soundness) via internal
specs for `pbLoop` (slack-counter propagation) and `watchLoop` (two-watched-literal clause
propagation).
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab.Sound

open PBConstr

/-! ### The slack-counter loop -/

@[local simp, local grind =]
private theorem getElem!_set {α : Type} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hi : i < a.size) : (a.set i v hi)[j]! = if i = j then v else a[j]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_set]
  split_ifs <;> grind

private theorem take_set {ws : Array ℕ} {j : ℕ} (hj : j < ws.size) (c : ℕ) :
    (ws.set! j c).toList.take (j + 1) = ws.toList.take j ++ [c] :=
  List.ext_getElem? fun _ => by
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.getElem?_take,
      List.getElem?_set, List.getElem?_append, List.length_take]
    grind

private theorem drop_set {ws : Array ℕ} {i j : ℕ} (hj : j < i + 1) (c : ℕ) :
    (ws.set! j c).toList.drop (i + 1) = ws.toList.drop (i + 1) :=
  List.ext_getElem? fun _ => by
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.getElem?_drop,
      List.getElem?_set]
    grind

/-- The postcondition of the slack-counter propagation loop on `h`. -/
private structure PBPost (s : EState) (G : ℕ → Option PBConstr) (f : ℕ) (h : Hot) : Prop where
  lits : h.lits = s.lits
  watches : h.watches = s.watches
  arr : h.arr.toList = flatL ((pairsL s.occ[f]!.toList).filter fun p => s.alive.get! p.1 != 0)
  slack_size : h.slack.size = s.cons.size
  slack : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
    h.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc
  prog : AsgProgress s.vars G s.asg (hotAsg h)
  confl : ConflOk s.vars G h.trail h.confl

/-- Invariant state of `pbLoop` at read index `i` and write index `j`. -/
private structure PBState (s : EState) (G : ℕ → Option PBConstr) (f : ℕ) (i j : ℕ)
    (os : Array ℕ) (confl : Option ℕ) (slack : Array ℤ) (a : Asg) (P : List (ℕ × ℕ)) : Prop where
  size : os.size = s.occ[f]!.size
  unread : ∀ t, i ≤ t → os[t]! = s.occ[f]![t]!
  split : P ++ pairsL (s.occ[f]!.toList.drop i) = pairsL s.occ[f]!.toList
  jle : j ≤ i
  taken : os.toList.take j = flatL (P.filter fun p => s.alive.get! p.1 != 0)
  slack_size : slack.size = s.cons.size
  slack_sum : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
    slack[c]! + psum c P = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc
  prog : AsgProgress s.vars G s.asg a
  confl : ConflOk s.vars G a.trail confl

private theorem PBState.pair_split {s : EState} {G : ℕ → Option PBConstr} {f i j : ℕ}
    {os : Array ℕ} {confl : Option ℕ} {slack : Array ℤ} {a : Asg} {P : List (ℕ × ℕ)}
    (st : PBState s G f i j os confl slack a P) (hlt : i + 1 < os.size) :
    (P ++ [(os[i]!, os[i + 1]!)]) ++ pairsL (s.occ[f]!.toList.drop (i + 2)) =
      pairsL s.occ[f]!.toList := by
  have hlt0 : i + 1 < s.occ[f]!.size := st.size ▸ hlt
  rw [st.unread i le_rfl, st.unread (i + 1) (by omega), getElem!_pos s.occ[f]! i (by omega),
    getElem!_pos s.occ[f]! (i + 1) hlt0, ← Array.getElem_toList, ← Array.getElem_toList,
    List.append_assoc, List.singleton_append, ← pairsL_drop _ i (by simpa using hlt0), st.split]

/-- Skipping a dead constraint in `pbLoop` preserves `PBState`. -/
private theorem PBState.step_dead {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f i j : ℕ} {os : Array ℕ} {confl : Option ℕ} {slack : Array ℤ} {a : Asg} {P : List (ℕ × ℕ)}
    (st : PBState s G f i j os confl slack a P) (hlt : i + 1 < os.size)
    (hd0 : s.alive.get! os[i]! = 0) :
    PBState s G f (i + 2) j os confl slack a (P ++ [(os[i]!, os[i + 1]!)]) :=
  { st with
    unread := fun t ht => st.unread t (by omega)
    split := st.pair_split hlt
    jle := Nat.le_trans st.jle (Nat.le_add_right _ _)
    taken := by simp [st.taken, List.filter_append, hd0]
    slack_sum := fun c pc hG hr => by
      simpa [show os[i]! ≠ c from fun e => ((h.live c).1 (by simp [hG])).2 (e ▸ hd0)] using
        st.slack_sum c pc hG hr }

/-- Processing a live occurrence pair in `pbLoop` preserves the array, pair-split, and slack
invariants, and bounds the constraint's true slack above by its updated counter. -/
private theorem PBState.step_live {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f i j : ℕ} {os : Array ℕ} {confl : Option ℕ} {slack : Array ℤ} {a : Asg} {P : List (ℕ × ℕ)}
    (st : PBState s G f i j os confl slack a P) (hlt : i + 1 < os.size)
    (hq : s.qhead < s.asg.trail.size) (hd0 : s.alive.get! os[i]! ≠ 0)
    (hW : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc =
        VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc - wsum c s.occ[f]!) :
    ∃ pc, G os[i]! = some pc ∧ reg s.cons[os[i]!]! = true ∧
      VeriPB.slack (tlits s.vars a.trail a.trail.size) pc ≤ slack[os[i]!]! - (os[i + 1]! : ℤ) ∧
      ∀ cf' (a' : Asg), AsgProgress s.vars G s.asg a' → ConflOk s.vars G a'.trail cf' →
        PBState s G f (i + 2) (j + 2) ((os.set! j os[i]!).set! (j + 1) os[i + 1]!) cf'
          (slack.set! os[i]! (slack[os[i]!]! - (os[i + 1]! : ℤ))) a'
          (P ++ [(os[i]!, os[i + 1]!)]) := by
  have hP' := st.pair_split hlt
  obtain ⟨hcs, hcreg⟩ := h.occ_name f (os[i]!, os[i + 1]!) (by simp [← hP'])
  obtain ⟨pc, hGc⟩ := Option.isSome_iff_exists.1 ((h.live _).2 ⟨hcs, hd0⟩)
  have h3 : psum os[i]! P + os[i + 1]! ≤ wsum os[i]! s.occ[f]! := by
    simp [wsum, ← hP', psum]
  have h4 : VeriPB.slack (tlits s.vars a.trail a.trail.size) pc ≤
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc :=
    (ext_tlits st.prog.ext (k := s.qhead + 1) (by omega)).symm ▸ slack_anti
      (fun _ hl => tlits_sub (Nat.le_trans (Nat.succ_le_of_lt hq) st.prog.ext.size_le) hl) pc
  exact ⟨pc, hGc, hcreg hd0, by grind [st.slack_sum _ pc hGc (hcreg hd0), hW _ pc hGc (hcreg hd0)],
    fun cf' a' hap' hcf' =>
      ⟨by simp [st.size], fun t ht => by grind [st.jle, st.unread t (by omega)], hP',
        Nat.add_le_add_right st.jle 2, by
          rw [take_set (by grind [st.jle]), take_set (by grind [st.jle]), st.taken]
          simp [hd0, flatL_append, flatL],
        by simp [st.slack_size], fun c pc' hG hr => by
          grind [st.slack_sum c pc' hG hr, psum_append, psum_single, st.slack_size],
        hap', hcf'⟩⟩

private theorem pbLoop_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} (hq : s.qhead < s.asg.trail.size)
    (hW : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc =
        VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc - wsum c s.occ[f]!)
    (os : Array ℕ) (i j : ℕ) (confl : Option ℕ) (slack : Array ℤ) (a : Asg) (P : List (ℕ × ℕ))
    (st : PBState s G f i j os confl slack a P) :
    PBPost s G f (pbLoop s.cons s.alive s.lits s.coeffs s.watches os i j confl slack
      a.value a.reason a.tpos a.trail) := by
  obtain ⟨value, reason, tpos, trail⟩ := a
  fun_induction pbLoop s.cons s.alive s.lits s.coeffs s.watches os i j confl slack
      value reason tpos trail generalizing P with
  | case1 os i j confl slack value reason tpos trail hlt c hd0 ih =>
    exact ih _ (st.step_dead h hlt (by simpa [c] using hd0))
  | case2 os i j confl slack value reason tpos trail hlt c w hd0 os' sl slack' hcf ih =>
    obtain ⟨pc, hGc, -, hbound, hstep⟩ := st.step_live h hlt hq (by simpa [c] using hd0) hW
    simp only [c, w, sl, Bool.and_eq_true, decide_eq_true_eq] at hcf
    exact ih _ (hstep (some c) _ st.prog (ConflOk.some hGc (by omega)))
  | case3 os i j confl slack value reason tpos trail hlt c w hd0 os' sl slack' hcf1 hcf2
      v' r' tp' tr' hpr ih =>
    obtain ⟨pc, hGc, hreg, hbound, hstep⟩ := st.step_live h hlt hq (by simpa [c] using hd0) hW
    have hp := hpr ▸ propagatePB_spec (G := G) h.nodup st.prog.ok (h.rep _ pc hGc)
      (reg_clause_false hreg) hGc hbound
    exact ih _ (hstep confl ⟨v', r', tp', tr'⟩ (st.prog.trans hp)
      (Option.isNone_iff_eq_none.1 hcf2 ▸ ConflOk.none))
  | case4 os i j confl slack value reason tpos trail hlt c w hd0 os' sl slack' _ _ ih =>
    obtain ⟨-, -, -, -, hstep⟩ := st.step_live h hlt hq (by simpa [c] using hd0) hW
    exact ih _ (hstep confl _ st.prog st.confl)
  | case5 os i j confl slack value reason tpos trail hlt =>
    have hP : P = pairsL s.occ[f]!.toList := by
      simpa [pairsL_short (show (s.occ[f]!.toList.drop i).length ≤ 1 by grind [st.size])]
        using st.split
    exact ⟨rfl, rfl, by simpa [Array.toList_shrink, ← hP] using st.taken, st.slack_size,
      fun c pc hG hr => by grind [st.slack_sum c pc hG hr, hW c pc hG hr],
      st.prog, st.confl⟩

private theorem pbLoop_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (hq : s.qhead < s.asg.trail.size) :
    let f := s.asg.trail[s.qhead]! ^^^ 1
    PBPost s G f (pbLoop s.cons s.alive s.lits s.coeffs s.watches s.occ[f]! 0 0 none s.slack
      s.asg.value s.asg.reason s.asg.tpos s.asg.trail) :=
  pbLoop_inv h hq (fun c pc hG hr => by
      rw [slack_succ h.nodup h.asg hq (h.rep c pc hG) (reg_clause_false hr),
        h.occ_exact c pc hG hr])
    s.occ[_]! 0 0 none s.slack s.asg []
    ⟨rfl, fun _ _ => rfl, by simp, le_rfl, by simp [flatL], h.slack_size,
      fun c pc hG hr => by simp [psum, slackOk_iff.1 hs c pc hG hr],
      AsgProgress.refl h.asg, ConflOk.none⟩

/-! ### The clause loop -/

private theorem keepLive_toList (alive : ByteArray) (ws : Array ℕ) (i j : ℕ) (hji : j ≤ i) :
    (keepLive alive ws i j).toList =
      ws.toList.take j ++ (ws.toList.drop i).filter (fun c => alive.get! c != 0) := by
  fun_induction keepLive alive ws i j with
  | case1 ws i j hi c h0 ih =>
    rw [ih (by omega), List.drop_eq_getElem_cons (i := i) (by simpa using hi)]
    simp_all [c]
  | case2 ws i j hi c h0 ih =>
    rw [ih (by omega), take_set (by omega), drop_set (by omega),
      List.drop_eq_getElem_cons (i := i) (by simpa using hi)]
    simp_all [c]
  | case3 ws i j hi =>
    rw [List.drop_eq_nil_of_le (by grind)]
    simp

/-- `nonFalse` returns the first non-false position from `k`, or `e`. -/
private theorem nonFalse_spec (lits : Array ℕ) (value : ByteArray) (k e : ℕ) (hk : k ≤ e) :
    k ≤ nonFalse lits value k e ∧ nonFalse lits value k e ≤ e ∧
    (nonFalse lits value k e < e → litVal value lits[nonFalse lits value k e]! ≠ 2) ∧
    ∀ q, k ≤ q → q < nonFalse lits value k e → litVal value lits[q]! = 2 := by
  fun_induction nonFalse lits value k e with
  | case1 k hke h => exact ⟨le_rfl, by omega, fun _ => by simpa using h, by omega⟩
  | case2 k hke h ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    exact ⟨by omega, h2, h3, fun q hq1 hq2 => by grind⟩
  | case3 k hke => exact ⟨hk, le_rfl, by omega, by omega⟩

/-- The first watch swap puts `f` second and keeps the pair of watched literals. -/
private theorem first_swap {lits : Array ℕ} {p f : ℕ} (hp : p + 1 < lits.size)
    (hf : f = lits[p]! ∨ f = lits[p + 1]!) :
    let lits1 := if (lits[p]! == f) = true then lits.swapIfInBounds p (p + 1) else lits
    lits1[p + 1]! = f ∧
    (∀ ℓ : ℕ, [lits1[p]!, lits1[p + 1]!].count ℓ = [lits[p]!, lits[p + 1]!].count ℓ) ∧
    lits1.size = lits.size ∧ (lits1 = lits ∨ lits1 = lits.swapIfInBounds p (p + 1)) := by
  by_cases h : lits[p]! = f
  · exact ⟨by grind, fun ℓ => by grind, by simp [h], Or.inr (by simp [h])⟩
  · simp [h, (hf.resolve_left (Ne.symm h)).symm]

private theorem value3 {n : ℕ} {a : Asg} (ha : AsgOk n a) {ℓ : ℕ} (hℓ : ℓ < 2 * n) :
    a.value.get! ℓ = 0 ∨ a.value.get! ℓ = 1 ∨ a.value.get! ℓ = 2 := by
  rw [ha.value_eq ℓ hℓ]
  split_ifs <;> simp

/-- An assignment of an unassigned code keeps a false code false. -/
private theorem false_after {n : ℕ} {a : Asg} (ha : AsgOk n a) {f ℓ r : ℕ}
    (hℓ : ℓ < 2 * n) (hff : a.value.get! f = 2) (h0 : a.value.get! ℓ = 0) :
    (a.assign ℓ r).value.get! f = 2 := by
  rw [Asg.assign, byteArray_get!_setPair _ (ha.value_size ▸ hℓ) (ha.value_size ▸ xor_one_lt.2 hℓ)]
  split_ifs <;> grind

/-- The postcondition of the clause watch loop on `h`. -/
private structure WatchPost (s : EState) (G : ℕ → Option PBConstr) (f : ℕ) (slack : Array ℤ)
    (a0 : Asg) (h : Hot) : Prop where
  slack : h.slack = slack
  lits_size : h.lits.size = s.lits.size
  rep : ∀ c pc, G c = some pc → Rep s.vars h.lits s.coeffs s.cons[c]! pc
  stored : ∀ c pc, G c = some pc → s.cons[c]!.clause = false →
    stored h.lits s.coeffs s.cons[c]! = stored s.lits s.coeffs s.cons[c]!
  watches_size : h.watches.size = 2 * s.vars.size
  watches_f : h.watches[f]! = #[]
  watch_name : ∀ ℓ : ℕ, ∀ c ∈ h.watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true
  arr_name : ∀ c ∈ h.arr, c < s.cons.size ∧ s.cons[c]!.clause = true
  watch_count : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
    h.watches[ℓ]!.count c + (if ℓ = f then h.arr.count c else 0) ≤
      [h.lits[s.cons[c]!.start]!, h.lits[s.cons[c]!.start + 1]!].count ℓ
  prog : AsgProgress s.vars G a0 (hotAsg h)
  confl : ConflOk s.vars G h.trail h.confl

/-- The loop invariant of the clause watch loop. -/
private structure WatchState (s : EState) (G : ℕ → Option PBConstr) (f : ℕ) (a0 : Asg)
    (ws : Array ℕ) (i j : ℕ) (lits : Array ℕ) (watches : Array (Array ℕ)) (a : Asg) :
    Prop where
  jle : j ≤ i
  ile : i ≤ ws.size
  prog : AsgProgress s.vars G a0 a
  val_f : a.value.get! f = 2
  lits_size : lits.size = s.lits.size
  rep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc
  stored : ∀ c pc, G c = some pc → s.cons[c]!.clause = false →
    stored lits s.coeffs s.cons[c]! = stored s.lits s.coeffs s.cons[c]!
  kept : ∀ c ∈ ws.toList.take j, c < s.cons.size ∧ s.cons[c]!.clause = true
  pend : ∀ c ∈ ws.toList.drop i, c < s.cons.size ∧ s.cons[c]!.clause = true
  watch_name : ∀ ℓ : ℕ, ∀ c ∈ watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true
  watches_f : watches[f]! = #[]
  watches_size : watches.size = 2 * s.vars.size
  watch_count : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
    watches[ℓ]!.count c + (if ℓ = f then
      (ws.toList.take j).count c + (ws.toList.drop i).count c else 0) ≤
      [lits[s.cons[c]!.start]!, lits[s.cons[c]!.start + 1]!].count ℓ

/-- Finishing the clause watch loop from a valid `WatchState`, either at loop end or on conflict. -/
private theorem WatchState.toPost {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {slack : Array ℤ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ}
    {watches : Array (Array ℕ)} {a : Asg} (st : WatchState s G f a0 ws i j lits watches a)
    {arr : Array ℕ} {cf : Option ℕ}
    (harr : arr.toList =
      ws.toList.take j ++ (ws.toList.drop i).filter fun c => s.alive.get! c != 0)
    (hcf : ConflOk s.vars G a.trail cf) :
    WatchPost s G f slack a0
      ⟨cf, arr, lits, watches, slack, a.value, a.reason, a.tpos, a.trail⟩ :=
  ⟨rfl, st.lits_size, st.rep, st.stored, st.watches_size, st.watches_f, st.watch_name,
    fun c hc => (List.mem_append.1 (harr ▸ Array.mem_toList_iff.2 hc)).elim (st.kept c)
      fun h' => st.pend c (List.mem_of_mem_filter h'),
    fun c pc hc hcl ℓ => by
      have hc' : (s.alive.get! c != 0) = true := by simpa using ((h.live c).1 (by simp [hc])).2
      have hcount : arr.count c = (ws.toList.take j).count c + (ws.toList.drop i).count c := by
        rw [← Array.count_toList, harr, List.count_append,
          List.count_filter (p := fun c => s.alive.get! c != 0) (a := c) hc']
      simpa [hcount] using st.watch_count c pc hc hcl ℓ,
    st.prog, hcf⟩

/-- Dropping a dead clause from the pending watch list preserves `WatchState`. -/
private theorem WatchState.drop_dead {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} (st : WatchState s G f a0 ws i j lits watches a) (hi : i < ws.size)
    (hal0 : s.alive.get! ws[i]! = 0) :
    WatchState s G f a0 ws (i + 1) j lits watches a :=
  have hP0 : ws.toList.drop i = ws[i]! :: ws.toList.drop (i + 1) := by
    rw [getElem!_pos ws i hi, ← Array.getElem_toList]
    exact List.drop_eq_getElem_cons (by simpa using hi)
  { st with
    jle := Nat.le_succ_of_le st.jle, ile := by omega
    pend := fun c hc => st.pend c (hP0.symm ▸ List.mem_cons_of_mem _ hc)
    watch_count := fun c pc hc hcl ℓ => by
      simpa [hP0, show ws[i]! ≠ c from fun h' => ((h.live c).1 (by simp [hc])).2 (h' ▸ hal0)] using
        st.watch_count c pc hc hcl ℓ }

/-- Keeping `c0` watched by `f` (writing it to slot `j`) advances `(i, j)` to `(i + 1, j + 1)`. -/
private theorem WatchState.keep_watch {s : EState} {G : ℕ → Option PBConstr}
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} {c0 : ℕ}
    (st : WatchState s G f a0 ws i j lits watches a) (hi : i < ws.size)
    (hP0 : ws.toList.drop i = c0 :: ws.toList.drop (i + 1))
    (hc0lt : c0 < s.cons.size) (hc0cl : s.cons[c0]!.clause = true) :
    WatchState s G f a0 (ws.set! j c0) (i + 1) (j + 1) lits watches a :=
  have hK1 := take_set (ws := ws) (j := j) (Nat.lt_of_le_of_lt st.jle hi) c0
  have hD1 := drop_set (ws := ws) (i := i) (j := j) (Nat.lt_succ_of_le st.jle) c0
  { st with
    jle := Nat.add_le_add_right st.jle 1, ile := by grind [Array.size_set!, st.ile]
    kept := fun c hc => (List.mem_append.1 (hK1 ▸ hc)).elim (st.kept c)
      fun h' => List.mem_singleton.1 h' ▸ ⟨hc0lt, hc0cl⟩
    pend := fun c hc => st.pend c (hP0.symm ▸ List.mem_cons_of_mem _ (hD1 ▸ hc))
    watch_count := fun c pc hc hcl ℓ => by grind [st.watch_count c pc hc hcl ℓ] }

/-- Normalizing a live watched clause puts `f` in watch slot `start + 1`, preserves `WatchState`,
and extracts its layout, representation, and keep-watch step. -/
private theorem WatchState.normalize_watch {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} (st : WatchState s G f a0 ws i j lits watches a) (hi : i < ws.size)
    {c0 p : ℕ} {lits1 : Array ℕ} (hc0 : c0 = ws[i]!) (hp : p = s.cpos[c0]!)
    (hl1 : lits1 = if _ : (lits[p]! == f) = true then lits.swapIfInBounds p (p + 1) else lits)
    (hal0 : s.alive.get! c0 ≠ 0) :
    ∃ pc0, G c0 = some pc0 ∧ s.cons[c0]!.clause = true ∧ s.cons[c0]!.start = p ∧
      (if _ : c0 + 1 < s.cpos.size then s.cpos[c0 + 1]! else lits1.size) = p + s.cons[c0]!.size ∧
      0 < pc0.degree ∧ 2 ≤ s.cons[c0]!.size ∧ ws.toList.drop i = c0 :: ws.toList.drop (i + 1) ∧
      lits1[p + 1]! = f ∧ lits1[p]! < 2 * s.vars.size ∧
      WatchState s G f a0 ws i j lits1 watches a ∧
      WatchState s G f a0 (ws.set! j c0) (i + 1) (j + 1) lits1 watches a := by
  have hP0 : ws.toList.drop i = c0 :: ws.toList.drop (i + 1) := by
    simp [hc0, getElem!_pos ws i hi, ← Array.getElem_toList]
  obtain ⟨hc0lt, hc0cl⟩ := st.pend c0 (hP0.symm ▸ List.mem_cons_self)
  obtain ⟨pc0, hG0⟩ := Option.isSome_iff_exists.1 ((h.live c0).2 ⟨hc0lt, hal0⟩)
  obtain ⟨hc01, -⟩ := h.live_pos hG0
  obtain ⟨hst0, hend0⟩ := h.layout c0 hc01 hc0lt
  obtain ⟨hd0, hsz0, -⟩ := (st.rep c0 pc0 hG0).clause hc0cl
  have hfin0 := range_end h.layout _ c0 rfl hc01 hc0lt
  have hfw : f = lits[p]! ∨ f = lits[p + 1]! := by
    have hcf := st.watch_count c0 pc0 hG0 hc0cl f
    simp only [↓reduceIte, hP0, hst0, ← hp, List.count_cons, List.count_nil, beq_iff_eq] at hcf
    grind
  obtain ⟨hl1f, hl1c, hl1s, hl1e⟩ :=
    (by simpa using hl1 : lits1 = if (lits[p]! == f) = true then lits.swapIfInBounds p (p + 1)
      else lits) ▸ first_swap (lits := lits) (p := p) (by grind [st.lits_size]) hfw
  have hp1 : LitsPerm s G c0 lits lits1 := hl1e.elim (·.symm ▸ LitsPerm.refl st.rep)
    (·.symm ▸ swap_live h st.lits_size st.rep hG0 hc0cl
      (by omega) (by omega) (by omega) (by omega))
  have st1 : WatchState s G f a0 ws i j lits1 watches a :=
    { st with
      lits_size := hl1s.trans st.lits_size, rep := hp1.rep
      stored := fun c pc hc hcl => (hp1.stored_nonclause c pc hc hcl).trans (st.stored c pc hc hcl)
      watch_count := fun c pc hc hcl ℓ => (em (c = c0)).elim
        (fun e => by simpa [e, hst0, ← hp, hl1c ℓ] using st.watch_count c0 pc (e ▸ hc) (e ▸ hcl) ℓ)
        fun hcc => by simpa [hp1.watches_other c pc hc hcl hcc] using st.watch_count c pc hc hcl ℓ }
  exact ⟨pc0, hG0, hc0cl, hp ▸ hst0, by simp [h.cpos_size, st1.lits_size, ← hend0, hst0, hp],
    hd0, hsz0, hP0, hl1f, (st1.rep c0 pc0 hG0).lt _ (by
      simpa only [scodes, Nat.add_zero, hst0, hp] using
        mem_seg (L := lits1) (p := s.cons[c0]!.start) (k := s.cons[c0]!.size) (t := 0) (by omega)),
    st1, st1.keep_watch hi hP0 hc0lt hc0cl⟩

/-- Moving watch slot `start + 1` of clause `c0` from `f` to a non-false literal at index `k`
preserves `WatchState`. -/
private theorem WatchState.move_watch {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits1 : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} {c0 k : ℕ} {pc0 : PBConstr}
    (st1 : WatchState s G f a0 ws i j lits1 watches a) (hi : i < ws.size)
    (hP0 : ws.toList.drop i = c0 :: ws.toList.drop (i + 1))
    (hG0 : G c0 = some pc0) (hc0cl : s.cons[c0]!.clause = true)
    (hl1f : lits1[s.cons[c0]!.start + 1]! = f)
    (hk1 : s.cons[c0]!.start + 2 ≤ k) (hke : k < s.cons[c0]!.start + s.cons[c0]!.size)
    (hk3 : litVal a.value lits1[k]! ≠ 2) :
    WatchState s G f a0 ws (i + 1) j
      (lits1.swapIfInBounds (s.cons[c0]!.start + 1) k)
      (watches.modify lits1[k]! (·.push c0)) a := by
  obtain ⟨hc01, hc0lt⟩ := h.live_pos hG0
  have hfin0 := range_end h.layout _ c0 rfl hc01 hc0lt
  have hp2 := swap_live h st1.lits_size st1.rep hG0 hc0cl (x := s.cons[c0]!.start + 1) (y := k)
    (by omega) (by omega) (by omega) (by omega)
  exact
    { st1 with
      jle := Nat.le_succ_of_le st1.jle, ile := by omega, lits_size := by simp [st1.lits_size]
      rep := hp2.rep
      stored := fun c pc hc hcl => (hp2.stored_nonclause c pc hc hcl).trans (st1.stored c pc hc hcl)
      pend := fun c hc => st1.pend c (hP0.symm ▸ List.mem_cons_of_mem _ hc)
      watch_name := fun ℓ c hc => by grind [st1.watch_name ℓ c]
      watches_f := by simp [show lits1[k]! ≠ f from fun h' => hk3 (h' ▸ st1.val_f), st1.watches_f]
      watches_size := by simp [st1.watches_size]
      watch_count := fun c pc hc hcl ℓ => (em (c = c0)).elim
        (fun e => by
          have h0 := st1.watch_count c pc hc hcl ℓ
          simp only [e, count_modify_push, hP0, hl1f, List.count_cons, List.count_nil,
            beq_iff_eq] at h0 ⊢
          grind [st1.lits_size])
        fun hcc => by
          obtain ⟨ew0, ew1⟩ := hp2.watches_other c pc hc hcl hcc
          rw [count_modify_push, ew0, ew1]
          by_cases hℓ : ℓ = f <;>
            simpa [hP0, hℓ, Ne.symm hcc] using st1.watch_count c pc hc hcl ℓ }

/-- When `nonFalse` finds no replacement literal for a live watched clause, only watch slot `start`
can remain unfalsified. -/
private theorem WatchState.no_replacement {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} (st : WatchState s G f a0 ws i j lits watches a) (hi : i < ws.size)
    {c0 p e : ℕ} {lits1 : Array ℕ} (hc0 : c0 = ws[i]!) (hp : p = s.cpos[c0]!)
    (hl1 : lits1 = if _ : (lits[p]! == f) = true then lits.swapIfInBounds p (p + 1) else lits)
    (he : e = if _ : c0 + 1 < s.cpos.size then s.cpos[c0 + 1]! else lits1.size)
    (hal0 : s.alive.get! c0 ≠ 0) (hke : ¬ nonFalse lits1 a.value (p + 2) e < e) :
    ∃ pc0, G c0 = some pc0 ∧ s.cons[c0]!.start = p ∧ 0 < pc0.degree ∧
      lits1[p]! < 2 * s.vars.size ∧
      WatchState s G f a0 ws i j lits1 watches a ∧
      WatchState s G f a0 (ws.set! j c0) (i + 1) (j + 1) lits1 watches a ∧
      (scodes lits1 s.cons[c0]!).filter (fun ℓ => a.value.get! ℓ != 2) =
        if a.value.get! lits1[p]! != 2 then [lits1[p]!] else [] := by
  obtain ⟨pc0, hG0, -, hst0, hend0, hd0, hsz0, -, hl1f, ho, st1, stKeep⟩ :=
    st.normalize_watch h hi hc0 hp hl1 hal0
  have he' : e = p + s.cons[c0]!.size := he.trans hend0
  obtain ⟨-, hk2, -, hk4⟩ := nonFalse_spec lits1 a.value (p + 2) e (by rw [he']; omega)
  refine ⟨pc0, hG0, hst0, hd0, ho, st1, stKeep, ?_⟩
  rw [← hst0]
  exact scodes_filter (by omega) fun k' h1 h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h'
    · simpa [hst0, hl1f] using st1.val_f
    · simpa [hst0, litVal] using hk4 (p + k') (by omega) (by omega)

private theorem watchLoop_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {slack : Array ℤ} {a0 : Asg} (ws : Array ℕ) (i j : ℕ) (lits : Array ℕ)
    (watches : Array (Array ℕ)) (a : Asg) (st : WatchState s G f a0 ws i j lits watches a) :
    WatchPost s G f slack a0
      (watchLoop s.cpos s.alive f ws i j lits watches slack a.value a.reason a.tpos a.trail) := by
  obtain ⟨value, reason, tpos, trail⟩ := a
  fun_induction watchLoop s.cpos s.alive f ws i j lits watches slack value reason tpos trail with
  | case1 ws i j lits watches value reason tpos trail hi c hal0 ih =>
    exact ih (st.drop_dead h hi (by simpa [c] using hal0))
  | case2 ws i j lits watches value reason tpos trail hi c hal0 p lits1 o vo hv1 ih =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, stKeep⟩ :=
      st.normalize_watch h hi (c0 := c) (p := p) (lits1 := lits1) rfl rfl rfl (by simpa using hal0)
    exact ih stKeep
  | case3 ws i j lits watches value reason tpos trail hi c hal0 p lits1 o vo hv1 e k hke lits2
      watches2 ih =>
    obtain ⟨pc0, hG0, hc0cl, hst0, hend0, -, hsz0, hP0, hl1f, -, st1, -⟩ :=
      st.normalize_watch h hi (c0 := c) (p := p) (lits1 := lits1) rfl rfl rfl (by simpa using hal0)
    obtain ⟨hk1, -, hk3, -⟩ :=
      nonFalse_spec lits1 value (p + 2) e ((show e = _ from hend0) ▸ by omega)
    have hfin0 := range_end h.layout _ c rfl (h.live_pos hG0).1 (h.live_pos hG0).2
    have hw2 : watches2 = watches.modify lits1[k]! (·.push c) := by
      simp [watches2, show lits2[p + 1]! = lits1[k]! by grind [st1.lits_size]]
    exact ih (by
      simpa only [hw2, lits2, ← hst0] using st1.move_watch (k := k) h hi hP0 hG0 hc0cl
        (hst0.symm ▸ hl1f) (by omega) (by grind) (hk3 hke))
  | case4 ws i j lits watches value reason tpos trail hi c hal0 p lits1 o vo hv1 e k hke ws' hv0
      v' r' tp' tr' hass ih =>
    obtain ⟨pc0, hG0, -, hd0, ho, st1, stKeep, hall⟩ := st.no_replacement h hi (c0 := c) (p := p)
      (e := e) (lits1 := lits1) rfl rfl rfl rfl (by simpa using hal0) hke
    have hv0' : value.get! lits1[p]! = 0 := by simpa [vo, o, litVal] using hv0
    exact ih { stKeep with
      prog := st.prog.trans (hass ▸ AsgProgress.assign st.prog.ok ho hv0' hG0 (forces_iff.2
        ⟨st.prog.ok.not_mem_of_zero h.nodup ho hv0',
          slack_one h.nodup st.prog.ok (st1.rep c pc0 hG0) (by simpa [hv0'] using hall) hd0⟩))
      val_f := hass ▸ false_after st.prog.ok ho st.val_f hv0' }
  | case5 ws i j lits watches value reason tpos trail hi c hal0 p lits1 o vo hv1 e k hke ws' hv0 =>
    obtain ⟨pc0, hG0, -, hd0, ho, st1, stKeep, hall⟩ := st.no_replacement h hi (c0 := c) (p := p)
      (e := e) (lits1 := lits1) rfl rfl rfl rfl (by simpa using hal0) hke
    have hv2 : value.get! lits1[p]! = 2 := by
      rcases value3 st.prog.ok ho with h' | h' | h' <;> simp_all [vo, o, litVal]
    exact stKeep.toPost h
      (keepLive_toList s.alive ws' (i + 1) (j + 1) (Nat.add_le_add_right st.jle 1))
      (ConflOk.some hG0 (slack_none h.nodup st.prog.ok (st1.rep c pc0 hG0)
        (by simpa [hv2] using hall) hd0))
  | case6 ws i j lits watches value reason tpos trail hi =>
    exact st.toPost h
      (by simp [List.drop_eq_nil_of_le (show ws.toList.length ≤ i by grind [st.ile])]) ConflOk.none

private theorem watchLoop_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} (hf : f < s.watches.size) {slack : Array ℤ} {a : Asg} (ha : AsgOk s.vars.size a)
    (hff : a.value.get! f = 2) :
    WatchPost s G f slack a (watchLoop s.cpos s.alive f s.watches[f]! 0 0 s.lits
      (s.watches.set f #[] hf) slack a.value a.reason a.tpos a.trail) :=
  watchLoop_inv h s.watches[f]! 0 0 s.lits (s.watches.set f #[] hf) a
    ⟨le_rfl, Nat.zero_le _, AsgProgress.refl ha, hff, rfl, h.rep, fun _ _ _ _ => rfl, by simp,
      fun c hc => h.watch_name f c (by simpa using hc), fun ℓ c hc => by
        simp only [getElem!_set] at hc
        split at hc <;> first | simp at hc | exact h.watch_name ℓ c hc,
      by simp, by simp [h.watches_size], fun c pc hG hcl ℓ => by
        by_cases e : f = ℓ
        · subst e
          simpa using h.watch_count c pc hG hcl f
        · simpa [e, Ne.symm e] using h.watch_count c pc hG hcl ℓ⟩

/-! ### The outer propagation loop -/

/-- The invariant after a change of the fields that propagation changes. -/
private theorem core {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {lits : Array ℕ} {watches occ : Array (Array ℕ)} {slack : Array ℤ} {asg : Asg}
    {qhead : ℕ} (hasg : AsgOk s.vars.size asg) (hq : qhead ≤ asg.trail.size)
    (hws : watches.size = 2 * s.vars.size) (hos : occ.size = 2 * s.vars.size)
    (hsl : slack.size = s.cons.size) (hls : lits.size = s.lits.size)
    (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc)
    (hoe : ∀ ℓ : ℕ, occ[ℓ]!.size % 2 = 0)
    (hon : ∀ ℓ : ℕ, ∀ p ∈ pairsL occ[ℓ]!.toList, p.1 < s.cons.size ∧
      (s.alive.get! p.1 ≠ 0 → reg s.cons[p.1]! = true))
    (hox : ∀ c pc, G c = some pc → reg s.cons[c]! = true → ∀ ℓ : ℕ,
      wsum c occ[ℓ]! = (((stored lits s.coeffs s.cons[c]!).filter (·.2 == ℓ)).map (·.1)).sum)
    (hwn : ∀ ℓ : ℕ, ∀ c ∈ watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true)
    (hwc : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
      watches[ℓ]!.count c ≤ [lits[s.cons[c]!.start]!, lits[s.cons[c]!.start + 1]!].count ℓ) :
    InvCore { s with lits, watches, occ, slack, asg, qhead } G :=
  { h with
    asg := hasg, watches_size := hws, occ_size := hos, qhead_le := hq, slack_size := hsl,
    coeffs_size := hls.symm ▸ h.coeffs_size, layout := fun c h1 h2 => hls.symm ▸ h.layout c h1 h2,
    rep := hrep, occ_even := hoe, occ_name := hon, occ_exact := hox, watch_name := hwn,
    watch_count := hwc }

/-- The occurrence lists after one literal's list is compacted. -/
private theorem occ_after {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {f : ℕ}
    (hf : f < s.occ.size) {arr : Array ℕ}
    (harr : arr.toList = flatL ((pairsL s.occ[f]!.toList).filter fun p => s.alive.get! p.1 != 0)) :
    let occ := (s.occ.set f #[] hf).set! f arr
    occ.size = 2 * s.vars.size ∧ (∀ ℓ : ℕ, occ[ℓ]!.size % 2 = 0) ∧
    (∀ ℓ : ℕ, ∀ p ∈ pairsL occ[ℓ]!.toList, p.1 < s.cons.size ∧
      (s.alive.get! p.1 ≠ 0 → reg s.cons[p.1]! = true)) ∧
    (∀ c pc, G c = some pc → reg s.cons[c]! = true → ∀ ℓ : ℕ,
      wsum c occ[ℓ]! = (((stored s.lits s.coeffs s.cons[c]!).filter (·.2 == ℓ)).map (·.1)).sum) ∧
    OccFiltered s.alive s.occ occ := by
  intro occ
  have hget : ∀ ℓ, occ[ℓ]! = if f = ℓ then arr else s.occ[ℓ]! := fun ℓ => by grind
  exact ⟨by simp [occ, h.occ_size],
    fun ℓ => (em (f = ℓ)).elim (fun e => by simp [hget, e, ← Array.length_toList, harr])
      fun e => by simpa [hget, e] using h.occ_even ℓ,
    fun ℓ p hp => (em (f = ℓ)).elim
      (fun e => h.occ_name f p (by simpa [hget, e, harr] using hp : _ ∧ _).1)
      fun e => h.occ_name ℓ p (by simpa [hget, e] using hp),
    fun c pc hG hr ℓ => (em (f = ℓ)).elim
      (fun e => by simpa [hget, e] using
        (wsum_filter ((h.live c).1 (by simp [hG])).2 harr).trans (e ▸ h.occ_exact c pc hG hr f))
      fun e => by simpa [hget, e] using h.occ_exact c pc hG hr ℓ,
    occFiltered_iff.2 fun ℓ => (em (f = ℓ)).elim
      (fun e => .inr (by simp [hget, e, harr])) fun e => .inl (by simp [hget, e])⟩

/-- The state after propagation, from the results of `propLoop`. -/
private def res (s : EState) (q' : ℕ) (occ' : Array (Array ℕ)) (H : Hot) : EState :=
  { s with lits := H.lits, watches := H.watches, occ := occ', slack := H.slack, asg := hotAsg H,
           qhead := q' }

/-- Completing one `propLoop` iteration when `pbLoop` detects a conflict. -/
private theorem propLoop_step_pb {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {H1 : Hot} (hq : s.qhead < s.asg.trail.size)
    (hfo : s.asg.trail[s.qhead]! ^^^ 1 < s.occ.size)
    (hP : PBPost s G (s.asg.trail[s.qhead]! ^^^ 1) H1) :
    PropOut s G (res s (s.qhead + 1)
      ((s.occ.set (s.asg.trail[s.qhead]! ^^^ 1) #[] hfo).set! (s.asg.trail[s.qhead]! ^^^ 1) H1.arr)
      H1, H1.confl) := by
  obtain ⟨hl1, hw1, harr1, hsz1, hsl1, ⟨ha1, he1, hch1⟩, hcf1⟩ := hP
  obtain ⟨hosz, hoe, hon, hox, hocc⟩ := occ_after h hfo harr1
  exact ⟨⟨_, _, _, _, _, _, rfl⟩,
    core h ha1 (Nat.le_trans (Nat.succ_le_of_lt hq) he1.size_le) (hw1 ▸ h.watches_size) hosz hsz1
      (congrArg Array.size hl1) (hl1 ▸ h.rep) hoe hon (hl1 ▸ hox) (hw1 ▸ h.watch_name)
      (hl1 ▸ hw1 ▸ h.watch_count),
    slackOk_iff.2 fun c pc hG hr => (hsl1 c pc hG hr).trans
      (congrArg (VeriPB.slack · pc) (ext_tlits he1 hq).symm),
    he1, hch1, hocc, hcf1⟩

/-- Completing one `propLoop` iteration across both `pbLoop` and `watchLoop`. -/
private theorem propLoop_step_watch {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {H1 H2 : Hot} (hq : s.qhead < s.asg.trail.size)
    (hf : s.asg.trail[s.qhead]! ^^^ 1 < 2 * s.vars.size)
    (hfo : s.asg.trail[s.qhead]! ^^^ 1 < s.occ.size)
    (hP : PBPost s G (s.asg.trail[s.qhead]! ^^^ 1) H1)
    (hW : WatchPost s G (s.asg.trail[s.qhead]! ^^^ 1) H1.slack (hotAsg H1) H2) :
    let f := s.asg.trail[s.qhead]! ^^^ 1
    PropOut s G ({ s with
      lits := H2.lits
      watches := H2.watches.set! f H2.arr
      occ := (s.occ.set f #[] hfo).set! f H1.arr
      slack := H2.slack
      asg := hotAsg H2
      qhead := s.qhead + 1 }, H2.confl) := by
  intro f
  obtain ⟨-, -, harr1, hsz1, hsl1, ⟨ha1, he1, hch1⟩, -⟩ := hP
  obtain ⟨hsl2, hls2, hrep2, hst2, hwsz2, hwf2, hwn2, harr2, hwc2, ⟨ha2, he2, hch2⟩, hcf2⟩ := hW
  obtain ⟨hosz, hoe, hon, hox, hocc⟩ := occ_after h hfo harr1
  have hfw : f < H2.watches.size := hwsz2 ▸ hf
  have hq1 : s.qhead + 1 ≤ (hotAsg H1).trail.size := Nat.le_trans (Nat.succ_le_of_lt hq) he1.size_le
  exact ⟨⟨_, _, _, _, _, _, rfl⟩,
    core h ha2 (Nat.le_trans hq1 he2.size_le) (by simp [hwsz2]) hosz (hsl2 ▸ hsz1) hls2 hrep2 hoe
      hon (fun c pc hG hr ℓ => (hst2 c pc hG (reg_clause_false hr)).symm ▸ hox c pc hG hr ℓ)
      (fun ℓ c hc => by grind [harr2 c, hwn2 ℓ c])
      (fun c pc hG hcl ℓ => (em (f = ℓ)).elim
        (fun e => by
          have h0 := hwc2 c pc hG hcl (s.asg.trail[s.qhead]! ^^^ 1)
          rw [hwf2] at h0
          simpa [← e, f, hfw] using h0)
        fun e => by simpa [e, Ne.symm e, f] using hwc2 c pc hG hcl ℓ),
    slackOk_iff.2 fun c pc hG hr => hsl2 ▸ (hsl1 c pc hG hr).trans
      (congrArg (VeriPB.slack · pc) ((ext_tlits he1 hq).symm.trans (ext_tlits he2 hq1).symm)),
    he1.trans he2, hch1.ext he2 hch2, hocc, hcf2⟩

private theorem propLoop_inv {G : ℕ → Option PBConstr} :
    ∀ (fuel : ℕ) (s : EState), InvCore s G → SlackOk s G →
    ∀ q' occ' (H : Hot), propLoop s.cons s.cpos s.alive s.coeffs fuel s.qhead s.lits s.watches
      s.occ s.slack s.asg.value s.asg.reason s.asg.tpos s.asg.trail = (q', occ', H) →
    PropOut s G (res s q' occ' H, H.confl)
  | 0, s, h, hs, q', occ', H, hR => by
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [propLoop, Prod.mk.injEq] using hR
    exact PropOut.refl h hs
  | fuel + 1, s, h, hs, q', occ', H, hR => by
    rw [propLoop] at hR
    split at hR
    · rename_i hq
      set f := s.asg.trail[s.qhead]! ^^^ 1
      have htqb := getElem!_pos s.asg.trail s.qhead hq
      have hf : f < 2 * s.vars.size := xor_one_lt.2 (htqb ▸ h.asg.trail_lt _ (Array.getElem_mem hq))
      have hfo : f < s.occ.size := h.occ_size ▸ hf
      have hfw : f < s.watches.size := h.watches_size ▸ hf
      simp only [Array.swapAt!_def hfo] at hR
      rw [(getElem!_pos s.occ f hfo).symm] at hR
      have hP : PBPost s G f _ := pbLoop_spec h hs hq
      generalize pbLoop s.cons s.alive s.lits s.coeffs s.watches s.occ[f]! 0 0 none s.slack
        s.asg.value s.asg.reason s.asg.tpos s.asg.trail = H1 at hP hR
      split at hR
      · obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using hR
        exact propLoop_step_pb h hq hfo hP
      · simp only [hP.lits, hP.watches, Array.swapAt!_def hfw] at hR
        rw [(getElem!_pos s.watches f hfw).symm] at hR
        have hm : s.asg.trail[s.qhead] ∈ (hotAsg H1).trail := Array.mem_def.2
          ((asgExt_iff.1 hP.prog.ext).1.subset (Array.mem_def.1 (Array.getElem_mem hq)))
        have hW := watchLoop_spec h hfw (slack := H1.slack) hP.prog.ok (by
          rw [hP.prog.ok.value_eq f hf]
          simp [f, htqb, Nat.xor_assoc, show s.asg.trail[s.qhead] ^^^ 1 ∉ H1.trail from
            not_both hP.prog.ok hm, hm])
        generalize watchLoop s.cpos s.alive f s.watches[f]! 0 0 s.lits (s.watches.set f #[] hfw)
          H1.slack H1.value H1.reason H1.tpos H1.trail = H2 at hW hR
        have hstep2 := propLoop_step_watch h hq hf hfo hP hW
        split at hR
        · obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using hR
          exact hstep2
        · exact hstep2.trans (propLoop_inv fuel _ hstep2.core hstep2.slack q' occ' H hR)
    · obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using hR
      exact PropOut.refl h hs

/-- **Propagation keeps the invariant**, extends the trail by forced entries, only drops pairs of
dead constraints from the occurrence lists, and reports only real conflicts. -/
theorem propagate_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) : PropOut s G s.propagate := by
  have key := propLoop_inv (G := G) (s.asg.value.size + 1) s h hs
  cases s with
  | mk _ _ _ _ _ _ _ _ _ _ asg _ _ _ _ _ _ _ =>
    cases asg
    dsimp only [EState.propagate]
    rcases hR : propLoop .. with ⟨q', occ', H⟩
    cases H
    exact key q' occ' _ hR

end Cslib.Logic.PL.VeriPB.Elab.Sound

end
