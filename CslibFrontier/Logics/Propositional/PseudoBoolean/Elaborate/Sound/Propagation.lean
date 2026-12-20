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
    (ws.set! j c).toList.take (j + 1) = ws.toList.take j ++ [c] := by
  apply List.ext_getElem?
  intro k
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.getElem?_take,
    List.getElem?_set, List.getElem?_append, List.length_take]
  grind

private theorem drop_set {ws : Array ℕ} {i j : ℕ} (hj : j < i + 1) (c : ℕ) :
    (ws.set! j c).toList.drop (i + 1) = ws.toList.drop (i + 1) := by
  apply List.ext_getElem?
  intro k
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
  have hlt0 : i + 1 < s.occ[f]!.toList.length := by simpa [← st.size] using hlt
  have hci : os[i]! = s.occ[f]!.toList[i] := by
    rw [st.unread i le_rfl, getElem!_pos _ _ (by grind)]
    simp
  have hwi : os[i + 1]! = s.occ[f]!.toList[i + 1] := by
    rw [st.unread (i + 1) (by omega), getElem!_pos _ _ (by simpa using hlt0)]
    simp
  rw [hci, hwi, List.append_assoc, List.singleton_append, ← pairsL_drop s.occ[f]!.toList i hlt0,
    st.split]

/-- Skipping a dead constraint in `pbLoop` preserves `PBState`. -/
private theorem PBState.step_dead {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f i j : ℕ} {os : Array ℕ} {confl : Option ℕ} {slack : Array ℤ} {a : Asg} {P : List (ℕ × ℕ)}
    (st : PBState s G f i j os confl slack a P) (hlt : i + 1 < os.size)
    (hd0 : s.alive.get! os[i]! = 0) :
    PBState s G f (i + 2) j os confl slack a (P ++ [(os[i]!, os[i + 1]!)]) where
  size := st.size
  unread t ht := st.unread t (by omega)
  split := st.pair_split hlt
  jle := Nat.le_trans st.jle (Nat.le_add_right _ _)
  taken := by simp [st.taken, List.filter_append, hd0]
  slack_size := st.slack_size
  slack_sum c pc hG hr := by
    have hne : os[i]! ≠ c := fun e => ((h.live c).1 (by simp [hG])).2 (e ▸ hd0)
    simpa [hne] using st.slack_sum c pc hG hr
  prog := st.prog
  confl := st.confl

/-- Processing a live occurrence pair in `pbLoop` preserves the array, pair-split, and slack
invariants, and bounds the constraint's true slack above by its updated counter. -/
private theorem PBState.step_live {s : EState} {G : ℕ → Option PBConstr}
    {f i j : ℕ} {os : Array ℕ} {confl : Option ℕ} {slack : Array ℤ} {a : Asg} {P : List (ℕ × ℕ)}
    {pc : PBConstr} (st : PBState s G f i j os confl slack a P) (hlt : i + 1 < os.size)
    (hq : s.qhead < s.asg.trail.size) (hd0 : s.alive.get! os[i]! ≠ 0)
    (hcs : os[i]! < s.cons.size) (hGc : G os[i]! = some pc) (hreg : reg s.cons[os[i]!]! = true)
    (hW : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc =
        VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc - wsum c s.occ[f]!) :
    VeriPB.slack (tlits s.vars a.trail a.trail.size) pc ≤ slack[os[i]!]! - (os[i + 1]! : ℤ) ∧
    ∀ cf' (a' : Asg), AsgProgress s.vars G s.asg a' → ConflOk s.vars G a'.trail cf' →
      PBState s G f (i + 2) (j + 2) ((os.set! j os[i]!).set! (j + 1) os[i + 1]!) cf'
        (slack.set! os[i]! (slack[os[i]!]! - (os[i + 1]! : ℤ))) a'
        (P ++ [(os[i]!, os[i + 1]!)]) := by
  have hP' := st.pair_split hlt
  have h3 : psum os[i]! P + os[i + 1]! ≤ wsum os[i]! s.occ[f]! := by
    rw [wsum, ← hP', psum_append, psum_append, psum_single]
    simp
  have h4 : VeriPB.slack (tlits s.vars a.trail a.trail.size) pc ≤
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc :=
    (ext_tlits st.prog.ext (k := s.qhead + 1) (by omega)).symm ▸ slack_anti
      (fun _ hl => tlits_sub (Nat.le_trans (Nat.succ_le_of_lt hq) st.prog.ext.size_le) hl) pc
  have hbound : VeriPB.slack (tlits s.vars a.trail a.trail.size) pc ≤
      slack[os[i]!]! - (os[i + 1]! : ℤ) := by
    have := st.slack_sum _ pc hGc hreg
    have := hW _ pc hGc hreg
    omega
  refine ⟨hbound, fun cf' a' hap' hcf' =>
    { size := by simp [st.size]
      unread := fun t ht => by grind [st.jle, st.unread t (by omega)]
      split := hP'
      jle := Nat.add_le_add_right st.jle 2
      taken := by
        rw [take_set (by grind [st.jle]), take_set (by grind [st.jle]), st.taken]
        simp [hd0, flatL_append, flatL]
      slack_size := by simp [st.slack_size]
      slack_sum := fun c pc' hG hr => by
        by_cases hc : os[i]! = c
        · subst hc
          obtain rfl : pc = pc' := Option.some.inj (hGc.symm.trans hG)
          simp only [Array.set!_eq_setIfInBounds, getElem!_setIfInBounds, st.slack_size, hcs,
            ↓reduceIte, and_self, psum_append, psum_single]
          have := st.slack_sum _ pc hGc hr
          omega
        · simpa [hc] using st.slack_sum c pc' hG hr
      prog := hap'
      confl := hcf' }⟩

private theorem pbLoop_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} (hq : s.qhead < s.asg.trail.size)
    (hW : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc =
        VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc - wsum c s.occ[f]!) :
    ∀ n i j (os : Array ℕ) (confl : Option ℕ) (slack : Array ℤ) (a : Asg) (P : List (ℕ × ℕ)),
    os.size - i = n → PBState s G f i j os confl slack a P →
    PBPost s G f (pbLoop s.cons s.alive s.lits s.coeffs s.watches os i j confl slack
      a.value a.reason a.tpos a.trail) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i j os confl slack a P hn st
  rw [pbLoop]
  by_cases hlt : i + 1 < os.size
  · simp only [hlt, ↓reduceIte]
    have hP' := st.pair_split hlt
    obtain ⟨hcs, hcreg⟩ := h.occ_name f (os[i]!, os[i + 1]!) (by simp [← hP'])
    by_cases hd0 : s.alive.get! os[i]! = 0
    · simp only [hd0, beq_self_eq_true, ↓reduceIte]
      exact ih _ (by omega) (i + 2) j os confl slack a _ rfl (st.step_dead h hlt hd0)
    · simp only [show (s.alive.get! os[i]! == 0) = false by simpa using hd0,
        Bool.false_eq_true, ↓reduceIte]
      obtain ⟨pc, hGc⟩ := Option.isSome_iff_exists.1 ((h.live _).2 ⟨hcs, hd0⟩)
      have hreg := hcreg hd0
      obtain ⟨hbound, hstep⟩ := st.step_live hlt hq hd0 hcs hGc hreg hW
      have step := fun cf' (a' : Asg) hap' hcf' =>
        ih (os.size - (i + 2)) (by omega) (i + 2) (j + 2)
          ((os.set! j os[i]!).set! (j + 1) os[i + 1]!) cf'
          (slack.set! os[i]! (slack[os[i]!]! - (os[i + 1]! : ℤ))) a' _ (by simp)
          (hstep cf' a' hap' hcf')
      cases confl with
      | some k0 => exact step (some k0) a st.prog st.confl
      | none =>
        by_cases hneg : slack[os[i]!]! - (os[i + 1]! : ℤ) < 0
        · simp only [Option.isNone_none, hneg, decide_true, Bool.and_self, ↓reduceIte]
          exact step (some os[i]!) a st.prog (ConflOk.some hGc (by omega))
        · simp only [Option.isNone_none, hneg, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
          exact step none _
            (st.prog.trans (propagatePB_spec (G := G) h.nodup st.prog.ok (h.rep _ pc hGc)
              (reg_clause_false hreg) hGc hbound)) ConflOk.none
  · simp only [hlt, ↓reduceIte]
    have hP : P = pairsL s.occ[f]!.toList := by
      simpa [pairsL_short (show (s.occ[f]!.toList.drop i).length ≤ 1 by grind [st.size])]
        using st.split
    refine ⟨rfl, rfl, by simpa [Array.toList_shrink, ← hP] using st.taken, st.slack_size,
      fun c pc hG hr => ?_, st.prog, st.confl⟩
    have h1 := st.slack_sum c pc hG hr
    have h2 := hW c pc hG hr
    dsimp only
    simp only [wsum, ← hP] at h2
    omega

private theorem pbLoop_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (hq : s.qhead < s.asg.trail.size) :
    let f := s.asg.trail[s.qhead]! ^^^ 1
    PBPost s G f (pbLoop s.cons s.alive s.lits s.coeffs s.watches s.occ[f]! 0 0 none s.slack
      s.asg.value s.asg.reason s.asg.tpos s.asg.trail) := by
  have hW : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc =
        VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc -
          wsum c s.occ[s.asg.trail[s.qhead]! ^^^ 1]! :=
    fun c pc hG hr => by
      rw [slack_succ h.nodup h.asg hq (h.rep c pc hG) (reg_clause_false hr),
        h.occ_exact c pc hG hr]
  exact pbLoop_inv h hq hW _ 0 0 s.occ[_]! none s.slack s.asg [] rfl
    ⟨rfl, fun _ _ => rfl, by simp, le_rfl, by simp [flatL], h.slack_size,
      fun c pc hG hr => by simp [psum, slackOk_iff.1 hs c pc hG hr],
      AsgProgress.refl h.asg, ConflOk.none⟩

/-! ### The clause loop -/

private theorem keepLive_toList (alive : ByteArray) :
    ∀ (n : ℕ) (ws : Array ℕ) (i j : ℕ), ws.size - i = n → j ≤ i →
      (keepLive alive ws i j).toList =
        ws.toList.take j ++ (ws.toList.drop i).filter (fun c => alive.get! c != 0)
  | 0, ws, i, j, hn, _ => by
    rw [keepLive, ite_eq_right (by omega), List.drop_eq_nil_of_le (by grind)]
    simp
  | n + 1, ws, i, j, hn, hji => by
    have hi : i < ws.size := by omega
    have hd : ws.toList.drop i = ws[i] :: ws.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (by grind)
    rw [keepLive]
    simp only [hi, ↓reduceIte, getElem!_pos ws i hi]
    split
    · rename_i h0
      rw [keepLive_toList alive n ws (i + 1) j (by omega) (by omega), hd]
      simp [show alive.get! ws[i] = 0 by simpa using h0]
    · rename_i h0
      rw [keepLive_toList alive n _ (i + 1) (j + 1) (by grind) (by omega),
        take_set (by omega), drop_set (by omega), hd]
      simp [show alive.get! ws[i] ≠ 0 by simpa using h0]

/-- `nonFalse` returns the first non-false position from `k`, or `e`. -/
private theorem nonFalse_spec (lits : Array ℕ) (value : ByteArray) :
    ∀ (n k e : ℕ), e - k = n → k ≤ e →
      k ≤ nonFalse lits value k e ∧ nonFalse lits value k e ≤ e ∧
      (nonFalse lits value k e < e → litVal value lits[nonFalse lits value k e]! ≠ 2) ∧
      ∀ q, k ≤ q → q < nonFalse lits value k e → litVal value lits[q]! = 2
  | 0, k, e, hn, hk => by
    rw [nonFalse, ite_eq_right (by omega)]
    exact ⟨hk, le_rfl, by omega, by omega⟩
  | n + 1, k, e, hn, hk => by
    rw [nonFalse, ite_eq_left (by omega)]
    split
    · rename_i h
      exact ⟨le_rfl, by omega, fun _ => by simpa using h, by omega⟩
    · rename_i h
      obtain ⟨h1, h2, h3, h4⟩ := nonFalse_spec lits value n (k + 1) e (by omega) (by omega)
      refine ⟨by omega, h2, h3, fun q hq1 hq2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hq1 with rfl | hq
      · simpa using h
      · exact h4 q hq hq2

/-- The first watch swap puts `f` second and keeps the pair of watched literals. -/
private theorem first_swap {lits : Array ℕ} {p f : ℕ} (hp : p + 1 < lits.size)
    (hf : f = lits[p]! ∨ f = lits[p + 1]!) :
    let lits1 := if (lits[p]! == f) = true then lits.swapIfInBounds p (p + 1) else lits
    lits1[p + 1]! = f ∧
    (∀ ℓ : ℕ, [lits1[p]!, lits1[p + 1]!].count ℓ = [lits[p]!, lits[p + 1]!].count ℓ) ∧
    lits1.size = lits.size ∧ (lits1 = lits ∨ lits1 = lits.swapIfInBounds p (p + 1)) := by
  intro lits1
  by_cases h : lits[p]! = f
  · have e : lits1 = lits.swapIfInBounds p (p + 1) := by simp [lits1, h]
    refine ⟨by grind, fun ℓ => ?_, by simp [e], Or.inr e⟩
    rw [e, show (lits.swapIfInBounds p (p + 1))[p]! = lits[p + 1]! by grind,
      show (lits.swapIfInBounds p (p + 1))[p + 1]! = lits[p]! by grind]
    exact (List.Perm.swap lits[p]! lits[p + 1]! []).count_eq ℓ
  · have e : lits1 = lits := by simp [lits1, h]
    exact ⟨e ▸ (hf.resolve_left (Ne.symm h)).symm, fun _ => by rw [e], by simp [e], Or.inl e⟩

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
      ⟨cf, arr, lits, watches, slack, a.value, a.reason, a.tpos, a.trail⟩ where
  slack := rfl
  lits_size := st.lits_size
  rep := st.rep
  stored := st.stored
  watches_size := st.watches_size
  watches_f := st.watches_f
  watch_name := st.watch_name
  arr_name c hc := by
    rw [← Array.mem_toList_iff, harr] at hc
    exact (List.mem_append.1 hc).elim (st.kept c) fun h' => st.pend c (List.mem_of_mem_filter h')
  watch_count c pc hc hcl ℓ := by
    have hc' : (s.alive.get! c != 0) = true := by simpa using ((h.live c).1 (by simp [hc])).2
    have hcount : arr.count c = (ws.toList.take j).count c + (ws.toList.drop i).count c := by
      rw [← Array.count_toList, harr, List.count_append,
        List.count_filter (p := fun c => s.alive.get! c != 0) (a := c) hc']
    simpa [hcount] using st.watch_count c pc hc hcl ℓ
  prog := st.prog
  confl := hcf

/-- Dropping a dead clause from the pending watch list preserves `WatchState`. -/
private theorem WatchState.drop_dead {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} (st : WatchState s G f a0 ws i j lits watches a) (hi : i < ws.size)
    (hal0 : s.alive.get! ws[i] = 0) :
    WatchState s G f a0 ws (i + 1) j lits watches a := by
  have hP0 : ws.toList.drop i = ws[i] :: ws.toList.drop (i + 1) :=
    List.drop_eq_getElem_cons (by simpa using hi)
  refine { st with
    jle := Nat.le_succ_of_le st.jle
    ile := by omega
    pend := fun c hc => st.pend c (hP0.symm ▸ List.mem_cons_of_mem _ hc)
    watch_count := fun c pc hc hcl ℓ => ?_ }
  have h0 := st.watch_count c pc hc hcl ℓ
  have hne : ws[i] ≠ c := fun h' => ((h.live c).1 (by simp [hc])).2 (h' ▸ hal0)
  simpa [hP0, hne] using h0

/-- Normalizing a live watched clause puts the falsified literal `f` in watch slot `start + 1`
and preserves `WatchState`. -/
private theorem WatchState.normalize_watch {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} {c0 : ℕ} {pc0 : PBConstr}
    (st : WatchState s G f a0 ws i j lits watches a)
    (hP0 : ws.toList.drop i = c0 :: ws.toList.drop (i + 1))
    (hG0 : G c0 = some pc0) (hc0cl : s.cons[c0]!.clause = true) :
    let lits1 := if (lits[s.cons[c0]!.start]! == f) = true then
      lits.swapIfInBounds s.cons[c0]!.start (s.cons[c0]!.start + 1) else lits
    lits1[s.cons[c0]!.start + 1]! = f ∧
    WatchState s G f a0 ws i j lits1 watches a := by
  obtain ⟨hc01, hc0lt⟩ := h.live_pos hG0
  obtain ⟨-, hsz0, -⟩ := (st.rep c0 pc0 hG0).clause hc0cl
  have hfin0 := range_end h.layout _ c0 rfl hc01 hc0lt
  have hfw : f = lits[s.cons[c0]!.start]! ∨ f = lits[s.cons[c0]!.start + 1]! := by
    have hcf := st.watch_count c0 pc0 hG0 hc0cl f
    by_contra hno
    simp only [not_or] at hno
    simp only [↓reduceIte, hP0, List.count_cons, List.count_nil, beq_iff_eq,
      Ne.symm hno.1, Ne.symm hno.2] at hcf
    omega
  obtain ⟨hl1f, hl1c, hl1s, hl1e⟩ :=
    first_swap (lits := lits) (p := s.cons[c0]!.start) (by grind [st.lits_size]) hfw
  intro lits1
  have hp1 : LitsPerm s G c0 lits lits1 := by
    dsimp only [lits1]
    exact hl1e.elim (fun e => e.symm ▸ LitsPerm.refl st.rep) fun e =>
      e.symm ▸ swap_live h st.lits_size st.rep hG0 hc0cl le_rfl (by omega) (by omega) (by omega)
  refine ⟨hl1f,
    { st with
      lits_size := hl1s.trans st.lits_size
      rep := hp1.rep
      stored := fun c pc hc hcl =>
        (hp1.stored_nonclause c pc hc hcl).trans (st.stored c pc hc hcl)
      watch_count := fun c pc hc hcl ℓ => by
        have h0 := st.watch_count c pc hc hcl ℓ
        by_cases hcc : c = c0
        · subst hcc
          rwa [hl1c ℓ]
        · obtain ⟨ew0, ew1⟩ := hp1.watches_other c pc hc hcl hcc
          rwa [ew0, ew1] }⟩

/-- Keeping `c0` watched by `f` (writing it to slot `j`) advances `(i, j)` to `(i + 1, j + 1)`. -/
private theorem WatchState.keep_watch {s : EState} {G : ℕ → Option PBConstr}
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} {c0 : ℕ}
    (st : WatchState s G f a0 ws i j lits watches a) (hi : i < ws.size)
    (hP0 : ws.toList.drop i = c0 :: ws.toList.drop (i + 1))
    (hc0lt : c0 < s.cons.size) (hc0cl : s.cons[c0]!.clause = true) :
    WatchState s G f a0 (ws.set! j c0) (i + 1) (j + 1) lits watches a := by
  have hK1 := take_set (ws := ws) (j := j) (Nat.lt_of_le_of_lt st.jle hi) c0
  have hD1 := drop_set (ws := ws) (i := i) (j := j) (Nat.lt_succ_of_le st.jle) c0
  exact
    { st with
      jle := Nat.add_le_add_right st.jle 1
      ile := by grind [Array.size_set!, st.ile]
      kept := fun c hc => (List.mem_append.1 (hK1 ▸ hc)).elim (st.kept c)
        fun h' => List.mem_singleton.1 h' ▸ ⟨hc0lt, hc0cl⟩
      pend := fun c hc => st.pend c (hP0.symm ▸ List.mem_cons_of_mem _ (hD1 ▸ hc))
      watch_count := fun c pc hc hcl ℓ => by
        have h0 := st.watch_count c pc hc hcl ℓ
        by_cases hℓ : ℓ = f
        · subst hℓ
          rw [hK1, hD1]
          rw [hP0] at h0
          simp only [↓reduceIte, List.count_append, List.count_cons, List.count_nil] at h0 ⊢
          omega
        · simpa only [hℓ, ↓reduceIte] using h0 }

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
  have hp2 := swap_live h st1.lits_size st1.rep hG0 hc0cl
    (x := s.cons[c0]!.start + 1) (y := k) (by omega) (by omega) (by omega) (by omega)
  have hgf : lits1[k]! ≠ f := fun h' => hk3 (h' ▸ st1.val_f)
  refine
    { st1 with
      jle := Nat.le_succ_of_le st1.jle
      ile := by omega
      lits_size := by simp [st1.lits_size]
      rep := hp2.rep
      stored := fun c pc hc hcl =>
        (hp2.stored_nonclause c pc hc hcl).trans (st1.stored c pc hc hcl)
      pend := fun c hc => st1.pend c (hP0.symm ▸ List.mem_cons_of_mem _ hc)
      watch_name := fun ℓ c hc => by
        rw [getElem!_modify] at hc
        split_ifs at hc
        · exact (Array.mem_push.1 hc).elim (st1.watch_name ℓ c) fun h' => h' ▸ ⟨hc0lt, hc0cl⟩
        · exact st1.watch_name ℓ c hc
      watches_f := by simp [hgf, st1.watches_f]
      watches_size := by simp [st1.watches_size]
      watch_count := fun c pc hc hcl ℓ => ?_ }
  have h0 := st1.watch_count c pc hc hcl ℓ
  rw [count_modify_push]
  by_cases hcc : c = c0
  · subst hcc
    simp only [hP0, hl1f, List.count_cons, List.count_nil, beq_iff_eq] at h0 ⊢
    grind [st1.lits_size]
  · obtain ⟨ew0, ew1⟩ := hp2.watches_other c pc hc hcl hcc
    rw [ew0, ew1]
    by_cases hℓ : ℓ = f <;> simpa [hP0, hℓ, Ne.symm hcc] using h0

/-- When no replacement literal exists from `start + 2` onward, only slot `start` can be
unfalsified in clause `c0`. -/
private theorem WatchState.unfalsified_filter {s : EState} {G : ℕ → Option PBConstr}
    {f : ℕ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits1 : Array ℕ} {watches : Array (Array ℕ)}
    {a : Asg} {c0 : ℕ} (st1 : WatchState s G f a0 ws i j lits1 watches a)
    (hsz0 : 2 ≤ s.cons[c0]!.size) (hl1f : lits1[s.cons[c0]!.start + 1]! = f)
    (hk4 : ∀ q, s.cons[c0]!.start + 2 ≤ q → q < s.cons[c0]!.start + s.cons[c0]!.size →
      litVal a.value lits1[q]! = 2) :
    (scodes lits1 s.cons[c0]!).filter (fun ℓ => a.value.get! ℓ != 2) =
      if a.value.get! lits1[s.cons[c0]!.start]! != 2 then [lits1[s.cons[c0]!.start]!] else [] :=
  scodes_filter (by omega) fun k' h1 h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h'
    · simpa [hl1f] using st1.val_f
    · simpa [litVal] using hk4 (s.cons[c0]!.start + k') (by omega) (by omega)

private theorem watchLoop_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {slack : Array ℤ} {a0 : Asg} (hf : f < 2 * s.vars.size) :
    ∀ (n : ℕ) (ws : Array ℕ) (i j : ℕ) (lits : Array ℕ) (watches : Array (Array ℕ)) (a : Asg),
    ws.size - i = n → WatchState s G f a0 ws i j lits watches a →
    WatchPost s G f slack a0
      (watchLoop s.cpos s.alive f ws i j lits watches slack a.value a.reason a.tpos a.trail)
  | 0, ws, i, j, lits, watches, a, hn, st => by
    have hi' : ¬ i < ws.size := Nat.not_lt_of_ge (by grind [st.ile])
    rw [watchLoop, ite_eq_right hi']
    exact st.toPost h
      (by simp [List.drop_eq_nil_of_le (show ws.toList.length ≤ i by grind [st.ile])])
      ConflOk.none
  | n + 1, ws, i, j, lits, watches, a, hn, st => by
    have hi' : i < ws.size := by grind [st.ile]
    have hP0 : ws.toList.drop i = ws[i] :: ws.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (by simpa using hi')
    rw [watchLoop]
    simp only [hi', ↓reduceIte, getElem!_pos ws i hi']
    by_cases hal0 : s.alive.get! ws[i] = 0
    · simp only [hal0, beq_self_eq_true, ↓reduceIte]
      exact watchLoop_inv h hf n ws (i + 1) j lits watches a (by omega) (st.drop_dead h hi' hal0)
    · simp only [show (s.alive.get! ws[i] == 0) = false by simpa using hal0,
        Bool.false_eq_true, ↓reduceIte]
      generalize hc0 : ws[i] = c0 at hP0 hal0 ⊢
      obtain ⟨hc0lt, hc0cl⟩ := st.pend c0 (hP0.symm ▸ List.mem_cons_self)
      obtain ⟨pc0, hG0⟩ := Option.isSome_iff_exists.1 ((h.live c0).2 ⟨hc0lt, hal0⟩)
      obtain ⟨hst0, hend0⟩ := h.layout c0 (h.live_pos hG0).1 hc0lt
      obtain ⟨hd0, hsz0, -⟩ := (st.rep c0 pc0 hG0).clause hc0cl
      rw [← hst0]
      obtain ⟨hl1f, st1⟩ := st.normalize_watch h hP0 hG0 hc0cl
      generalize hl1 : (if (lits[s.cons[c0]!.start]! == f) = true then
        lits.swapIfInBounds s.cons[c0]!.start (s.cons[c0]!.start + 1) else lits) = lits1
        at hl1f st1 ⊢
      have stKeep := st1.keep_watch hi' hP0 hc0lt hc0cl
      have ho : lits1[s.cons[c0]!.start]! < 2 * s.vars.size :=
        (st1.rep c0 pc0 hG0).lt _ (by
          simpa using mem_seg (L := lits1) (p := s.cons[c0]!.start)
            (k := s.cons[c0]!.size) (t := 0) (by omega))
      split
      · exact watchLoop_inv h hf n _ (i + 1) (j + 1) lits1 watches a (by grind) stKeep
      · rename_i hv1
        rw [show (if c0 + 1 < s.cpos.size then s.cpos[c0 + 1]! else lits1.size) =
            s.cons[c0]!.start + s.cons[c0]!.size from h.cpos_size ▸ st1.lits_size ▸ hend0.symm]
        obtain ⟨hk1, hk2, hk3, hk4⟩ := nonFalse_spec lits1 a.value _ (s.cons[c0]!.start + 2)
          (s.cons[c0]!.start + s.cons[c0]!.size) rfl (by omega)
        generalize hk : nonFalse lits1 a.value (s.cons[c0]!.start + 2)
          (s.cons[c0]!.start + s.cons[c0]!.size) = k at hk1 hk2 hk3 hk4 ⊢
        split
        · rename_i hke
          have hfin0 := range_end h.layout _ c0 rfl (h.live_pos hG0).1 hc0lt
          rw [show (lits1.swapIfInBounds (s.cons[c0]!.start + 1) k)[s.cons[c0]!.start + 1]! =
              lits1[k]! by grind [st1.lits_size]]
          exact watchLoop_inv h hf n ws (i + 1) j _ _ a (by omega)
            (st1.move_watch h hi' hP0 hG0 hc0cl hl1f hk1 hke (hk3 hke))
        · rename_i hke
          have hall := st1.unfalsified_filter hsz0 hl1f fun q hq1 hq2 => hk4 q hq1 (by omega)
          split
          · rename_i hv0
            have hv0' : a.value.get! lits1[s.cons[c0]!.start]! = 0 := by simpa [litVal] using hv0
            have hp1' := AsgProgress.assign st.prog.ok ho hv0' hG0
              (forces_iff.2 ⟨st.prog.ok.not_mem_of_zero h.nodup ho hv0',
                slack_one h.nodup st.prog.ok (st1.rep c0 pc0 hG0) (by simpa [hv0'] using hall)
                  (by omega)⟩)
            exact watchLoop_inv h hf n _ (i + 1) (j + 1) lits1 watches
              (a.assign lits1[s.cons[c0]!.start]! c0) (by grind)
              { stKeep with
                prog := st.prog.trans hp1'
                val_f := false_after st.prog.ok ho st.val_f hv0' }
          · rename_i hv0
            have hv2 : a.value.get! lits1[s.cons[c0]!.start]! = 2 := by
              rcases value3 st.prog.ok ho with h' | h' | h' <;> simp_all [litVal]
            exact stKeep.toPost h
              (keepLive_toList s.alive _ (ws.set! j c0) (i + 1) (j + 1) rfl
                (Nat.add_le_add_right st.jle 1))
              (ConflOk.some hG0 (slack_none h.nodup st.prog.ok (st1.rep c0 pc0 hG0)
                (by simpa [hv2] using hall) (by omega)))

private theorem watchLoop_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} (hf : f < s.watches.size) {slack : Array ℤ} {a : Asg} (ha : AsgOk s.vars.size a)
    (hff : a.value.get! f = 2) :
    WatchPost s G f slack a (watchLoop s.cpos s.alive f s.watches[f]! 0 0 s.lits
      (s.watches.set f #[] hf) slack a.value a.reason a.tpos a.trail) := by
  refine watchLoop_inv h (h.watches_size ▸ hf) s.watches[f]!.size s.watches[f]! 0 0 s.lits
    (s.watches.set f #[] hf) a (by simp)
    { jle := le_rfl
      ile := Nat.zero_le _
      prog := AsgProgress.refl ha
      val_f := hff
      lits_size := rfl
      rep := h.rep
      stored := fun _ _ _ _ => rfl
      kept := by simp
      pend := fun c hc => h.watch_name f c (by simpa using hc)
      watch_name := fun ℓ c hc => by
        simp only [getElem!_set] at hc
        split at hc <;> first | simp at hc | exact h.watch_name ℓ c hc
      watches_f := by simp
      watches_size := by simp [h.watches_size]
      watch_count := fun c pc hG hcl ℓ => by
        by_cases e : f = ℓ
        · subst e
          simpa using h.watch_count c pc hG hcl f
        · simpa [e, Ne.symm e] using h.watch_count c pc hG hcl ℓ }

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
    coeffs_size := hls.symm ▸ h.coeffs_size,
    layout := fun c h1 h2 => by
      rw [hls]
      exact h.layout c h1 h2,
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
  have hget : ∀ ℓ, ((s.occ.set f #[] hf).set! f arr)[ℓ]! = if f = ℓ then arr else s.occ[ℓ]! :=
    fun ℓ => by grind
  refine ⟨by simp [h.occ_size], fun ℓ => by
      rw [hget]
      split
      · simp [← Array.length_toList, harr]
      · exact h.occ_even ℓ,
    fun ℓ p hp => by
      rw [hget] at hp
      split at hp
      · rw [harr, pairsL_flatL] at hp
        exact h.occ_name f p (List.mem_of_mem_filter hp)
      · exact h.occ_name ℓ p hp,
    fun c pc hG hr ℓ => by
      rw [hget]
      split
      · subst ‹f = ℓ›
        rw [wsum_filter ((h.live c).1 (by simp [hG])).2 harr]
        exact h.occ_exact c pc hG hr f
      · exact h.occ_exact c pc hG hr ℓ,
    occFiltered_iff.2 fun ℓ => by
      rw [hget]
      split
      · subst ‹f = ℓ›
        exact Or.inr harr
      · exact Or.inl rfl⟩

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
  obtain ⟨cf1, arr1, lits1, watches1, slack1, value1, reason1, tpos1, trail1⟩ := H1
  obtain ⟨rfl, rfl, harr1, hsz1, hsl1, ⟨ha1, he1, hch1⟩, hcf1⟩ := hP
  dsimp only [hotAsg, res] at ha1 he1 hch1 hcf1 ⊢
  obtain ⟨hosz, hoe, hon, hox, hocc⟩ := occ_after h hfo harr1
  exact ⟨⟨_, _, _, _, _, _, rfl⟩,
    core h ha1 (Nat.le_trans (Nat.succ_le_of_lt hq) he1.size_le) h.watches_size hosz hsz1 rfl
      h.rep hoe hon hox h.watch_name h.watch_count,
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
  obtain ⟨cf1, arr1, lits1, watches1, slack1, value1, reason1, tpos1, trail1⟩ := H1
  obtain ⟨rfl, rfl, harr1, hsz1, hsl1, ⟨ha1, he1, hch1⟩, -⟩ := hP
  obtain ⟨cf2, arr2, lits2, watches2, slack2, value2, reason2, tpos2, trail2⟩ := H2
  obtain ⟨rfl, hls2, hrep2, hst2, hwsz2, hwf2, hwn2, harr2, hwc2, ⟨ha2, he2, hch2⟩, hcf2⟩ := hW
  dsimp only [hotAsg] at ha1 he1 hch1 ha2 he2 hch2 hcf2 ⊢
  obtain ⟨hosz, hoe, hon, hox, hocc⟩ := occ_after h hfo harr1
  have hfw : s.asg.trail[s.qhead]! ^^^ 1 < watches2.size := hwsz2 ▸ hf
  have hq1 : s.qhead + 1 ≤ trail1.size := Nat.le_trans (Nat.succ_le_of_lt hq) he1.size_le
  refine ⟨⟨_, _, _, _, _, _, rfl⟩,
    core h ha2 (Nat.le_trans hq1 he2.size_le) (by simp [hwsz2]) hosz hsz1 hls2 hrep2 hoe hon
      (fun c pc hG hr ℓ => (hst2 c pc hG (reg_clause_false hr)).symm ▸ hox c pc hG hr ℓ)
      (fun ℓ c hc => by
        simp only [Array.set!_eq_setIfInBounds, getElem!_setIfInBounds, hfw, and_true] at hc
        split at hc
        · exact harr2 c hc
        · exact hwn2 ℓ c hc)
      (fun c pc hG hcl ℓ => by
        have h0 := hwc2 c pc hG hcl ℓ
        by_cases e : s.asg.trail[s.qhead]! ^^^ 1 = ℓ
        · subst e
          rw [hwf2] at h0
          simpa [hfw] using h0
        · simpa [e, Ne.symm e] using h0),
    slackOk_iff.2 fun c pc hG hr => (hsl1 c pc hG hr).trans
      (congrArg (VeriPB.slack · pc) ((ext_tlits he1 hq).symm.trans (ext_tlits he2 hq1).symm)),
    he1.trans he2, hch1.ext he2 hch2, hocc, hcf2⟩

private theorem propLoop_inv {G : ℕ → Option PBConstr} :
    ∀ (fuel : ℕ) (s : EState), InvCore s G → SlackOk s G →
    ∀ q' occ' (H : Hot), propLoop s.cons s.cpos s.alive s.coeffs fuel s.qhead s.lits s.watches
      s.occ s.slack s.asg.value s.asg.reason s.asg.tpos s.asg.trail = (q', occ', H) →
    PropOut s G (res s q' occ' H, H.confl)
  | 0, s, h, hs, q', occ', H, hR => by
    simp only [propLoop, Prod.mk.injEq] at hR
    obtain ⟨rfl, rfl, rfl⟩ := hR
    exact PropOut.refl h hs
  | fuel + 1, s, h, hs, q', occ', H, hR => by
    rw [propLoop] at hR
    by_cases hq : s.qhead < s.asg.trail.size
    · simp only [hq, ↓reduceIte] at hR
      have htqb : s.asg.trail[s.qhead]! = s.asg.trail[s.qhead] :=
        getElem!_pos s.asg.trail s.qhead hq
      have hf : s.asg.trail[s.qhead]! ^^^ 1 < 2 * s.vars.size :=
        xor_one_lt.2 (htqb ▸ h.asg.trail_lt _ (Array.getElem_mem hq))
      have hfo : s.asg.trail[s.qhead]! ^^^ 1 < s.occ.size := h.occ_size ▸ hf
      have hfw : s.asg.trail[s.qhead]! ^^^ 1 < s.watches.size := h.watches_size ▸ hf
      rw [Array.swapAt!_def hfo] at hR
      dsimp only at hR
      rw [(getElem!_pos s.occ _ hfo).symm] at hR
      have hP := pbLoop_spec h hs hq
      dsimp only at hP
      generalize pbLoop s.cons s.alive s.lits s.coeffs s.watches
        s.occ[s.asg.trail[s.qhead]! ^^^ 1]! 0 0 none s.slack s.asg.value s.asg.reason s.asg.tpos
        s.asg.trail = H1 at hP hR
      by_cases hc1 : H1.confl.isSome = true
      · simp only [hc1, ↓reduceIte, Prod.mk.injEq] at hR
        obtain ⟨rfl, rfl, rfl⟩ := hR
        exact propLoop_step_pb h hq hfo hP
      · simp only [show H1.confl.isSome = false by simpa using hc1, Bool.false_eq_true,
          ↓reduceIte] at hR
        rw [hP.lits, hP.watches, Array.swapAt!_def hfw] at hR
        dsimp only at hR
        rw [(getElem!_pos s.watches _ hfw).symm] at hR
        have hff : H1.value.get! (s.asg.trail[s.qhead]! ^^^ 1) = 2 := by
          have hm : s.asg.trail[s.qhead] ∈ (hotAsg H1).trail :=
            Array.mem_def.2 ((asgExt_iff.1 hP.prog.ext).1.subset
              (Array.mem_def.1 (Array.getElem_mem hq)))
          rw [hP.prog.ok.value_eq _ hf]
          simp [htqb, Nat.xor_assoc, show s.asg.trail[s.qhead] ^^^ 1 ∉ (hotAsg H1).trail from
            not_both hP.prog.ok hm, hm]
        have hW := watchLoop_spec h hfw (slack := H1.slack) hP.prog.ok hff
        generalize watchLoop s.cpos s.alive (s.asg.trail[s.qhead]! ^^^ 1)
          s.watches[s.asg.trail[s.qhead]! ^^^ 1]! 0 0 s.lits
          (s.watches.set (s.asg.trail[s.qhead]! ^^^ 1) #[] hfw) H1.slack H1.value H1.reason
          H1.tpos H1.trail = H2 at hW hR
        have hstep2 := propLoop_step_watch h hq hf hfo hP hW
        by_cases hc2 : H2.confl.isSome = true
        · simp only [hc2, ↓reduceIte, Prod.mk.injEq] at hR
          obtain ⟨rfl, rfl, rfl⟩ := hR
          exact hstep2
        · simp only [show H2.confl.isSome = false by simpa using hc2, Bool.false_eq_true,
            ↓reduceIte] at hR
          exact hstep2.trans (propLoop_inv fuel _ hstep2.core hstep2.slack q' occ' H hR)
    · simp only [hq, ↓reduceIte, Prod.mk.injEq] at hR
      obtain ⟨rfl, rfl, rfl⟩ := hR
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
