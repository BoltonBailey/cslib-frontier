/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Propagate
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Propagation
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.AddCons
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Backtrack

/-!
# Soundness of the propagation engine of the VeriPB elaborator

The elaborator (`Cslib.Logic.PL.VeriPB.Elab`) turns the hintless `rup C;` of the augmented format
into a hinted kernel step, with the hints its propagation engine finds
(`Cslib.Logic.PL.VeriPB.Elab.Engine.rupHints`). The kernel checks those hints when the step
reaches the kernel proof, but trimming drops the steps that nothing uses, and for those the
engine's verdict is all there is. This file proves the verdict sound: when the engine reports a
conflict for the negation of `C`, then `C` follows from the engine's constraints by reverse unit
propagation in the kernel's sense (`Cslib.Logic.PL.VeriPB.rup`), along some list of hints.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built e D`: the engine `e` is built from
  `Cslib.Logic.PL.VeriPB.Elab.Engine.new` by the engine's operations (`add`, `kill`, `rupHints`,
  `extend`), and `D` gives the kernel hint and the constraint of each engine index added and not
  deleted since.

## Main results

* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built.rupHints_sound`: if `rupHints neg` returns hints, then
  some list of hints takes the kernel's propagation (`Cslib.Logic.PL.VeriPB.rupHints`) from `neg`
  and a database holding the constraints of `D` under their hints to a conflict.
* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built.rup_of_rupHints`: the same for `neg` the kernel's
  negation of `C`: `Cslib.Logic.PL.VeriPB.rup db C hs = true` for some `hs`.

The list of hints of these theorems is the reasons of the entries of the engine's trail, in trail
order, then the conflicting constraint (`Cslib.Logic.PL.VeriPB.rupHints_of_forces`). It need not be
the list `rupHints` returns, which keeps only the reasons the conflict needs; that the returned
list replays as well is not proved here.
-/

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr Sound

/-! ### Replaying a chain and adding constraints -/

/-- A chain of forced trail entries ending in a conflict gives hints that the kernel's
propagation replays to a conflict: the reasons of the entries in trail order, then the
conflicting constraint. -/
private theorem rup_of_chain {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    {cons : Array CRec} {db : List (ℕ × PBConstr)} {neg : PBConstr}
    (hch : ChainFrom vars G 0 a)
    (hres : ∀ c pc, G c = some pc → resolve db neg cons[c]!.hint = some pc)
    {k : ℕ} {pc : PBConstr} (hk : G k = some pc)
    (hsl : VeriPB.slack (tlits vars a.trail a.trail.size) pc < 0) :
    ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  let xs : List (Hint × Literal ℕ) :=
    a.trail.toList.map fun ℓ => (cons[a.reason[ℓ / 2]!]!.hint, dec vars ℓ)
  exact ⟨xs.map (·.1) ++ [cons[k]!.hint], rupHints_of_forces xs [] [] (by simp)
    (fun j hj =>
      let ⟨pc', hG', hF⟩ := chainFrom_iff.1 hch j (by simpa [xs] using hj) (Nat.zero_le _)
      ⟨pc', by simpa [xs] using hres _ _ hG',
        by simpa [xs, tlits, List.map_take, Function.comp_def] using hF⟩)
    ⟨pc, hres _ _ hk, by simpa [xs, tlits, Function.comp_def, List.take_of_length_le] using hsl⟩⟩

private theorem foldl_fst_add (l : List (ℕ × ℕ)) (n : ℕ) :
    l.foldl (fun t x => t + x.1) n = n + (l.map (·.1)).sum := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    simp [ih]
    omega

/-- The total of the coefficients computed by `add`. -/
private theorem foldl_fst_eq {vars : Array ℕ} {ts : Array (ℕ × ℕ)} {c : PBConstr}
    (h : (ts.toList.map fun p => (p.1, dec vars p.2)).Perm (posTerms c)) :
    ts.foldl (fun t x => t + x.1) 0 = coeffSum c.terms := by
  rw [← coeffSum_posTerms, ← Array.foldl_toList, foldl_fst_add, Nat.zero_add, coeffSum,
    (by simpa [List.map_map, Function.comp_def] using h.map (·.1) :
      (ts.toList.map (·.1)).Perm ((posTerms c).map (·.1))).sum_nat]

private theorem getD_zero_le_foldl (ts : Array (ℕ × ℕ)) :
    ((ts[0]?.map (·.1)).getD 0) ≤ ts.foldl (fun t x => t + x.1) 0 := by
  rw [← Array.foldl_toList]
  rcases ts with ⟨_ | ⟨x, l⟩⟩ <;> simp [foldl_fst_add]

/-- A state with a root level to be rebuilt or in conflict, marked so, keeps the invariant. -/
private theorem markDirty_spec {s : EState} {G : ℕ → Option PBConstr} (hs : SlackOk s G)
    (h : InvCore s G) (hd : (s.dirty || s.rootConflict.isSome) = true) :
    Inv s.markDirty G ∧ s.markDirty.cons = s.cons := by
  unfold EState.markDirty
  split
  · exact ⟨Inv.of_dirty { h with } hs.of_eq rfl, rfl⟩
  · exact ⟨Inv.of_dirty h hs (by simpa [‹_›] using hd), rfl⟩

/-- `addTail` preserves the invariant after `codes`, `pushCons`, and optional root insertion. -/
private theorem addTail_spec {s s₂ : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {c : PBConstr} {cl : Bool} {hh : Hint} {R : Array ℕ}
    (h : Inv s G) (hGi : G s.cons.size = none)
    (hcp : AddedCons s s₂ G ts c cl hh s.cons.size)
    (hRok : ∀ j ∈ R, j < s₂.cons.size ∧ (s₂.cons[j]!.clause = true ∨ 0 < s₂.cons[j]!.degree)) :
    let X : EState := { s₂ with roots := R }
    (X.addTail cl s.cons.size).2 = s.cons.size ∧
    Inv (X.addTail cl s.cons.size).1 (Function.update G s.cons.size (some c)) ∧
    (X.addTail cl s.cons.size).1.cons =
      s.cons.push (X.addTail cl s.cons.size).1.cons[s.cons.size]! ∧
    (X.addTail cl s.cons.size).1.cons[s.cons.size]!.hint = hh := by
  intro X
  unfold EState.addTail
  have hI₃ : InvCore X (Function.update G s.cons.size (some c)) := { hcp.core with roots := hRok }
  have hsbX : SlackOkBut X (Function.update G s.cons.size (some c)) s.cons.size :=
    slackOkBut_iff.2 ((slackOkBut_iff (s := s₂)).1 hcp.slack_but)
  have hrep := hcp.core.rep s.cons.size c (Function.update_self ..)
  have fin : ∀ Z : EState, Inv Z (Function.update G s.cons.size (some c)) → Z.cons = s₂.cons →
      Inv Z (Function.update G s.cons.size (some c)) ∧
        Z.cons = s.cons.push Z.cons[s.cons.size]! ∧ Z.cons[s.cons.size]!.hint = hh :=
    fun Z hZ hc => ⟨hZ, hc ▸ hcp.cons_push, hc ▸ hcp.rec_fields.2.2⟩
  split
  · rename_i hdc
    cases cl <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    · rw [freshSlack_eq hI₃ (r := s₂.cons[s.cons.size]!) hcp.stored_perm hrep.lt hrep.degree]
      let ⟨h1, h2⟩ := markDirty_spec
        (hsbX.set (Function.update_self ..)
          (by simp [hI₃.slack_size, X, congrArg Array.size hcp.cons_push]))
        { hI₃ with slack_size := by simp [hI₃.slack_size] } hdc
      exact fin _ h1 h2
    · let ⟨h1, h2⟩ := markDirty_spec (s := { X with watches := _ })
        (hsbX.of_not_reg (reg_of_clause hcp.rec_fields.2.1)).of_eq
        (hI₃.watch_new (Function.update_self ..) hcp.rec_fields.2.1 hcp.not_watched) hdc
      exact fin _ h1 h2
  · rename_i hdc
    have hd2 : s₂.dirty = false ∧ s₂.rootConflict = none := by simpa [X] using hdc
    have hds : s.dirty = false := hcp.static.2.1.symm.trans hd2.1
    have hp5 := propagateFresh_spec (s := X) hI₃ hsbX (Function.update_self ..) hcp.stored_perm
      hcp.not_watched
    rcases hpf : X.propagateFresh s.cons.size with ⟨s₅, cf⟩
    rw [hpf] at hp5
    obtain ⟨hv5, hc5, -, -, hr5, -, hrc5⟩ := hp5.static_eq
    dsimp only at hrc5
    have hes : AsgExt s.asg s₅.asg := hcp.asg_ext.trans hp5.ext
    have hn₀ : s₂.asg.trail.size = s.asg.trail.size := congrArg Array.size hcp.trail_eq
    obtain ⟨⟨_, hm⟩, -⟩ := markRootReasons_spec s₅ s₂.asg.trail.size
    exact ⟨rfl, fin _ (Inv.of_mark hp5.core hp5.slack
      (ChainFrom.extend_added h hds hGi (hv5 ▸ hcp.vars_pre) hes (hn₀ ▸ hv5 ▸ hp5.chain))
      (fun k _ hkn => by
        obtain ⟨_, hpc, -⟩ := chainFrom_iff.1 (h.chain hds) k (hn₀ ▸ hkn) (Nat.zero_le _)
        rw [ext_getElem hes (hn₀ ▸ hkn), (asgExt_iff.1 hes).2 _ (by simp), hr5,
          hcp.rr_old _ (Nat.ne_of_lt (h.live_pos hpc).2)]
        exact h.rr hds k (hn₀ ▸ hkn))
      (fun k hk => by
        split at hk <;> first
          | exact hv5 ▸ conflOk_iff.1 hp5.confl k hk
          | simp [hm, hrc5, X, hd2.2] at hk) _) ((congrArg EState.cons hm).trans hc5)⟩

/-- **Adding a constraint** keeps the invariant, the constraint taking the next engine index. -/
private theorem add_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) (c : PBConstr)
    (hh : Hint) :
    (s.add c hh).2 = s.cons.size ∧ Inv (s.add c hh).1 (Function.update G s.cons.size (some c)) ∧
    (s.add c hh).1.cons = s.cons.push (s.add c hh).1.cons[s.cons.size]! ∧
    (s.add c hh).1.cons[s.cons.size]!.hint = hh := by
  have hGi := h.toInvCore.none_of_size
  have hcp := codes_pushCons_spec h.toInvCore h.slack c
    (fun ts => ((ts.foldl (fun t x => t + x.1) 0 : ℕ) : ℤ) - c.degree)
    (fun ts => 2 ≤ ts.size && 0 < c.degree && ts.all (c.degree ≤ ·.1)) hh
    fun hperm hc => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.2, hc.1.1, by rw [foldl_fst_eq hperm]⟩
  dsimp only [EState.add]
  rcases hcd : s.codes c with ⟨s₁, ts⟩
  rcases hpc : s₁.pushCons ts c.degree _ _ hh with ⟨s₂, i⟩
  simp only [hcd, hpc] at hcp
  obtain rfl := hcp.idx
  split
  · rename_i hcond
    refine addTail_spec h hGi hcp fun j hj => (Array.mem_push.1 hj).elim (hcp.core.roots j) ?_
    rintro rfl
    exact ⟨by simp [congrArg Array.size hcp.cons_push], Or.inr (by
      rw [hcp.rec_fields.1]
      have := getD_zero_le_foldl ts
      rcases (by simpa using hcond : _ ∨ _) with h' | h' <;> omega)⟩
  · exact addTail_spec h hGi hcp hcp.core.roots

/-! ### `rupHints`, `extend`, and initial engine state -/

/-- **The hints of `rup`** keep the invariant, and a reported conflict is a real one. -/
private theorem rupHints_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G)
    (neg : PBConstr) :
    Inv (s.rupHints neg).1 G ∧ (s.rupHints neg).1.cons = s.cons ∧
    ∀ {db : List (ℕ × PBConstr)},
      (∀ c pc, G c = some pc → resolve db neg s.cons[c]!.hint = some pc) →
      (s.rupHints neg).2.isSome = true → ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  have h1 := rebuilt_spec h
  simp only [EState.rupHints, Id.run]
  generalize (if s.dirty = true then s.rebuild else s) = s₁ at h1 ⊢
  obtain ⟨h₁, hc₁, hd₁⟩ := h1
  rw [← hc₁]
  split
  · rename_i k hk
    obtain ⟨_, hseen⟩ := s₁.analyze_fst k
    exact ⟨hseen.symm ▸ { h₁ with slack := h₁.slack.of_eq }, congrArg (·.cons) hseen,
      fun hres _ => let ⟨_, hpc, hsl⟩ := conflOk_iff.1 (h₁.conflict hd₁) k hk
        rup_of_chain (h₁.chain hd₁) hres hpc hsl⟩
  · have hGi := h₁.toInvCore.none_of_size
    have hcp := codes_pushCons_spec h₁.toInvCore h₁.slack neg (fun _ => 0) (fun _ => false) .neg
      (by simp)
    rcases hcd : s₁.codes neg with ⟨s₂, ts⟩
    rcases hpc : s₂.pushCons ts neg.degree 0 false .neg with ⟨s₃, i⟩
    simp only [hcd, hpc] at hcp
    obtain rfl := hcp.idx
    have hp5 := propagateFresh_spec hcp.core hcp.slack_but (by simp) hcp.stored_perm hcp.not_watched
    rcases hpf : s₃.propagateFresh s₁.cons.size with ⟨s₅, cf⟩
    simp only [hpf] at hp5 ⊢
    obtain ⟨hv5, hc5, -, ho5, hr5, hrl5, hrc5⟩ := hp5.static_eq
    have hrem (seen' : ByteArray) (res : Option (Array Hint)) :=
      removal_spec (s₆ := { s₅ with seen := seen' }) (neg := neg) (res := res)
        (start := s₃.cons[s₁.cons.size]!.start) h₁ hd₁ hGi { hp5.core with } hp5.slack.of_eq
        (hcp.asg_ext.trans hp5.ext) (hv5 ▸ hcp.vars_pre) (hc5 ▸ hcp.cons_push)
        (hc5 ▸ hcp.rec_fields.2.1) (congrArg (·[s₁.cons.size]!.start) hc5)
        (fun j hj => (congrArg (·.get! j) hr5).trans (hcp.rr_old j hj))
        (hrl5.trans hcp.static.2.2.1) (hrc5.trans hcp.static.2.2.2) (ho5.trans hcp.static.1)
        (hcp.occ_split rfl hp5.occ)
        (fun p hp => (hp5.core.occ_size.trans (congrArg (2 * ·.size) hv5)).symm ▸ hcp.terms_lt p hp)
    cases cf with
    | some k =>
      obtain ⟨seen, hseen⟩ := s₅.analyze_fst k
      simp only [hseen]
      exact ⟨(hrem seen _).1, (hrem seen _).2, fun hres _ =>
        let ⟨_, hpc, hsl⟩ := conflOk_iff.1 hp5.confl k rfl
        rup_of_chain (cons := s₅.cons)
          (ChainFrom.extend_added h₁ hd₁ hGi (hv5 ▸ hcp.vars_pre) (hcp.asg_ext.trans hp5.ext)
            (congrArg Array.size hcp.trail_eq ▸ hv5 ▸ hp5.chain))
          (fun c pc' hc => (em (c = s₁.cons.size)).elim
            (fun e => e ▸ hc5.symm ▸ hcp.rec_fields.2.2.symm ▸
              (by simpa [e] using hc : neg = pc') ▸ rfl)
            fun hci => by
              rw [hc5, hcp.cons_push, getElem!_push, ite_eq_right hci]
              exact hres c pc' (by simpa [Function.update, hci] using hc))
          hpc (hv5 ▸ hsl)⟩
    | none =>
      exact ⟨(hrem s₅.seen none).1, (hrem s₅.seen none).2,
        fun _ hs => by simp [pure, removeTail_snd] at hs⟩

/-- Invariant maintained across the literal-extension loop of `EState.extend`. -/
private structure ExtendInv (s₁ Y : EState) (G : ℕ → Option PBConstr) : Prop where
  core : InvCore Y G
  slack : SlackOk Y G
  ext : AsgExt s₁.asg Y.asg
  vars_pre : s₁.vars.toList <+: Y.vars.toList
  cons : Y.cons = s₁.cons
  rr : Y.rootReason = s₁.rootReason
  rootLen : Y.rootLen = s₁.rootLen
  rootConflict : Y.rootConflict = s₁.rootConflict

private theorem list_forIn_inv {α β γ : Type} (P : β → Prop) (Q : γ → Prop)
    {f : α → β → Id (ForInStep β)} {g : β → Id γ} (hf : ∀ a b, P b → P (f a b).value)
    (hg : ∀ b, P b → Q (g b)) :
    ∀ (xs : List α) (init : β), P init → Q (forIn (m := Id) xs init f >>= g)
  | [], _, h0 => hg _ h0
  | a :: xs, b, h0 => by
    rw [List.forIn_cons]
    have h1 := hf a b h0
    cases h : f a b <;> rw [h] at h1
    · exact hg _ h1
    · exact list_forIn_inv P Q hf hg xs _ h1

/-- **Extending an assignment** keeps the invariant. -/
private theorem extend_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G)
    (ls : List (Literal ℕ)) :
    Inv (s.extend ls).1 G ∧ (s.extend ls).1.cons = s.cons := by
  have h1 := rebuilt_spec h
  simp only [EState.extend, Id.run]
  generalize (if s.dirty = true then s.rebuild else s) = s₁ at h1 ⊢
  obtain ⟨h₁, hc₁, hd₁⟩ := h1
  rw [← hc₁]
  split
  · exact ⟨h₁, rfl⟩
  have fin : ∀ Y : EState, ExtendInv s₁ Y G →
      Inv (Y.backtrack s₁.rootLen) G ∧ (Y.backtrack s₁.rootLen).cons = s₁.cons := fun Y hY =>
    let ⟨⟨_, _, hb⟩, hI, hS, ht, hre⟩ :=
      backtrack_spec hY.core hY.slack (h₁.rootLen hd₁ ▸ hY.ext.size_le)
    ⟨Inv.of_root h₁ hd₁ hI hS (hb ▸ hY.rootLen) (hb ▸ hY.rootConflict)
      (ht.trans (h₁.rootLen hd₁ ▸ hY.ext.take_eq))
      (fun ℓ hℓ => hre ▸ (asgExt_iff.1 hY.ext).2 ℓ hℓ) (hb ▸ hY.vars_pre)
      (fun j _ => congrArg (·.get! j) ((congrArg EState.rootReason hb).trans hY.rr)),
      hb ▸ hY.cons⟩
  refine list_forIn_inv (fun r : EState × Bool => ExtendInv s₁ r.1 G)
    (fun r : EState × _ => Inv r.1 G ∧ r.1.cons = s₁.cons) ?_ ?_
    ls (s₁, true) ⟨h₁.toInvCore, h₁.slack, AsgExt.refl _, List.prefix_refl _, rfl, rfl, rfl, rfl⟩
  · rintro l ⟨st, ok⟩ hP
    obtain ⟨hv', hlt, -⟩ := litCode_spec hP.core hP.slack l
    obtain ⟨ec, -, er, el, ef, -, -⟩ := hv'.static_eq
    have hP' : ExtendInv s₁ (st.litCode l).1 G :=
      ⟨hv'.core, hv'.slack, hP.ext.trans hv'.asg_ext, hP.vars_pre.trans hv'.vars_pre,
        ec.trans hP.cons, er.trans hP.rr, el.trans hP.rootLen, ef.trans hP.rootConflict⟩
    dsimp only
    split
    · rename_i h0
      obtain ⟨ha, hea, -, -⟩ := hv'.core.asg.assign (r := 0) hlt (by simpa [litVal] using h0)
      obtain ⟨hI'', hS''⟩ := InvCore.asg_ext hv'.core hv'.slack ha hea
      exact { hP' with core := hI'', slack := hS'', ext := hP'.ext.trans hea }
    · split <;> exact hP'
  · rintro ⟨Y, ok⟩ hP
    dsimp only
    split
    · have hp := propagate_spec hP.core hP.slack
      obtain ⟨ev, ec, -, -, er, el, ef⟩ := hp.static_eq
      exact fin Y.propagate.1 ⟨hp.core, hp.slack, hP.ext.trans hp.ext, ev.symm ▸ hP.vars_pre,
        ec.trans hP.cons, er.trans hP.rr, el.trans hP.rootLen, ef.trans hP.rootConflict⟩
    · exact fin Y hP

/-- The empty engine satisfies the invariant. -/
private theorem inv_new : Inv ({} : EState) fun _ => none :=
  ⟨⟨by simp, by simp, by simp, ⟨rfl, rfl, rfl, by simp, by simp, by simp, by simp⟩, rfl, rfl,
      le_rfl, le_rfl, rfl, rfl, le_rfl, le_rfl, rfl, fun _ _ h2 => by grind, rfl,
      fun c => by grind [show ({} : EState).alive.get! 0 = 0 from rfl],
      by simp, by simp [show (default : Array ℕ) = #[] from rfl],
      by simp [show (default : Array ℕ) = #[] from rfl, pairsL], by simp,
      by simp [show (default : Array ℕ) = #[] from rfl], by simp, by simp⟩,
    slackOk_iff.2 fun _ _ hc => by simp at hc, fun _ => rfl, by simp,
    fun _ => chainFrom_iff.2 fun _ hk => by simp at hk, fun _ => ConflOk.none⟩

end Cslib.Logic.PL.VeriPB.Elab

public section

namespace Cslib.Logic.PL.VeriPB.Elab.Engine

open Sound

/-- `e` is built from `Cslib.Logic.PL.VeriPB.Elab.Engine.new` by the engine's operations, and `D`
gives the kernel hint and the constraint of each engine index added and not deleted since. -/
inductive Built : Engine → (ℕ → Option (Hint × PBConstr)) → Prop
  /-- The empty engine holds no constraint. -/
  | new : Built Engine.new fun _ => none
  /-- Adding a constraint gives it the returned index. -/
  | add {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (c : PBConstr) (h : Hint) :
      Built e D → Built (e.add c h).1 (Function.update D (e.add c h).2 (some (h, c)))
  /-- Deleting the constraint of an index. -/
  | kill {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (i : ℕ) :
      Built e D → Built (e.kill i) (Function.update D i none)
  /-- The search for the hints of a `rup` step keeps the constraints. -/
  | rupHints {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (neg : PBConstr) :
      Built e D → Built (e.rupHints neg).1 D
  /-- Extending an assignment keeps the constraints. -/
  | extend {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (ls : List (Literal ℕ)) :
      Built e D → Built (e.extend ls).1 D

@[local simp]
private theorem add_eq' (e : Engine) (c : PBConstr) (h : Hint) :
    e.add c h = (⟨(e.st.add c h).1⟩, (e.st.add c h).2) := rfl

@[local simp]
private theorem rupHints_eq' (e : Engine) (neg : PBConstr) :
    e.rupHints neg = (⟨(e.st.rupHints neg).1⟩, (e.st.rupHints neg).2) := rfl

@[local simp]
private theorem extend_eq' (e : Engine) (ls : List (Literal ℕ)) :
    e.extend ls = (⟨(e.st.extend ls).1⟩, (e.st.extend ls).2) := rfl

/-- The invariant of a built engine, and its constraints. -/
private theorem Built.inv {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D) :
    ∃ G, Inv e.st G ∧ ∀ c, D c = (G c).map fun pc => (e.st.cons[c]!.hint, pc) := by
  induction hB with
  | new => exact ⟨fun _ => none, inv_new, fun _ => rfl⟩
  | @add e D c h _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hi, hI', hcons, hhint⟩ := add_spec hI c h
    exact ⟨Function.update G e.st.cons.size (some c), by simpa using hI', fun c' => by
      by_cases hc : c' = e.st.cons.size
      · simp [hc, hi, hhint]
      · simp only [add_eq', hi, Function.update, hc, dite_false, hD c']
        rw [hcons, getElem!_push, ite_eq_right hc]⟩
  | @kill e D i _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hI', hcons⟩ := kill_spec hI i
    exact ⟨Function.update G i none, hI', fun c => by
      by_cases hc : c = i <;> simp [Function.update, hc, Engine.kill, hD c, hcons]⟩
  | @rupHints e D neg _ ih =>
    exact let ⟨G, hI, hD⟩ := ih
      let ⟨hI', hcons, _⟩ := rupHints_spec hI neg
      ⟨G, by simpa using hI', fun c => by simpa [hcons] using hD c⟩
  | @extend e D ls _ ih =>
    exact let ⟨G, hI, hD⟩ := ih
      let ⟨hI', hcons⟩ := extend_spec hI ls
      ⟨G, by simpa using hI', fun c => by simpa [hcons] using hD c⟩

/-- **Soundness of the propagation engine.** If the engine `e`, built by its operations with
the constraints `D`, reports a conflict for the negation `neg` (`Engine.rupHints` returns hints),
then some list of hints takes the kernel's propagation (`Cslib.Logic.PL.VeriPB.rupHints`) from
`neg` and the database `db` to a conflict, provided `db` holds each constraint of `D` under its
hint. -/
theorem Built.rupHints_sound {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D)
    {db : List (ℕ × PBConstr)} {neg : PBConstr}
    (hdb : ∀ i h c, D i = some (h, c) → resolve db neg h = some c)
    (hr : (e.rupHints neg).2.isSome = true) : ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  obtain ⟨G, hI, hD⟩ := hB.inv
  exact (rupHints_spec hI neg).2.2 (fun c _ hc => hdb c _ _ (by simp [hD c, hc]))
    (by simpa [rupHints_eq'] using hr)

/-- **A conflict of the engine is a RUP proof**: if the engine reports a conflict for the
negation of `C`, then `C` follows from the database by reverse unit propagation
(`Cslib.Logic.PL.VeriPB.rup`) along some list of hints. -/
theorem Built.rup_of_rupHints {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D)
    {db : List (ℕ × PBConstr)} {C : PBConstr}
    (hdb : ∀ i h c, D i = some (h, c) → resolve db C.negate h = some c)
    (hr : (e.rupHints C.negate).2.isSome = true) : ∃ hs, rup db C hs = true :=
  hB.rupHints_sound hdb hr

end Cslib.Logic.PL.VeriPB.Elab.Engine

end
