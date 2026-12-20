/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Alternative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import Mathlib.Tactic.Linarith

/-!
# Constant and additive closure of `#L`

Proves that `Cslib.Complexity.SharpL` contains the constant functions `0` and `1` and is closed
under pointwise addition on native logarithmic-space counting machines (`Turing.MultiTapeCTM`).

## Main results

* `Cslib.Complexity.SharpL.zero_mem`: the constant zero function lies in `SharpL`.
* `Cslib.Complexity.SharpL.one_mem`: the constant one function lies in `SharpL`.
* `Cslib.Complexity.SharpL.add_mem`: `SharpL` is closed under pointwise addition.

## Implementation notes

* `SharpL.zero_mem` and `SharpL.one_mem` use a zero-work-tape, one-step machine (`constCTM`).
* `SharpL.add_mem` pads both component machines to `max k₁ k₂` work tapes via
  `Turing.MultiTapeCTM.extendTapes` and combines them with `Turing.MultiTapeCTM.alternative`.
* Because `SharpL` does not assume global `MultiTapeCTM.Nonblocking`, halting clocks
  (`HaltsWithin`) and space bounds (`RunsInSpace`) are transported directly through `extendTapes`
  and `alternative` without invoking the `Nonblocking`-guarded lemmas.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeCTM Finset

variable {α : Type}

/-! ### Constant `#L` machines -/

/-- Zero-tape counting machine halting in 1 step with optional output `out`. -/
private def constCTM (out : Option Bool) : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ :=
    [MultiTapeMachine.Action.emptyOracleEquiv.symm
      { inputTape := 0, workTapes := Fin.elim0, output := out, state := none }]

private theorem constCTM_spec (out : Option Bool) (w : List Bool) :
    (constCTM out).toNTM.RunsInSpace w (0 * (Nat.log2 w.length + 1)) ∧
      (constCTM out).HaltsWithin 1 (Cfg.init (constCTM out).initial w) ∧
      (constCTM out).acceptCount 1 (Cfg.init (constCTM out).initial w) =
        if out = some true then 1 else 0 := by
  have hact : (constCTM out).actions (Cfg.init (constCTM out).initial w) =
      [{ inputTape := 0, workTapes := Fin.elim0, output := out, state := none }] := by
    simp [constCTM, actions, Cfg.init]
  refine ⟨MultiTapeNTM.runsInSpace_zero_tapes _ _ _,
    HaltsWithin.step (hact.symm ▸ List.cons_ne_nil _ _) fun idx => ?_, ?_⟩
  · have h0 : idx.val = 0 :=
      Nat.lt_one_iff.mp (by simpa only [hact, List.length_singleton] using idx.isLt)
    change (constCTM out).HaltsWithin 0
      ((((constCTM out).actions (Cfg.init (constCTM out).initial w))[idx.val]).apply _)
    simp only [hact, h0, List.getElem_cons_zero]
    exact HaltsWithin.halt rfl
  · rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_succ _ _ 0 () rfl, hact,
      List.flatMap_singleton, runList_zero]
    cases out with
    | none => simp [Turing.Action.apply, Cfg.init]
    | some b => cases b <;> simp [Turing.Action.apply, Cfg.init]

/-- The constant zero function belongs to `SharpL`. -/
theorem SharpL.zero_mem {enc : α ↪ List Bool} : (0 : α → ℕ) ∈ SharpL enc :=
  ⟨0, Unit, inferInstance, constCTM none, 0, fun a =>
    let ⟨hs, hh, hc⟩ := constCTM_spec none (enc a)
    ⟨hs, 1, hh, by simpa using hc.symm⟩⟩

/-- The constant one function belongs to `SharpL`. -/
theorem SharpL.one_mem {enc : α ↪ List Bool} : (1 : α → ℕ) ∈ SharpL enc :=
  ⟨0, Unit, inferInstance, constCTM (some true), 0, fun a =>
    let ⟨hs, hh, hc⟩ := constCTM_spec (some true) (enc a)
    ⟨hs, 1, hh, by simpa using hc.symm⟩⟩

/-- Generic simulation lift for `HaltsWithin` along a configuration embedding and action lift. -/
private theorem haltsWithin_map {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    (embed : Cfg k₁ Bool S₁ input → Cfg k₂ Bool S₂ input)
    (lift : Turing.Action k₁ Bool S₁ → Turing.Action k₂ Bool S₂)
    (hhalt : ∀ c, c.Halted → (embed c).Halted)
    (hact : ∀ c, ¬c.Halted → M₂.actions (embed c) = (M₁.actions c).map lift)
    (happly : ∀ c act, (lift act).apply (embed c) = embed (act.apply c))
    {t : ℕ} {cfg : Cfg k₁ Bool S₁ input} (h : M₁.HaltsWithin t cfg) :
    M₂.HaltsWithin t (embed cfg) := by
  induction h with
  | halt hh => exact HaltsWithin.halt (hhalt _ hh)
  | @step fuel cfg hne _ ih =>
    by_cases hh : cfg.Halted
    · exact HaltsWithin.halt (hhalt _ hh)
    · have hact_eq := hact cfg hh
      refine HaltsWithin.step (hact_eq ▸ mt List.map_eq_nil_iff.1 hne) fun idx => ?_
      have hlt : idx.val < (M₁.actions cfg).length := by
        simpa only [hact_eq, List.length_map] using idx.isLt
      have hget : (M₂.actions (embed cfg))[idx] = lift ((M₁.actions cfg)[idx.val]'hlt) := by
        change (M₂.actions (embed cfg))[idx.val] = _
        simp only [hact_eq, List.getElem_map]
      rw [hget, happly]
      exact ih ⟨idx.val, hlt⟩

/-! ### Tape extension halting and space transfer -/

section TapeExtension

variable {k k' : ℕ} {State : Type} {input : List Bool}

private theorem runPath_zero {M : MultiTapeNTM k Bool State}
    (p : M.ComputationPath input) :
    p.toRunPath 0 = M.initCfg input :=
  p.head_eq

/-- A work tape whose head remains at `0` throughout a run visits at most `1` cell. -/
private theorem visitedByTapeHead_card_le_one_of_eq_zero {M : MultiTapeNTM k Bool State}
    (p : M.RunPath input) (i : Fin k)
    (h0 : ∀ m : Fin (p.length + 1), (p m).workTapePos i = 0) :
    (MultiTapeNTM.RunPath.visitedByTapeHead p i).card ≤ 1 := by
  refine (Finset.card_le_card (t := {0}) fun z hz => ?_).trans (by simp)
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_singleton.mpr (h0 m)

/-- Extending work tapes preserves `HaltsWithin` without requiring a global `Nonblocking`
hypothesis. -/
private theorem haltsWithin_extendTapes_of_haltsWithin {M : MultiTapeCTM k Bool State}
    (e : Fin k ↪ Fin k') {t : ℕ} {cfg : Cfg k Bool State input}
    (extraTapes : Fin k' → ℤ → Option Bool) (extraPos : Fin k' → ℤ)
    (h : M.HaltsWithin t cfg) :
    MultiTapeCTM.HaltsWithin (M.extendTapes e) t
      ((MultiTapeMachine.Config.emptyOracleEquiv.symm cfg).embed e extraTapes extraPos).tapes := by
  refine haltsWithin_map (M₁ := M) (M₂ := M.extendTapes e)
    (fun c => ((MultiTapeMachine.Config.emptyOracleEquiv.symm c).embed e extraTapes extraPos).tapes)
    (fun a => MultiTapeMachine.extendAction a e) (fun _ hh => hh) (fun c hne => ?_)
    (fun c act => congrArg MultiTapeMachine.Config.tapes
      (MultiTapeMachine.Config.step_embed (MultiTapeMachine.Config.emptyOracleEquiv.symm c)
        e extraTapes extraPos act Empty.elim Empty.elim)) h
  obtain ⟨q, hs⟩ := Option.ne_none_iff_exists'.mp hne
  let cfgE := (MultiTapeMachine.Config.emptyOracleEquiv.symm c).embed e extraTapes extraPos
  have hws : (fun i : Fin k => cfgE.tapes.workTapeSymbols (e i)) = c.workTapeSymbols :=
    funext fun i => MultiTapeMachine.Config.embed_workTapeSymbols _ e extraTapes extraPos i
  have hin : cfgE.tapes.inputSymbol = c.inputSymbol :=
    MultiTapeMachine.Config.embed_inputSymbol _ e extraTapes extraPos
  have hst : cfgE.tapes.state = some q :=
    (MultiTapeMachine.Config.embed_state _ e extraTapes extraPos).trans hs
  rw [actions, hst, actions, hs]
  dsimp only [MultiTapeMachine.extendTapes, MultiTapeMachine.adapt]
  rw [hin, hws]
  change (List.map (MultiTapeMachine.Action.mapStep (fun a => MultiTapeMachine.extendAction a e))
      (M.tr q c.inputSymbol c.workTapeSymbols Empty.elim)).map
        MultiTapeMachine.Action.emptyOracleEquiv =
      ((M.tr q c.inputSymbol c.workTapeSymbols Empty.elim).map
        MultiTapeMachine.Action.emptyOracleEquiv).map (fun a => MultiTapeMachine.extendAction a e)
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  cases a with
  | step _ _ _ => rfl
  | query o _ => exact o.elim

private theorem haltsWithin_extendTapes_init {M : MultiTapeCTM k Bool State}
    (e : Fin k ↪ Fin k') {t : ℕ}
    (h : M.HaltsWithin t (Cfg.init M.initial input)) :
    MultiTapeCTM.HaltsWithin (M.extendTapes e) t (Cfg.init (M.extendTapes e).initial input) := by
  have hcfg : ((MultiTapeMachine.Config.emptyOracleEquiv.symm
      (Cfg.init M.initial input)).embed e (fun _ _ => none) (fun _ => 0)).tapes =
      Cfg.init (M.extendTapes e).initial input :=
    (congrArg MultiTapeMachine.Config.tapes
      (MultiTapeMachine.initialConfig_extendTapes M e input)).symm
  exact hcfg ▸ haltsWithin_extendTapes_of_haltsWithin e (fun _ _ => none) (fun _ => 0) h

/-- Extending work tapes of a `MultiTapeCTM` adds at most `k'` visited cells (each unused tape
stays at position `0`). -/
private theorem runsInSpace_extendTapes {M : MultiTapeCTM k Bool State}
    (e : Fin k ↪ Fin k') {s : ℕ} (hs : M.toNTM.RunsInSpace input s) :
    (MultiTapeCTM.toNTM (M.extendTapes e)).RunsInSpace input (s + k') := by
  classical
  let proj (c : Cfg k' Bool State input) : Cfg k Bool State input :=
    ⟨c.state, c.inputPos, fun j => c.workTapes (e j), fun j => c.workTapePos (e j), c.output⟩
  -- Every step of the extended machine projects to a step of `M` and leaves extra tapes fixed.
  have hstep : ∀ {c c' : Cfg k' Bool State input},
      (MultiTapeCTM.toNTM (M.extendTapes e)).Step c c' →
      M.toNTM.Step (proj c) (proj c') ∧
        ∀ i, i ∉ Set.range e → c'.workTapePos i = c.workTapePos i := by
    intro c c' hst
    cases hcs : c.state with
    | none =>
      rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
      exact ⟨(MultiTapeNTM.step_of_halt (by exact hcs : (proj c).state = none)).mpr rfl,
        fun _ _ => rfl⟩
    | some q =>
      simp only [MultiTapeNTM.Step, hcs] at hst
      obtain ⟨act, htr, rfl⟩ := hst
      obtain ⟨a0, ha0_mem, ha0_eq⟩ := List.mem_map.1 htr
      have hact : act =
          MultiTapeMachine.extendAction (MultiTapeMachine.Action.emptyOracleEquiv a0) e := by
        cases a0 with
        | step a _ _ =>
          have h := congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq
          simp only [Equiv.apply_symm_apply] at h
          exact h.symm
        | query o _ => exact o.elim
      subst hact
      refine ⟨?_, fun i hi => by
        simp [Turing.Action.apply_workTapePos, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_eq_none e hi]⟩
      simp only [MultiTapeNTM.Step, proj, hcs]
      have ha0_tr : MultiTapeMachine.Action.emptyOracleEquiv.symm
          (MultiTapeMachine.Action.emptyOracleEquiv a0) ∈
          M.tr q c.inputSymbol (fun i => c.workTapeSymbols (e i)) Empty.elim := by
        simpa only [Equiv.symm_apply_apply] using ha0_mem
      refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0, ha0_tr, Cfg.ext rfl rfl ?_ ?_ rfl⟩
      · funext j z
        simp [Turing.Action.apply_workTapes, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_embed]
      · funext j
        simp [Turing.Action.apply_workTapePos, MultiTapeMachine.extendAction,
          MultiTapeTM.partialInv_embed]
  -- Split the visited-cell sum between embedded tapes (`≤ s`) and unused tapes (`≤ k'`).
  intro p
  let fHom : ((MultiTapeCTM.toNTM (M.extendTapes e)).stepRel input).Hom (M.toNTM.stepRel input) :=
    ⟨proj, fun h => (hstep h).1⟩
  let q : M.toNTM.ComputationPath input :=
    ⟨p.toRunPath.map fHom, by
      change proj p.toRunPath.head = _
      rw [p.head_eq]
      rfl⟩
  have hpos_extra (n : Fin (p.toRunPath.length + 1)) (i : Fin k') (hi : i ∉ Set.range e) :
      (p.toRunPath n).workTapePos i = 0 := by
    induction n using Fin.induction with
    | zero =>
      rw [runPath_zero]
      rfl
    | succ m ih => exact ((hstep (p.toRunPath.step m)).2 i hi).trans ih
  change ∑ i : Fin k', (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card ≤ s + k'
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]
  refine Nat.add_le_add ?_ ?_
  · calc ∑ j : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (e j)).card
        = q.space := Finset.sum_congr rfl fun j _ => congrArg Finset.card
            (MultiTapeNTM.RunPath.visitedByTapeHead_map p.toRunPath fHom
              (i := e j) (i' := j) (fun _ _ => rfl)).symm
      _ ≤ s := hs q
  · calc ∑ i ∈ (Finset.univ.map e)ᶜ,
            (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card
        ≤ ∑ _ ∈ (Finset.univ.map e)ᶜ, 1 := Finset.sum_le_sum fun i hi =>
          visitedByTapeHead_card_le_one_of_eq_zero p.toRunPath i fun m =>
            hpos_extra m i (by simpa [Finset.mem_compl, Finset.mem_map, Set.mem_range] using hi)
      _ = ((Finset.univ.map e)ᶜ : Finset (Fin k')).card := by simp
      _ ≤ Fintype.card (Fin k') := Finset.card_le_univ _
      _ = k' := Fintype.card_fin k'

end TapeExtension

/-! ### Alternative combinator halting and space transfer -/

section AlternativeTransfer

variable {k : ℕ} {State₀ State₁ S : Type} {input : List Bool}

private theorem apply_jump_alternative_init
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    (inj : S → State₀ ⊕ State₁) (q₀ : S) :
    (Alternative.jump (k := k) (some (inj q₀))).apply
        (Cfg.init (M₀.alternative M₁).initial input) =
      Alternative.config (some ∘ inj) (Cfg.init q₀ input) := by
  simp [Alternative.jump, Alternative.config, Cfg.mapState, Turing.Action.apply, Cfg.init,
    moveInputPos, alternative]

/-- `HaltsWithin` transfers through `MultiTapeCTM.alternative` (adding 1 step for the selector). -/
private theorem haltsWithin_alternative_of_haltsWithin
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁} {t : ℕ}
    (h₀ : M₀.HaltsWithin t (Cfg.init M₀.initial input))
    (h₁ : M₁.HaltsWithin t (Cfg.init M₁.initial input)) :
    (M₀.alternative M₁).HaltsWithin (t + 1) (Cfg.init (M₀.alternative M₁).initial input) := by
  have hbranch {S' : Type} (M : MultiTapeCTM k Bool S') (inj : S' → State₀ ⊕ State₁)
      (htr : ∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
        (M.tr q sym work Empty.elim).map fun a =>
          MultiTapeMachine.Action.emptyOracleEquiv.symm
            (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)))
      {cfg : Cfg k Bool S' input} (h : M.HaltsWithin t cfg) :
      (M₀.alternative M₁).HaltsWithin t (Alternative.config (some ∘ inj) cfg) :=
    haltsWithin_map (Alternative.config (some ∘ inj)) (Alternative.mapAction (some ∘ inj))
      (fun _ hh => by simp [Alternative.config, Cfg.mapState, Cfg.Halted, hh])
      (fun c hne => by
        obtain ⟨q, hs⟩ := Option.ne_none_iff_exists'.mp hne
        simp only [actions, Alternative.config, Cfg.mapState, hs, Option.map_some,
          Function.comp_apply, htr, List.map_map]
        rfl)
      (fun c act => Alternative.apply_mapAction _ _ _) h
  -- Dispatch on the two initial selector branches.
  have hact0 : (M₀.alternative M₁).actions (Cfg.init (M₀.alternative M₁).initial input) =
      [Alternative.jump (some (.inl M₀.initial)), Alternative.jump (some (.inr M₁.initial))] := by
    simp [actions, Cfg.init, alternative]
  refine HaltsWithin.step (hact0.symm ▸ List.cons_ne_nil _ _) fun idx => ?_
  have hlt : idx.val < 2 := by simpa only [hact0, List.length_cons, List.length_nil] using idx.isLt
  change (M₀.alternative M₁).HaltsWithin t
    ((((M₀.alternative M₁).actions (Cfg.init (M₀.alternative M₁).initial input))[idx.val]).apply _)
  rcases (by omega : idx.val = 0 ∨ idx.val = 1) with h0 | h1
  · simp only [hact0, h0, List.getElem_cons_zero, apply_jump_alternative_init Sum.inl]
    exact hbranch M₀ Sum.inl (fun _ _ _ => rfl) h₀
  · simp only [hact0, h1, List.getElem_cons_succ, List.getElem_cons_zero,
      apply_jump_alternative_init Sum.inr]
    exact hbranch M₁ Sum.inr (fun _ _ _ => rfl) h₁

/-- Step-projection helper for one branch (`Sum.inl` or `Sum.inr`) of `M₀.alternative M₁`. -/
private theorem alternative_step_branch
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {M : MultiTapeCTM k Bool S} (inj : S → State₀ ⊕ State₁)
    (htr : ∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
      (M.tr q sym work Empty.elim).map fun a =>
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)))
    {c : Cfg k Bool S input} {next : Cfg k Bool (Option (State₀ ⊕ State₁)) input}
    (hst : (M₀.alternative M₁).toNTM.Step (Alternative.config (some ∘ inj) c) next) :
    ∃ c' : Cfg k Bool S input, next = Alternative.config (some ∘ inj) c' ∧ M.toNTM.Step c c' := by
  cases hs : c.state with
  | none =>
    have hh : (Alternative.config (some ∘ inj) c).state = none := by
      simp [Alternative.config, Cfg.mapState, hs]
    exact ⟨c, (MultiTapeNTM.step_of_halt hh).mp hst, (MultiTapeNTM.step_of_halt hs).mpr rfl⟩
  | some q =>
    have hst_c : (Alternative.config (some ∘ inj) c).state = some (some (inj q)) := by
      simp [Alternative.config, Cfg.mapState, hs]
    simp only [MultiTapeNTM.Step, hst_c] at hst
    obtain ⟨act', htr', hnext⟩ := hst
    have htr'' : MultiTapeMachine.Action.emptyOracleEquiv.symm act' ∈
        (M.tr q c.inputSymbol c.workTapeSymbols Empty.elim).map fun a =>
          MultiTapeMachine.Action.emptyOracleEquiv.symm
            (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)) := by
      change MultiTapeMachine.Action.emptyOracleEquiv.symm act' ∈
        (M₀.alternative M₁).tr (some (inj q)) c.inputSymbol c.workTapeSymbols Empty.elim at htr'
      rwa [htr] at htr'
    obtain ⟨a', ha'_mem, ha'_eq⟩ := List.mem_map.1 htr''
    obtain rfl := (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha'_eq).symm
    refine ⟨(MultiTapeMachine.Action.emptyOracleEquiv a').apply c,
      hnext.trans (Alternative.apply_mapAction _ _ _), ?_⟩
    simp only [MultiTapeNTM.Step, hs]
    exact ⟨MultiTapeMachine.Action.emptyOracleEquiv a',
      by simpa [MultiTapeCTM.toNTM] using ha'_mem, rfl⟩

/-- Space bound for a path of `M₀.alternative M₁` whose first transition enters one branch. -/
private theorem runsInSpace_alternative_branch
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁}
    {M : MultiTapeCTM k Bool S} (inj : S → State₀ ⊕ State₁)
    (un : Option (Option (State₀ ⊕ State₁)) → Option S)
    (hun_none : un none = none) (hun_some : ∀ q, un (some (some (inj q))) = some q)
    (htr : ∀ q sym work, (M₀.alternative M₁).tr (some (inj q)) sym work Empty.elim =
      (M.tr q sym work Empty.elim).map fun a =>
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          (Alternative.mapAction (some ∘ inj) (MultiTapeMachine.Action.emptyOracleEquiv a)))
    {s : ℕ} (hM : M.toNTM.RunsInSpace input s)
    (p : (M₀.alternative M₁).toNTM.ComputationPath input) {m : ℕ}
    (hlen : p.toRunPath.length = m + 1)
    (h1_eq : p.toRunPath ⟨1, by omega⟩ =
      Alternative.config (some ∘ inj) (M.toNTM.initCfg input)) :
    p.space ≤ s := by
  let proj (c : Cfg k Bool (Option (State₀ ⊕ State₁)) input) : Cfg k Bool S input :=
    c.mapState un
  have hproj_cfg (c : Cfg k Bool S input) : proj (Alternative.config (some ∘ inj) c) = c := by
    apply Cfg.ext <;> try rfl
    cases hs : c.state with
    | none => simp [proj, Alternative.config, Cfg.mapState, hs, hun_none]
    | some q => simp [proj, Alternative.config, Cfg.mapState, hs, hun_some]
  -- Every configuration after step `0` remains inside the chosen branch.
  have hstay (i : ℕ) (hi : i < m + 1) :
      p.toRunPath ⟨i + 1, by omega⟩ =
        Alternative.config (some ∘ inj) (proj (p.toRunPath ⟨i + 1, by omega⟩)) := by
    induction i with
    | zero => rw [h1_eq, hproj_cfg]
    | succ i ih =>
      have hst := p.toRunPath.step ⟨i + 1, by omega⟩
      rw [Fin.castSucc_mk, ih (by omega)] at hst
      obtain ⟨c', hc', _⟩ := alternative_step_branch inj htr hst
      rw [Fin.succ_mk] at hc'
      rw [hc', hproj_cfg]
  -- Project the suffix `1 .. m + 1` to a computation path of `M`.
  let qComp : M.toNTM.ComputationPath input :=
    ⟨⟨m, fun j => proj (p.toRunPath ⟨j.val + 1, by omega⟩), fun j => by
        have hst := p.toRunPath.step ⟨j.val + 1, by omega⟩
        rw [Fin.castSucc_mk, hstay j.val (Nat.lt_succ_of_lt j.isLt)] at hst
        obtain ⟨c', hc', hstep⟩ := alternative_step_branch inj htr hst
        change M.toNTM.Step (proj (p.toRunPath ⟨j.val + 1, by omega⟩))
          (proj (p.toRunPath ⟨j.val + 1 + 1, by omega⟩))
        rw [Fin.succ_mk] at hc'
        rwa [hc', hproj_cfg]⟩,
      by
        change proj (p.toRunPath ⟨1, by omega⟩) = _
        rw [h1_eq, hproj_cfg]⟩
  -- Step `0` shares initial head positions (`0`) with step `1`, so `p.space ≤ qComp.space`.
  have hle : p.space ≤ qComp.space := by
    change ∑ i : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card ≤
      ∑ i : Fin k, (MultiTapeNTM.RunPath.visitedByTapeHead qComp.toRunPath i).card
    refine Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => ?_
    simp only [MultiTapeNTM.RunPath.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
      true_and] at hz ⊢
    obtain ⟨idx, rfl⟩ := hz
    cases hidx : idx.val with
    | zero =>
      refine ⟨⟨0, by omega⟩, ?_⟩
      have hidx0 : idx = 0 := Fin.ext hidx
      change (proj (p.toRunPath ⟨1, by omega⟩)).workTapePos i = _
      rw [h1_eq, hidx0, runPath_zero]
      rfl
    | succ r =>
      refine ⟨⟨r, by
          change r < m + 1
          omega⟩, ?_⟩
      have hidx_eq : (⟨r + 1, by omega⟩ : Fin (p.toRunPath.length + 1)) = idx := Fin.ext hidx.symm
      change (p.toRunPath ⟨r + 1, by omega⟩).workTapePos i = _
      rw [hidx_eq]
  exact hle.trans (hM qComp)

/-- `RunsInSpace` transfers through `MultiTapeCTM.alternative` (the selector does not move any work
tape, and each branch stays inside its component). -/
private theorem runsInSpace_alternative
    {M₀ : MultiTapeCTM k Bool State₀} {M₁ : MultiTapeCTM k Bool State₁} {s₀ s₁ : ℕ}
    (h₀ : M₀.toNTM.RunsInSpace input s₀) (h₁ : M₁.toNTM.RunsInSpace input s₁) :
    (M₀.alternative M₁).toNTM.RunsInSpace input (max s₀ s₁) := by
  intro p
  cases hlen : p.toRunPath.length with
  | zero =>
    have hsp : p.space ≤ k := by
      calc p.space = ∑ i : Fin k,
            (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card := rfl
        _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ =>
            visitedByTapeHead_card_le_one_of_eq_zero p.toRunPath i fun idx => by
              have hidx0 : idx = 0 := Fin.ext (by
                have := idx.isLt
                omega)
              rw [hidx0, runPath_zero]
              rfl
        _ = k := by simp
    exact hsp.trans (h₀.numTapes_le.trans (le_max_left _ _))
  | succ m =>
    have hst0 : (M₀.alternative M₁).toNTM.Step (p.toRunPath 0) (p.toRunPath ⟨1, by omega⟩) :=
      p.toRunPath.step ⟨0, by omega⟩
    rw [runPath_zero] at hst0
    simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init, MultiTapeCTM.toNTM, alternative,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hst0
    obtain ⟨act, ⟨a0, rfl | rfl, haeq⟩, hcfg1⟩ := hst0
    · exact (runsInSpace_alternative_branch Sum.inl
        (fun | some (some (.inl q)) => some q | _ => none) rfl (fun _ => rfl) (fun _ _ _ => rfl)
        h₀ p hlen (by
          rw [hcfg1, (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective haeq).symm]
          exact apply_jump_alternative_init (M₀ := M₀) (M₁ := M₁) Sum.inl M₀.initial)).trans
        (le_max_left _ _)
    · exact (runsInSpace_alternative_branch Sum.inr
        (fun | some (some (.inr q)) => some q | _ => none) rfl (fun _ => rfl) (fun _ _ _ => rfl)
        h₁ p hlen (by
          rw [hcfg1, (MultiTapeMachine.Action.emptyOracleEquiv.symm.injective haeq).symm]
          exact apply_jump_alternative_init (M₀ := M₀) (M₁ := M₁) Sum.inr M₁.initial)).trans
        (le_max_right _ _)

end AlternativeTransfer

/-- **`SharpL` is closed under addition**: pad work tapes to `max k₁ k₂` and run
`MultiTapeCTM.alternative`. -/
theorem SharpL.add_mem {enc : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc) : (f₁ + f₂) ∈ SharpL enc := by
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hf₂
  let k := max k₁ k₂
  let e₁ : Fin k₁ ↪ Fin k := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin k := Fin.castLEEmb (le_max_right k₁ k₂)
  let M₁' : MultiTapeCTM k Bool S₁ := M₁.extendTapes e₁
  let M₂' : MultiTapeCTM k Bool S₂ := M₂.extendTapes e₂
  let M := M₁'.alternative M₂'
  refine ⟨k, Option (S₁ ⊕ S₂), inferInstance, M, c₁ + c₂ + k, fun a => ?_⟩
  obtain ⟨hs₁, t₁, hhalt₁, hf₁a⟩ := hM₁ a
  obtain ⟨hs₂, t₂, hhalt₂, hf₂a⟩ := hM₂ a
  have hsp : M.toNTM.RunsInSpace (enc a) ((c₁ + c₂ + k) * (Nat.log2 (enc a).length + 1)) := by
    have hsp₁ : M₁'.toNTM.RunsInSpace (enc a) ((c₁ + c₂ + k) * (Nat.log2 (enc a).length + 1)) :=
      (runsInSpace_extendTapes e₁ hs₁).mono (by nlinarith)
    have hsp₂ : M₂'.toNTM.RunsInSpace (enc a) ((c₁ + c₂ + k) * (Nat.log2 (enc a).length + 1)) :=
      (runsInSpace_extendTapes e₂ hs₂).mono (by nlinarith)
    simpa only [max_self] using runsInSpace_alternative hsp₁ hsp₂
  let t := max t₁ t₂
  refine ⟨hsp, t + 1, haltsWithin_alternative_of_haltsWithin
    (haltsWithin_extendTapes_init e₁ (hhalt₁.mono (le_max_left t₁ t₂)))
    (haltsWithin_extendTapes_init e₂ (hhalt₂.mono (le_max_right t₁ t₂))), ?_⟩
  rw [Pi.add_apply, hf₁a, hf₂a, MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount,
    ← hhalt₁.branchCount_eq (le_max_left t₁ t₂), ← hhalt₂.branchCount_eq (le_max_right t₁ t₂)]
  change M₁.branchCount (· == [true]) t (M₁.initialConfig (enc a)).tapes +
    M₂.branchCount (· == [true]) t (M₂.initialConfig (enc a)).tapes = _
  rw [← branchCount_extendTapes (e := e₁), ← branchCount_extendTapes (e := e₂),
    MultiTapeCTM.acceptCount, branchCount_alternative]
  rfl

end Cslib.Complexity
