/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CBPL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.Basic
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.PL
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ChoiceTable

/-!
# Unbounded-error randomized catalytic space (`CPrSPACE`, `CPrL`)

Formalizes unbounded-error randomized catalytic space (`Cslib.Complexity.CPrSPACE`,
`Cslib.Complexity.CPrL`) directly on native `(k + 1)`-tape fair-coin Turing machines
`Turing.MultiTapePTM (k + 1) Bool State` in the canonical `CleanInWindow` / `IsBinaryCatalytic`
catalytic-step model of `CatalyticSpace.lean`, following [KouckyMertzPyneSami2025]
(arXiv:2504.08444v1, §2, Definitions 1–4):

- On every input `a` and every binary initial catalytic tape `τ` of length `c |enc a|`, every coin
  replay stays inside `CleanInWindow (s |enc a|)` and `IsBinaryCatalytic (c |enc a|)`, every coin
  sequence of length `≥ T` halts (absolute halting on all branches, matching `Cslib.Complexity.PL`
  and `Cslib.Complexity.CBPL`), every halted branch restores tape `Fin.last k` identically to
  `catalyticTape τ`, and membership is decided by strict majority (`2 ^ T < 2 * accept` vs
  `2 * accept ≤ 2 ^ T`).
- **Ties-at-`1/2` convention vs. [KouckyMertzPyneSami2025] §2 Definition 2:** Definition 2 of
  [KouckyMertzPyneSami2025] requires strict $\Pr[\text{output} = f(x)] > 1/2$ on both yes and no
  instances (so acceptance probability $< 1/2$ on `a ∉ A`), whereas `DecidesCatalyticallyPr`
  follows `Cslib.Complexity.PL` / `PP` in rejecting ties at `1/2` (`≤ 1/2` on `a ∉ A`). Because
  ties-reject defines a (weakly) larger class, `CPrL ⊆ CL` (and hence `CL = CPrL`) holds under both
  conventions; conversely, the fixed-`(s, c)` space inclusion `CNSPACE_subset_CPrSPACE` uses the
  ties-reject convention (accepting with probability exactly `1/2` on `a ∉ A`).
- `CPrSPACE` enforces the addressability side condition `∀ n, c n ≤ 2 ^ s n` of
  [KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definition 1).
- Provides `catalyticAcceptCoins_strict_majority_iff` (halting-time invariance via
  `Turing.MultiTapePTM.acceptCoinsFrom_mul_two_pow`) and the foundational inclusions
  `CBPSPACE ⊆ CPrSPACE`, `CSPACE ⊆ CPrSPACE`, `CNSPACE ⊆ CPrSPACE` (via
  `Turing.MultiTapeNTM.choiceTable`), `CL ⊆ CPrL`, `CNL ⊆ CPrL`, `CBPL ⊆ CPrL`, and `PL ⊆ CPrL`.

## Main definitions

* `Cslib.Complexity.CatalyticStep.DecidesCatalyticallyPr`: native unbounded-error randomized
  catalytic decidability on `MultiTapePTM` (strict majority `> 1/2` vs `≤ 1/2`, ties-reject).
* `Cslib.Complexity.CPrSPACE`, `Cslib.Complexity.CPrL`: unbounded-error randomized catalytic space
  classes.

## Main results

* `Cslib.Complexity.CatalyticStep.catalyticAcceptCoins_strict_majority_iff`: strict-majority
  acceptance is independent of the chosen halting time `T`.
* `Cslib.Complexity.CBPSPACE_subset_CPrSPACE`,
  `Cslib.Complexity.CSPACE_subset_CPrSPACE`,
  `Cslib.Complexity.CNSPACE_subset_CPrSPACE`: space-level inclusions into `CPrSPACE`.
* `Cslib.Complexity.CL_subset_CPrL`, `Cslib.Complexity.CNL_subset_CPrL`,
  `Cslib.Complexity.CBPL_subset_CPrL`,
  `Cslib.Complexity.PL_subset_CPrL`: logspace inclusions into `CPrL`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Unbounded-error randomized catalytic space (`CPrSPACE`, `CPrL`) -/

/-- Unbounded-error randomized catalytic decidability on native `MultiTapePTM`, adapted from
[KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definitions 1–2) using the `PL`/`PP`
ties-at-`1/2` reject convention (`> 1/2` for `a ∈ A` vs `≤ 1/2` for `a ∉ A`, rather than KMPS
Def 2's strict `< 1/2` on `a ∉ A`). Because ties-reject is at least as broad, proving `CPrL ⊆ CL`
under this definition implies `CL = CPrL` under both conventions. -/
@[expose] def DecidesCatalyticallyPr {α : Type} {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∃ T : ℕ, CatalyticPTMValid M (enc a) τ (s a) (c a) T ∧
      (a ∈ A → 2 ^ T < 2 * catalyticAcceptCoins M (enc a) τ T) ∧
      (a ∉ A → 2 * catalyticAcceptCoins M (enc a) τ T ≤ 2 ^ T)

/-! ### Transition unfolding and halting-time invariance of `catalyticAcceptCoins` -/

/-- Unfold the transition table of `(M.withCoin b).toTM` directly to `M.tr`. -/
theorem withCoin_toTM_tr {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (b : Bool) (q : State) (inp : Option Bool) (work : Fin k → Option Bool) :
    (M.withCoin b).toTM.tr q inp work =
      MultiTapeMachine.Action.emptyOracleEquiv (M.tr q inp work Empty.elim b) := by
  dsimp only [MultiTapeMachine.toTM, MultiTapePTM.withCoin]
  exact MultiTapeTM.tr_ofTr _ _ _ _ _

/-- Strict-majority acceptance (`> 1/2`) is independent of the chosen halting time `t`. -/
theorem catalyticAcceptCoins_strict_majority_iff {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {input τ : List Bool} {t t' : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted)
    (ht' : ∀ coins : List Bool, t' ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted) :
    2 ^ t < 2 * catalyticAcceptCoins M input τ t ↔
      2 ^ t' < 2 * catalyticAcceptCoins M input τ t' := by
  have hmul : catalyticAcceptCoins M input τ t' * 2 ^ t =
      catalyticAcceptCoins M input τ t * 2 ^ t' :=
    M.acceptCoinsFrom_mul_two_pow ht ht'
  have h1 := Nat.two_pow_pos t
  have h2 := Nat.two_pow_pos t'
  constructor <;> intro h <;> nlinarith

/-! ### `CNSPACE ⊆ CPrSPACE` helpers via `MultiTapeNTM.choiceTable` -/

/-- Every coin replay of `ntm.choiceTable` from a catalytic initial configuration tracks a genuine
`RunPath` of `ntm` and makes at least one `ntm` step every `Nat.card (Action ...)` coins. -/
private theorem choiceTable_stepCoins_tracks_runPath {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM (k + 1) Bool State) {w τ : List Bool}
    (hns : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ →
      ¬p.last.Halted → ∃ c', ntm.Step p.last c')
    (coins : List Bool) :
    let B := Nat.card (Action (k + 1) Bool State)
    let c0 := catalyticInitNTM ntm w τ
    let cfg := ntm.choiceTable.stepCoins coins (catalyticInitNTM ntm.choiceTable.toNTM w τ)
    (∃ (p : ntm.RunPath w) (q : State) (j : Fin (B + 1)),
      p.head = c0 ∧ p.last.state = some q ∧
      j.val < (ntm.actions q p.last.inputSymbol p.last.workTapeSymbols).length ∧
      coins.length ≤ B * p.length + j.val ∧
      cfg = MultiTapeNTM.ChoiceTable.scanCfg p.last q j) ∨
    (∃ p : ntm.RunPath w, p.head = c0 ∧ p.last.Halted ∧
      cfg = MultiTapeNTM.ChoiceTable.haltCfg p.last) := by
  intro B c0
  have hacts_pos (p : ntm.RunPath w) (q : State) (hp0 : p.head = c0)
      (hq : p.last.state = some q) :
      0 < (ntm.actions q p.last.inputSymbol p.last.workTapeSymbols).length := by
    obtain ⟨_, hstep⟩ := hns p hp0 (by simp [Cfg.Halted, hq])
    simp only [MultiTapeNTM.Step, hq] at hstep
    exact List.length_pos_of_ne_nil (List.ne_nil_of_mem (ntm.mem_actions.mpr hstep.choose_spec.1))
  induction coins using List.reverseRecOn with
  | nil =>
    exact .inl ⟨RelSeries.singleton _ c0, ntm.q₀, 0, rfl, rfl,
      hacts_pos (RelSeries.singleton _ c0) ntm.q₀ rfl rfl, Nat.zero_le _, rfl⟩
  | append_singleton coins bit ih =>
    rw [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil]
    rcases ih with ⟨p, q, j, hp0, hq, hj, hlen, hcfg⟩ | ⟨p, hp0, hh, hcfg⟩
    · rw [hcfg]
      set acts := ntm.actions q p.last.inputSymbol p.last.workTapeSymbols
      have hacts_le : acts.length ≤ B :=
        ntm.length_actions_le q p.last.inputSymbol p.last.workTapeSymbols
      by_cases htake : bit = true ∨ j.val + 1 = acts.length
      · rw [MultiTapeNTM.ChoiceTable.step_scanCfg_take (List.getElem?_eq_getElem hj) htake]
        have hstep : ntm.Step p.last ((acts[j.val]'hj).apply p.last) := by
          simp only [MultiTapeNTM.Step, hq]
          exact ⟨acts[j.val]'hj, ntm.mem_actions.mp (List.getElem_mem hj), rfl⟩
        let p' := p.snoc _ hstep
        have hp'0 : p'.head = c0 := (RelSeries.head_snoc p _ hstep).trans hp0
        rcases hq' : (acts[j.val]'hj).state with _ | q'
        · exact .inr ⟨p', hp'0, by simp [Cfg.Halted, p', Action.apply, hq'],
            by simp [MultiTapeNTM.ChoiceTable.simCfg, p', Action.apply, hq']⟩
        · have hq'p : p'.last.state = some q' := by simp [p', Action.apply, hq']
          exact .inl ⟨p', q', 0, hp'0, hq'p, hacts_pos p' q' hp'0 hq'p, by
            rw [List.length_append, List.length_singleton, RelSeries.snoc_length, Nat.mul_succ]
            omega,
            by simp [MultiTapeNTM.ChoiceTable.simCfg, p', Action.apply, hq']⟩
      · obtain ⟨rfl, hne⟩ : bit = false ∧ j.val + 1 ≠ acts.length := by simpa [not_or] using htake
        rw [MultiTapeNTM.ChoiceTable.step_scanCfg_skip (List.getElem?_eq_getElem hj) hne]
        exact .inl ⟨p, q, ⟨j.val + 1, Nat.lt_succ_of_le (Nat.le_trans hj hacts_le)⟩, hp0, hq,
          Nat.lt_of_le_of_ne hj hne, (List.length_append ..).trans_le (Nat.succ_le_succ hlen), rfl⟩
    · rw [hcfg, MultiTapeTM.step_of_halt rfl]
      exact .inr ⟨p, hp0, hh, rfl⟩

/-- Prepend one fair coin to a `MultiTapePTM`: on `false`, immediately halt with output `[true]`
without touching any tape; on `true`, run `M` unchanged. -/
private def biasAcceptPTM {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) : MultiTapePTM (k + 1) Bool (Option State) where
  initial := none
  tr s inp work ans bit :=
    match s with
    | none =>
      if bit then
        .step (Action.idle (some M.initial)) (fun _ => none) (fun _ => 0)
      else
        .step { Action.idle none with output := some true } (fun _ => none) (fun _ => 0)
    | some q =>
      match M.tr q inp work ans bit with
      | .step act sym mv =>
        .step { act with state := act.state.map some } sym mv
      | .query op _ => op.elim

private theorem biasAcceptPTM_stepCoins_false {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w τ rest : List Bool) :
    let c0 := catalyticInitNTM (biasAcceptPTM M).toNTM w τ
    (biasAcceptPTM M).stepCoins (false :: rest) c0 =
      { c0 with state := none, output := [true] } := by
  intro c0
  rw [MultiTapePTM.stepCoins_cons,
    show ((biasAcceptPTM M).withCoin false).toTM.step c0 =
        { c0 with state := none, output := [true] } by
      rw [MultiTapeTM.step_of_state (q := (none : Option State)) rfl, withCoin_toTM_tr]
      simp [biasAcceptPTM, MultiTapeMachine.Action.emptyOracleEquiv_step, Action.apply, Action.idle,
        c0, catalyticInitNTM],
    (biasAcceptPTM M).stepCoins_of_halted rfl]

private theorem biasAcceptPTM_stepCoins_true {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w τ rest : List Bool) :
    (biasAcceptPTM M).stepCoins (true :: rest) (catalyticInitNTM (biasAcceptPTM M).toNTM w τ) =
      (M.stepCoins rest (catalyticInitNTM M.toNTM w τ)).mapState (Option.map some) := by
  rw [MultiTapePTM.stepCoins_cons,
    show ((biasAcceptPTM M).withCoin true).toTM.step
        (catalyticInitNTM (biasAcceptPTM M).toNTM w τ) =
        (catalyticInitNTM M.toNTM w τ).mapState (Option.map some) by
      rw [MultiTapeTM.step_of_state (q := (none : Option State)) rfl, withCoin_toTM_tr]
      simp only [biasAcceptPTM, ite_true, MultiTapeMachine.Action.emptyOracleEquiv_step,
        Action.apply_idle]
      rfl]
  suffices ∀ (bs : List Bool) (c : Cfg (k + 1) Bool State w),
      (biasAcceptPTM M).stepCoins bs (c.mapState (Option.map some)) =
        (M.stepCoins bs c).mapState (Option.map some) from this rest _
  intro bs
  induction bs with
  | nil => exact fun _ => rfl
  | cons b bs ih =>
    intro c
    rw [MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_cons, ← ih]
    congr 1
    cases hq : c.state with
    | none =>
      rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt (congrArg (Option.map some) hq)]
    | some q =>
      rw [MultiTapeTM.step_of_state hq, MultiTapeTM.step_of_state (congrArg (Option.map some) hq),
        withCoin_toTM_tr, withCoin_toTM_tr]
      dsimp only [biasAcceptPTM]
      rw [show (c.mapState (Option.map some)).inputSymbol = c.inputSymbol from rfl,
        show (c.mapState (Option.map some)).workTapeSymbols = c.workTapeSymbols from rfl]
      cases M.tr q c.inputSymbol c.workTapeSymbols Empty.elim b with
      | step act sym mv =>
        rw [MultiTapeMachine.Action.emptyOracleEquiv_step,
          MultiTapeMachine.Action.emptyOracleEquiv_step]
        rfl
      | query op _ => exact op.elim

private theorem catalyticAcceptCoins_biasAcceptPTM {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w τ : List Bool) (T : ℕ) :
    catalyticAcceptCoins (biasAcceptPTM M) w τ (T + 1) =
      2 ^ T + catalyticAcceptCoins M w τ T := by
  classical
  have hF := biasAcceptPTM_stepCoins_false M w τ []
  simp only [MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil] at hF
  change (biasAcceptPTM M).acceptCoinsFrom _ (T + 1) = _
  rw [MultiTapePTM.acceptCoinsFrom_succ, hF, MultiTapePTM.acceptCoinsFrom_of_halted _ rfl,
    ite_eq_left rfl]
  congr 1
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  have hT := biasAcceptPTM_stepCoins_true M w τ (List.ofFn u)
  rw [MultiTapePTM.stepCoins_cons] at hT
  simp [hT, Cfg.Halted, Cfg.mapState]

private theorem valid_biasAcceptPTM {k : ℕ} {State : Type}
    {M : MultiTapePTM (k + 1) Bool State} {w τ : List Bool} {s c T : ℕ} :
    CatalyticPTMValid M w τ s c T →
    CatalyticPTMValid (biasAcceptPTM M) w τ s c (T + 1)
  | ⟨hwin, hhalt, hrest⟩ => by
    refine ⟨fun coins => ?_, fun coins hge => ?_, fun coins hh => ?_⟩
    · rcases coins with _ | ⟨_ | _, rest⟩
      · exact hwin []
      · exact biasAcceptPTM_stepCoins_false M w τ rest ▸ hwin []
      · exact biasAcceptPTM_stepCoins_true M w τ rest ▸ hwin rest
    · rcases coins with _ | ⟨_ | _, rest⟩
      · simp at hge
      · rw [biasAcceptPTM_stepCoins_false]
      · simpa [biasAcceptPTM_stepCoins_true, Cfg.Halted, Cfg.mapState] using
          hhalt rest (Nat.succ_le_succ_iff.mp hge)
    · rcases coins with _ | ⟨_ | _, rest⟩
      · simp [Cfg.Halted, catalyticInitNTM] at hh
      · exact biasAcceptPTM_stepCoins_false M w τ rest ▸ by simp [catalyticInitNTM]
      · exact biasAcceptPTM_stepCoins_true M w τ rest ▸
          hrest rest (by simpa [biasAcceptPTM_stepCoins_true, Cfg.Halted, Cfg.mapState] using hh)

private theorem choiceTable_catalyticValid {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM (k + 1) Bool State) {w τ : List Bool} {s c T : ℕ}
    (hwin : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ →
      ∀ cfg ∈ p, CleanInWindow s cfg ∧
        IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hns : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ →
      ¬p.last.Halted → ∃ c', ntm.Step p.last c')
    (htime : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ →
      T ≤ p.length → p.last.Halted)
    (hrest : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ →
      p.last.Halted → p.last.workTapes (Fin.last k) = catalyticTape τ) :
    CatalyticPTMValid ntm.choiceTable w τ s c (Nat.card (Action (k + 1) Bool State) * T) := by
  refine ⟨fun coins => ?_, fun coins hge => ?_, fun coins hh => ?_⟩
  · rcases choiceTable_stepCoins_tracks_runPath ntm hns coins with
      ⟨p, _, _, hp0, -, -, -, hcfg⟩ | ⟨p, hp0, -, hcfg⟩ <;>
    exact hcfg ▸ hwin p hp0 p.last (RelSeries.last_mem p)
  · rcases choiceTable_stepCoins_tracks_runPath ntm hns coins with
      ⟨p, q, j, hp0, hq, hj, hlen, _⟩ | ⟨_, _, _, hcfg⟩
    · exact (Option.some_ne_none _ (hq.symm.trans (htime p hp0 (by
        nlinarith [ntm.length_actions_le q p.last.inputSymbol p.last.workTapeSymbols])))).elim
    · exact hcfg ▸ rfl
  · rcases choiceTable_stepCoins_tracks_runPath ntm hns coins with
      ⟨_, _, _, _, _, _, _, hcfg⟩ | ⟨p, hp0, hph, hcfg⟩
    · simp [hcfg, Cfg.Halted, MultiTapeNTM.ChoiceTable.scanCfg] at hh
    · exact hcfg ▸ hrest p hp0 hph

/-- Converting a nondeterministic catalytic decider `ntm` into the fair-coin PTM `ntm.choiceTable`
preserves exact clean space `s` and catalyst length `c`, satisfies `CatalyticPTMValid`, and accepts
with positive coin count (`0 < catalyticAcceptCoins`) iff `a ∈ A`. -/
theorem DecidesCatalyticallyNTM.choiceTable_spec {α : Type} {k : ℕ} {State : Type} [Finite State]
    {ntm : MultiTapeNTM (k + 1) Bool State} {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    (hdec : DecidesCatalyticallyNTM ntm enc A s c) (a : α) (τ : List Bool) (hlen : τ.length = c a) :
    ∃ T : ℕ, CatalyticPTMValid ntm.choiceTable (enc a) τ (s a) (c a) T ∧
      (a ∈ A ↔ 0 < catalyticAcceptCoins ntm.choiceTable (enc a) τ T) := by
  classical
  let B := Nat.card (Action (k + 1) Bool State)
  obtain ⟨hwin, hns, ⟨T, htime⟩, hrest, hacc⟩ := hdec a τ hlen
  refine ⟨B * T, choiceTable_catalyticValid ntm hwin hns htime hrest,
    ⟨fun ha => ?_, fun hpos => ?_⟩⟩
  · obtain ⟨p, hp0, hpH, hpOut⟩ := hacc.mp ha
    obtain ⟨p', hp'0, hp'len, hp'H, hp'Out⟩ :
        ∃ p' : ntm.RunPath (enc a), p'.head = catalyticInitNTM ntm (enc a) τ ∧
          p'.length ≤ T ∧ p'.last.Halted ∧ p'.last.output = [true] := by
      by_cases hle : p.length ≤ T
      · exact ⟨p, hp0, hle, hpH, hpOut⟩
      · have hiH : (p ⟨T, by omega⟩).Halted :=
          htime (p.take ⟨T, by omega⟩) ((RelSeries.head_take ..).trans hp0)
            (show T ≤ (p.take ⟨T, by omega⟩).length by simp)
        exact ⟨p.take ⟨T, by omega⟩, (RelSeries.head_take ..).trans hp0, by simp,
          by simpa using hiH,
          by simpa [← MultiTapeNTM.RunPath.last_eq_of_halted p ⟨T, by omega⟩ hiH] using hpOut⟩
    obtain ⟨cs, hcsLen, hcsEq⟩ := MultiTapeNTM.ChoiceTable.exists_coins_runPath p'
    have hcs_le : cs.length ≤ B * T := hcsLen.trans (Nat.mul_le_mul_left B hp'len)
    let pad := cs ++ List.replicate (B * T - cs.length) false
    have hpadLen : pad.length = B * T := by
      simp only [pad, List.length_append, List.length_replicate]
      omega
    refine Finset.card_pos.mpr
      ⟨fun i => pad[i.val]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [show List.ofFn (fun i : Fin (B * T) => pad[i.val]'(by omega)) = pad from
        List.ext_getElem (by simp [hpadLen]) fun _ _ _ => by simp,
      MultiTapePTM.stepCoins_append,
      show catalyticInitNTM ntm.choiceTable.toNTM (enc a) τ =
        MultiTapeNTM.ChoiceTable.simCfg p'.head from hp'0.symm ▸ rfl, hcsEq,
      show MultiTapeNTM.ChoiceTable.simCfg p'.last = MultiTapeNTM.ChoiceTable.haltCfg p'.last by
        simp [MultiTapeNTM.ChoiceTable.simCfg, show p'.last.state = none from hp'H],
      MultiTapeNTM.ChoiceTable.stepCoins_haltCfg]
    simp [Cfg.Halted, MultiTapeNTM.ChoiceTable.haltCfg, hp'Out]
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, hH, hOut⟩ := Finset.mem_filter.mp hu
    rcases choiceTable_stepCoins_tracks_runPath ntm hns (List.ofFn u) with
      ⟨_, _, _, _, _, _, _, hcfg⟩ | ⟨p, hp0, hph, hcfg⟩
    · simp [hcfg, Cfg.Halted, MultiTapeNTM.ChoiceTable.scanCfg] at hH
    · exact hacc.mpr ⟨p, hp0, hph, by_contra fun hne => by
        simp [hcfg, MultiTapeNTM.ChoiceTable.haltCfg, hne] at hOut⟩

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open CatalyticStep _root_.Turing _root_.Turing.MultiTapeTM

/-- Unbounded-error randomized catalytic space `CPrSPACE(s, c)` with the `c ≤ 2^s` addressability
bound ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–3, with ties at `1/2`
rejected as in `DecidesCatalyticallyPr`). -/
@[expose] def CPrSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | (∀ n, c n ≤ 2 ^ s n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM (k + 1) Bool State),
      DecidesCatalyticallyPr M enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CPrL`**: unbounded-error randomized catalytic logarithmic space,
`CPrSPACE(O(log n), poly(n))` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4,
with ties at `1/2` rejected as in `DecidesCatalyticallyPr`). Every branch halts within a finite
bound `T` (absolute halting, matching `Cslib.Complexity.PL` and `Cslib.Complexity.CBPL`). -/
@[expose] def CPrL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CPrSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

-- Addressability boundary check: violating `c ≤ 2 ^ s` leaves `CPrSPACE` empty.
private example {α : Type} {enc : α ↪ List Bool} :
    CPrSPACE enc (fun _ => 0) (fun _ => 2) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
    have : 2 ≤ 2 ^ 0 := h.1 0
    omega

/-! ### `CBPSPACE ⊆ CPrSPACE`, `CSPACE ⊆ CPrSPACE`, and `CNSPACE ⊆ CPrSPACE` -/

/-- **`CBPSPACE ⊆ CPrSPACE`**: bounded-error (`≥ 2/3` vs `≤ 1/3`) acceptance implies
unbounded-error (`> 1/2` vs `≤ 1/2`) acceptance on the exact same machine and bounds. -/
theorem CBPSPACE_subset_CPrSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CBPSPACE enc s c ⊆ CPrSPACE enc s c := by
  rintro A ⟨haddr, k, State, hFin, M, hdec⟩
  refine ⟨haddr, k, State, hFin, M, fun a τ hlen => ?_⟩
  obtain ⟨T, hval, hyes, hno⟩ := hdec a τ hlen
  have := Nat.two_pow_pos T
  exact ⟨T, hval, fun ha => by have := hyes ha; omega, fun ha => by have := hno ha; omega⟩

/-- **`CSPACE ⊆ CPrSPACE`**. -/
theorem CSPACE_subset_CPrSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CSPACE enc s c ⊆ CPrSPACE enc s c :=
  CSPACE_subset_CBPSPACE.trans CBPSPACE_subset_CPrSPACE

/-- **`CNSPACE ⊆ CPrSPACE`**: every nondeterministic catalytic decider is
simulated by an unbounded-error randomized catalytic decider with the exact same clean space `s`
and catalyst length `c` (flip one coin: accept immediately on `false`, or simulate `ntm` via
`Turing.MultiTapeNTM.choiceTable` on `true`). Relies on `DecidesCatalyticallyPr`'s ties-at-`1/2`
reject convention: non-members `a ∉ A` are accepted with probability exactly `1/2`. -/
theorem CNSPACE_subset_CPrSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CNSPACE enc s c ⊆ CPrSPACE enc s c := by
  rintro A ⟨haddr, k, State, hFin, ntm, hdec⟩
  have : Finite OutputSummary := Finite.of_equiv _ OutputSummary.equivFin.symm
  refine ⟨haddr, k, Option (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State), inferInstance,
    biasAcceptPTM ntm.choiceTable, fun a τ hlen => ?_⟩
  obtain ⟨T, hvalidM, hiff⟩ := DecidesCatalyticallyNTM.choiceTable_spec hdec a τ hlen
  refine ⟨T + 1, valid_biasAcceptPTM hvalidM, fun ha => ?_, fun ha => ?_⟩
  · rw [catalyticAcceptCoins_biasAcceptPTM, pow_succ]
    have := hiff.mp ha
    omega
  · rw [catalyticAcceptCoins_biasAcceptPTM, pow_succ, Nat.eq_zero_of_not_pos (mt hiff.mpr ha)]
    omega

/-! ### Logspace inclusions into `CPrL` -/

/-- **`CBPL ⊆ CPrL`**. -/
theorem CBPL_subset_CPrL {α : Type} {enc : α ↪ List Bool} : CBPL enc ⊆ CPrL enc :=
  fun _ ⟨d, p, h⟩ => ⟨d, p, CBPSPACE_subset_CPrSPACE h⟩

/-- **`CNL ⊆ CPrL`**. -/
theorem CNL_subset_CPrL {α : Type} {enc : α ↪ List Bool} : CNL enc ⊆ CPrL enc :=
  fun _ ⟨d, p, h⟩ => ⟨d, p, CNSPACE_subset_CPrSPACE h⟩

/-- **`CL ⊆ CPrL`**. -/
theorem CL_subset_CPrL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ CPrL enc :=
  CL_subset_CBPL.trans CBPL_subset_CPrL

/-- **`PL ⊆ CPrL`**. -/
theorem PL_subset_CPrL {α : Type} {enc : α ↪ List Bool} : PL enc ⊆ CPrL enc :=
  PL_subset_CL.trans CL_subset_CPrL

end Cslib.Complexity
