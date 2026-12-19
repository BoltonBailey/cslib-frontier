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
  calc 2 ^ t < 2 * catalyticAcceptCoins M input τ t
      ↔ 2 ^ t' * 2 ^ t < 2 ^ t' * (2 * catalyticAcceptCoins M input τ t) :=
        (mul_lt_mul_iff_right₀ (Nat.two_pow_pos t')).symm
    _ ↔ 2 ^ t * 2 ^ t' < 2 ^ t * (2 * catalyticAcceptCoins M input τ t') := by
        rw [mul_comm (2 ^ t') (2 ^ t),
          show 2 ^ t' * (2 * catalyticAcceptCoins M input τ t) =
            2 ^ t * (2 * catalyticAcceptCoins M input τ t') by linarith]
    _ ↔ 2 ^ t' < 2 * catalyticAcceptCoins M input τ t' :=
        mul_lt_mul_iff_right₀ (Nat.two_pow_pos t)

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
  have hacts_pos : ∀ (p : ntm.RunPath w) (q : State), p.head = c0 → p.last.state = some q →
      0 < (ntm.actions q p.last.inputSymbol p.last.workTapeSymbols).length := by
    intro p q hp0 hq
    obtain ⟨c', hstep⟩ := hns p hp0 (by simp [Cfg.Halted, hq])
    simp only [MultiTapeNTM.Step, hq] at hstep
    obtain ⟨act, htr, _⟩ := hstep
    exact List.length_pos_of_ne_nil (List.ne_nil_of_mem (ntm.mem_actions.mpr htr))
  induction coins using List.reverseRecOn with
  | nil =>
    left
    let p0 : ntm.RunPath w := RelSeries.singleton _ c0
    exact ⟨p0, ntm.q₀, 0, rfl, rfl, hacts_pos p0 ntm.q₀ rfl rfl, Nat.zero_le _, rfl⟩
  | append_singleton coins bit ih =>
    rw [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil]
    rcases ih with ⟨p, q, j, hp0, hq, hj, hlen, hcfg⟩ | ⟨p, hp0, hh, hcfg⟩
    · rw [hcfg]
      let acts := ntm.actions q p.last.inputSymbol p.last.workTapeSymbols
      have hget : acts[j.val]? = some (acts[j.val]'hj) := List.getElem?_eq_getElem hj
      by_cases htake : bit = true ∨ j.val + 1 = acts.length
      · rw [MultiTapeNTM.ChoiceTable.step_scanCfg_take hget htake]
        have hstep : ntm.Step p.last ((acts[j.val]'hj).apply p.last) := by
          simp only [MultiTapeNTM.Step, hq]
          exact ⟨acts[j.val]'hj, ntm.mem_actions.mp (List.getElem_mem hj), rfl⟩
        let p' := p.snoc ((acts[j.val]'hj).apply p.last) hstep
        have hp'0 : p'.head = c0 := by simpa [p'] using hp0
        rcases hq' : (acts[j.val]'hj).state with _ | q'
        · right
          have hh' : p'.last.Halted := by simp [Cfg.Halted, p', Action.apply, hq']
          exact ⟨p', hp'0, hh', by simp [MultiTapeNTM.ChoiceTable.simCfg, p', Action.apply, hq']⟩
        · left
          have hacts_le :
              (ntm.actions q p.last.inputSymbol p.last.workTapeSymbols).length ≤ B :=
            ntm.length_actions_le q _ _
          have hlen' : (coins ++ [bit]).length ≤ B * p'.length + 0 := by
            simp only [List.length_append, List.length_singleton, p', RelSeries.snoc_length,
              Nat.mul_succ]
            omega
          have hq'p : p'.last.state = some q' := by simp [p', Action.apply, hq']
          exact ⟨p', q', 0, hp'0, hq'p, hacts_pos p' q' hp'0 hq'p, hlen',
            by simp [MultiTapeNTM.ChoiceTable.simCfg, p', Action.apply, hq']⟩
      · push Not at htake
        have hbf : bit = false := Bool.eq_false_iff.mpr htake.1
        subst hbf
        rw [MultiTapeNTM.ChoiceTable.step_scanCfg_skip hget htake.2]
        left
        have hacts_le := ntm.length_actions_le q p.last.inputSymbol p.last.workTapeSymbols
        dsimp only [acts] at hj htake
        have hlen' : (coins ++ [false]).length ≤ B * p.length + (j.val + 1) := by
          simp only [List.length_append, List.length_singleton]
          omega
        refine ⟨p, q, ⟨j.val + 1, by omega⟩, hp0, hq, ?_, hlen', rfl⟩
        dsimp only
        omega
    · right
      rw [hcfg, MultiTapeTM.step_of_halt rfl]
      exact ⟨p, hp0, hh, rfl⟩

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
  rw [MultiTapePTM.stepCoins_cons]
  have h1 : ((biasAcceptPTM M).withCoin false).toTM.step c0 =
      { c0 with state := none, output := [true] } := by
    rw [MultiTapeTM.step_of_state (q := (none : Option State)) rfl, withCoin_toTM_tr]
    change (MultiTapeMachine.Action.emptyOracleEquiv
      (.step { Action.idle none with output := some true } (fun _ => none) (fun _ => 0))).apply c0 =
      _
    rw [MultiTapeMachine.Action.emptyOracleEquiv_step]
    refine Cfg.ext rfl (by simp [Action.apply, Action.idle])
      (funext fun i => by simp [Action.apply, Action.idle])
      (funext fun i => by simp [Action.apply, Action.idle])
      (by simp [Action.apply, c0, catalyticInitNTM])
  rw [h1, (biasAcceptPTM M).stepCoins_of_halted rfl]

private theorem biasAcceptPTM_stepCoins_true {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w τ rest : List Bool) :
    (biasAcceptPTM M).stepCoins (true :: rest) (catalyticInitNTM (biasAcceptPTM M).toNTM w τ) =
      (M.stepCoins rest (catalyticInitNTM M.toNTM w τ)).mapState (Option.map some) := by
  rw [MultiTapePTM.stepCoins_cons]
  have h1 : ((biasAcceptPTM M).withCoin true).toTM.step
      (catalyticInitNTM (biasAcceptPTM M).toNTM w τ) =
      (catalyticInitNTM M.toNTM w τ).mapState (Option.map some) := by
    rw [MultiTapeTM.step_of_state (q := (none : Option State)) rfl, withCoin_toTM_tr]
    change (MultiTapeMachine.Action.emptyOracleEquiv
      (.step (Action.idle (some (some M.initial))) (fun _ => none) (fun _ => 0))).apply _ = _
    rw [MultiTapeMachine.Action.emptyOracleEquiv_step, Action.apply_idle]
    rfl
  rw [h1]
  suffices ∀ (bs : List Bool) (c : Cfg (k + 1) Bool State w),
      (biasAcceptPTM M).stepCoins bs (c.mapState (Option.map some)) =
        (M.stepCoins bs c).mapState (Option.map some) from this rest _
  intro bs
  induction bs with
  | nil =>
    intro _
    rfl
  | cons b bs ih =>
    intro c
    rw [MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_cons, ← ih]
    congr 1
    cases hq : c.state with
    | none =>
      rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt (by simp [Cfg.mapState, hq])]
    | some q =>
      rw [MultiTapeTM.step_of_state hq,
        MultiTapeTM.step_of_state
          (by simp [Cfg.mapState, hq] : (c.mapState _).state = some (some q)),
        withCoin_toTM_tr, withCoin_toTM_tr]
      have hin : (c.mapState (Option.map some)).inputSymbol = c.inputSymbol := rfl
      have hwk : (c.mapState (Option.map some)).workTapeSymbols = c.workTapeSymbols := rfl
      dsimp only [biasAcceptPTM]
      rw [hin, hwk]
      cases htr : M.tr q c.inputSymbol c.workTapeSymbols Empty.elim b with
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
  change (biasAcceptPTM M).acceptCoinsFrom
      (catalyticInitNTM (biasAcceptPTM M).toNTM w τ) (T + 1) = _
  rw [MultiTapePTM.acceptCoinsFrom_succ]
  have hF : ((biasAcceptPTM M).withCoin false).toTM.step
      (catalyticInitNTM (biasAcceptPTM M).toNTM w τ) =
      { catalyticInitNTM (biasAcceptPTM M).toNTM w τ with state := none, output := [true] } := by
    simpa [MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil] using
      biasAcceptPTM_stepCoins_false M w τ []
  have hT : (biasAcceptPTM M).acceptCoinsFrom
      (((biasAcceptPTM M).withCoin true).toTM.step
        (catalyticInitNTM (biasAcceptPTM M).toNTM w τ)) T =
      catalyticAcceptCoins M w τ T := by
    unfold MultiTapePTM.acceptCoinsFrom catalyticAcceptCoins
    congr 1
    ext u
    have hstep : (biasAcceptPTM M).stepCoins (List.ofFn u)
        (((biasAcceptPTM M).withCoin true).toTM.step
          (catalyticInitNTM (biasAcceptPTM M).toNTM w τ)) =
        (M.stepCoins (List.ofFn u) (catalyticInitNTM M.toNTM w τ)).mapState (Option.map some) := by
      simpa [MultiTapePTM.stepCoins_cons] using biasAcceptPTM_stepCoins_true M w τ (List.ofFn u)
    simp [hstep, Cfg.Halted, Cfg.mapState]
  rw [hF, MultiTapePTM.acceptCoinsFrom_of_halted _ rfl, ite_eq_left rfl, hT]

private theorem valid_biasAcceptPTM {k : ℕ} {State : Type}
    {M : MultiTapePTM (k + 1) Bool State} {w τ : List Bool} {s c T : ℕ}
    (hval : CatalyticPTMValid M w τ s c T) :
    CatalyticPTMValid (biasAcceptPTM M) w τ s c (T + 1) := by
  have hinitBin : IsBinaryCatalytic c (catalyticTape τ) 0 := by
    simpa [MultiTapePTM.stepCoins_nil, catalyticInitNTM] using (hval.1 []).2
  refine ⟨fun coins => ?_, fun coins hge => ?_, fun coins hh => ?_⟩
  · rcases coins with _ | ⟨_ | _, rest⟩
    · exact ⟨fun _ => by simp [catalyticInitNTM], by simpa [catalyticInitNTM] using hinitBin⟩
    · rw [biasAcceptPTM_stepCoins_false]
      exact ⟨fun _ => by simp [catalyticInitNTM], by simpa [catalyticInitNTM] using hinitBin⟩
    · rw [biasAcceptPTM_stepCoins_true]
      exact hval.1 rest
  · rcases coins with _ | ⟨_ | _, rest⟩
    · simp at hge
    · rw [biasAcceptPTM_stepCoins_false]
    · rw [biasAcceptPTM_stepCoins_true]
      have hge' : T ≤ rest.length := by
        simp at hge
        omega
      simpa [Cfg.Halted, Cfg.mapState] using hval.2.1 rest hge'
  · rcases coins with _ | ⟨_ | _, rest⟩
    · simp [Cfg.Halted, catalyticInitNTM] at hh
    · rw [biasAcceptPTM_stepCoins_false]
      simp [catalyticInitNTM]
    · rw [biasAcceptPTM_stepCoins_true] at hh ⊢
      exact hval.2.2 rest (by simpa [Cfg.Halted, Cfg.mapState] using hh)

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
      ⟨p, _, _, hp0, -, -, -, hcfg⟩ | ⟨p, hp0, -, hcfg⟩
    · rw [hcfg]
      exact hwin p hp0 p.last (RelSeries.last_mem p)
    · rw [hcfg]
      exact hwin p hp0 p.last (RelSeries.last_mem p)
  · rcases choiceTable_stepCoins_tracks_runPath ntm hns coins with
      ⟨p, q, j, hp0, hq, hj, hlen, _⟩ | ⟨_, _, _, hcfg⟩
    · exfalso
      have hacts_le := ntm.length_actions_le q p.last.inputSymbol p.last.workTapeSymbols
      have hlt : Nat.card (Action (k + 1) Bool State) * T <
          Nat.card (Action (k + 1) Bool State) * (p.length + 1) := by
        rw [Nat.mul_succ]
        omega
      have hTle : T ≤ p.length := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
      have hh : p.last.state = none := htime p hp0 hTle
      rw [hq] at hh
      exact Option.some_ne_none _ hh
    · rw [hcfg]
      rfl
  · rcases choiceTable_stepCoins_tracks_runPath ntm hns coins with
      ⟨_, _, _, _, _, _, _, hcfg⟩ | ⟨p, hp0, hph, hcfg⟩
    · rw [hcfg] at hh
      simp [Cfg.Halted, MultiTapeNTM.ChoiceTable.scanCfg] at hh
    · rw [hcfg]
      exact hrest p hp0 hph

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
    have hshort : ∃ p' : ntm.RunPath (enc a), p'.head = catalyticInitNTM ntm (enc a) τ ∧
        p'.length ≤ T ∧ p'.last.Halted ∧ p'.last.output = [true] := by
      by_cases hle : p.length ≤ T
      · exact ⟨p, hp0, hle, hpH, hpOut⟩
      · let i : Fin (p.length + 1) := ⟨T, by omega⟩
        have hiH : (p i).Halted :=
          htime (p.take i) ((RelSeries.head_take ..).trans hp0)
            (show T ≤ (p.take i).length by simp [i])
        have hlast_eq : p.last = p i := MultiTapeNTM.RunPath.last_eq_of_halted p i hiH
        exact ⟨p.take i, (RelSeries.head_take ..).trans hp0, by simp [i],
          by simpa [RelSeries.last_take] using hiH,
          by simpa [RelSeries.last_take, ← hlast_eq] using hpOut⟩
    obtain ⟨p', hp'0, hp'len, hp'H, hp'Out⟩ := hshort
    obtain ⟨cs, hcsLen, hcsEq⟩ := MultiTapeNTM.ChoiceTable.exists_coins_runPath p'
    have hcs_le : cs.length ≤ B * T := hcsLen.trans (Nat.mul_le_mul_left B hp'len)
    let pad := cs ++ List.replicate (B * T - cs.length) false
    have hpadLen : pad.length = B * T := by
      simp [pad]
      omega
    let w0 : Fin (B * T) → Bool := fun i => pad[i.val]'(by omega)
    have hofFn : List.ofFn w0 = pad :=
      List.ext_getElem (by simp [hpadLen]) fun i hi _ => by simp [w0]
    have hsim : MultiTapeNTM.ChoiceTable.simCfg p'.last =
        MultiTapeNTM.ChoiceTable.haltCfg p'.last := by
      simp [MultiTapeNTM.ChoiceTable.simCfg, show p'.last.state = none from hp'H]
    refine Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hofFn, show pad = cs ++ List.replicate (B * T - cs.length) false from rfl,
      MultiTapePTM.stepCoins_append]
    have hinit : catalyticInitNTM ntm.choiceTable.toNTM (enc a) τ =
        MultiTapeNTM.ChoiceTable.simCfg p'.head := by
      rw [hp'0]
      rfl
    rw [hinit, hcsEq, hsim, MultiTapeNTM.ChoiceTable.stepCoins_haltCfg]
    simp [Cfg.Halted, MultiTapeNTM.ChoiceTable.haltCfg, hp'Out]
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, hH, hOut⟩ := Finset.mem_filter.mp hu
    rcases choiceTable_stepCoins_tracks_runPath ntm hns (List.ofFn u) with
      ⟨_, _, _, _, _, _, _, hcfg⟩ | ⟨p, hp0, hph, hcfg⟩
    · rw [hcfg] at hH
      simp [Cfg.Halted, MultiTapeNTM.ChoiceTable.scanCfg] at hH
    · rw [hcfg] at hOut
      simp only [MultiTapeNTM.ChoiceTable.haltCfg, ite_eq_left_iff] at hOut
      have hpOut : p.last.output = [true] := by
        by_contra hne
        have hnil := hOut hne
        simp at hnil
      exact hacc.mpr ⟨p, hp0, hph, hpOut⟩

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
  have hpos : 0 < 2 ^ T := Nat.two_pow_pos T
  refine ⟨T, hval, fun ha => ?_, fun ha => ?_⟩
  · have := hyes ha
    omega
  · have := hno ha
    omega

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
  · rw [catalyticAcceptCoins_biasAcceptPTM, pow_succ]
    have h0 : catalyticAcceptCoins ntm.choiceTable (enc a) τ T = 0 := by
      by_contra hne
      exact ha (hiff.mpr (Nat.pos_of_ne_zero hne))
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
