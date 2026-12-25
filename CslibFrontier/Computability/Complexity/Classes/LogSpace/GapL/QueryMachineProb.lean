/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
public import Mathlib.Data.Rat.Defs

/-!
# Fair-coin acceptance probability of compiled query machines

Relates the abstract fair-coin acceptance probability `Cslib.Complexity.nqmProb` of a halting
binary-choice `Turing.NondeterministicQueryMachine` to the exact rational acceptance ratio
`acceptCoins / 2 ^ fuel` of the compiled native fair-coin Turing machine `Native.table`.

## Main definitions

* `Cslib.Complexity.nqmProb`: fair-coin acceptance probability of a `NondeterministicQueryMachine`
  within a given step fuel.

## Main results

* `Cslib.Complexity.nqmProb_of_halted`: a halted state evaluates immediately to `1` or `0`.
* `Cslib.Complexity.nqmProb_zero_of_not_halted`: a non-halted state evaluates to `0` at fuel `0`.
* `Cslib.Complexity.nqmProb_succ_of_not_halted`: one fair-coin branching step averages the two
  successor probabilities.
* `Cslib.Complexity.nqmProb_nonneg`, `Cslib.Complexity.nqmProb_mono`: `nqmProb` is nonnegative and
  monotone in the step fuel.
* `Cslib.Complexity.nqmProb_add`: `nqmProb` is the average, over the first `m` coins, of the
  acceptance probability of the replayed state.
* `Cslib.Complexity.table_acceptCoins_ratio`: for compiled `Routines`, the native fair-coin
  acceptance ratio of `Native.table` equals `nqmProb` at any halting clock.
* `Cslib.Complexity.exists_acceptCoins_div_eq_nqmProb`: a halting query machine with logspace
  callbacks compiles to a logspace fair-coin machine with acceptance probability `nqmProb`.

## Implementation notes

* Deterministic phases of `Native.table` (`.init`, `.pass b`, `.check`, `.finish`) ignore their
  fair coin bit (`acceptCoinsFrom_det_step`), so running paths along deterministic subroutines
  preserve the acceptance ratio exactly (`acceptCoinsFrom_det_path`).
* Only `.choose` steps split probability `1/2` / `1/2` across `b = false` and `b = true`,
  matching the recursion of `nqmProb` step by step (`table_boundary_ratio`).
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
  _root_.Turing.NondeterministicQueryMachine

/-! ### Abstract query-machine acceptance probability -/

/-- Acceptance probability of a binary-choice query machine from state `s` within `fuel` steps.
At `fuel = 0`, only a halted accepting state (`Q.halted s && Q.accept s`) contributes `1`;
unhalted states evaluate to `0` regardless of `Q.accept`. -/
@[expose] def nqmProb {σ : Type*} (Q : NondeterministicQueryMachine σ) (input : List Bool) :
    σ → ℕ → ℚ
  | s, 0 => if Q.halted s && Q.accept s then 1 else 0
  | s, fuel + 1 =>
    if Q.halted s then (if Q.accept s then 1 else 0)
    else (nqmProb Q input (Q.step input s false) fuel +
      nqmProb Q input (Q.step input s true) fuel) / 2

/-- A halted query-machine state evaluates immediately to `1` (accepting) or `0` (rejecting). -/
theorem nqmProb_of_halted {σ : Type*} (Q : NondeterministicQueryMachine σ)
    (input : List Bool) {s : σ} (hh : Q.halted s = true) (fuel : ℕ) :
    nqmProb Q input s fuel = if Q.accept s then 1 else 0 := by
  cases fuel <;> simp [nqmProb, hh]

/-- A non-halted query-machine state evaluates to `0` at fuel `0`, ignoring `Q.accept`. -/
theorem nqmProb_zero_of_not_halted {σ : Type*} (Q : NondeterministicQueryMachine σ)
    (input : List Bool) {s : σ} (hh : Q.halted s = false) :
    nqmProb Q input s 0 = 0 := by
  simp [nqmProb, hh]

/-- A non-halted query-machine state averages the acceptance probabilities of its two branches. -/
theorem nqmProb_succ_of_not_halted {σ : Type*} (Q : NondeterministicQueryMachine σ)
    (input : List Bool) {s : σ} (hh : Q.halted s = false) (fuel : ℕ) :
    nqmProb Q input s (fuel + 1) =
      (nqmProb Q input (Q.step input s false) fuel +
        nqmProb Q input (Q.step input s true) fuel) / 2 := by
  simp [nqmProb, hh]

/-- Acceptance probability of a query machine is always nonnegative. -/
theorem nqmProb_nonneg {σ : Type*} (Q : NondeterministicQueryMachine σ)
    (input : List Bool) (s : σ) (fuel : ℕ) :
    0 ≤ nqmProb Q input s fuel := by
  induction fuel generalizing s with
  | zero =>
    dsimp only [nqmProb]
    split_ifs <;> decide
  | succ fuel ih =>
    dsimp only [nqmProb]
    split_ifs
    · decide
    · decide
    · exact div_nonneg (add_nonneg (ih _) (ih _)) (by decide)

/-- Acceptance probability of a query machine is monotone in the step fuel. -/
theorem nqmProb_mono {σ : Type*} (Q : NondeterministicQueryMachine σ)
    (input : List Bool) (s : σ) {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) :
    nqmProb Q input s fuel₁ ≤ nqmProb Q input s fuel₂ := by
  have hstep : ∀ (f : ℕ) (t : σ), nqmProb Q input t f ≤ nqmProb Q input t (f + 1) := by
    intro f
    induction f with
    | zero =>
      intro t
      cases hh : Q.halted t with
      | true => rw [nqmProb_of_halted Q input hh 0, nqmProb_of_halted Q input hh 1]
      | false =>
        rw [nqmProb_zero_of_not_halted Q input hh]
        exact nqmProb_nonneg Q input t 1
    | succ f ih =>
      intro t
      cases hh : Q.halted t with
      | true => rw [nqmProb_of_halted Q input hh, nqmProb_of_halted Q input hh]
      | false =>
        rw [nqmProb_succ_of_not_halted Q input hh f, nqmProb_succ_of_not_halted Q input hh (f + 1)]
        exact div_le_div_of_nonneg_right
          (add_le_add (ih (Q.step input t false)) (ih (Q.step input t true))) (by decide)
  exact monotone_nat_of_le_succ (f := fun fuel => nqmProb Q input s fuel) (fun f => hstep f s) h

/-- **Averaging over the first `m` coins**: the acceptance probability within `m + fuel` steps is
the average, over the coin strings of length `m`, of that of the replayed state within `fuel`
steps. -/
theorem nqmProb_add {σ : Type*} (Q : NondeterministicQueryMachine σ) (input : List Bool)
    (m fuel : ℕ) (s : σ) :
    nqmProb Q input s (m + fuel) =
      (∑ w : Fin m → Bool, nqmProb Q input (Q.replay input (List.ofFn w) s) fuel) / 2 ^ m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, List.ofFn_cons, replay_cons]
    rw [pow_succ, ← div_div, add_div, ← ih, ← ih, Nat.add_right_comm]
    cases hh : Q.halted s with
    | true =>
      have hstep (b : Bool) : Q.step input s b = s := by
        simp [NondeterministicQueryMachine.step, hh]
      rw [hstep, hstep, nqmProb_of_halted Q input hh, nqmProb_of_halted Q input hh]
      ring
    | false => rw [nqmProb_succ_of_not_halted Q input hh, add_comm]

/-! ### Coin-string acceptance counts from arbitrary configurations -/

section CoinCounts

variable {k : ℕ} {State : Type} {input : List Bool}

/-- Every coin string of length `m` halts `P` from configuration `c`. -/
private def RunsInTimeFrom (P : MultiTapePTM k Bool State)
    (c : Cfg k Bool State input) (m : ℕ) : Prop :=
  ∀ w : List Bool, w.length = m → (P.stepCoins w c).Halted

private theorem runsInTimeFrom_step (P : MultiTapePTM k Bool State)
    {c : Cfg k Bool State input} {m : ℕ}
    (hr : RunsInTimeFrom P c (m + 1)) (b : Bool) :
    RunsInTimeFrom P ((P.withCoin b).toTM.step c) m := fun w hw => by
  simpa only [MultiTapePTM.stepCoins_cons] using hr (b :: w) (by simp [hw])

private theorem acceptCoinsFrom_det_step (P : MultiTapePTM k Bool State)
    {c c' : Cfg k Bool State input} {m : ℕ}
    (hstep : ∀ b, (P.withCoin b).toTM.step c = c') :
    (acceptCoinsFrom P c (m + 1) : ℚ) / 2 ^ (m + 1) = (acceptCoinsFrom P c' m : ℚ) / 2 ^ m := by
  rw [acceptCoinsFrom_succ, hstep false, hstep true, Nat.cast_add, ← two_mul, pow_succ',
    mul_div_mul_left _ _ two_ne_zero]

private theorem acceptCoinsFrom_det_path {S NS : Type}
    (P : MultiTapePTM k Bool NS) (D : MultiTapeTM k Bool S)
    (φ : Option S → Option NS) (hφ_some : ∀ s : S, φ (some s) ≠ none)
    (hstep : ∀ (c : Cfg k Bool S input), ¬c.Halted → ∀ b,
      (P.withCoin b).toTM.step (c.mapState φ) = (D.step c).mapState φ)
    (q : RelSeries (D.runningStepRel input)) {m : ℕ}
    (hr : RunsInTimeFrom P (q.head.mapState φ) m) :
    q.length ≤ m ∧ RunsInTimeFrom P (q.last.mapState φ) (m - q.length) ∧
      (acceptCoinsFrom P (q.head.mapState φ) m : ℚ) / 2 ^ m =
        (acceptCoinsFrom P (q.last.mapState φ) (m - q.length) : ℚ) / 2 ^ (m - q.length) := by
  induction hlen : q.length generalizing q m with
  | zero =>
    have hql : q.last = q.head := congrArg q (Fin.ext (by simp [hlen]))
    exact ⟨Nat.zero_le m, by simpa [hql] using hr, by simp [hql]⟩
  | succ L ih =>
    have hs0 := q.step ⟨0, by omega⟩
    have hlive : ¬q.head.Halted := hs0.1
    have hlive_map : ¬(q.head.mapState φ).Halted := by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hlive
      change φ q.head.state ≠ none
      rw [hs]
      exact hφ_some s
    cases m with
    | zero => exact absurd (hr [] rfl) hlive_map
    | succ m' =>
      have hq1 : q ⟨1, by omega⟩ = D.step q.head := (MultiTapeTM.step_iff.mp hs0.2).symm
      have hdet (b : Bool) : (P.withCoin b).toTM.step (q.head.mapState φ) =
          (q ⟨1, by omega⟩).mapState φ := by rw [hstep q.head hlive b, ← hq1]
      have hr1 : RunsInTimeFrom P ((q ⟨1, by omega⟩).mapState φ) m' := by
        simpa only [hdet false] using runsInTimeFrom_step P hr false
      let q' := q.drop ⟨1, by omega⟩
      have hq'len : q'.length = L := by simp [q', hlen]
      obtain ⟨hle', hr', hrat'⟩ := ih q' hr1 hq'len
      have hq'last : q'.last = q.last := by simp [q']
      rw [hq'last] at hr' hrat'
      refine ⟨Nat.succ_le_succ hle', by simpa only [Nat.succ_sub_succ] using hr', ?_⟩
      simpa only [Nat.succ_sub_succ] using (acceptCoinsFrom_det_step P (m := m') hdet).trans hrat'

/-- Lift a halting deterministic subroutine path into a coin-ratio-preserving segment of `P`. -/
private theorem acceptCoinsFrom_det_run {S NS : Type}
    (P : MultiTapePTM k Bool NS) (D : MultiTapeTM k Bool S)
    (φ : Option S → Option NS) (hφ_some : ∀ s : S, φ (some s) ≠ none)
    (hstep : ∀ (c : Cfg k Bool S input), ¬c.Halted → ∀ b,
      (P.withCoin b).toTM.step (c.mapState φ) = (D.step c).mapState φ)
    {c₀ : Cfg k Bool NS input} (c₁ : Cfg k Bool NS input) {q₀ : D.RunPath input}
    (hlast_halt : q₀.last.Halted) (hhead : c₀ = q₀.head.mapState φ)
    (hlast : q₀.last.mapState φ = c₁) {m : ℕ} (hr : RunsInTimeFrom P c₀ m) :
    ∃ d ≤ m, RunsInTimeFrom P c₁ (m - d) ∧
      (acceptCoinsFrom P c₀ m : ℚ) / 2 ^ m = (acceptCoinsFrom P c₁ (m - d) : ℚ) / 2 ^ (m - d) := by
  obtain ⟨q, hqhead, hqlast, _, _⟩ := q₀.exists_running hlast_halt
  have hm0 : c₀ = q.head.mapState φ := hhead.trans (congrArg (·.mapState φ) hqhead.symm)
  obtain ⟨hle, hr', hrat⟩ := acceptCoinsFrom_det_path P D φ hφ_some hstep q (hm0 ▸ hr)
  exact ⟨q.length, hle, by rwa [hqlast, hlast] at hr', by rwa [← hm0, hqlast, hlast] at hrat⟩

end CoinCounts

/-! ### Exact probability invariance for `Native.table` -/

section NativeTableProb

variable {α σ : Type} {Q : NondeterministicQueryMachine σ}
  {enc : α ↪ List Bool} {start : α → σ} {S : α → ℕ}

/-- Deterministic `.check` dispatch step preserves acceptance probability. -/
private theorem table_check_step_ratio (R : Routines Q start enc S)
    (a : α) (s : σ) (flag : Bool) (out : List Bool) {m : ℕ}
    (hr : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
      (wordsCfg (enc a) (some .check) (R.boundary s flag) out) m) :
    1 ≤ m ∧
      RunsInTimeFrom (Native.table R.I R.P R.F R.C) (wordsCfg (enc a)
        (some (if flag then .choose else .finish R.F.q₀)) (R.boundary s flag) out) (m - 1) ∧
      (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
          (wordsCfg (enc a) (some .check) (R.boundary s flag) out) m : ℚ) / 2 ^ m =
        (acceptCoinsFrom (Native.table R.I R.P R.F R.C) (wordsCfg (enc a)
          (some (if flag then .choose else .finish R.F.q₀)) (R.boundary s flag) out)
          (m - 1) : ℚ) / 2 ^ (m - 1) := by
  let P := Native.table R.I R.P R.F R.C
  cases m with
  | zero => exact absurd (hr [] rfl) (by simp [MultiTapePTM.stepCoins, Cfg.Halted, wordsCfg])
  | succ m' =>
    have hdet (b : Bool) : (P.withCoin b).toTM.step
        (wordsCfg (enc a) (some .check) (R.boundary s flag) out) =
        wordsCfg (enc a) (some (if flag then .choose else .finish R.F.q₀))
          (R.boundary s flag) out := by
      rw [Native.step_check R.I R.P R.F R.C b _ rfl]
      simp only [Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero, R.boundary_flag]
      cases flag <;> simp [flagWord, Cfg.withState]
    exact ⟨Nat.succ_pos _,
      by simpa only [hdet false, Nat.add_sub_cancel] using runsInTimeFrom_step P hr false,
      by simpa only [Nat.add_sub_cancel] using acceptCoinsFrom_det_step P (m := m') hdet⟩

/-- Deterministic `.finish` phase of `Native.table` evaluates to `1` or `0` by `Q.accept`. -/
private theorem table_finish_ratio (R : Routines Q start enc S)
    (a : α) (s : σ) (hs : (Q.withInit (start a)).Reachable (enc a) s) (flag : Bool) (m : ℕ)
    (hr : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
      (wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s flag) []) m) :
    (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s flag) []) m : ℚ) / 2 ^ m =
      if Q.accept s then 1 else 0 := by
  let P := Native.table R.I R.P R.F R.C
  obtain ⟨_, ht⟩ := R.final_spec a s hs flag
  obtain ⟨ws', e, he, q₀, hqhead, hqlast, _, _⟩ := ht _ _ [] ⟨rfl, rfl⟩
  obtain ⟨d, _, _, hrat⟩ := acceptCoinsFrom_det_run P R.F Native.finishState
    (fun _ => by simp [Native.finishState])
    (fun c hc b => Native.step_finish R.I R.P R.F R.C b c hc)
    (wordsCfg (enc a) (none : Option (Native.State R.SI R.SP R.SF)) ws' [Q.accept s])
    (q₀ := q₀) (hqlast ▸ rfl)
    (by
      rw [hqhead, mapState_wordsCfg]
      rfl)
    (by simp [hqlast, Native.finishState, he]) hr
  rw [hrat, acceptCoinsFrom_of_halted P rfl]
  cases hacc : Q.accept s <;> simp

/-- Boundary-to-boundary acceptance-probability invariance for `Native.table`. -/
private theorem table_boundary_ratio (R : Routines Q start enc S) (a : α) :
    ∀ (r : ℕ) (s : σ) (_ : (Q.withInit (start a)).Reachable (enc a) s)
      (_ : ∀ choices : List Bool, choices.length = r →
        Q.halted (Q.replay (enc a) choices s) = true)
      (m : ℕ)
      (_ : RunsInTimeFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (if !Q.halted s then .choose else .finish R.F.q₀))
          (R.boundary s (!Q.halted s)) []) m),
      (acceptCoinsFrom (Native.table R.I R.P R.F R.C)
        (wordsCfg (enc a) (some (if !Q.halted s then .choose else .finish R.F.q₀))
          (R.boundary s (!Q.halted s)) []) m : ℚ) / 2 ^ m =
        nqmProb Q (enc a) s r := by
  let P := Native.table R.I R.P R.F R.C
  intro r
  induction r with
  | zero =>
    intro s hs hr_halt m hm
    have hh : Q.halted s = true := hr_halt [] rfl
    simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    rw [table_finish_ratio R a s hs false m hm, nqmProb_of_halted Q (enc a) hh 0]
  | succ r ih =>
    intro s hs hr_halt m hm
    cases hh : Q.halted s with
    | true =>
      simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      rw [table_finish_ratio R a s hs false m hm, nqmProb_of_halted Q (enc a) hh (r + 1)]
    | false =>
      simp only [hh, Bool.not_false, ↓reduceIte] at hm ⊢
      cases m with
      | zero => exact absurd (hm [] rfl) (by simp [MultiTapePTM.stepCoins, Cfg.Halted, wordsCfg])
      | succ m' =>
        -- Split on the fair coin chosen at `.choose`, then run `.pass b` and `.check`.
        rw [acceptCoinsFrom_succ, Nat.cast_add, pow_succ', mul_comm 2, ← div_div, add_div]
        have hbranch (b : Bool) :
            (acceptCoinsFrom P ((P.withCoin b).toTM.step
              (wordsCfg (enc a) (some .choose) (R.boundary s true) [])) m' : ℚ) / 2 ^ m' =
              nqmProb Q (enc a) (Q.step (enc a) s b) r := by
          have hchoose : (P.withCoin b).toTM.step
              (wordsCfg (enc a) (some .choose) (R.boundary s true) []) =
              wordsCfg (enc a) (some (.pass b (R.P b).q₀)) (R.boundary s true) [] := by
            rw [Native.step_choose R.I R.P R.F R.C b _ rfl, withState_wordsCfg]
          rw [hchoose]
          have hrm' := hchoose ▸ runsInTimeFrom_step P hm b
          obtain ⟨_, ht⟩ := R.pass_spec a s hs b true
          obtain ⟨ws', e, ⟨hws, he⟩, q₀, hqhead, hqlast, _, _⟩ := ht _ _ [] ⟨rfl, rfl⟩
          obtain ⟨d, _, hr_chk, hrat_p⟩ := acceptCoinsFrom_det_run P (R.P b) (Native.passState b)
            (fun _ => by simp [Native.passState])
            (fun c hc coin => Native.step_pass R.I R.P R.F R.C coin b c hc)
            (wordsCfg (enc a) (some (.check : Native.State R.SI R.SP R.SF))
              (R.boundary (Q.step (enc a) s b) (!Q.halted (Q.step (enc a) s b))) [])
            (q₀ := q₀) (hqlast ▸ rfl)
            (by
              rw [hqhead, mapState_wordsCfg]
              rfl)
            (by simp [hqlast, Native.passState, hws, he]) hrm'
          obtain ⟨_, hr_next, hrat_chk⟩ := table_check_step_ratio R a (Q.step (enc a) s b)
            (!Q.halted (Q.step (enc a) s b)) [] hr_chk
          rw [hrat_p, hrat_chk]
          exact ih (Q.step (enc a) s b) (Reachable.step _ (enc a) hs b)
            (fun choices hlen => by
              simpa only [NondeterministicQueryMachine.replay_cons] using
                hr_halt (b :: choices) (by simp [hlen]))
            (m' - d - 1) hr_next
        rw [hbranch false, hbranch true, nqmProb_succ_of_not_halted Q (enc a) hh r]

/-- For a compiled `NondeterministicQueryMachine` whose branches all halt within `T` steps,
the acceptance probability of the native fair-coin machine `Native.table R.I R.P R.F R.C` equals
`nqmProb Q (enc a) (start a) T` exactly. -/
theorem table_acceptCoins_ratio (R : Routines Q start enc S) (a : α) {fuel T : ℕ}
    (hclock : R.machine.RunsInTime (enc a) fuel)
    (hhalt : (Q.withInit (start a)).HaltsWithin (enc a) T) :
    ((Native.table R.I R.P R.F R.C).acceptCoins (enc a) fuel : ℚ) / 2 ^ fuel =
      nqmProb Q (enc a) (start a) T := by
  let P := Native.table R.I R.P R.F R.C
  have hr_init : RunsInTimeFrom P (P.toNTM.initCfg (enc a)) fuel :=
    fun w hw => MultiTapePTM.halted_stepCoins P hclock (le_of_eq hw.symm)
  obtain ⟨_, hI⟩ := R.initial_spec a
  obtain ⟨wsI, eI, ⟨hwsI, heI⟩, q₀, hqhead, hqlast, _, _⟩ := hI _ _ [] ⟨rfl, rfl⟩
  have hhead : P.toNTM.initCfg (enc a) = q₀.head.mapState Native.initState := by
    rw [hqhead, mapState_wordsCfg]
    apply Cfg.ext <;> try rfl
    funext i z
    simp [P, Native.table, wordsCfg, Cfg.init]
  obtain ⟨d, _, hr_chk, hrat_I⟩ := acceptCoinsFrom_det_run P R.I Native.initState
    (fun _ => by simp [Native.initState])
    (fun c hc b => Native.step_init R.I R.P R.F R.C b c hc)
    (wordsCfg (enc a) (some (.check : Native.State R.SI R.SP R.SF))
      (R.boundary (start a) (!Q.halted (start a))) [])
    (q₀ := q₀) (hqlast ▸ rfl) hhead (by simp [hqlast, Native.initState, hwsI, heI]) hr_init
  obtain ⟨_, hr_b0, hrat_chk⟩ := table_check_step_ratio R a (start a)
    (!Q.halted (start a)) [] hr_chk
  change (acceptCoinsFrom P (P.toNTM.initCfg (enc a)) fuel : ℚ) / 2 ^ fuel = _
  rw [hrat_I, hrat_chk]
  exact table_boundary_ratio R a T (start a) ((Q.withInit (start a)).reachable_init _) hhalt
    (fuel - d - 1) hr_b0

/-- **Compiling a halting query machine to a logspace fair-coin machine**: if the callbacks of `Q`
use linear space in the encoded state, the start state is computable in logarithmic space, reachable
states have logarithmic encoded length and every branch halts within `T a` steps, then one
finite-state fair-coin machine runs in logarithmic space, halts on every branch, and accepts `enc a`
with probability exactly `nqmProb Q (enc a) (start a) (T a)`. -/
theorem exists_acceptCoins_div_eq_nqmProb {encS : σ ↪ List Bool}
    (hquery : ComputableInSpaceWithOutput Q.query encS encNat fun s => (encS s).length)
    (hnext : ComputableInSpaceWithOutput Q.next (encProd encS encReadChoice) encS
      fun p => (encProd encS encReadChoice p).length)
    (hhalted : ComputableInSpaceWithOutput Q.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput Q.accept encS encBool fun s => (encS s).length)
    (hstart : ComputableInSpaceWithOutput start enc encS fun a => Nat.log2 (enc a).length + 1)
    (hsize : ∃ c, ∀ a choices,
      (encS (Q.replay (enc a) choices (start a))).length ≤ c * (Nat.log2 (enc a).length + 1))
    {T : α → ℕ} (hhalt : ∀ a, Q.HaltsFrom (enc a) (start a) (T a)) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (P : MultiTapePTM k Bool State) (c : ℕ),
      ∀ a, P.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
        ∃ t, P.toNTM.RunsInTime (enc a) t ∧
          (P.acceptCoins (enc a) t : ℚ) / 2 ^ t = nqmProb Q (enc a) (start a) (T a) := by
  obtain ⟨R⟩ := Q.exists_routines hquery hnext hhalted haccept start
    (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl) hstart hsize
  obtain ⟨L, d, hLd⟩ := R.exists_logSpace_polyClock hhalt
  let : Finite R.SI := R.finiteI
  let : ∀ b, Finite (R.SP b) := R.finiteP
  let : Finite R.SF := R.finiteF
  exact ⟨R.k, Native.State R.SI R.SP R.SF, inferInstance, Native.table R.I R.P R.F R.C, L,
    fun a => ⟨(hLd a).1, _, (hLd a).2, table_acceptCoins_ratio R a (hLd a).2 (hhalt a)⟩⟩

end NativeTableProb

end Cslib.Complexity
