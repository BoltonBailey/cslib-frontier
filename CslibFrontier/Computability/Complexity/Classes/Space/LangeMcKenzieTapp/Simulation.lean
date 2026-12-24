/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.EulerTour
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Reversibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Simulation in `FencedCfg` and Iterative-Deepening Halting Theorem

Connects the reversible Euler-tour rounds of `lmtTM M emptyAns` to the simulated deterministic
decider `M` and proves the main space-optimal simulation specification `lmtTM_spec`
[LangeMcKenzieTapp2000]:

1. **Discrete IVT head bound (`head_bounds_of_runsInSpace`)**: if `M` uses at most `s` work-tape
   cells, every work-tape head remains in `[-s, s]` at every step.
2. **Faithful fenced trajectory (`lmtBase_sim_M`)**: `paddedBoundaryTM M` lifts into `fcIterParent`
   inside fence `s` and reaches a `.halt b bd` configuration.
3. **Fence truncation (`fc_trunc_or_match`)**: restricting the halting trajectory to any smaller
   fence `S ≤ s` either hits a non-halting fence-boundary root or tracks the trajectory faithfully.
4. **Iterative deepening (`lmtTM_deepen_to_fence`, `lmtTM_spec`)**: `lmtTM M emptyAns` sweeps
   fences `S = 0, 1, …, S₀ ≤ s`, finds the halting root at the smallest sufficient fence `S₀`,
   halts with `[b]`, and visits at most `2 * (k + 1) * (2 * s + 5)` total work-tape cells.

## Main results

* `Cslib.Complexity.LangeMcKenzieTapp.lmtTM_spec`: exact time/space simulation specification of
  `lmtTM M emptyAns`.
* `Cslib.Complexity.LangeMcKenzieTapp.lmtTM_spec_reaches_haltFinal`: non-halting trajectory witness
  from `initCfg` to `.haltFinal b` staying within `InRange (s + 2)` and never re-entering `.boot`.

## Implementation notes

* `lmtInpOk_of_paddedBdInv` reads the boundary zone directly through `BoundaryZoneMatches`'s
  named fields (`zero_iff`, `one_iff`, `two_iff`).
* Only `lmtTM_spec` and `lmtTM_spec_reaches_haltFinal` are exported; all tracking, truncation, and
  iterative-deepening steps remain `private`.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Head-position bounds and fenced trajectory tracking -/

section FencedSimulation

variable {K k : ℕ} {State : Type} {input : List Bool}

/-- Discrete intermediate value theorem on a `MultiTapeTM` run: if tape `i` visits at most `s`
distinct cells during steps `0 .. t`, every head position at steps `0 .. t` lies in `[-s, s]`. -/
private theorem head_bounds_of_runsInSpace {State' : Type*} (M : MultiTapeTM K Bool State')
    {t s : ℕ} (hsp : M.RunsInSpace input s) (i : Fin K) :
    ∀ j ≤ t, -(s : ℤ) ≤ (M.runFrom (M.initCfg input) j).workTapePos i ∧
      (M.runFrom (M.initCfg input) j).workTapePos i ≤ (s : ℤ) := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic M input t
  let V := MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i
  have hV_le : V.card ≤ s :=
    (Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hsp p)
  have hmem_at : ∀ j ≤ t, (M.runFrom (M.initCfg input) j).workTapePos i ∈ V := fun j hj =>
    (MultiTapeNTM.RunPath.mem_visitedByTapeHead p.toRunPath).mpr
      ⟨p.toRunPath ⟨j, Nat.lt_succ_of_le hj⟩, ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩, rfl⟩
  have hstep_diff (j : ℕ) :
      |(M.runFrom (M.initCfg input) (j + 1)).workTapePos i -
        (M.runFrom (M.initCfg input) j).workTapePos i| ≤ 1 := by
    rw [runFrom_succ]
    set cj := M.runFrom (M.initCfg input) j
    cases hst : cj.state with
    | none => simp [step_of_halt hst]
    | some q =>
      rw [step_of_state hst, Action.apply_workTapePos, add_sub_cancel_left]
      cases ((M.tr q cj.inputSymbol cj.workTapeSymbols).workTapes i).2 <;> decide
  have hivt : ∀ j ≤ t,
      Finset.Icc (min 0 ((M.runFrom (M.initCfg input) j).workTapePos i))
        (max 0 ((M.runFrom (M.initCfg input) j).workTapePos i)) ⊆ V := by
    intro j
    induction j with
    | zero =>
      intro _ z hz
      simp only [Finset.mem_Icc, runFrom, Function.iterate_zero_apply, MultiTapeNTM.initCfg,
        Cfg.init, min_self, max_self] at hz
      exact (by omega : z = 0) ▸ hmem_at 0 (Nat.zero_le t)
    | succ j ih =>
      intro hj z hz
      rw [Finset.mem_Icc] at hz
      have hdiff := abs_le.mp (hstep_diff j)
      by_cases hcur : z = (M.runFrom (M.initCfg input) (j + 1)).workTapePos i
      · exact hcur ▸ hmem_at (j + 1) hj
      · exact ih (by omega) (Finset.mem_Icc.mpr (by omega))
  intro j hj
  have hcard := (Finset.card_le_card (hivt j hj)).trans hV_le
  rw [Int.card_Icc] at hcard
  omega

/-- `PaddedBdInv` at any non-halting state implies local input consistency `lmtInpOk = true`. -/
private theorem lmtInpOk_of_paddedBdInv (hne : 1 ≤ input.length) {q : PaddedBdState State}
    {pos : Fin (input.length + 2)} (hinv : PaddedBdInv q pos) (hnot_halt : ∀ a b', q ≠ .halt a b') :
    lmtInpOk q (inputAt input pos.val) = true := by
  cases q with
  | halt a b' => exact absurd rfl (hnot_halt a b')
  | checkBd _ _ _ => rfl
  | init =>
    dsimp only [PaddedBdInv] at hinv
    simp [lmtInpOk, hinv, inputAt_succ, List.getElem?_eq_getElem (by omega : 0 < input.length)]
  | run _ bd' _ =>
    dsimp only [PaddedBdInv] at hinv
    dsimp only [lmtInpOk]
    have hlt := pos.isLt
    rcases (by omega : bd' = 0 ∨ bd' = 1 ∨ bd' = 2) with rfl | rfl | rfl
    · simp [hinv.zero_iff.mp rfl]
    · have hmid := hinv.one_iff.mp rfl
      rw [ite_eq_left rfl, ← Option.ne_none_iff_isSome]
      intro hs
      have := (inputAt_eq_none_iff input pos.val).mp hs
      omega
    · have h2 := hinv.two_iff.mp rfl
      simp only [ite_eq_right (by decide : (2 : Fin 3) ≠ 1), Option.isNone_iff_eq_none,
        inputAt_eq_none_iff]
      omega

/-- Single-step lifting of a `paddedBoundaryTM` configuration `cp` (matching `u` inside fence `s`)
to `fcParent? M u = some u'` matching `(paddedBoundaryTM M).step cp`. -/
private theorem lmtBase_track_step (M : MultiTapeTM (k + 1) Bool State) {s : ℕ}
    (hne : 1 ≤ input.length) {cp : Cfg (k + 1) Bool (PaddedBdState State) input}
    {u : FencedCfg (k + 1) State input s}
    (hst : cp.state = some u.q) (hip : u.inPos = cp.inputPos)
    (htp : fcTape u = cp.workTapes) (hhd : fcHeads u = cp.workTapePos)
    (hinv : PaddedBdInv u.q u.inPos) (hnot_halt : ∀ a b', u.q ≠ .halt a b')
    (hwp_next : ∀ i : Fin (k + 1),
      -(s : ℤ) ≤ ((paddedBoundaryTM M).step cp).workTapePos i ∧
      ((paddedBoundaryTM M).step cp).workTapePos i ≤ (s : ℤ)) :
    ∃ u' : FencedCfg (k + 1) State input s,
      fcParent? M u = some u' ∧
      ((paddedBoundaryTM M).step cp).state = some u'.q ∧
      u'.inPos = ((paddedBoundaryTM M).step cp).inputPos ∧
      fcTape u' = ((paddedBoundaryTM M).step cp).workTapes ∧
      fcHeads u' = ((paddedBoundaryTM M).step cp).workTapePos := by
  let P := paddedBoundaryTM M
  have hok : lmtInpOk u.q u.inputSym = true := lmtInpOk_of_paddedBdInv hne hinv hnot_halt
  have hsym : cp.inputSymbol = u.inputSym := by
    rw [Cfg.inputSymbol_eq_inputAt, ← hip]
  have hw : cp.workTapeSymbols = u.workSyms := funext fun i => by
    dsimp only [FencedCfg.workSyms]
    rw [← fcTape_at_head, htp, hhd]
    rfl
  have hcp_step : P.step cp = (u.action M).apply cp := by
    rw [step_of_state hst, paddedBoundaryTM_tr, hsym, hw]
  set act := u.action M
  have hwp_eq (i : Fin (k + 1)) :
      fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) = (P.step cp).workTapePos i := by
    rw [hcp_step, Action.apply_workTapePos]
    exact congrArg (· + _) (congrFun hhd i)
  have hin (i : Fin (k + 1)) :
      -(s : ℤ) ≤ fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) ∧
      fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ) ≤ (s : ℤ) :=
    hwp_eq i ▸ hwp_next i
  let u' : FencedCfg (k + 1) State input s :=
    { q := paddedBoundaryNext M u.q u.inputSym u.workSyms
      inPos := moveInputPos u.inPos act.inputTape
      tape := fun i x => if x = u.head i then (act.workTapes i).1.getD (u.workSyms i)
        else u.tape i x
      head := fun i => fcOfInt s (fcToInt s (u.head i) + ((act.workTapes i).2 : ℤ))
        (hin i).1 (hin i).2 }
  have hu'_par : fcParent? M u = some u' := (fcParent?_eq_some_iff M).mpr ⟨hok, hin, rfl⟩
  refine ⟨u', hu'_par,
    by rw [hcp_step, Action.apply_state, paddedBoundaryTr_state_eq_some],
    by rw [hcp_step, Action.apply_inputPos, ← hip], ?_,
    funext fun i => by simp [fcHeads, u', fcToInt_ofInt, hwp_eq]⟩
  rw [fcTape_of_fcParent? M hu'_par, hcp_step]
  funext i z
  rw [Action.apply_workTapes_eq_ite]
  by_cases hz : z = cp.workTapePos i
  · subst hz
    simp [fcMidTape, htp, hhd, act]
  · simp [fcMidTape, htp, hhd, hz]

private theorem lmtBase_sim_M (M : MultiTapeTM (k + 1) Bool State) {b : Bool} {t s : ℕ}
    (hne : 1 ≤ input.length) (hM : M.ComputesInTimeAndSpace input [b] t s) :
    ∃ (D : ℕ) (uH : FencedCfg (k + 1) State input s) (bd : Fin 3),
      fcIterParent M D (fcInit hne s) = some uH ∧ uH.q = .halt b bd := by
  classical
  let P := paddedBoundaryTM M
  obtain ⟨hlive, hvis, hhalt⟩ := paddedBoundaryTM_sim_M M hne hM
  obtain ⟨_, _, hM_sp⟩ := hM
  have hwp_bd (T : ℕ) (i : Fin (k + 1)) :
      -(s : ℤ) ≤ (P.runFrom (P.initCfg input) T).workTapePos i ∧
      (P.runFrom (P.initCfg input) T).workTapePos i ≤ (s : ℤ) := by
    obtain ⟨j, hj, hpos⟩ := hvis T i
    rw [hpos]
    exact head_bounds_of_runsInSpace M hM_sp i j hj
  have hex : ∃ d, ∃ ans bd, (P.runFrom (P.initCfg input) d).state = some (.halt ans bd) := by
    obtain ⟨bd, hbd⟩ := hhalt (2 * t + 2) le_rfl
    exact ⟨2 * t + 2, b, bd, hbd⟩
  let D := Nat.find hex
  obtain ⟨ans, bd, hstD⟩ := Nat.find_spec hex
  have hD_le : D ≤ 2 * t + 2 := by
    obtain ⟨bd', hbd'⟩ := hhalt (2 * t + 2) le_rfl
    exact Nat.find_min' hex ⟨b, bd', hbd'⟩
  have hans : ans = b := by
    have hstay := paddedBoundaryTM_halt_stay M hstD (2 * t + 2 - D)
    rw [← runFrom_add, Nat.add_sub_of_le hD_le] at hstay
    obtain ⟨bd', hbd'⟩ := hhalt (2 * t + 2) le_rfl
    have heq := (hstD.symm.trans hstay.symm).trans hbd'
    cases heq
    rfl
  subst hans
  have htrack : ∀ d ≤ D, ∃ u : FencedCfg (k + 1) State input s,
      fcIterParent M d (fcInit hne s) = some u ∧
      (P.runFrom (P.initCfg input) d).state = some u.q ∧
      u.inPos = (P.runFrom (P.initCfg input) d).inputPos ∧
      fcTape u = (P.runFrom (P.initCfg input) d).workTapes ∧
      fcHeads u = (P.runFrom (P.initCfg input) d).workTapePos := fun d => by
    induction d with
    | zero =>
      exact fun _ => ⟨fcInit hne s, rfl, rfl, rfl, fcTape_fcInit hne s, fcHeads_fcInit hne s⟩
    | succ d ih =>
      intro hd
      obtain ⟨u, hiter, hst, hip, htp, hhd⟩ := ih (by omega)
      obtain ⟨q_d, hq_d, hinv_d⟩ := hlive d
      obtain rfl : q_d = u.q := Option.some.inj (hq_d.symm.trans hst)
      obtain ⟨u', hpar, hst', hip', htp', hhd'⟩ := lmtBase_track_step M hne hst hip htp hhd
        (by rwa [hip])
        (fun a b' heq => Nat.find_min hex (by omega : d < D) ⟨a, b', by rw [hst, heq]⟩)
        (fun i => P.runFrom_succ _ d ▸ hwp_bd (d + 1) i)
      refine ⟨u', ?_, P.runFrom_succ _ d ▸ hst', P.runFrom_succ _ d ▸ hip',
        P.runFrom_succ _ d ▸ htp', P.runFrom_succ _ d ▸ hhd'⟩
      rw [fcIterParent, hiter]
      exact hpar
  obtain ⟨uH, hD, hst, _, _, _⟩ := htrack D le_rfl
  exact ⟨D, uH, bd, hD, Option.some.inj (hst.symm.trans hstD)⟩

/-- Single-step restriction from fence `s` down to `S ≤ s`: either `uS'` hits a non-halting
fence-boundary root in `S`, or `fcParent? M uS'` stays inside `S` and matches `u`. -/
private theorem fc_trunc_or_match_step (M : MultiTapeTM (k + 1) Bool State) {s S : ℕ}
    {u' u : FencedCfg (k + 1) State input s} {uS' : FencedCfg (k + 1) State input S}
    (hu : fcParent? M u' = some u) (hq' : uS'.q = u'.q) (hip' : uS'.inPos = u'.inPos)
    (htp' : fcTape uS' = fcTape u') (hhd' : fcHeads uS' = fcHeads u') :
    (fcParent? M uS' = none ∧ ∀ ans bd, uS'.q ≠ .halt ans bd) ∨
    (∃ uS : FencedCfg (k + 1) State input S,
      fcParent? M uS' = some uS ∧ uS.q = u.q ∧ uS.inPos = u.inPos ∧
        fcTape uS = fcTape u ∧ fcHeads uS = fcHeads u) := by
  obtain ⟨hok, _, hu_eq⟩ := (fcParent?_eq_some_iff M).mp hu
  have hokS : lmtInpOk uS'.q uS'.inputSym = true := by
    simpa only [FencedCfg.inputSym, hq', hip'] using hok
  have hw_eq : uS'.workSyms = u'.workSyms := funext fun i => by
    dsimp only [FencedCfg.workSyms]
    rw [← fcTape_at_head, ← fcTape_at_head, htp', hhd']
  have hactS : uS'.action M = u'.action M := by
    dsimp only [FencedCfg.action, FencedCfg.inputSym]
    rw [hq', hip', hw_eq]
  by_cases hinS : ∀ i : Fin (k + 1),
      -(S : ℤ) ≤ fcToInt S (uS'.head i) + (((uS'.action M).workTapes i).2 : ℤ) ∧
      fcToInt S (uS'.head i) + (((uS'.action M).workTapes i).2 : ℤ) ≤ (S : ℤ)
  · right
    let uS : FencedCfg (k + 1) State input S :=
      { q := paddedBoundaryNext M uS'.q uS'.inputSym uS'.workSyms
        inPos := moveInputPos uS'.inPos (uS'.action M).inputTape
        tape := fun i x =>
          if x = uS'.head i then ((uS'.action M).workTapes i).1.getD (uS'.workSyms i)
          else uS'.tape i x
        head := fun i => fcOfInt S (fcToInt S (uS'.head i) + (((uS'.action M).workTapes i).2 : ℤ))
          (hinS i).1 (hinS i).2 }
    have hparS : fcParent? M uS' = some uS := (fcParent?_eq_some_iff M).mpr ⟨hokS, hinS, rfl⟩
    refine ⟨uS, hparS, ?_, ?_, ?_, ?_⟩
    · rw [hu_eq]
      exact congrArg (fun a => a.state.getD .init) hactS
    · rw [hu_eq]
      dsimp only [uS]
      rw [hip', hactS]
    · rw [fcTape_of_fcParent? M hparS, fcTape_of_fcParent? M hu]
      funext i z
      dsimp only [fcMidTape]
      rw [congrFun hhd' i, hactS, congrFun (congrFun htp' i) z]
    · funext i
      rw [hu_eq]
      dsimp only [uS, fcHeads]
      rw [fcToInt_ofInt, fcToInt_ofInt, hactS]
      exact congrArg (· + _) (congrFun hhd' i)
  · left
    refine ⟨?_, fun ans bd heq => ?_⟩
    · unfold fcParent?
      rw [dite_eq_left hokS, dite_eq_right hinS]
    · simp [heq, lmtInpOk] at hokS

/-- Restricting a halting trajectory in fence `s` down to any fence `S` either hits a non-halting
fence-boundary root in `S`, or tracks the entire trajectory faithfully inside `S`. -/
private theorem fc_trunc_or_match (M : MultiTapeTM (k + 1) Bool State) (hne : 1 ≤ input.length)
    {s S : ℕ} :
    ∀ m : ℕ, ∀ u : FencedCfg (k + 1) State input s,
      fcIterParent M m (fcInit hne s) = some u →
      (∃ (d : ℕ) (r : FencedCfg (k + 1) State input S),
        fcIterParent M d (fcInit hne S) = some r ∧ fcParent? M r = none ∧
          ∀ ans bd, r.q ≠ .halt ans bd) ∨
      (∃ uS : FencedCfg (k + 1) State input S,
        fcIterParent M m (fcInit hne S) = some uS ∧ uS.q = u.q ∧ uS.inPos = u.inPos ∧
          fcTape uS = fcTape u ∧ fcHeads uS = fcHeads u) := by
  intro m
  induction m with
  | zero =>
    rintro u ⟨rfl⟩
    exact Or.inr ⟨fcInit hne S, rfl, rfl, rfl,
      (fcTape_fcInit hne S).trans (fcTape_fcInit hne s).symm,
      (fcHeads_fcInit hne S).trans (fcHeads_fcInit hne s).symm⟩
  | succ m ih =>
    intro u hu
    rw [fcIterParent] at hu
    cases hm : fcIterParent M m (fcInit hne s) with
    | none => simp [hm] at hu
    | some u' =>
      rw [hm] at hu
      rcases ih u' hm with hroot | ⟨uS', hS', hq', hip', htp', hhd'⟩
      · exact Or.inl hroot
      · rcases fc_trunc_or_match_step M hu hq' hip' htp' hhd' with
          ⟨hnoneS, hneH⟩ | ⟨uS, hparS, hq, hip, htp, hhd⟩
        · exact Or.inl ⟨m, uS', hS', hnoneS, hneH⟩
        · refine Or.inr ⟨uS, ?_, hq, hip, htp, hhd⟩
          rw [fcIterParent, hS']
          exact hparS

end FencedSimulation

/-! ### Iterative deepening and main simulation theorem -/

section IterativeDeepening

variable {k : ℕ} {State : Type} [Fintype State]

private theorem lmtTM_spec_nil (M : MultiTapeTM (k + 1) Bool State) (b : Bool) (s : ℕ) :
    ∃ T : ℕ, (lmtTM M b).ComputesInTimeAndSpace [] [b] T (2 * (k + 1) * (2 * s + 5)) := by
  let L := lmtTM M b
  obtain ⟨h1, h2⟩ := lmtTM_runFrom_nil M b
  refine ⟨2, computesInTimeAndSpace_iff_exists_runPath.mpr ?_⟩
  let p := MultiTapeNTM.RunPath.ofDeterministic L (L.initCfg []) 2
  refine ⟨p, rfl, congrArg Cfg.state h2, congrArg Cfg.output h2, le_rfl, ?_⟩
  have hmem : ∀ c ∈ p, ∀ j : Fin ((k + 1) + (k + 1)), c.workTapePos j ∈ ({0} : Finset ℤ) := by
    rintro _ ⟨idx, rfl⟩ j
    rw [Finset.mem_singleton]
    change (L.runFrom (L.initCfg []) idx.val).workTapePos j = 0
    rcases idx.val with _ | _ | m
    · rfl
    · exact congrFun (congrArg Cfg.workTapePos h1) j
    · rw [runFrom_eq_of_halt L _ (by omega : 2 ≤ m + 2) (congrArg Cfg.state h2), h2]
  have hsp := MultiTapeNTM.RunPath.space_le_sum_card p hmem
  simp only [Finset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsp
  exact hsp.trans ((two_mul (k + 1)).symm ▸ Nat.le_mul_of_pos_right _ (by omega))

/-- Iterative-deepening loop from fence `0` up to any fence `S ≤ S₀` (where no smaller fence
reaches a halting configuration). -/
private theorem lmtTM_deepen_to_fence (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length) {b : Bool} {D s S₀ : ℕ}
    {uH : FencedCfg (k + 1) State input s} {bdH : Fin 3}
    (hD : fcIterParent M D (fcInit hne s) = some uH) (huH_q : uH.q = .halt b bdH)
    (hS₀_le : S₀ ≤ s)
    (hmin : ∀ S < S₀, ¬ ∃ (d : ℕ) (cH : FencedCfg (k + 1) State input S) (bd : Fin 3),
      fcIterParent M d (fcInit hne S) = some cH ∧ cH.q = .halt b bd) :
    ∀ S ≤ S₀,
      ReachesWithin M emptyAns (s + 2)
        (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) (initInputPos hne)
          (fun _ _ => none) (fun _ => fenceTape 0) (originHeads (k + 1)) [])
        (lmtCfg M (some (.scanEnter (.invRetTrue (Fin.last k) none))) (initInputPos hne)
          (fun _ _ => none) (fun _ => fenceTape S) (originHeads (k + 1)) []) := by
  intro S
  induction S with
  | zero =>
    exact fun _ => ReachesWithin.refl (inRange_lmtCfg fun _ =>
      ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), Int.natCast_nonneg _⟩)
  | succ S ih =>
    intro hle
    have hroot_S : ∃ (dS : ℕ) (rS : FencedCfg (k + 1) State input S),
        fcIterParent M dS (fcInit hne S) = some rS ∧ fcParent? M rS = none ∧
          ∀ ans bd, rS.q ≠ .halt ans bd := by
      rcases fc_trunc_or_match M hne D uH hD with hfound | ⟨uS, hDS, hqS, _, _, _⟩
      · exact hfound
      · exact (hmin S (by omega) ⟨D, uS, bdH, hDS, hqS.trans huH_q⟩).elim
    obtain ⟨dS, rS, hdS, hparS, hneH⟩ := hroot_S
    have htog_none : toggleIfHalt rS.q none = none := by
      cases hq : rS.q with
      | halt ans bd => exact absurd hq (hneH ans bd)
      | init | run _ _ _ | checkBd _ _ _ => rfl
    have henter := (lmt_enterTour_from_inv M emptyAns hne S (fun _ _ => none) none
      (fun _ _ _ _ => rfl)).mono (by omega : S + 1 ≤ s + 2)
    have hround := (lmt_euler_round M emptyAns hne hdS hparS).mono (by omega : S + 1 ≤ s + 2)
    simp only [fcLift, fcTape_fcInit, fcHeads_fcInit, htog_none] at hround
    have hext := (lmt_extFence_run M emptyAns S (initInputPos hne) (fun _ _ => none)).mono
      (by omega : S + 2 ≤ s + 2)
    exact (((ih (by omega)).trans henter).trans hround).trans hext

/-- Two-step exit `atCInit (some b) → tourDone b → haltFinal b` on non-empty input. -/
private theorem lmt_finish_to_haltFinal (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} (hne : 1 ≤ input.length) (S₀ s : ℕ) (b : Bool) :
    ReachesWithin M emptyAns (s + 2)
      (lmtCfg M (some (.atCInit (some b))) (initInputPos hne) (fun _ _ => none)
        (fun _ => fenceTape S₀) (originHeads (k + 1)) [])
      (lmtCfg M (some (.haltFinal b)) (initInputPos hne) (fun _ _ => none)
        (fun _ => fenceTape S₀) (originHeads (k + 1)) []) := by
  let cfg0 (st : Option (LmtState (k + 1) State M)) :=
    lmtCfg M st (initInputPos hne) (fun _ _ => none) (fun _ => fenceTape S₀)
      (originHeads (k + 1)) []
  have hir0 (st) : InRange (s + 2) (cfg0 st) :=
    inRange_lmtCfg fun _ =>
      ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), Int.natCast_nonneg _⟩
  refine (lmt_reaches_noop M emptyAns (q := .atCInit (some b)) (q' := .tourDone b)
    (hir0 _) rfl).trans (lmt_reaches_noop M emptyAns (q := .tourDone b) (q' := .haltFinal b)
    (hir0 _) ?_)
  have hin : (cfg0 (some (.tourDone b))).inputSymbol = some (input[0]'(by omega)) :=
    inputSymbolInner (cfg := cfg0 (some (.tourDone b))) 0 rfl (by omega)
  dsimp only [lmtTr]
  rw [hin]

/-- Non-empty-input reachability from `initCfg` to `.haltFinal b` inside `InRange (s + 2)`. -/
private theorem lmtTM_reaches_haltFinal_of_nonempty (M : MultiTapeTM (k + 1) Bool State)
    (emptyAns : Bool) {input : List Bool} (hne : 1 ≤ input.length) {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s) :
    ∃ S₀ : ℕ, ReachesWithin M emptyAns (s + 2) ((lmtTM M emptyAns).initCfg input)
      (lmtCfg M (some (.haltFinal b)) (initInputPos hne) (fun _ _ => none)
        (fun _ => fenceTape S₀) (originHeads (k + 1)) []) := by
  classical
  obtain ⟨D, uH, bdH, hD, huH_q⟩ := lmtBase_sim_M M hne hM
  have hexS : ∃ S : ℕ, ∃ (d : ℕ) (cH : FencedCfg (k + 1) State input S) (bd : Fin 3),
      fcIterParent M d (fcInit hne S) = some cH ∧ cH.q = .halt b bd :=
    ⟨s, D, uH, bdH, hD, huH_q⟩
  set S₀ := Nat.find hexS with hS₀_def
  have hS₀_le : S₀ ≤ s := Nat.find_min' hexS ⟨D, uH, bdH, hD, huH_q⟩
  obtain ⟨d₀, cH₀, bd₀, hd₀, hcH₀_q⟩ := Nat.find_spec hexS
  have hroot₀ : fcParent? M cH₀ = none := by
    unfold fcParent?
    rw [dite_eq_right (by simp [hcH₀_q, lmtInpOk])]
  have hboot := (lmt_boot_run M emptyAns hne).mono (by omega : 1 ≤ s + 2)
  have hdeep := lmtTM_deepen_to_fence M emptyAns hne hD huH_q hS₀_le
    (fun S hS => Nat.find_min hexS hS) S₀ le_rfl
  have hfinal_enter := (lmt_enterTour_from_inv M emptyAns hne S₀ (fun _ _ => none) none
    (fun _ _ _ _ => rfl)).mono (by omega : S₀ + 1 ≤ s + 2)
  have hfinal_round := (lmt_euler_round M emptyAns hne hd₀ hroot₀).mono
    (by omega : S₀ + 1 ≤ s + 2)
  simp only [← hS₀_def, fcLift, fcTape_fcInit, fcHeads_fcInit, hcH₀_q, toggleIfHalt]
    at hfinal_round
  exact ⟨S₀, (((hboot.trans hdeep).trans hfinal_enter).trans hfinal_round).trans
    (lmt_finish_to_haltFinal M emptyAns hne S₀ s b)⟩

/-- Non-halting trajectory witness of `lmtTM M emptyAns` from `initCfg` to `.haltFinal b`: every
step stays in `InRange (s + 2)`, never halts, never re-enters `.boot` after step `0`, and only
reaches `.haltFinal _` at the terminal step `T`. -/
theorem lmtTM_spec_reaches_haltFinal (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    {input : List Bool} {b : Bool} {t s : ℕ} (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    ∃ T : ℕ,
      ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) T).state =
        some (.haltFinal b) ∧
      (∀ j ≤ T, InRange (s + 2)
        ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j)) ∧
      (∀ j, 0 < j → j ≤ T →
        ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j).state ≠ some .boot) ∧
      (∀ j ≤ T, ¬ ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j).Halted) ∧
      ∀ j < T, ∀ ans,
        ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j).state ≠
          some (.haltFinal ans) := by
  let L := lmtTM M emptyAns
  have hreach : ∃ T : ℕ,
      (L.runFrom (L.initCfg input) T).state = some (.haltFinal b) ∧
      (∀ j ≤ T, InRange (s + 2) (L.runFrom (L.initCfg input) j)) ∧
      ∀ j, 0 < j → j ≤ T → (L.runFrom (L.initCfg input) j).state ≠ some .boot := by
    rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
    · obtain rfl : input = [] := List.eq_nil_of_length_eq_zero hlen0
      obtain rfl : b = emptyAns := (hempty rfl).symm
      obtain ⟨h1, _⟩ := lmtTM_runFrom_nil M b
      refine ⟨1, congrArg Cfg.state h1, fun j hj k' => ?_, fun j hpos hj => ?_⟩
      · rcases j with _ | j
        · simp only [L, runFrom, Function.iterate_zero_apply, MultiTapeNTM.initCfg, Cfg.init]
          exact ⟨by omega, by omega⟩
        · obtain rfl : j = 0 := by omega
          rw [show L.runFrom (L.initCfg []) 1 = _ from h1]
          dsimp only
          exact ⟨by omega, by omega⟩
      · obtain rfl : j = 1 := by omega
        rw [congrArg Cfg.state h1]
        simp
    · obtain ⟨_, T, hT_end, hT_range, hT_nb⟩ :=
        lmtTM_reaches_haltFinal_of_nonempty M emptyAns hne hM
      exact ⟨T, congrArg Cfg.state hT_end, hT_range, hT_nb⟩
  obtain ⟨T, hT_st, hT_range, hT_nb⟩ := hreach
  have hnotHalt : ∀ j ≤ T, ¬ (L.runFrom (L.initCfg input) j).Halted := fun j hj hH => by
    have hEq := runFrom_eq_of_halt L (L.initCfg input) hj hH
    rw [hEq] at hT_st
    exact Option.some_ne_none _ (hT_st.symm.trans hH)
  refine ⟨T, hT_st, hT_range, hT_nb, hnotHalt, fun j hj ans hst => ?_⟩
  have hnext : (L.runFrom (L.initCfg input) (j + 1)).Halted := by
    rw [runFrom_succ, step_of_state hst, lmtTM_tr]
    rfl
  exact hnotHalt (j + 1) hj hnext

/-- **Lange–McKenzie–Tapp (2000) simulation specification**: on any `input` where `M` computes `[b]`
in time `t` and space `s`, `lmtTM M emptyAns` halts with output `[b]` while visiting at most
`2 * (k + 1) * (2 * s + 5)` total work-tape cells. -/
theorem lmtTM_spec (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool}
    {b : Bool} {t s : ℕ} (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    ∃ T : ℕ, (lmtTM M emptyAns).ComputesInTimeAndSpace input [b] T (2 * (k + 1) * (2 * s + 5)) := by
  let L := lmtTM M emptyAns
  rcases Nat.eq_zero_or_pos input.length with hlen0 | hne
  · obtain rfl : input = [] := List.eq_nil_of_length_eq_zero hlen0
    obtain rfl : b = emptyAns := (hempty rfl).symm
    exact lmtTM_spec_nil M b s
  · obtain ⟨S₀, htoHalt⟩ := lmtTM_reaches_haltFinal_of_nonempty M emptyAns hne hM
    let p1 : Fin (input.length + 2) := initInputPos hne
    let h0 : Fin (k + 1) → ℤ := originHeads (k + 1)
    have hir0 (st : Option (LmtState (k + 1) State M)) (out : List Bool) :
        InRange (s + 2) (lmtCfg M st p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 out) :=
      inRange_lmtCfg fun _ =>
        ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), Int.natCast_nonneg _⟩
    have hfin3 : ReachesWithin M emptyAns (s + 2)
        (lmtCfg M (some (.haltFinal b)) p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [])
        (lmtCfg M none p1 (fun _ _ => none) (fun _ => fenceTape S₀) h0 [b]) :=
      ReachesWithin.step (by
        rw [step_of_state (q := .haltFinal b) rfl, lmtTM_tr]
        refine Cfg.ext rfl (by simp [lmtTr, Action.apply_inputPos, lmtCfg])
          (funext fun j => funext fun z => by
            rw [Action.apply_workTapes_eq_ite]
            simp only [lmtTr, Option.getD_none, ite_self]
            rfl)
          (funext fun j => by
            simp only [lmtTr, Action.apply_workTapePos, SignType.coe_zero, add_zero]
            rfl)
          (by simp [lmtTr, Action.apply_output, lmtCfg])) (hir0 _ _) (hir0 _ _)
    obtain ⟨T, hT_end, hT_range, -⟩ := htoHalt.trans hfin3
    refine ⟨T, computesInTimeAndSpace_iff_exists_runPath.mpr ?_⟩
    let p := MultiTapeNTM.RunPath.ofDeterministic L (L.initCfg input) T
    refine ⟨p, rfl, congrArg Cfg.state hT_end, congrArg Cfg.output hT_end, le_rfl, ?_⟩
    have hmem : ∀ c ∈ p, ∀ j : Fin ((k + 1) + (k + 1)),
        c.workTapePos j ∈ Finset.Icc (-((s + 2 : ℕ) : ℤ)) ((s + 2 : ℕ) : ℤ) := by
      rintro _ ⟨idx, rfl⟩ j
      exact Finset.mem_Icc.mpr (hT_range idx.val (Nat.lt_succ_iff.mp idx.isLt) j)
    have hsp := MultiTapeNTM.RunPath.space_le_sum_card p hmem
    simp only [Int.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsp
    have hcard : (((s + 2 : ℕ) : ℤ) + 1 - -((s + 2 : ℕ) : ℤ)).toNat = 2 * s + 5 := by omega
    rw [hcard] at hsp
    exact hsp.trans_eq (congrArg (· * _) (two_mul (k + 1)).symm)

end IterativeDeepening

end Cslib.Complexity.LangeMcKenzieTapp
