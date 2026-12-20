/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine

/-!
# Nondeterministic catalytic step machines (`CNSPACE`)

Provides `Cslib.Complexity.CatalyticNondetStepMachine`, a nondeterministic two-way catalytic step
machine abstraction whose macro-step reads `(state, inSym, catSym)` together with one
nondeterministic guess bit `b : Bool` and returns a `StepAction σ`. Whenever both branches
`fun x => M.step x false` and `fun x => M.step x true` are computable in space linear in the
encoded state, every branch halts within a finite macro-step bound `T` while keeping the state
encoding within `L |enc a|`, keeping the catalytic head within `[-1, c |enc a|]`, and restoring
the catalytic tape identically upon halting, and `a ∈ A` iff some branch halts with output `true`,
the decided language lies in `Cslib.Complexity.CNSPACE enc (fun n => D * (L n + 1)) c`
(`CatalyticNondetStepMachine.mem_CNSPACE`).

## Main definitions

* `Cslib.Complexity.CatalyticNondetStepMachine`: abstract nondeterministic catalytic step machine.
* `Cslib.Complexity.CatalyticNondetStepMachine.initCfg`,
  `Cslib.Complexity.CatalyticNondetStepMachine.macroStepBit`,
  `Cslib.Complexity.CatalyticNondetStepMachine.runBits`: abstract configurations and branch runs.

## Main results

* `Cslib.Complexity.CatalyticNondetStepMachine.mem_CNSPACE`: compiles a linear-space
  `CatalyticNondetStepMachine` directly into native `Cslib.Complexity.CNSPACE`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–3, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM CatalyticStep

/-- Abstract nondeterministic catalytic step machine with clean state `σ`: each macro-step reads
`(state, inSym, catSym)` and one nondeterministic bit `b : Bool`, returning a `StepAction σ`. -/
structure CatalyticNondetStepMachine (σ : Type*) : Type _ where
  /-- Initial clean state. -/
  init : σ
  /-- Macro-step transition parameterized by one nondeterministic bit. -/
  step : StepInput σ → Bool → StepAction σ

/-- Initial abstract configuration of a nondeterministic catalytic step machine on `(w, τ)`. -/
@[expose] def CatalyticNondetStepMachine.initCfg {σ : Type*}
    (M : CatalyticNondetStepMachine σ) (w τ : List Bool) : CatalyticStepCfg σ w where
  state := some M.init
  out := none
  inPos := ⟨1, by omega⟩
  catTape := catalyticTape τ
  catPos := 0

/-- One abstract macro-step of `M` on input `w` taking nondeterministic bit `b`. -/
@[expose] def CatalyticNondetStepMachine.macroStepBit {σ : Type*}
    (M : CatalyticNondetStepMachine σ) (w : List Bool) (b : Bool)
    (c : CatalyticStepCfg σ w) : CatalyticStepCfg σ w :=
  c.stepWith w (fun x => M.step x b)

/-- Execute `M` along a finite sequence of nondeterministic bits `bs`. -/
@[expose] def CatalyticNondetStepMachine.runBits {σ : Type*}
    (M : CatalyticNondetStepMachine σ) (w : List Bool)
    (c : CatalyticStepCfg σ w) : List Bool → CatalyticStepCfg σ w
  | [] => c
  | b :: bs => M.runBits w (M.macroStepBit w b c) bs

@[simp] theorem CatalyticNondetStepMachine.runBits_nil {σ : Type*}
    (M : CatalyticNondetStepMachine σ) (w : List Bool) (c : CatalyticStepCfg σ w) :
    M.runBits w c [] = c := rfl

@[simp] theorem CatalyticNondetStepMachine.runBits_cons {σ : Type*}
    (M : CatalyticNondetStepMachine σ) (w : List Bool) (c : CatalyticStepCfg σ w)
    (b : Bool) (bs : List Bool) :
    M.runBits w c (b :: bs) = M.runBits w (M.macroStepBit w b c) bs := rfl

@[simp] theorem CatalyticNondetStepMachine.runBits_append {σ : Type*}
    (M : CatalyticNondetStepMachine σ) (w : List Bool) (c : CatalyticStepCfg σ w)
    (bs₁ bs₂ : List Bool) :
    M.runBits w c (bs₁ ++ bs₂) = M.runBits w (M.runBits w c bs₁) bs₂ := by
  induction bs₁ generalizing c with
  | nil => rfl
  | cons b bs₁ ih => exact ih (M.macroStepBit w b c)

@[simp] theorem CatalyticNondetStepMachine.macroStepBit_of_none {σ : Type*}
    (M : CatalyticNondetStepMachine σ) (w : List Bool) (b : Bool)
    {c : CatalyticStepCfg σ w} (h : c.state = none) :
    M.macroStepBit w b c = c := by
  simp [macroStepBit, CatalyticStepCfg.stepWith, h]

@[simp] theorem CatalyticNondetStepMachine.runBits_of_none {σ : Type*}
    (M : CatalyticNondetStepMachine σ) (w : List Bool)
    {c : CatalyticStepCfg σ w} (h : c.state = none) (bs : List Bool) :
    M.runBits w c bs = c := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [runBits, macroStepBit_of_none M w b h, ih]

/-! ### Nondeterministic dispatch loop over `(initTM, roundF, roundT)` -/

private def stayAction {k : ℕ} {State : Type*} (qNext : Option State) :
    Action k Bool State where
  inputTape := 0
  workTapes _ := (none, 0)
  output := none
  state := qNext

private theorem stayAction_apply {k : ℕ} {State : Type*} {w : List Bool}
    (qNext : Option State) (cfg : Cfg k Bool State w) :
    (stayAction qNext).apply cfg = cfg.withState qNext := by
  refine Cfg.ext rfl ?_ (funext fun i => rfl) (funext fun i => ?_) ?_
  · simp [Action.apply, stayAction, moveInputPos, Cfg.withState]
  · simp [Action.apply, stayAction, Cfg.withState]
  · simp [Action.apply, stayAction, Cfg.withState]

private def mapStateOpt {S State : Type*} (emb : S → State) (qExit : Option State) :
    Option S → Option State
  | some s => some (emb s)
  | none => qExit

private theorem apply_mapStateOpt {k : ℕ} {S State : Type*} {w : List Bool}
    (emb : S → State) (qExit : Option State) (a : Action k Bool S) (c : Cfg k Bool S w) :
    ({ a with state := mapStateOpt emb qExit a.state } : Action k Bool State).apply
      (c.mapState (mapStateOpt emb qExit)) = (a.apply c).mapState (mapStateOpt emb qExit) :=
  Cfg.ext rfl rfl rfl rfl rfl

private theorem catSafe_mapState {k : ℕ} {S₀ S₁ : Type*} {w : List Bool} {s cb : ℕ}
    {f : Option S₀ → Option S₁} {cfg : Cfg (k + 1) Bool S₀ w} :
    CatSafe s cb (cfg.mapState f) ↔ CatSafe s cb cfg := Iff.rfl

private abbrev NondetLoopState (SInit SF ST : Type*) := SInit ⊕ (Unit ⊕ (SF ⊕ ST))

private def qDisp {SInit SF ST : Type*} : NondetLoopState SInit SF ST := .inr (.inl ())
private def embF {SInit SF ST : Type*} (s : SF) :
    NondetLoopState SInit SF ST := .inr (.inr (.inl s))
private def embT {SInit SF ST : Type*} (s : ST) :
    NondetLoopState SInit SF ST := .inr (.inr (.inr s))

private def nondetMkLoop {σ : Type} (encS : σ ↪ List Bool) {K : ℕ} (inT flagT : Fin K)
    {w : List Bool} (cfg : CatalyticStepCfg σ w) : Cfg (K + 1) Bool Unit w :=
  catCfg w none cfg.inPos
    (stepMachineMkWs inT flagT
      (match cfg.state with
       | some s' => encStepInput encS ⟨s', inputSymAt w cfg.inPos, cfg.catTape cfg.catPos⟩
       | none => headerBits (inputSymAt w cfg.inPos) (cfg.catTape cfg.catPos))
      (if cfg.state.isSome then [true] else []))
    cfg.catTape cfg.catPos cfg.out.toList

private noncomputable def nondetCatLoop {K : ℕ} {SInit SF ST : Type*} (flagT : Fin K)
    (initTM : MultiTapeTM (K + 1) Bool SInit)
    (roundF : MultiTapeTM (K + 1) Bool SF)
    (roundT : MultiTapeTM (K + 1) Bool ST) :
    MultiTapeNTM (K + 1) Bool (NondetLoopState SInit SF ST) where
  q₀ := .inl initTM.q₀
  Tr q inp wk act :=
    match q with
    | .inl s =>
      let a := initTM.tr s inp wk
      act = { a with state := mapStateOpt .inl (some qDisp) a.state }
    | .inr (.inl ()) =>
      if (wk flagT.castSucc).isSome then
        act = stayAction (some (embF roundF.q₀)) ∨ act = stayAction (some (embT roundT.q₀))
      else
        act = stayAction none
    | .inr (.inr (.inl s)) =>
      let a := roundF.tr s inp wk
      act = { a with state := mapStateOpt embF (some qDisp) a.state }
    | .inr (.inr (.inr s)) =>
      let a := roundT.tr s inp wk
      act = { a with state := mapStateOpt embT (some qDisp) a.state }

private theorem nondetCatLoop_not_stuck {K : ℕ} {SInit SF ST : Type*} {flagT : Fin K}
    {initTM : MultiTapeTM (K + 1) Bool SInit}
    {roundF : MultiTapeTM (K + 1) Bool SF}
    {roundT : MultiTapeTM (K + 1) Bool ST} {w : List Bool}
    (cfg : Cfg (K + 1) Bool (NondetLoopState SInit SF ST) w) (h : ¬cfg.Halted) :
    ∃ cfg', (nondetCatLoop flagT initTM roundF roundT).Step cfg cfg' := by
  rcases hq : cfg.state with _ | q
  · exact (h hq).elim
  · simp only [MultiTapeNTM.Step, hq, nondetCatLoop]
    rcases q with s | (⟨⟩ | (s | s))
    · exact ⟨_, _, rfl, rfl⟩
    · by_cases hf : (cfg.workTapeSymbols flagT.castSucc).isSome
      · simp only [hf, ↓reduceIte]
        exact ⟨_, _, .inl rfl, rfl⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩

/-- A deterministic sub-machine embedded into `ntm` forces every `RunPath` starting at its initial
state to follow `tm.runFrom` verbatim up to its first halting step `u ≤ t0`, exiting at `qExit`. -/
private theorem runPath_det_phase {K : ℕ} {S State : Type*}
    {ntm : MultiTapeNTM (K + 1) Bool State} {tm : MultiTapeTM (K + 1) Bool S}
    (emb : S → State) (qExit : Option State)
    (hEmb : ∀ q inp wk act, ntm.Tr (emb q) inp wk act ↔
      act = { tm.tr q inp wk with state := mapStateOpt emb qExit (tm.tr q inp wk).state })
    {w : List Bool} {s cb t0 : ℕ} {cStart cEnd : Cfg (K + 1) Bool Unit w}
    (hRun : CatRuns tm s cb cStart cEnd t0) :
    ∃ u ≤ t0, 1 ≤ u ∧
      (∀ (p : ntm.RunPath w), p.head = cStart.withState (some (emb tm.q₀)) →
        (∀ j : Fin (p.length + 1), j.val ≤ u →
          p j = (tm.runFrom (cStart.withState (some tm.q₀)) j.val).mapState
            (mapStateOpt emb qExit)) ∧
        (∀ j : Fin (p.length + 1), j.val ≤ u → CatSafe s cb (p j)) ∧
        (p.length < u → ¬p.last.Halted) ∧
        (∀ hu : u ≤ p.length, p ⟨u, by omega⟩ = cEnd.withState qExit)) ∧
      (∃ p : ntm.RunPath w, p.length = u ∧ p.head = cStart.withState (some (emb tm.q₀)) ∧
        p.last = cEnd.withState qExit) := by
  let c0 := cStart.withState (some tm.q₀)
  obtain ⟨u, hu_le, hu_halt⟩ := exists_haltsAt (tm := tm)
    (show (tm.runFrom c0 t0).Halted by rw [hRun.run_eq]; rfl)
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    have hH := hu_halt.halted
    rw [hu0] at hH
    simp [MultiTapeTM.runFrom, c0, Cfg.Halted, Cfg.withState] at hH
  have hstep_emb : ∀ (c : Cfg (K + 1) Bool S w) (c' : Cfg (K + 1) Bool State w),
      ¬c.Halted → (ntm.Step (c.mapState (mapStateOpt emb qExit)) c' ↔
        c' = (tm.step c).mapState (mapStateOpt emb qExit)) := by
    intro c c' hnh
    rcases hq : c.state with _ | q
    · exact (hnh hq).elim
    · simp only [MultiTapeNTM.Step, Cfg.mapState, hq, mapStateOpt, hEmb, exists_eq_left]
      have hst : tm.step c = (tm.tr q c.inputSymbol c.workTapeSymbols).apply c :=
        step_of_state hq
      rw [hst]
      exact Eq.congr_right (apply_mapStateOpt emb qExit _ c)
  have hEnd : (tm.runFrom c0 u).mapState (mapStateOpt emb qExit) = cEnd.withState qExit := by
    have h1 : tm.runFrom c0 u = cEnd.withState none := by
      rw [← hu_halt.runFrom_eq hu_le, hRun.run_eq]
    rw [h1]; rfl
  refine ⟨u, hu_le, hu_pos, ?_, ?_⟩
  · intro p hp
    have htrack : ∀ (k : ℕ) (hk : k ≤ p.length), k ≤ u →
        p ⟨k, by omega⟩ = (tm.runFrom c0 k).mapState (mapStateOpt emb qExit) := by
      intro k
      induction k with
      | zero => intro _ _; exact hp
      | succ k ih =>
        intro hk hku
        have hprev := ih (by omega) (by omega)
        have hst : ntm.Step (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := p.step ⟨k, by omega⟩
        rw [hprev, hstep_emb _ _ (hu_halt.not_halted (by omega))] at hst
        simpa [runFrom_succ] using hst
    refine ⟨fun j hj => htrack j.val (by omega) hj, fun j hj => ?_, fun hlt => ?_, fun hu => ?_⟩
    · rw [htrack j.val (by omega) hj, catSafe_mapState]
      exact hRun.safe j.val (hj.trans hu_le)
    · have hlast := htrack p.length le_rfl hlt.le
      have hnh := hu_halt.not_halted hlt
      rcases hq : (tm.runFrom c0 p.length).state with _ | q
      · exact (hnh hq).elim
      · intro hH
        change (p ⟨p.length, Nat.lt_succ_self _⟩).state = none at hH
        rw [hlast] at hH
        simp [Cfg.mapState, hq, mapStateOpt] at hH
    · rw [htrack u hu le_rfl, hEnd]
  · refine ⟨⟨u, fun j => (tm.runFrom c0 j.val).mapState (mapStateOpt emb qExit), fun j => ?_⟩,
      rfl, rfl, hEnd⟩
    exact (hstep_emb _ _ (hu_halt.not_halted j.isLt)).mpr (by simp [runFrom_succ])

/-- Every `runBits` configuration stays `IsBinaryCatalytic` when all prefixes stay in `[-1, cb]`. -/
private theorem isBinaryCatalytic_runBits {σ : Type*} (M : CatalyticNondetStepMachine σ)
    (w : List Bool) (cb : ℕ) :
    ∀ (bs : List Bool) (c : CatalyticStepCfg σ w), IsBinaryCatalytic cb c.catTape c.catPos →
      (∀ k ≤ bs.length,
        -1 ≤ (M.runBits w c (bs.take k)).catPos ∧ (M.runBits w c (bs.take k)).catPos ≤ cb) →
      IsBinaryCatalytic cb (M.runBits w c bs).catTape (M.runBits w c bs).catPos
  | [], _, hc, _ => hc
  | b :: bs, c, hc, hpos => by
    refine isBinaryCatalytic_runBits M w cb bs (M.macroStepBit w b c) ?_
      (fun k hk => hpos (k + 1) (by simp; omega))
    have h1 := hpos 1 (by simp)
    dsimp only [CatalyticNondetStepMachine.runBits, List.take_succ_cons, List.take_zero,
      CatalyticNondetStepMachine.macroStepBit, CatalyticStepCfg.stepWith] at h1 ⊢
    cases hst : c.state with
    | none => exact hc
    | some st =>
      rw [hst] at h1
      dsimp only at h1 ⊢
      cases hact : M.step ⟨st, inputSymAt w c.inPos, c.catTape c.catPos⟩ b with
      | halt _ => rw [hact] at h1; exact ⟨h1.1, h1.2, hc.2.2⟩
      | cont _ _ flip _ =>
        rw [hact] at h1
        refine ⟨h1.1, h1.2, ?_⟩
        cases flip <;> [exact hc.2.2; exact (isBinaryCatalytic_flipCell hc).2.2]

/-- Shared one-round phase extractor for `nondetCatLoop` on branch `b : Bool`. -/
private theorem nondetCatLoop_runRound {K : ℕ} {flagT : Fin K} {SInit SF ST : Type}
    (initTM : MultiTapeTM (K + 1) Bool SInit) (roundF : MultiTapeTM (K + 1) Bool SF)
    (roundT : MultiTapeTM (K + 1) Bool ST) {w : List Bool} {s cb tR : ℕ}
    {cStart cEnd : Cfg (K + 1) Bool Unit w} (b : Bool)
    (hRun : if b then CatRuns roundT s cb cStart cEnd tR else CatRuns roundF s cb cStart cEnd tR) :
    let ntm := nondetCatLoop flagT initTM roundF roundT
    let qStart : NondetLoopState SInit SF ST := if b then embT roundT.q₀ else embF roundF.q₀
    ∃ u ≤ tR, 1 ≤ u ∧
      (∀ (p : ntm.RunPath w), p.head = cStart.withState (some qStart) →
        (∀ j : Fin (p.length + 1), j.val ≤ u → CatSafe s cb (p j)) ∧
        (p.length < u → ¬p.last.Halted) ∧
        (∀ hu : u ≤ p.length, p ⟨u, by omega⟩ = cEnd.withState (some qDisp))) ∧
      (∃ p : ntm.RunPath w, p.head = cStart.withState (some qStart) ∧
        p.last = cEnd.withState (some qDisp)) := by
  cases b with
  | false =>
    obtain ⟨u, hu_le, hu_pos, hph, pR, _, hpH, hpL⟩ :=
      runPath_det_phase (ntm := nondetCatLoop flagT initTM roundF roundT) (tm := roundF)
        embF (some qDisp) (fun _ _ _ _ => Iff.rfl) hRun
    exact ⟨u, hu_le, hu_pos, fun p hp => ⟨(hph p hp).2.1, (hph p hp).2.2.1, (hph p hp).2.2.2⟩,
      pR, hpH, hpL⟩
  | true =>
    obtain ⟨u, hu_le, hu_pos, hph, pR, _, hpH, hpL⟩ :=
      runPath_det_phase (ntm := nondetCatLoop flagT initTM roundF roundT) (tm := roundT)
        embT (some qDisp) (fun _ _ _ _ => Iff.rfl) hRun
    exact ⟨u, hu_le, hu_pos, fun p hp => ⟨(hph p hp).2.1, (hph p hp).2.2.1, (hph p hp).2.2.2⟩,
      pR, hpH, hpL⟩

private theorem runPath_drop_spec {k : ℕ} {State : Type*} {ntm : MultiTapeNTM k Bool State}
    {w : List Bool} (p : ntm.RunPath w) (u : ℕ) (hu : u ≤ p.length) :
    (p.drop ⟨u, by omega⟩).head = p ⟨u, by omega⟩ ∧
    (p.drop ⟨u, by omega⟩).last = p.last ∧
    (p.drop ⟨u, by omega⟩).length = p.length - u ∧
    ∀ j : Fin (p.length + 1), u ≤ j.val → p j ∈ p.drop ⟨u, by omega⟩ := by
  refine ⟨by simp [RelSeries.head, RelSeries.drop], ?_, by simp [RelSeries.drop], fun j hj => ?_⟩
  · simp only [RelSeries.last, RelSeries.drop]; exact congrArg p (Fin.ext (by simp; omega))
  · refine ⟨⟨j.val - u, by simp [RelSeries.drop]; have := j.isLt; omega⟩, ?_⟩
    simp only [RelSeries.drop]; exact congrArg p (Fin.ext (by simp; omega))

private theorem nondetMkLoop_flag {σ : Type} {encS : σ ↪ List Bool} {K : ℕ} {inT flagT : Fin K}
    (hif : inT ≠ flagT) {State : Type*} (q : Option State) {w : List Bool}
    (c : CatalyticStepCfg σ w) :
    ((nondetMkLoop encS inT flagT c).withState q).workTapeSymbols flagT.castSucc =
    if c.state.isSome then some true else none := by
  cases h : c.state <;>
    simp [nondetMkLoop, h, Cfg.workTapeSymbols, catCfg, stepMachineMkWs, hif.symm, tapeOfList]

private theorem runPath_len_zero_cases {k : ℕ} {State : Type*}
    {ntm : MultiTapeNTM (k + 1) Bool State}
    {w : List Bool} {s cb : ℕ} {q : State} {c : Cfg (k + 1) Bool Unit w}
    (p : ntm.RunPath w) (hp : p.head = c.withState (some q)) (hlen : p.length = 0)
    (hsafe : CatSafe s cb (p 0)) :
    (∀ cfg ∈ p, CatSafe s cb cfg) ∧ ¬p.last.Halted := by
  refine ⟨fun cfg ⟨i, hi⟩ => by rw [← hi, show i = 0 from Fin.ext (by omega)]; exact hsafe,
    fun hH => ?_⟩
  have : p.last = p.head :=
    congrArg p.toFun (Fin.ext (show (Fin.last p.length).val = (0 : Fin (p.length + 1)).val by
      simp [hlen]))
  rw [this, hp] at hH; simp [Cfg.Halted, Cfg.withState] at hH

/-- Single-step dispatch characterization of `nondetCatLoop` at `qDisp`. -/
private theorem nondetCatLoop_step_qDisp {σ : Type} {encS : σ ↪ List Bool}
    {K : ℕ} {inT flagT : Fin K} (hif : inT ≠ flagT)
    {SInit SF ST : Type} (initTM : MultiTapeTM (K + 1) Bool SInit)
    (roundF : MultiTapeTM (K + 1) Bool SF) (roundT : MultiTapeTM (K + 1) Bool ST)
    {w : List Bool} (c : CatalyticStepCfg σ w)
    (cfg' : Cfg (K + 1) Bool (NondetLoopState SInit SF ST) w) :
    (nondetCatLoop flagT initTM roundF roundT).Step
      ((nondetMkLoop encS inT flagT c).withState (some qDisp)) cfg' ↔
    if c.state.isSome then
      ∃ b : Bool, cfg' = (nondetMkLoop encS inT flagT c).withState
        (some (if b then embT roundT.q₀ else embF roundF.q₀))
    else cfg' = (nondetMkLoop encS inT flagT c).withState none := by
  dsimp only [MultiTapeNTM.Step, nondetCatLoop, qDisp]
  rw [nondetMkLoop_flag hif _ c]
  cases c.state <;> simp [stayAction_apply, Cfg.withState, Bool.exists_bool]

/-- Splice a deterministic prefix phase (`u ≤ B`) with a suffix continuation on `p.drop u`,
lifting safety, halting-time bound, and halting postcondition to `p`. -/
private theorem runPath_splice_det_phase {K : ℕ} {State : Type*}
    {ntm : MultiTapeNTM (K + 1) Bool State} {w : List Bool} {s cb u B remLen : ℕ}
    {cNext : Cfg (K + 1) Bool State w} {Q : Cfg (K + 1) Bool State w → Prop}
    (p : ntm.RunPath w) (huB : u ≤ B)
    (hsafe_pre : ∀ j : Fin (p.length + 1), j.val ≤ u → CatSafe s cb (p j))
    (hnh_short : p.length < u → ¬p.last.Halted)
    (hreach_u : ∀ hu : u ≤ p.length, p ⟨u, by omega⟩ = cNext)
    (hcont : ∀ p2 : ntm.RunPath w, p2.head = cNext →
      (∀ cfg ∈ p2, CatSafe s cb cfg) ∧ (remLen ≤ p2.length → p2.last.Halted) ∧
      (p2.last.Halted → Q p2.last)) :
    (∀ cfg ∈ p, CatSafe s cb cfg) ∧ (B + remLen ≤ p.length → p.last.Halted) ∧
    (p.last.Halted → Q p.last) := by
  by_cases hlt : p.length < u
  · exact ⟨fun cfg ⟨j, hj⟩ => hj ▸ hsafe_pre j (by omega),
      fun h => by omega, fun hH => (hnh_short hlt hH).elim⟩
  · push Not at hlt
    obtain ⟨hp2_h, hp2_l, hp2_len, hp2_mem⟩ := runPath_drop_spec p u hlt
    have h2 := hcont (p.drop ⟨u, by omega⟩) (hp2_h.trans (hreach_u hlt))
    refine ⟨fun cfg ⟨j, hj⟩ => ?_, fun hle => hp2_l ▸ h2.2.1 (by omega),
      fun hH => hp2_l ▸ h2.2.2 (hp2_l.symm ▸ hH)⟩
    by_cases hju : j.val ≤ u
    · exact hj ▸ hsafe_pre j hju
    · exact hj ▸ h2.1 _ (hp2_mem j (by omega))

/-- Peel the first transition off a `RunPath` starting at a non-halted safe configuration. -/
private theorem runPath_head_step {K : ℕ} {State : Type*}
    {ntm : MultiTapeNTM (K + 1) Bool State} {w : List Bool} {s cb remLen : ℕ}
    {q : State} {c : Cfg (K + 1) Bool Unit w} {Q : Cfg (K + 1) Bool State w → Prop}
    (p : ntm.RunPath w) (hp : p.head = c.withState (some q)) (hsafe0 : CatSafe s cb p.head)
    (hcont : ∀ cfg', ntm.Step p.head cfg' → ∀ p1 : ntm.RunPath w, p1.head = cfg' →
      (∀ cfg ∈ p1, CatSafe s cb cfg) ∧ (remLen ≤ p1.length → p1.last.Halted) ∧
      (p1.last.Halted → Q p1.last)) :
    (∀ cfg ∈ p, CatSafe s cb cfg) ∧ (remLen + 1 ≤ p.length → p.last.Halted) ∧
    (p.last.Halted → Q p.last) := by
  cases hlen : p.length with
  | zero =>
    obtain ⟨h1, h2⟩ := runPath_len_zero_cases p hp hlen hsafe0
    exact ⟨h1, fun h => by omega, fun hH => (h2 hH).elim⟩
  | succ m =>
    obtain ⟨hp1_h, hp1_l, hp1_len, hp1_mem⟩ := runPath_drop_spec p 1 (by omega)
    have h1 := hcont (p ⟨1, by omega⟩) (p.step ⟨0, by omega⟩) (p.drop ⟨1, by omega⟩) hp1_h
    refine ⟨fun cfg ⟨j, hj⟩ => ?_, fun hle => hp1_l ▸ h1.2.1 (by omega),
      fun hH => hp1_l ▸ h1.2.2 (hp1_l.symm ▸ hH)⟩
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · exact hj ▸ (show j = 0 from Fin.ext hj0) ▸ hsafe0
    · exact hj ▸ h1.1 _ (hp1_mem j hjpos)

/-- Soundness and termination of every `nondetCatLoop` run path starting at the dispatch state. -/
private theorem nondetCatLoop_dispatch_sound {σ : Type} {encS : σ ↪ List Bool}
    (M : CatalyticNondetStepMachine σ) {K : ℕ} {inT flagT : Fin K} (hif : inT ≠ flagT)
    {SInit SF ST : Type} (initTM : MultiTapeTM (K + 1) Bool SInit)
    (roundF : MultiTapeTM (K + 1) Bool SF) (roundT : MultiTapeTM (K + 1) Bool ST)
    (w : List Bool) (s cb L Bround : ℕ)
    (hRound : ∀ (b : Bool) (c : CatalyticStepCfg σ w) (st : σ),
      c.state = some st → c.out = none → (encS st).length ≤ L →
      IsBinaryCatalytic cb c.catTape c.catPos →
      IsBinaryCatalytic cb (M.macroStepBit w b c).catTape (M.macroStepBit w b c).catPos →
      ∃ tR ≤ Bround,
        if b then CatRuns roundT s cb (nondetMkLoop encS inT flagT c)
            (nondetMkLoop encS inT flagT (M.macroStepBit w b c)) tR
        else CatRuns roundF s cb (nondetMkLoop encS inT flagT c)
            (nondetMkLoop encS inT flagT (M.macroStepBit w b c)) tR) :
    let ntm := nondetCatLoop flagT initTM roundF roundT
    ∀ (rem : ℕ) (c : CatalyticStepCfg σ w),
      (∀ bs : List Bool, bs.length ≤ rem →
        IsBinaryCatalytic cb (M.runBits w c bs).catTape (M.runBits w c bs).catPos ∧
        (∀ st, (M.runBits w c bs).state = some st →
          (M.runBits w c bs).out = none ∧ (encS st).length ≤ L)) →
      (∀ bs : List Bool, bs.length = rem → (M.runBits w c bs).state = none) →
      ∀ (p : ntm.RunPath w), p.head = (nondetMkLoop encS inT flagT c).withState (some qDisp) →
        (∀ cfg ∈ p, CatSafe s cb cfg) ∧
        (rem * (Bround + 1) + 1 ≤ p.length → p.last.Halted) ∧
        (p.last.Halted → ∃ bs : List Bool, bs.length ≤ rem ∧
          (M.runBits w c bs).state = none ∧
          p.last = (nondetMkLoop encS inT flagT (M.runBits w c bs)).withState none) := by
  intro ntm rem
  let Q (k : ℕ) (c : CatalyticStepCfg σ w) (x : Cfg (K + 1) Bool (NondetLoopState SInit SF ST) w) :
      Prop :=
    ∃ bs : List Bool, bs.length ≤ k ∧ (M.runBits w c bs).state = none ∧
      x = (nondetMkLoop encS inT flagT (M.runBits w c bs)).withState none
  have hnone_case (k : ℕ) (c : CatalyticStepCfg σ w) (hnone : c.state = none)
      (hbin : IsBinaryCatalytic cb c.catTape c.catPos) (p : ntm.RunPath w)
      (hp : p.head = (nondetMkLoop encS inT flagT c).withState (some qDisp)) :=
    runPath_head_step (s := s) (remLen := k * (Bround + 1)) (Q := Q k c) p hp
      (hp.symm ▸ catSafe_withState.mpr (catSafe_catCfg hbin)) fun cfg' hstep p1 hp1 => by
        have hcfg' : cfg' = (nondetMkLoop encS inT flagT c).withState none := by
          simpa [hnone] using
            (nondetCatLoop_step_qDisp (encS := encS) hif initTM roundF roundT c cfg').mp
              (hp ▸ hstep)
        have hall (j : Fin (p1.length + 1)) :
            p1 j = (nondetMkLoop encS inT flagT c).withState none := by
          have h0 : p1 j = p1.head := by
            simpa [RelSeries.last, RelSeries.take, RelSeries.head] using
              MultiTapeNTM.RunPath.last_eq_of_halted (p1.take j) ⟨0, Nat.zero_lt_succ _⟩
                (by simpa [RelSeries.take, RelSeries.head, Cfg.Halted, Cfg.withState] using
                  congrArg Cfg.state (hp1.trans hcfg'))
          exact h0.trans (hp1.trans hcfg')
        exact ⟨fun _ ⟨j, hj⟩ => hj ▸ hall j ▸ catSafe_withState.mpr (catSafe_catCfg hbin),
          fun _ => (show p1.last = _ from hall (Fin.last _)).symm ▸ rfl,
          fun _ => ⟨[], Nat.zero_le _, hnone, hall (Fin.last _)⟩⟩
  induction rem with
  | zero =>
    intro c hinv hterm p hp
    exact hnone_case 0 c (hterm [] rfl) (hinv [] le_rfl).1 p hp
  | succ rem ih =>
    intro c hinv hterm p hp
    have hbin := (hinv [] (Nat.zero_le _)).1
    rcases hst : c.state with _ | st
    · exact hnone_case (rem + 1) c hst hbin p hp
    · obtain ⟨hout, hlenSt⟩ := (hinv [] (Nat.zero_le _)).2 st hst
      rw [show (rem + 1) * (Bround + 1) + 1 = (Bround + (rem * (Bround + 1) + 1)) + 1 by ring]
      refine runPath_head_step (remLen := Bround + (rem * (Bround + 1) + 1)) (Q := Q (rem + 1) c)
        p hp (hp.symm ▸ catSafe_withState.mpr (catSafe_catCfg hbin)) fun cfg' hstep p1 hp1 => ?_
      obtain ⟨b, hcfg'⟩ : ∃ b : Bool, cfg' = (nondetMkLoop encS inT flagT c).withState
          (some (if b then embT roundT.q₀ else embF roundF.q₀)) := by
        simpa only [hst, Option.isSome_some, ↓reduceIte] using
          (nondetCatLoop_step_qDisp (encS := encS) hif initTM roundF roundT c cfg').mp (hp ▸ hstep)
      obtain ⟨tR, htR, hCatRun⟩ := hRound b c st hst hout hlenSt hbin (hinv [b] (by simp)).1
      obtain ⟨u, hu_le, _, hph, _⟩ := nondetCatLoop_runRound initTM roundF roundT b hCatRun
      obtain ⟨hsafe_pre, hnh_short, hreach_u⟩ := hph p1 (hp1.trans hcfg')
      have hsp := runPath_splice_det_phase (Q := Q rem (M.macroStepBit w b c))
        p1 (hu_le.trans htR) hsafe_pre hnh_short hreach_u fun p2 hp2 =>
          ih (M.macroStepBit w b c)
            (fun bs hbs => hinv (b :: bs) (by simp only [List.length_cons]; omega))
            (fun bs hbs => hterm (b :: bs) (by simp only [List.length_cons]; omega)) p2 hp2
      refine ⟨hsp.1, hsp.2.1, fun hH => ?_⟩
      obtain ⟨bs, hbs, hst', hl⟩ := hsp.2.2 hH
      exact ⟨b :: bs, Nat.succ_le_succ hbs, hst', hl⟩

/-- Completeness of `nondetCatLoop`: any abstract bit sequence reaching a halted configuration
realizes a native `MultiTapeNTM.RunPath` from the dispatch state to the halted `nondetMkLoop`. -/
private theorem nondetCatLoop_dispatch_complete {σ : Type} {encS : σ ↪ List Bool}
    (M : CatalyticNondetStepMachine σ) {K : ℕ} {inT flagT : Fin K} (hif : inT ≠ flagT)
    {SInit SF ST : Type} (initTM : MultiTapeTM (K + 1) Bool SInit)
    (roundF : MultiTapeTM (K + 1) Bool SF) (roundT : MultiTapeTM (K + 1) Bool ST)
    (w : List Bool) (s cb L Bround : ℕ)
    (hRound : ∀ (b : Bool) (c : CatalyticStepCfg σ w) (st : σ),
      c.state = some st → c.out = none → (encS st).length ≤ L →
      IsBinaryCatalytic cb c.catTape c.catPos →
      IsBinaryCatalytic cb (M.macroStepBit w b c).catTape (M.macroStepBit w b c).catPos →
      ∃ tR ≤ Bround,
        if b then CatRuns roundT s cb (nondetMkLoop encS inT flagT c)
            (nondetMkLoop encS inT flagT (M.macroStepBit w b c)) tR
        else CatRuns roundF s cb (nondetMkLoop encS inT flagT c)
            (nondetMkLoop encS inT flagT (M.macroStepBit w b c)) tR) :
    let ntm := nondetCatLoop flagT initTM roundF roundT
    ∀ (bs : List Bool) (c : CatalyticStepCfg σ w),
      (∀ k ≤ bs.length,
        IsBinaryCatalytic cb (M.runBits w c (bs.take k)).catTape
          (M.runBits w c (bs.take k)).catPos ∧
        (∀ st, (M.runBits w c (bs.take k)).state = some st →
          (M.runBits w c (bs.take k)).out = none ∧ (encS st).length ≤ L)) →
      (M.runBits w c bs).state = none →
      ∃ p : ntm.RunPath w, p.head = (nondetMkLoop encS inT flagT c).withState (some qDisp) ∧
        p.last = (nondetMkLoop encS inT flagT (M.runBits w c bs)).withState none := by
  intro ntm bs
  have hhalt {c : CatalyticStepCfg σ w} (hnone : c.state = none) :
      ∃ p : ntm.RunPath w, p.head = (nondetMkLoop encS inT flagT c).withState (some qDisp) ∧
        p.last = (nondetMkLoop encS inT flagT c).withState none :=
    ⟨RelSeries.cons (RelSeries.singleton _ _) _
      ((nondetCatLoop_step_qDisp (encS := encS) hif initTM roundF roundT c _).mpr
        (by simp [hnone, Cfg.withState])), RelSeries.head_cons .., RelSeries.last_cons ..⟩
  induction bs with
  | nil => exact fun _ _ hnone => hhalt hnone
  | cons b bs ih =>
    intro c hinv hnone
    rcases hst : c.state with _ | st
    · simpa [M.runBits_of_none w hst] using hhalt hst
    · obtain ⟨hbin0, hst0⟩ := hinv 0 (Nat.zero_le _)
      obtain ⟨_, _, hCatRun⟩ :=
        hRound b c st hst (hst0 st hst).1 (hst0 st hst).2 hbin0 (hinv 1 (by simp)).1
      obtain ⟨_, _, _, _, pR, hpR_h, hpR_l⟩ := nondetCatLoop_runRound initTM roundF roundT b hCatRun
      have hstep := (nondetCatLoop_step_qDisp (encS := encS) hif initTM roundF roundT c pR.head).mpr
        (by simp only [hst, Option.isSome_some, ↓reduceIte]; exact ⟨b, hpR_h⟩)
      obtain ⟨p2, hp2_h, hp2_l⟩ := ih (M.macroStepBit w b c)
        (fun k hk => hinv (k + 1) (by simp; omega)) hnone
      exact ⟨(pR.cons ((nondetMkLoop encS inT flagT c).withState (some qDisp)) hstep).smash p2
          (by rw [RelSeries.last_cons]; exact hpR_l.trans hp2_h.symm),
        by simp [RelSeries.head_cons], by simpa using hp2_l⟩

/-- **Compiling a `CatalyticNondetStepMachine` into `CNSPACE`**: if both transition branches
(`false` and `true`) run in space linear in `encStepInput`, `c n ≤ 2 ^ (D₀ * (L n + 1))`, and on
every `(a, τ)` every nondeterministic branch stays within encoding length `L |enc a|` and catalytic
head bounds `[-1, c |enc a|]`, halts within `T` macro-steps restoring `catalyticTape τ`, and some
branch halts with output `true` iff `a ∈ A`, then `A ∈ CNSPACE enc (fun n => D * (L n + 1)) c`. -/
theorem CatalyticNondetStepMachine.mem_CNSPACE {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : CatalyticNondetStepMachine σ) {A : Set α}
    (hF : ComputableInSpaceWithOutput (fun x => M.step x false)
      (encStepInput encS) (encStepAction encS) fun x => (encStepInput encS x).length)
    (hT : ComputableInSpaceWithOutput (fun x => M.step x true)
      (encStepInput encS) (encStepAction encS) fun x => (encStepInput encS x).length)
    (L c : ℕ → ℕ) (D₀ : ℕ) (haddr : ∀ n, c n ≤ 2 ^ (D₀ * (L n + 1)))
    (hrun : ∀ (a : α) (τ : List Bool), τ.length = c (enc a).length →
      ∃ T : ℕ,
        (∀ (bs : List Bool), bs.length ≤ T →
          let cfg := M.runBits (enc a) (M.initCfg (enc a) τ) bs
          (-1 ≤ cfg.catPos ∧ cfg.catPos ≤ c (enc a).length) ∧
          (∀ st, cfg.state = some st → cfg.out = none ∧ (encS st).length ≤ L (enc a).length) ∧
          (cfg.state = none → cfg.catTape = catalyticTape τ)) ∧
        (∀ (bs : List Bool), bs.length = T →
          (M.runBits (enc a) (M.initCfg (enc a) τ) bs).state = none) ∧
        (a ∈ A ↔ ∃ bs : List Bool, bs.length ≤ T ∧
          (M.runBits (enc a) (M.initCfg (enc a) τ) bs).state = none ∧
          (M.runBits (enc a) (M.initCfg (enc a) τ) bs).out = some true)) :
    ∃ D : ℕ, A ∈ CNSPACE enc (fun n => D * (L n + 1)) c := by
  obtain ⟨D1, _, C1, C2, K, inT, flagT, SInit, SF, ST, _, _, _, initTM, roundF, roundT,
    hif, hInit, hRound⟩ :=
    exists_catInit_and_dualRounds M.init (fun x => M.step x false) (fun x => M.step x true) hF hT
  let ntm := nondetCatLoop flagT initTM roundF roundT
  refine ⟨max D1 D₀, fun n => (haddr n).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (le_max_right D1 D₀))), K, _, inferInstance, ntm, fun a τ hlen => ?_⟩
  let w := enc a
  let Ln := L w.length
  let cb := c w.length
  have hsD1 : D1 * (Ln + 1) ≤ max D1 D₀ * (Ln + 1) := Nat.mul_le_mul_right _ (le_max_left D1 D₀)
  obtain ⟨T, hpre, hterm, hacc⟩ := hrun a τ hlen
  have hbin_all (bs : List Bool) (hbs : bs.length ≤ T) :=
    isBinaryCatalytic_runBits M w cb bs (M.initCfg w τ)
      (by simpa [CatalyticNondetStepMachine.initCfg, hlen] using isBinaryCatalytic_catalyticTape τ)
      fun k hk => (hpre (bs.take k) (by rw [List.length_take]; omega)).1
  obtain ⟨uInit, _, _, hInitPh, pInit, _, hpInit_h, hpInit_l⟩ :=
    runPath_det_phase (ntm := ntm) (tm := initTM) .inl (some qDisp) (fun _ _ _ _ => Iff.rfl)
      (hInit w τ Ln cb hlen)
  have hinit_eq : (catCfg w (none : Option Unit) ⟨1, by omega⟩ (fun _ => [])
      (catalyticTape τ) 0 []).withState (some (.inl initTM.q₀)) = catalyticInitNTM ntm w τ := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      induction i using Fin.lastCases <;>
      simp [catCfg, Cfg.withState, catalyticInitNTM, ntm, nondetCatLoop]
  have hsound (p : ntm.RunPath w) (hp : p.head = catalyticInitNTM ntm w τ) :=
    let hph := hInitPh p (hp.trans hinit_eq.symm)
    runPath_splice_det_phase (Q := fun x => ∃ bs : List Bool, bs.length ≤ T ∧
        (M.runBits w (M.initCfg w τ) bs).state = none ∧
        x = (nondetMkLoop encS inT flagT (M.runBits w (M.initCfg w τ) bs)).withState none)
      p le_rfl hph.2.1 hph.2.2.1 hph.2.2.2 fun p2 hp2 =>
      nondetCatLoop_dispatch_sound M hif initTM roundF roundT w (D1 * (Ln + 1)) cb Ln
        (C1 * 2 ^ (C2 * (Ln + 1)) - 1)
        (fun | false => hRound false w Ln cb | true => hRound true w Ln cb)
        T (M.initCfg w τ) (fun bs hbs => ⟨hbin_all bs hbs, (hpre bs hbs).2.1⟩) hterm p2 hp2
  refine ⟨fun p hp cfg hc =>
      ⟨fun i => ((hsound p hp).1 cfg hc).1 i |>.trans (by exact_mod_cast hsD1),
        ((hsound p hp).1 cfg hc).2⟩,
    fun p _ => nondetCatLoop_not_stuck p.last,
    ⟨uInit + (T * ((C1 * 2 ^ (C2 * (Ln + 1)) - 1) + 1) + 1), fun p hp => (hsound p hp).2.1⟩,
    fun p hp hH => let ⟨bs, hbs, hst', hlast'⟩ := (hsound p hp).2.2 hH
      by simpa [hlast', nondetMkLoop, catCfg, Cfg.withState] using (hpre bs hbs).2.2 hst', ?_⟩
  rw [hacc]
  refine ⟨fun ⟨bs, hbs, hst', hout'⟩ => ?_, fun ⟨p, hp, hH, hout'⟩ => ?_⟩
  · obtain ⟨p2, hp2_h, hp2_l⟩ := nondetCatLoop_dispatch_complete M hif initTM roundF roundT w
      (D1 * (Ln + 1)) cb Ln (C1 * 2 ^ (C2 * (Ln + 1)) - 1)
      (fun | false => hRound false w Ln cb | true => hRound true w Ln cb) bs (M.initCfg w τ)
      (fun k hk => ⟨hbin_all (bs.take k) (by rw [List.length_take]; omega),
        (hpre (bs.take k) (by rw [List.length_take]; omega)).2.1⟩) hst'
    exact ⟨pInit.smash p2 (hpInit_l.trans hp2_h.symm),
      (RelSeries.head_smash ..).trans (hpInit_h.trans hinit_eq),
      by simp [hp2_l, Cfg.Halted, Cfg.withState],
      by simpa [RelSeries.last_smash, hp2_l, Cfg.withState, nondetMkLoop, catCfg]
        using congrArg Option.toList hout'⟩
  · obtain ⟨bs, hbs, hst', hlast'⟩ := (hsound p hp).2.2 hH
    have hOut : (M.runBits w (M.initCfg w τ) bs).out.toList = [true] := by
      simpa [hlast', nondetMkLoop, catCfg, Cfg.withState] using hout'
    exact ⟨bs, hbs, hst', by cases h : (M.runBits w (M.initCfg w τ) bs).out <;> simp_all⟩

/-! ### Bounded nondeterministic reachability combinators -/

/-- Bounded-height nondeterministic execution tree from `c` into postcondition `P` within `T`
macro-steps, maintaining encoding length `≤ L` and catalytic head position in `[0, cTot]`. -/
inductive NondetTo {σ : Type} (encS : σ ↪ List Bool)
    (M : CatalyticNondetStepMachine σ) (w : List Bool) (L cTot : ℕ)
    (P : CatalyticStepCfg σ w → Prop) : ℕ → CatalyticStepCfg σ w → Prop
  | done {T c} : P c → NondetTo encS M w L cTot P T c
  | step {T c} :
      (0 ≤ c.catPos ∧ c.catPos ≤ (cTot : ℤ)) →
      (∀ st, c.state = some st → c.out = none ∧ (encS st).length ≤ L) →
      c.state.isSome = true →
      NondetTo encS M w L cTot P T (M.macroStepBit w false c) →
      NondetTo encS M w L cTot P T (M.macroStepBit w true c) →
      NondetTo encS M w L cTot P (T + 1) c

/-- Height monotonicity of `NondetTo`. -/
private theorem NondetTo.mono {σ : Type} {encS : σ ↪ List Bool}
    {M : CatalyticNondetStepMachine σ} {w : List Bool} {L cTot : ℕ}
    {P : CatalyticStepCfg σ w → Prop} {T₁ T₂ : ℕ} {c : CatalyticStepCfg σ w}
    (h : NondetTo encS M w L cTot P T₁ c) (hle : T₁ ≤ T₂) :
    NondetTo encS M w L cTot P T₂ c := by
  induction h generalizing T₂ with
  | done hP => exact .done hP
  | step hpos hL hsome _ _ ihF ihT =>
    cases T₂ with
    | zero => omega
    | succ T₂ => exact .step hpos hL hsome (ihF (by omega)) (ihT (by omega))

/-- Monadic bind with finite-branching height aggregation (König's lemma for binary trees). -/
private theorem NondetTo.bindExists {σ : Type} {encS : σ ↪ List Bool}
    {M : CatalyticNondetStepMachine σ} {w : List Bool} {L cTot : ℕ}
    {P Q : CatalyticStepCfg σ w → Prop} {T : ℕ} {c : CatalyticStepCfg σ w}
    (h : NondetTo encS M w L cTot P T c)
    (hCont : ∀ c', P c' → ∃ T', NondetTo encS M w L cTot Q T' c') :
    ∃ T', NondetTo encS M w L cTot Q T' c := by
  induction h with
  | done hP => exact hCont _ hP
  | step hpos hL hsome _ _ ihF ihT =>
    obtain ⟨TF, hF⟩ := ihF
    obtain ⟨TT, hT⟩ := ihT
    exact ⟨max TF TT + 1, .step hpos hL hsome (hF.mono (le_max_left _ _))
      (hT.mono (le_max_right _ _))⟩

/-- Extract universal path safety, termination, and halting postcondition for `M.runBits` from
a `NondetTo` derivation whose postcondition guarantees halting and catalytic bounds. -/
theorem NondetTo.to_runBits {σ : Type} {encS : σ ↪ List Bool}
    {M : CatalyticNondetStepMachine σ} {w : List Bool} {L cTot : ℕ}
    {P : CatalyticStepCfg σ w → Prop} {T : ℕ} {c : CatalyticStepCfg σ w}
    (h : NondetTo encS M w L cTot P T c)
    (hP : ∀ c', P c' → c'.state = none ∧ (0 ≤ c'.catPos ∧ c'.catPos ≤ (cTot : ℤ))) :
    (∀ bs : List Bool, bs.length ≤ T →
      let cfg := M.runBits w c bs
      (-1 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
      (∀ st, cfg.state = some st → cfg.out = none ∧ (encS st).length ≤ L) ∧
      (cfg.state = none → P cfg)) ∧
    (∀ bs : List Bool, bs.length = T → (M.runBits w c bs).state = none) := by
  induction h with
  | done hPc =>
    obtain ⟨hnone, hpos⟩ := hP _ hPc
    refine ⟨fun bs _ => ?_, fun bs _ => ?_⟩
    · rw [M.runBits_of_none w hnone bs]
      exact ⟨⟨by omega, hpos.2⟩, (fun st hst => by rw [hnone] at hst; cases hst), fun _ => hPc⟩
    · rw [M.runBits_of_none w hnone bs]; exact hnone
  | step hpos hL hsome _ _ ihF ihT =>
    refine ⟨fun bs hbs => ?_, fun bs hbs => ?_⟩
    · cases bs with
      | nil =>
        simp only [CatalyticNondetStepMachine.runBits]
        exact ⟨⟨by omega, hpos.2⟩, hL, fun hnone => by rw [hnone] at hsome; simp at hsome⟩
      | cons b bs =>
        cases b
        · exact ihF.1 bs (by simp at hbs; omega)
        · exact ihT.1 bs (by simp at hbs; omega)
    · cases bs with
      | nil => simp at hbs
      | cons b bs =>
        cases b
        · exact ihF.2 bs (by simp at hbs; omega)
        · exact ihT.2 bs (by simp at hbs; omega)

/-- Existentially-bounded nondeterministic reachability into postcondition `P`. -/
abbrev NondetReaches {σ : Type} (encS : σ ↪ List Bool)
    (M : CatalyticNondetStepMachine σ) (w : List Bool) (L cTot : ℕ)
    (P : CatalyticStepCfg σ w → Prop) (c : CatalyticStepCfg σ w) : Prop :=
  ∃ T, NondetTo encS M w L cTot P T c

/-- Trivial zero-step nondeterministic reachability when `P c` already holds. -/
theorem NondetReaches.done {σ : Type} {encS : σ ↪ List Bool}
    {M : CatalyticNondetStepMachine σ} {w : List Bool} {L cTot : ℕ}
    {P : CatalyticStepCfg σ w → Prop} {c : CatalyticStepCfg σ w} (hP : P c) :
    NondetReaches encS M w L cTot P c :=
  ⟨0, .done hP⟩

/-- Sequential composition of `NondetReaches` derivations. -/
theorem NondetReaches.bind {σ : Type} {encS : σ ↪ List Bool}
    {M : CatalyticNondetStepMachine σ} {w : List Bool} {L cTot : ℕ}
    {P Q : CatalyticStepCfg σ w → Prop} {c : CatalyticStepCfg σ w}
    (h : NondetReaches encS M w L cTot P c)
    (hCont : ∀ c', P c' → NondetReaches encS M w L cTot Q c') :
    NondetReaches encS M w L cTot Q c :=
  let ⟨_, hT⟩ := h; hT.bindExists hCont

/-- Postcondition weakening for `NondetReaches`. -/
theorem NondetReaches.weaken {σ : Type} {encS : σ ↪ List Bool}
    {M : CatalyticNondetStepMachine σ} {w : List Bool} {L cTot : ℕ}
    {P Q : CatalyticStepCfg σ w → Prop} {c : CatalyticStepCfg σ w}
    (h : NondetReaches encS M w L cTot P c) (hPQ : ∀ c', P c' → Q c') :
    NondetReaches encS M w L cTot Q c :=
  h.bind fun _ hP => .done (hPQ _ hP)

/-- Single binary nondeterministic branch step for `NondetReaches`. -/
theorem NondetReaches.branch {σ : Type} {encS : σ ↪ List Bool}
    {M : CatalyticNondetStepMachine σ} {w : List Bool} {L cTot : ℕ}
    {P : CatalyticStepCfg σ w → Prop} {c : CatalyticStepCfg σ w}
    (hpos : 0 ≤ c.catPos ∧ c.catPos ≤ (cTot : ℤ))
    (hL : ∀ st, c.state = some st → c.out = none ∧ (encS st).length ≤ L)
    (hsome : c.state.isSome = true)
    (hF : NondetReaches encS M w L cTot P (M.macroStepBit w false c))
    (hT : NondetReaches encS M w L cTot P (M.macroStepBit w true c)) :
    NondetReaches encS M w L cTot P c := by
  obtain ⟨TF, hF'⟩ := hF; obtain ⟨TT, hT'⟩ := hT
  exact ⟨max TF TT + 1, .step hpos hL hsome (hF'.mono (le_max_left _ _))
    (hT'.mono (le_max_right _ _))⟩

/-- Existential nondeterministic reachability along some finite sequence of choice bits. -/
@[expose] def NondetExists {σ : Type} (M : CatalyticNondetStepMachine σ) (w : List Bool)
    (c₁ c₂ : CatalyticStepCfg σ w) : Prop :=
  ∃ bs : List Bool, M.runBits w c₁ bs = c₂

/-- Reflexivity of `NondetExists`. -/
theorem NondetExists.refl {σ : Type} {M : CatalyticNondetStepMachine σ} {w : List Bool}
    (c : CatalyticStepCfg σ w) : NondetExists M w c c :=
  ⟨[], rfl⟩

/-- Single-bit transition step for `NondetExists`. -/
theorem NondetExists.single {σ : Type} {M : CatalyticNondetStepMachine σ} {w : List Bool}
    {c₁ c₂ : CatalyticStepCfg σ w} (b : Bool) (h : M.macroStepBit w b c₁ = c₂) :
    NondetExists M w c₁ c₂ :=
  ⟨[b], by simp [CatalyticNondetStepMachine.runBits, h]⟩

/-- Transitivity of `NondetExists`. -/
theorem NondetExists.trans {σ : Type} {M : CatalyticNondetStepMachine σ} {w : List Bool}
    {c₁ c₂ c₃ : CatalyticStepCfg σ w}
    (h₁ : NondetExists M w c₁ c₂) (h₂ : NondetExists M w c₂ c₃) :
    NondetExists M w c₁ c₃ := by
  obtain ⟨bs₁, rfl⟩ := h₁; obtain ⟨bs₂, rfl⟩ := h₂
  exact ⟨bs₁ ++ bs₂, M.runBits_append w c₁ bs₁ bs₂⟩

/-- Truncating a witness bit sequence reaching `cEnd` to a universal halting bound `T` yields a
prefix of length `≤ T` reaching the same `cEnd`. -/
theorem NondetExists.exists_runBits_le {σ : Type} {M : CatalyticNondetStepMachine σ}
    {w : List Bool} {c cEnd : CatalyticStepCfg σ w} {T : ℕ}
    (hterm : ∀ bs : List Bool, bs.length = T → (M.runBits w c bs).state = none)
    (hEx : NondetExists M w c cEnd) :
    ∃ bs : List Bool, bs.length ≤ T ∧ M.runBits w c bs = cEnd := by
  obtain ⟨bs, hbs⟩ := hEx
  by_cases hle : bs.length ≤ T
  · exact ⟨bs, hle, hbs⟩
  · have htake : (bs.take T).length = T := by rw [List.length_take]; omega
    have h := M.runBits_append w c (bs.take T) (bs.drop T)
    rw [List.take_append_drop, hbs, M.runBits_of_none w (hterm _ htake)] at h
    exact ⟨bs.take T, htake.le, h.symm⟩

/-- Nondeterministic catalytic space is monotone in the clean space bound. -/
theorem CNSPACE_mono_space {α : Type} {enc : α ↪ List Bool} {s₁ s₂ c : ℕ → ℕ}
    (h : ∀ n, s₁ n ≤ s₂ n) :
    CNSPACE enc s₁ c ⊆ CNSPACE enc s₂ c := by
  rintro A ⟨haddr, k, State, hFin, ntm, hdec⟩
  refine ⟨fun n => (haddr n).trans (Nat.pow_le_pow_right (by decide) (h n)),
    k, State, hFin, ntm, fun a τ hlen => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hdec a τ hlen
  exact ⟨fun p hp cfg hcfg =>
    ⟨fun i => (h1 p hp cfg hcfg).1 i |>.trans (by exact_mod_cast h _), (h1 p hp cfg hcfg).2⟩,
    h2, h3, h4, h5⟩

end Cslib.Complexity
