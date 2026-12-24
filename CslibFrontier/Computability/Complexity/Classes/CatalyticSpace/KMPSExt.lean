/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.GeneralLoop
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# Lifted `KMPSState × Extra` catalytic step machine harness (`KMPSExt`)

Provides the reusable deterministic lifted-state harness shared by the parameterized catalytic
space simulations of Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§1.3 & §3.1, Theorems 3, 5, and 6), built on the shared `kmpsGenBaseMachine` shell in
`GeneralLoop.lean`:

1. **`kmpsExtMachine`**: lifts `kmpsGenBaseMachine` to `KMPSState × Extra`, running a custom
   linear-space solver `solveStep` on aligned solver modes (`isKMPSExtSolverMode`) and running
   `kmpsGenBaseStep` preserving `Extra` identically everywhere else (`kmpsExtMachine_inSpace`).
2. **`KMPSExtReaches` & `KMPSExtReaches.ofGen`**: encoding-length-bounded macro-step reachability
   for `kmpsExtMachine`, with universal zero-overhead lifting of every `KMPSGenReaches` trace via
   minimal-time fixed-point avoidance.
3. **`reaches_ext_queryEntry` & `reaches_ext_genSLoop`**: single-call wrappers exposing the
   `O(s)`-space, `O(c)`-catalytic-space, bit-for-bit `cat`-restoring matrix-entry oracle
   (`mode 18 → 27`, preserving `Extra` identically) and the full `s'`-enumeration driver
   (`reaches_genSLoop`), plus `kmpsExtMachine_mem_CSPACE` compiling into `Cslib.Complexity.CSPACE`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3 & §3.1, Theorems 3, 5, and 6, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Lifted `KMPSState × Extra` step machine -/

/-- Predicate identifying aligned solver modes (`25..32` and `36..39`). -/
@[expose] def isKMPSExtSolverMode (st : KMPSState) : Bool :=
  decide (st.head.inPos = st.head.tgtIn ∧ st.head.catPos = st.head.tgtCat ∧
    ((25 ≤ st.head.mode ∧ st.head.mode ≤ 32) ∨ (36 ≤ st.head.mode ∧ st.head.mode ≤ 39)))

/-- Lift a `StepAction KMPSState` into `StepAction (KMPSState × Extra)` while preserving `ex`. -/
@[expose] def liftStepAction {Extra : Type} (ex : Extra) :
    StepAction KMPSState → StepAction (KMPSState × Extra)
  | .halt b => .halt b
  | .cont st' idir fl cdir => .cont (st', ex) idir fl cdir

/-- Lifted transition function on `KMPSState × Extra`: delegates aligned solver modes
(`25..32`, `36..39`) to `solveStep` and runs `kmpsGenBaseStep` preserving `Extra` elsewhere. -/
@[expose] def kmpsExtStep {k : ℕ} {State Extra : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (D_c : ℕ) (solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra))
    (x : StepInput (KMPSState × Extra)) : StepAction (KMPSState × Extra) :=
  if isKMPSExtSolverMode x.state.1 then solveStep x
  else liftStepAction x.state.2 (kmpsGenBaseStep M eS D_c none ⟨x.state.1, x.inSym, x.catSym⟩)

/-- Lifted `CatalyticStepMachine (KMPSState × Extra)`. -/
@[expose] def kmpsExtMachine {k : ℕ} {State Extra : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (D_c : ℕ) (initEx : Extra)
    (solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra)) :
    CatalyticStepMachine (KMPSState × Extra) where
  init := (kmpsInitState, initEx)
  step := kmpsExtStep M eS D_c solveStep

/-- Linear-space projection `StepInput (KMPSState × Extra) → StepInput KMPSState`. -/
private theorem kmpsExtInput_inSpace {Extra : Type} (encEx : Extra ↪ List Bool) :
    ComputableInSpaceWithOutput
      (fun x : StepInput (KMPSState × Extra) =>
        ({ state := x.state.1, inSym := x.inSym, catSym := x.catSym } : StepInput KMPSState))
      (encStepInput (encProd eKMPSState encEx)) (encStepInput eKMPSState)
      fun x => (encStepInput (encProd eKMPSState encEx) x).length := by
  let encP := encProd eKMPSState encEx
  let Bs : StepInput (KMPSState × Extra) → ℕ := fun x => (encStepInput encP x).length
  have hraw : ComputableInSpaceWithOutput (fun x : StepInput (KMPSState × Extra) =>
      encStepInput encP x) (encStepInput encP) encBits Bs :=
    (ComputableInSpaceWithOutput.budget_id (enc := encStepInput encP) (S := Bs)
      ⟨1, fun _ => by dsimp only [Bs]; omega⟩).of_enc_eq fun _ => rfl
  have hbit (i : ℕ) : ComputableInSpaceWithOutput
      (fun x : StepInput (KMPSState × Extra) => (encStepInput encP x).getD i false)
      (encStepInput encP) encBool Bs :=
    ComputableInSpaceWithOutput.budget_comp_linear (ComputableInSpaceWithOutput.bitsGetD false)
      (ComputableInSpaceWithOutput.budget_prod hraw (ComputableInSpaceWithOutput.budget_const i))
  have hfst : ComputableInSpaceWithOutput (fun x : StepInput (KMPSState × Extra) =>
      eKMPSState x.state.1) (encStepInput encP) encBits Bs :=
    (ComputableInSpaceWithOutput.budget_comp_linear
      (ComputableInSpaceWithOutput.fst eKMPSState encEx)
      (computableInSpace_stepInput_state encP)).of_enc_eq fun _ => rfl
  have hbuild : ComputableInSpaceWithOutput (fun x : StepInput (KMPSState × Extra) =>
      (encStepInput encP x).getD 0 false :: (encStepInput encP x).getD 1 false ::
      (encStepInput encP x).getD 2 false :: (encStepInput encP x).getD 3 false ::
      eKMPSState x.state.1) (encStepInput encP) encBits Bs := by
    have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h3 := hbit 3
    space
  refine hbuild.of_enc_eq fun x => ?_
  simp [encStepInput, headerBits, encBits_apply]

/-- Linear-space lifting of `liftStepAction` on encoded actions. -/
private theorem liftStepAction_inSpace {Extra : Type} (encEx : Extra ↪ List Bool)
    {f : StepInput (KMPSState × Extra) → StepAction KMPSState}
    (hf : ComputableInSpaceWithOutput f (encStepInput (encProd eKMPSState encEx))
      (encStepAction eKMPSState)
      fun x => (encStepInput (encProd eKMPSState encEx) x).length) :
    ComputableInSpaceWithOutput (fun x => liftStepAction x.state.2 (f x))
      (encStepInput (encProd eKMPSState encEx))
      (encStepAction (encProd eKMPSState encEx))
      fun x => (encStepInput (encProd eKMPSState encEx) x).length := by
  let encP := encProd eKMPSState encEx
  let Bs : StepInput (KMPSState × Extra) → ℕ := fun x => (encStepInput encP x).length
  have hraw : ComputableInSpaceWithOutput (fun x => encStepAction eKMPSState (f x))
      (encStepInput encP) encBits Bs := hf.of_enc_eq fun _ => rfl
  have hbit (i : ℕ) : ComputableInSpaceWithOutput
      (fun x => (encStepAction eKMPSState (f x)).getD i false)
      (encStepInput encP) encBool Bs :=
    ComputableInSpaceWithOutput.budget_comp_linear (ComputableInSpaceWithOutput.bitsGetD false)
      (ComputableInSpaceWithOutput.budget_prod hraw (ComputableInSpaceWithOutput.budget_const i))
  have hbody : ComputableInSpaceWithOutput (fun x => (encStepAction eKMPSState (f x)).drop 6)
      (encStepInput encP) encBits Bs :=
    ComputableInSpaceWithOutput.budget_comp_linear (g := fun p : List Bool × ℕ => p.1.drop p.2)
      ComputableInSpaceWithOutput.bitsDrop
      (ComputableInSpaceWithOutput.budget_prod hraw (ComputableInSpaceWithOutput.budget_const 6))
  have hsnd : ComputableInSpaceWithOutput (fun x : StepInput (KMPSState × Extra) =>
      encEx x.state.2) (encStepInput encP) encBits Bs :=
    (ComputableInSpaceWithOutput.budget_comp_linear
      (ComputableInSpaceWithOutput.snd eKMPSState encEx)
      (computableInSpace_stepInput_state encP)).of_enc_eq fun _ => rfl
  have hpair : ComputableInSpaceWithOutput
      (fun x => encProd encBits encBits ((encStepAction eKMPSState (f x)).drop 6, encEx x.state.2))
      (encStepInput encP) encBits Bs :=
    (ComputableInSpaceWithOutput.budget_prod hbody hsnd).of_enc_eq fun _ => rfl
  have hcont : ComputableInSpaceWithOutput
      (fun x =>
        (encStepAction eKMPSState (f x)).getD 0 false ::
        (encStepAction eKMPSState (f x)).getD 1 false ::
        (encStepAction eKMPSState (f x)).getD 2 false ::
        (encStepAction eKMPSState (f x)).getD 3 false ::
        (encStepAction eKMPSState (f x)).getD 4 false ::
        (encStepAction eKMPSState (f x)).getD 5 false ::
        encProd encBits encBits ((encStepAction eKMPSState (f x)).drop 6, encEx x.state.2))
      (encStepInput encP) encBits Bs := by
    have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2
    have h3 := hbit 3; have h4 := hbit 4; have h5 := hbit 5
    space
  refine (ComputableInSpaceWithOutput.budget_ite (hbit 0) hcont hraw).of_enc_eq fun x => ?_
  cases hfx : f x with
  | halt b =>
    simp [liftStepAction, encStepAction, encBits_apply]
  | cont st' idir fl cdir =>
    simp only [liftStepAction, encStepAction, encBits_apply, Function.Embedding.coeFn_mk,
      List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero]
    rfl

/-- Linear-space projection of the `KMPSState` component from `StepInput (KMPSState × Extra)`. -/
theorem computableInSpace_kmpsExt_fst {Extra : Type} (encEx : Extra ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : StepInput (KMPSState × Extra) => x.state.1)
      (encStepInput (encProd eKMPSState encEx)) eKMPSState
      fun x => (encStepInput (encProd eKMPSState encEx) x).length :=
  ComputableInSpaceWithOutput.budget_comp_linear
    (ComputableInSpaceWithOutput.fst eKMPSState encEx)
    (computableInSpace_stepInput_state (encProd eKMPSState encEx))

/-- Linear-space projection of the `Extra` component from `StepInput (KMPSState × Extra)`. -/
theorem computableInSpace_kmpsExt_snd {Extra : Type} (encEx : Extra ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : StepInput (KMPSState × Extra) => x.state.2)
      (encStepInput (encProd eKMPSState encEx)) encEx
      fun x => (encStepInput (encProd eKMPSState encEx) x).length :=
  ComputableInSpaceWithOutput.budget_comp_linear
    (ComputableInSpaceWithOutput.snd eKMPSState encEx)
    (computableInSpace_stepInput_state (encProd eKMPSState encEx))

/-- Linear-space stationary `StepAction.cont` combinator for `KMPSState × Extra` solvers. -/
theorem computableInSpace_kmpsExt_cont {Extra : Type} (encEx : Extra ↪ List Bool)
    {f1 : StepInput (KMPSState × Extra) → KMPSState} {f2 : StepInput (KMPSState × Extra) → Extra}
    (hf1 : ComputableInSpaceWithOutput f1 (encStepInput (encProd eKMPSState encEx)) eKMPSState
      fun x => (encStepInput (encProd eKMPSState encEx) x).length)
    (hf2 : ComputableInSpaceWithOutput f2 (encStepInput (encProd eKMPSState encEx)) encEx
      fun x => (encStepInput (encProd eKMPSState encEx) x).length) :
    ComputableInSpaceWithOutput (fun x => StepAction.cont (f1 x, f2 x) .stay false .stay)
      (encStepInput (encProd eKMPSState encEx)) (encStepAction (encProd eKMPSState encEx))
      fun x => (encStepInput (encProd eKMPSState encEx) x).length :=
  computableInSpace_stepAction_cont_const (encProd eKMPSState encEx)
    (ComputableInSpaceWithOutput.budget_prod hf1 hf2) .stay false .stay

/-- Linear-space transition certificate for `kmpsExtMachine`: whenever `solveStep` runs in linear
space on `encStepInput (encProd eKMPSState encEx)`, the full lifted machine does as well. -/
theorem kmpsExtMachine_inSpace {k : ℕ} {State Extra : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (D_c : ℕ) (initEx : Extra) (encEx : Extra ↪ List Bool)
    {solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra)}
    (hsolve : ComputableInSpaceWithOutput solveStep
      (encStepInput (encProd eKMPSState encEx)) (encStepAction (encProd eKMPSState encEx))
      fun x => (encStepInput (encProd eKMPSState encEx) x).length) :
    ComputableInSpaceWithOutput (kmpsExtMachine M eS D_c initEx solveStep).step
      (encStepInput (encProd eKMPSState encEx)) (encStepAction (encProd eKMPSState encEx))
      fun x => (encStepInput (encProd eKMPSState encEx) x).length := by
  let encP := encProd eKMPSState encEx
  have hfst := computableInSpace_kmpsExt_fst encEx
  have hmode : ComputableInSpaceWithOutput
      (fun x : StepInput (KMPSState × Extra) => isKMPSExtSolverMode x.state.1)
      (encStepInput encP) encBool fun x => (encStepInput encP x).length := by
    space [isKMPSExtSolverMode]
  have hbase : ComputableInSpaceWithOutput
      (fun x : StepInput (KMPSState × Extra) =>
        liftStepAction x.state.2
          (kmpsGenBaseStep M eS D_c none ⟨x.state.1, x.inSym, x.catSym⟩))
      (encStepInput encP) (encStepAction encP) fun x => (encStepInput encP x).length :=
    liftStepAction_inSpace encEx
      (ComputableInSpaceWithOutput.budget_comp_linear
        (kmpsGenBaseStep_inSpace M eS D_c none (fun _ h => nomatch h))
        (kmpsExtInput_inSpace encEx))
  exact ComputableInSpaceWithOutput.budget_ite hmode hsolve hbase

/-! ### Encoding-length-bounded reachability and universal `KMPSGenReaches` lifting -/

/-- Lift a `CatalyticStepCfg KMPSState` into `CatalyticStepCfg (KMPSState × Extra)` with extra
state `ex`. -/
@[expose] def liftExtCfg {Extra : Type} {w : List Bool} (ex : Extra)
    (c : CatalyticStepCfg KMPSState w) : CatalyticStepCfg (KMPSState × Extra) w where
  state := c.state.map (·, ex)
  out := c.out
  inPos := c.inPos
  catTape := c.catTape
  catPos := c.catPos

/-- Running configuration of a `KMPSState × Extra` step machine with aligned physical heads. -/
@[expose] def extCfg {Extra : Type} (w : List Bool) (st : KMPSState) (ex : Extra)
    (hin : st.head.inPos < w.length + 2) (cat : List Bool) :
    CatalyticStepCfg (KMPSState × Extra) w :=
  liftExtCfg ex (kmpsCfg w st hin cat)

@[simp] theorem liftExtCfg_kmpsCfg {Extra : Type} (w : List Bool) (st : KMPSState) (ex : Extra)
    (hin : st.head.inPos < w.length + 2) (cat : List Bool) :
    liftExtCfg ex (kmpsCfg w st hin cat) = extCfg w st ex hin cat := rfl

/-- Encoding-length-bounded macro-step reachability for `CatalyticStepMachine (KMPSState × Extra)`:
tracks `(encProd eKMPSState encEx st).length ≤ L` and `0 ≤ catPos ≤ cTot` throughout. -/
@[expose] def KMPSExtReaches {Extra : Type} (encEx : Extra ↪ List Bool)
    (mach : CatalyticStepMachine (KMPSState × Extra)) (w : List Bool) (L cTot : ℕ)
    (c₁ c₂ : CatalyticStepCfg (KMPSState × Extra) w) : Prop :=
  ∃ T : ℕ,
    (mach.macroStep w)^[T] c₁ = c₂ ∧
    (∀ t < T, ∃ st, ((mach.macroStep w)^[t] c₁).state = some st ∧
      ((mach.macroStep w)^[t] c₁).out = none ∧
      (encProd eKMPSState encEx st).length ≤ L) ∧
    (∀ t ≤ T, 0 ≤ ((mach.macroStep w)^[t] c₁).catPos ∧
      ((mach.macroStep w)^[t] c₁).catPos ≤ cTot)

/-- Reflexivity of `KMPSExtReaches`. -/
theorem KMPSExtReaches.refl {Extra : Type} {encEx : Extra ↪ List Bool}
    {mach : CatalyticStepMachine (KMPSState × Extra)} {w : List Bool} {L cTot : ℕ}
    {c : CatalyticStepCfg (KMPSState × Extra) w}
    (h0 : 0 ≤ c.catPos) (h1 : c.catPos ≤ cTot) :
    KMPSExtReaches encEx mach w L cTot c c :=
  ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun t ht => by
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    exact ⟨h0, h1⟩⟩

/-- Single macro-step constructor for `KMPSExtReaches`. -/
theorem KMPSExtReaches.single {Extra : Type} {encEx : Extra ↪ List Bool}
    {mach : CatalyticStepMachine (KMPSState × Extra)} {w : List Bool} {L cTot : ℕ}
    {c₁ c₂ : CatalyticStepCfg (KMPSState × Extra) w} {st : KMPSState × Extra}
    (hstep : mach.macroStep w c₁ = c₂) (hst : c₁.state = some st) (hout : c₁.out = none)
    (hL : (encProd eKMPSState encEx st).length ≤ L)
    (h0 : 0 ≤ c₁.catPos) (h1 : c₁.catPos ≤ cTot)
    (h0' : 0 ≤ c₂.catPos) (h1' : c₂.catPos ≤ cTot) :
    KMPSExtReaches encEx mach w L cTot c₁ c₂ :=
  ⟨1, hstep, fun t ht => by
      have ht0 : t = 0 := Nat.lt_one_iff.mp ht
      subst ht0
      exact ⟨st, hst, hout, hL⟩,
    fun t ht => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact ⟨h0, h1⟩
      · simpa only [Function.iterate_one, hstep] using ⟨h0', h1'⟩⟩

/-- Single aligned solver step (`.cont (st', ex') .stay false .stay`) in `KMPSExtReaches`. -/
theorem KMPSExtReaches.singleSolver {k : ℕ} {State Extra : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {initEx : Extra} {encEx : Extra ↪ List Bool}
    {solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra)}
    {w cat : List Bool} {L cTot : ℕ} {st st' : KMPSState} {ex ex' : Extra}
    {hin : st.head.inPos < w.length + 2}
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : solveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ = .cont (st', ex') .stay false .stay)
    (hL : (encProd eKMPSState encEx (st, ex)).length ≤ L)
    (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos := by rfl)
    (hcat' : st'.head.catPos = st.head.catPos := by rfl) :
    KMPSExtReaches encEx (kmpsExtMachine M eS D_c initEx solveStep) w L cTot
      (extCfg w st ex hin cat) (extCfg w st' ex' (hin' ▸ hin) cat) := by
  have hms : (kmpsExtMachine M eS D_c initEx solveStep).macroStep w (extCfg w st ex hin cat) =
      extCfg w st' ex' (hin' ▸ hin) cat := by
    simp only [CatalyticStepMachine.macroStep, kmpsExtMachine, kmpsExtStep, extCfg, liftExtCfg,
      kmpsCfg, Option.map_some, hsol, ↓reduceIte, hstep, moveInputPos_stay, StepDir.toInt,
      Bool.false_eq_true, add_zero]
    congr 1
    · exact Fin.ext (by simp [hin'])
    · simp [hcat']
  exact KMPSExtReaches.single hms rfl rfl hL (Nat.cast_nonneg _) (Int.ofNat_le.mpr hcat)
    (Nat.cast_nonneg _) (Int.ofNat_le.mpr (hcat' ▸ hcat))

/-- Transitivity of `KMPSExtReaches`. -/
theorem KMPSExtReaches.trans {Extra : Type} {encEx : Extra ↪ List Bool}
    {mach : CatalyticStepMachine (KMPSState × Extra)} {w : List Bool} {L cTot : ℕ}
    {c₁ c₂ c₃ : CatalyticStepCfg (KMPSState × Extra) w}
    (h₁ : KMPSExtReaches encEx mach w L cTot c₁ c₂)
    (h₂ : KMPSExtReaches encEx mach w L cTot c₂ c₃) :
    KMPSExtReaches encEx mach w L cTot c₁ c₃ := by
  obtain ⟨T₁, he₁, hL₁, hp₁⟩ := h₁
  obtain ⟨T₂, he₂, hL₂, hp₂⟩ := h₂
  refine ⟨T₁ + T₂, by rw [Nat.add_comm, Function.iterate_add_apply, he₁, he₂],
    fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hlt : t < T₁
    · exact hL₁ t hlt
    · rw [show t = (t - T₁) + T₁ by omega, Function.iterate_add_apply, he₁]
      exact hL₂ (t - T₁) (by omega)
  · by_cases hle : t ≤ T₁
    · exact hp₁ t hle
    · rw [show t = (t - T₁) + T₁ by omega, Function.iterate_add_apply, he₁]
      exact hp₂ (t - T₁) (by omega)

/-- Any aligned solver mode is a fixed point of `(kmpsGenBaseMachine M eS D_c).macroStep w`. -/
private theorem kmpsGenBase_fixed_of_solverMode {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {w : List Bool} {c : CatalyticStepCfg KMPSState w} {st : KMPSState}
    (hst : c.state = some st) (hout : c.out = none) (hsol : isKMPSExtSolverMode st = true) :
    (kmpsGenBaseMachine M eS D_c).macroStep w c = c := by
  obtain ⟨hi, hc, hmode⟩ : st.head.inPos = st.head.tgtIn ∧ st.head.catPos = st.head.tgtCat ∧
      ((25 ≤ st.head.mode ∧ st.head.mode ≤ 32) ∨ (36 ≤ st.head.mode ∧ st.head.mode ≤ 39)) := by
    simpa [isKMPSExtSolverMode] using hsol
  have hstep : kmpsGenBaseStep M eS D_c none ⟨st, inputSymAt w c.inPos, c.catTape c.catPos⟩ =
      .cont st .stay false .stay := by
    have h0 : ¬ st.head.mode = 0 := by omega
    have h4 : ¬ st.head.mode ≤ 4 := by omega
    have h13 : ¬ st.head.mode ≤ 13 := by omega
    have h17 : ¬ st.head.mode ≤ 17 := by omega
    have h24 : ¬ st.head.mode ≤ 24 := by omega
    rcases hmode with ⟨_, h32⟩ | ⟨h36, h39⟩
    · simp [kmpsGenBaseStep, h0, hi, hc, h4, h13, h17, h24, h32]
    · have h32 : ¬ st.head.mode ≤ 32 := by omega
      have h35 : ¬ st.head.mode ≤ 35 := by omega
      simp [kmpsGenBaseStep, h0, hi, hc, h4, h13, h17, h24, h32, h35, h39]
  rcases c with ⟨state, out, inPos, catTape, catPos⟩
  dsimp only at hst hout
  subst hst
  subst hout
  simp only [CatalyticStepMachine.macroStep, kmpsGenBaseMachine, hstep, moveInputPos_stay,
    StepDir.toInt, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- Every `KMPSGenReaches` trace of `kmpsGenBaseMachine` admits a minimal step count `T₀` before
which no intermediate configuration enters an aligned solver mode. -/
theorem kmpsGenBase_det_trace {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {w : List Bool} {B cTot : ℕ} {c₁ c₂ : CatalyticStepCfg KMPSState w}
    (hgen : KMPSGenReaches (kmpsGenBaseMachine M eS D_c) w B cTot c₁ c₂) :
    let base := kmpsGenBaseMachine M eS D_c
    ∃ T₀ : ℕ,
      (base.macroStep w)^[T₀] c₁ = c₂ ∧
      (∀ t < T₀, ∃ st, ((base.macroStep w)^[t] c₁).state = some st ∧
        ((base.macroStep w)^[t] c₁).out = none ∧ st.Bounded B ∧
        isKMPSExtSolverMode st = false) ∧
      (∀ t ≤ T₀, 0 ≤ ((base.macroStep w)^[t] c₁).catPos ∧
        ((base.macroStep w)^[t] c₁).catPos ≤ cTot) := by
  classical
  intro base
  obtain ⟨T, hEnd, hRunB, hPos⟩ := hgen
  have hex : ∃ t, (base.macroStep w)^[t] c₁ = c₂ := ⟨T, hEnd⟩
  let T₀ := Nat.find hex
  have hT₀_end : (base.macroStep w)^[T₀] c₁ = c₂ := Nat.find_spec hex
  have hT₀_le : T₀ ≤ T := Nat.find_min' hex hEnd
  refine ⟨T₀, hT₀_end, fun t ht => ?_, fun t ht => hPos t (le_trans ht hT₀_le)⟩
  obtain ⟨st, hst, hout, hB⟩ := hRunB t (lt_of_lt_of_le ht hT₀_le)
  refine ⟨st, hst, hout, hB, ?_⟩
  cases hsol : isKMPSExtSolverMode st with
  | false => rfl
  | true =>
    exfalso
    have hfix := kmpsGenBase_fixed_of_solverMode (M := M) (eS := eS) (D_c := D_c) hst hout hsol
    have heq : (base.macroStep w)^[t] c₁ = c₂ := by
      have := Function.iterate_fixed hfix (T₀ - t)
      rw [← Function.iterate_add_apply, show T₀ - t + t = T₀ by omega, hT₀_end] at this
      exact this.symm
    exact Nat.find_min hex ht heq

/-- **Universal `KMPSGenReaches` lift**: every base trace of `kmpsGenBaseMachine` lifts into
`KMPSExtReaches` of `kmpsExtMachine` while preserving `ex : Extra` identically across every step. -/
private theorem KMPSExtReaches.ofGen {k : ℕ} {State Extra : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {initEx : Extra} {encEx : Extra ↪ List Bool}
    {solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra)}
    {w : List Bool} {B L cTot : ℕ} {c₁ c₂ : CatalyticStepCfg KMPSState w}
    (ex : Extra)
    (hL : ∀ st : KMPSState, st.Bounded B → (encProd eKMPSState encEx (st, ex)).length ≤ L)
    (hgen : KMPSGenReaches (kmpsGenBaseMachine M eS D_c) w B cTot c₁ c₂) :
    KMPSExtReaches encEx (kmpsExtMachine M eS D_c initEx solveStep) w L cTot
      (liftExtCfg ex c₁) (liftExtCfg ex c₂) := by
  let base := kmpsGenBaseMachine M eS D_c
  let extM := kmpsExtMachine M eS D_c initEx solveStep
  obtain ⟨T₀, hT₀_end, hRunB, hPos⟩ := kmpsGenBase_det_trace hgen
  have hstep_eq : ∀ t ≤ T₀,
      (extM.macroStep w)^[t] (liftExtCfg ex c₁) = liftExtCfg ex ((base.macroStep w)^[t] c₁) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨st, hst, _, _, hnotSol⟩ := hRunB t (by omega)
      set ct := (base.macroStep w)^[t] c₁
      dsimp only [CatalyticStepMachine.macroStep, liftExtCfg, extM, kmpsExtMachine, kmpsExtStep]
      rw [hst]
      dsimp only [Option.map_some]
      simp only [hnotSol, Bool.false_eq_true, ↓reduceIte]
      cases hact : kmpsGenBaseStep M eS D_c none
          ⟨st, inputSymAt w ct.inPos, ct.catTape ct.catPos⟩ <;>
        simp [base, kmpsGenBaseMachine, liftStepAction, hact]
  refine ⟨T₀, by rw [hstep_eq T₀ le_rfl, hT₀_end], fun t ht => ?_, fun t ht => ?_⟩
  · rw [hstep_eq t ht.le]
    obtain ⟨st, hst, hout, hB, _⟩ := hRunB t ht
    exact ⟨(st, ex), by dsimp only [liftExtCfg]; rw [hst]; rfl, hout, hL st hB⟩
  · rw [hstep_eq t ht]
    exact hPos t ht

/-! ### Lifted matrix-entry query, `s'`-loop driver, and `CSPACE` compilation -/

/-- Lifted on-the-fly matrix-entry oracle (`mode 18 → 27`): evaluates
`ptmTreeMatrix M eS w s' c (catSlice cat actOff c) K u v`, restores `cat` bit-for-bit, and
preserves `ex : Extra` identically. -/
theorem reaches_ext_queryEntry {k : ℕ} {State Extra : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {initEx : Extra} {encEx : Extra ↪ List Bool}
    {solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra)}
    {w cat : List Bool} {s' c B L cTot : ℕ} (st : KMPSState) (ex : Extra)
    (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s' c st.params B)
    (hmode : st.head.mode = 18)
    (hu : st.query.u ≤ st.params.kThr) (hv : st.query.v ≤ st.params.kThr)
    (hsmall : ((ptmForest M eS w s' c).treeFinset
      (catSlice cat st.comp.actOff c)).card < st.params.kThr)
    (hoffB : st.comp.actOff + c ≤ B) (hoffC : st.comp.actOff + c ≤ cTot)
    (hB : st.Bounded B)
    (hL : ∀ st' : KMPSState, st'.Bounded B → (encProd eKMPSState encEx (st', ex)).length ≤ L)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let σ := catSlice cat st.comp.actOff c
    let entry := ptmTreeMatrix M eS w s' c σ st.params.kThr
      ⟨st.query.u, Nat.lt_succ_of_le hu⟩ ⟨st.query.v, Nat.lt_succ_of_le hv⟩
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧ q'.val = entry ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 27, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
      KMPSExtReaches encEx (kmpsExtMachine M eS D_c initEx solveStep) w L cTot
        (extCfg w st ex hin cat) (extCfg w st' ex hin' cat) ∧ st'.Bounded B := by
  obtain ⟨inP', catP', q', tr', hin', hcat', hval, hr, hB'⟩ :=
    reaches_queryEntry_gen (isKMPSGenLoopMachine_kmpsGenBaseMachine M eS D_c).toIsKMPSCoreMachine
      st cat hlenCat hp hmode hu hv hsmall hoffB hoffC hB hin htgtIn hcat htgtCat
  exact ⟨inP', catP', q', tr', hin', hcat', hval, KMPSExtReaches.ofGen ex hL hr, hB'⟩

/-- Update `st.head` with aligned `(mode, inPos, catPos)` and fresh `(query, tour)`. -/
@[expose] def KMPSState.atMode (st : KMPSState) (m inP catP : ℕ)
    (q : KMPSQuery) (tr : KMPSTour) : KMPSState :=
  { st with
    head := { st.head with mode := m, inPos := inP, tgtIn := inP, catPos := catP, tgtCat := catP },
    query := q, tour := tr }

@[simp] theorem KMPSState.atMode_head (st : KMPSState) (m inP catP : ℕ) (q : KMPSQuery)
    (tr : KMPSTour) :
    (st.atMode m inP catP q tr).head =
      { st.head with mode := m, inPos := inP, tgtIn := inP, catPos := catP, tgtCat := catP } := rfl

@[simp] theorem KMPSState.atMode_params (st : KMPSState) (m inP catP : ℕ) (q : KMPSQuery)
    (tr : KMPSTour) : (st.atMode m inP catP q tr).params = st.params := rfl

@[simp] theorem KMPSState.atMode_comp (st : KMPSState) (m inP catP : ℕ) (q : KMPSQuery)
    (tr : KMPSTour) : (st.atMode m inP catP q tr).comp = st.comp := rfl

@[simp] theorem KMPSState.atMode_stream (st : KMPSState) (m inP catP : ℕ) (q : KMPSQuery)
    (tr : KMPSTour) : (st.atMode m inP catP q tr).stream = st.stream := rfl

@[simp] theorem KMPSState.atMode_query (st : KMPSState) (m inP catP : ℕ) (q : KMPSQuery)
    (tr : KMPSTour) : (st.atMode m inP catP q tr).query = q := rfl

@[simp] theorem KMPSState.atMode_tour (st : KMPSState) (m inP catP : ℕ) (q : KMPSQuery)
    (tr : KMPSTour) : (st.atMode m inP catP q tr).tour = tr := rfl

@[simp] theorem KMPSState.atMode_atMode (st : KMPSState) (m₁ i₁ c₁ m₂ i₂ c₂ : ℕ)
    (q₁ q₂ : KMPSQuery) (tr₁ tr₂ : KMPSTour) :
    (st.atMode m₁ i₁ c₁ q₁ tr₁).atMode m₂ i₂ c₂ q₂ tr₂ = st.atMode m₂ i₂ c₂ q₂ tr₂ := rfl

/-- Updating `st.head` with aligned `inPos`/`catPos` and unchanged `query`/`tour` equals
updating only `st.head.mode`. -/
theorem KMPSState.with_head_same (st : KMPSState) (m : ℕ)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat) :
    st.atMode m st.head.inPos st.head.catPos st.query st.tour =
      { st with head := { st.head with mode := m } } := by
  rcases st with ⟨⟨md, i0, c0, ti0, tc0⟩, p0, cp0, tr0, bs0, q0, sr0, pw0, rp0⟩
  dsimp only at hi hc; subst hi; subst hc; rfl

/-- Updating `st.head` with the same `mode`, aligned `inPos`/`catPos`, and unchanged
`query`/`tour` leaves `st` unchanged. -/
theorem KMPSState.with_head_eq_self (st : KMPSState) {m : ℕ}
    (hm : st.head.mode = m) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) :
    st.atMode m st.head.inPos st.head.catPos st.query st.tour = st := by
  rcases st with ⟨⟨md, i0, c0, ti0, tc0⟩, p0, cp0, tr0, bs0, q0, sr0, pw0, rp0⟩
  dsimp only at hm hi hc; subst hm; subst hi; subst hc; rfl

/-- Congruence of `extCfg` under equality of the underlying `KMPSState`. -/
theorem extCfg_congr_state {Extra : Type} {w : List Bool} {s₁ s₂ : KMPSState}
    (h : s₁ = s₂) (ex : Extra) (hin₁ : s₁.head.inPos < w.length + 2)
    (hin₂ : s₂.head.inPos < w.length + 2) (cat : List Bool) :
    extCfg w s₁ ex hin₁ cat = extCfg w s₂ ex hin₂ cat := by
  subst h; rfl

/-- Lifted on-the-fly submatrix query (`mode 18 → 27`) evaluating
`ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr u v` with `ex : Extra` preserved. -/
theorem reaches_ext_querySub {k : ℕ} {State Extra : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {initEx : Extra} {encEx : Extra ↪ List Bool}
    {solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (st : KMPSState) (ex : Extra) (u v : Fin p.kThr)
    (hlenCat : cat.length = cTot) (hp : KMPSCoreParamsOk M eS w s' c p B)
    (hstp : st.params = p) (hoff : st.comp.actOff = actOff) (hmode : st.head.mode = 18)
    (hu : st.query.u = u.val) (hv : st.query.v = v.val)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice cat actOff c)).card < p.kThr)
    (hoffB : actOff + c ≤ B) (hoffC : actOff + c ≤ cTot) (hB : st.Bounded B)
    (hL : ∀ st' : KMPSState, st'.Bounded B → (encProd eKMPSState encEx (st', ex)).length ≤ L)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      q'.val = ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr u v ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 27, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
      KMPSExtReaches encEx (kmpsExtMachine M eS D_c initEx solveStep) w L cTot
        (extCfg w st ex hin cat) (extCfg w st' ex hin' cat) ∧ st'.Bounded B := by
  obtain ⟨inP', catP', q', tr', hin', hcat', hval, hr, hB'⟩ :=
    reaches_ext_queryEntry (M := M) (eS := eS) (D_c := D_c) (initEx := initEx)
      (encEx := encEx) (solveStep := solveStep) st ex hlenCat (hstp.symm ▸ hp) hmode
      (by rw [hu, hstp]; exact u.isLt.le) (by rw [hv, hstp]; exact v.isLt.le)
      (by simpa only [hstp, hoff] using hsmall) (by simpa only [hoff] using hoffB)
      (by simpa only [hoff] using hoffC) hB hL hin htgtIn hcat htgtCat
  have hcast : ∀ (K₁ K₂ : ℕ) (hK : K₁ = K₂) (u0 v0 : ℕ) (a b : Fin K₂)
      (hu0 : u0 = a.val) (hv0 : v0 = b.val),
      ptmTreeMatrix M eS w s' c (catSlice cat st.comp.actOff c) K₁
        ⟨u0, by omega⟩ ⟨v0, by omega⟩ =
      ptmTreeSub M eS w s' c (catSlice cat actOff c) K₂ a b := by
    rintro _ _ rfl _ _ a b rfl rfl; rw [hoff]; rfl
  exact ⟨inP', catP', q', tr', hin', hcat',
    hval.trans (hcast st.params.kThr p.kThr (congrArg KMPSParams.kThr hstp)
      st.query.u st.query.v u v hu hv), hr, hB'⟩

/-- Lifted on-the-fly accept-vector query (`mode 18 → 27`) evaluating
`ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr u` with `ex : Extra` preserved. -/
theorem reaches_ext_queryAccept {k : ℕ} {State Extra : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {initEx : Extra} {encEx : Extra ↪ List Bool}
    {solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra)}
    {w cat : List Bool} {s' c B L cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (st : KMPSState) (ex : Extra) (u : Fin p.kThr)
    (hlenCat : cat.length = cTot) (hp : KMPSCoreParamsOk M eS w s' c p B)
    (hstp : st.params = p) (hoff : st.comp.actOff = actOff) (hmode : st.head.mode = 18)
    (hu : st.query.u = u.val) (hv : st.query.v = p.kThr)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice cat actOff c)).card < p.kThr)
    (hoffB : actOff + c ≤ B) (hoffC : actOff + c ≤ cTot) (hB : st.Bounded B)
    (hL : ∀ st' : KMPSState, st'.Bounded B → (encProd eKMPSState encEx (st', ex)).length ≤ L)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      q'.val = ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr u ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 27, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
      KMPSExtReaches encEx (kmpsExtMachine M eS D_c initEx solveStep) w L cTot
        (extCfg w st ex hin cat) (extCfg w st' ex hin' cat) ∧ st'.Bounded B := by
  obtain ⟨inP', catP', q', tr', hin', hcat', hval, hr, hB'⟩ :=
    reaches_ext_queryEntry (M := M) (eS := eS) (D_c := D_c) (initEx := initEx)
      (encEx := encEx) (solveStep := solveStep) st ex hlenCat (hstp.symm ▸ hp) hmode
      (by rw [hu, hstp]; exact u.isLt.le) (by rw [hv, hstp])
      (by simpa only [hstp, hoff] using hsmall) (by simpa only [hoff] using hoffB)
      (by simpa only [hoff] using hoffC) hB hL hin htgtIn hcat htgtCat
  have hcast : ∀ (K₁ K₂ : ℕ) (hK : K₁ = K₂) (u0 v0 : ℕ) (a : Fin K₂)
      (hu0 : u0 = a.val) (hv0 : v0 = K₂),
      ptmTreeMatrix M eS w s' c (catSlice cat st.comp.actOff c) K₁
        ⟨u0, by omega⟩ ⟨v0, by omega⟩ =
      ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) K₂ a := by
    rintro _ _ rfl _ _ a rfl rfl; rw [hoff]; rfl
  exact ⟨inP', catP', q', tr', hin', hcat',
    hval.trans (hcast st.params.kThr p.kThr (congrArg KMPSParams.kThr hstp)
      st.query.u st.query.v u hu hv), hr, hB'⟩

/-- Linear-in-`s(n)` bit-length bound for the uniform register bound
`D_c * (c n + 1) + kmpsGenRegBound k cardS n (s n) (c n)`. -/
theorem kmpsGen_encNat_regBound_le (k cardS : ℕ) {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (haddr : ∀ n, c n ≤ 2 ^ s n) :
    ∃ C_B : ℕ, ∀ n,
      (encNat (kmpsGenCatFactor k cardS * (c n + 1) +
        kmpsGenRegBound k cardS n (s n) (c n))).length ≤ C_B * (s n + 1) + 1 := by
  obtain ⟨Creg, hCreg⟩ := kmpsGenRegBound_le_two_pow k cardS
  let D_c := kmpsGenCatFactor k cardS
  refine ⟨max (D_c + 2) Creg + 4, fun n => ?_⟩
  have h1 : D_c * (c n + 1) ≤ 2 ^ ((D_c + 2) * (s n + 1)) := kmpsGenCatFactor_addr D_c haddr n
  have h2 : kmpsGenRegBound k cardS n (s n) (c n) ≤ 2 ^ (Creg * (s n + 1)) :=
    hCreg (hlog n) le_rfl (haddr n)
  have hmax1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    (Nat.mul_le_mul_right (s n + 1) (le_max_left (D_c + 2) Creg))
  have hmax2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    (Nat.mul_le_mul_right (s n + 1) (le_max_right (D_c + 2) Creg))
  have hpow : 2 * 2 ^ (max (D_c + 2) Creg * (s n + 1)) ≤
      2 ^ ((max (D_c + 2) Creg + 4) * (s n + 1)) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hlt : 2 ^ ((max (D_c + 2) Creg + 4) * (s n + 1)) <
      2 ^ ((max (D_c + 2) Creg + 4) * (s n + 1) + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [length_encNat_eq_size]
  dsimp only [D_c] at h1 hmax1 hmax2 hpow hlt ⊢
  exact Nat.size_le.mpr (by omega)

/-- Linear-in-`s` upper bound on `dPow` across all candidate windows `s' ≤ s`. -/
theorem kmpsGenParams_dPow_le {k cardS n s' s c ic : ℕ}
    (hlog : Nat.log2 n ≤ s) (hs' : s' ≤ s) (hc : c ≤ 2 ^ s) :
    (kmpsGenParams k cardS n s' c ic).dPow ≤ 2 * (kmpsGenBConst k cardS * (s + 1)) + 4 := by
  have hb := kmpsGenParams_b_le (k := k) (cardS := cardS) (ic := ic) hlog hs' hc
  change Nat.clog 2 (2 ^ (2 * (kmpsGenParams k cardS n s' c ic).b) + 1) ≤ _
  have hle : 2 ^ (2 * (kmpsGenParams k cardS n s' c ic).b) + 1 ≤
      2 ^ (2 * (kmpsGenParams k cardS n s' c ic).b + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (2 * (kmpsGenParams k cardS n s' c ic).b); omega
  have hcl := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
  omega

/-- For `kmpsGenParams`, `kThr ≤ 2 ^ dPow`. -/
theorem kmpsGenParams_kThr_le_two_pow_dPow (k cardS n s' c ic : ℕ) :
    (kmpsGenParams k cardS n s' c ic).kThr ≤
      2 ^ (kmpsGenParams k cardS n s' c ic).dPow := by
  have hle := Nat.le_pow_clog (by decide : 1 < 2) ((kmpsGenParams k cardS n s' c ic).kThr + 1)
  change (kmpsGenParams k cardS n s' c ic).kThr ≤
    2 ^ Nat.clog 2 ((kmpsGenParams k cardS n s' c ic).kThr + 1)
  omega

/-- End-to-end `s'`-enumeration driver for `kmpsExtMachine`: lifts any `mode 36 → 51` solver
(entering and exiting with `ex = initEx`) into a complete halting, catalyst-restoring run from
`(kmpsExtMachine ...).initCfg w τ`. -/
theorem reaches_ext_genSLoop {k : ℕ} {State Extra : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {initEx : Extra} {encEx : Extra ↪ List Bool}
    {solveStep : StepInput (KMPSState × Extra) → StepAction (KMPSState × Extra)}
    {w τ : List Bool} {s c B L : ℕ} {outBit : Bool}
    (hlenτ : τ.length = kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hlog : Nat.log2 w.length ≤ c) (hsc : s ≤ c)
    (hB : kmpsGenCatFactor k (Fintype.card State) * (c + 1) +
      kmpsGenRegBound k (Fintype.card State) w.length s c ≤ B)
    (hL : ∀ st : KMPSState, st.Bounded B → (encProd eKMPSState encEx (st, initEx)).length ≤ L)
    (hval : ∀ τAct : List Bool, τAct.length = c → ∃ T, CatalyticPTMValid M w τAct s c T)
    (hSolve : ∀ (s' : ℕ), s' ≤ s →
      ∀ (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2) (catMid : List Bool)
        (T : ℕ)
        (hvalMid : CatalyticPTMValid M w (List.ofFn (catSlice catMid st36.comp.actOff c)) s c T)
        (iStart : Fin st36.params.kThr) (tStart : ℕ),
        catMid.length = kmpsGenCatFactor k (Fintype.card State) * (c + 1) → st36.head.mode = 36 →
        st36.head.inPos = st36.head.tgtIn → st36.head.catPos = st36.head.tgtCat →
        st36.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1) →
        st36.params = kmpsGenParams k (Fintype.card State) w.length s' c
          (initCleanCode (k := k) eS w.length s' c M.initial) →
        st36.comp.actOff + c ≤ st36.params.extraBase →
        st36.stream.iStart = iStart.val → st36.stream.tBit = true → st36.Bounded B →
        ((ptmForest M eS w s' c).treeFinset (catSlice catMid st36.comp.actOff c)).card <
          st36.params.kThr →
        tStart < 2 * ((ptmForest M eS w s' c).treeFinset
          (catSlice catMid st36.comp.actOff c)).card →
        (ptmForest M eS w s' c).tourNext^[tStart]
            ((none, catSlice catMid st36.comp.actOff c), true) =
          (encodeVertex eS
            (catalyticInitNTM M.toNTM w (List.ofFn (catSlice catMid st36.comp.actOff c)))
            (cleanInWindow_init M.toNTM w (List.ofFn (catSlice catMid st36.comp.actOff c)) s')
            (hvalMid.1 []).2, true) →
        (ptmForest M eS w s' c).enterCount
            ((none, catSlice catMid st36.comp.actOff c), true) tStart = iStart.val →
        ∃ (in2 cat2Pos : ℕ) (ans' : Bool) (tr2 : KMPSTour) (q2 : KMPSQuery)
          (sr2 : KMPSStream) (pw2 : KMPSPow) (rp2 : KMPSRip) (hin2 : in2 < w.length + 2),
          cat2Pos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1) ∧
          (sr2.tBit = true → ans' = outBit) ∧ (s' = s → sr2.tBit = true) ∧
          let st51 : KMPSState :=
            { st36 with
              head := { st36.head with
                mode := 51, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
              comp := { st36.comp with ans := ans' },
              tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 }
          KMPSExtReaches encEx
            (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) initEx solveStep)
            w L (kmpsGenCatFactor k (Fintype.card State) * (c + 1))
            (extCfg w st36 initEx hin36 catMid) (extCfg w st51 initEx hin2 catMid) ∧
          st51.Bounded B) :
    let D_c := kmpsGenCatFactor k (Fintype.card State)
    let cTot := D_c * (c + 1)
    ∃ (inP : Fin (w.length + 2)) (catP : ℕ),
      catP ≤ cTot ∧
      KMPSExtReaches encEx (kmpsExtMachine M eS D_c initEx solveStep) w L cTot
        ((kmpsExtMachine M eS D_c initEx solveStep).initCfg w τ)
        { state := none, out := some outBit, inPos := inP,
          catTape := catalyticTape τ, catPos := (catP : ℤ) } := by
  intro D_c cTot
  let extM := kmpsExtMachine M eS D_c initEx solveStep
  let R : ℕ → CatalyticStepCfg KMPSState w → CatalyticStepCfg KMPSState w → Prop :=
    fun _ c₁ c₂ => KMPSExtReaches encEx extM w L cTot (liftExtCfg initEx c₁) (liftExtCfg initEx c₂)
  obtain ⟨_, inP, catP, _, hcatP, hr⟩ :=
    reaches_genSLoop (isKMPSGenLoopMachine_kmpsGenBaseMachine M eS D_c) (qStep := 0)
      (outBit := outBit) hlenτ hlog hsc hB hval R
      (fun h => KMPSExtReaches.ofGen initEx hL h)
      (fun h1 h2 => h1.trans h2)
      (fun s' hs' st36 hin36 catMid T hvalMid iStart tStart hlenM hm36 hi36 hc36 hcp36 hp36 hex36
          his36 ht36 hB36 hsmM htStart heqStart hcntStart => by
        obtain ⟨in2, cat2Pos, ans', tr2, q2, sr2, pw2, rp2, hin2, hcat2, hans, hsT, hrSol, hB51⟩ :=
          hSolve s' hs' st36 hin36 catMid T hvalMid iStart tStart hlenM hm36 hi36 hc36 hcp36 hp36
            hex36 his36 ht36 hB36 hsmM htStart heqStart hcntStart
        exact ⟨0, in2, cat2Pos, ans', tr2, q2, sr2, pw2, rp2, hin2, le_rfl, hcat2, hans, hsT,
          hrSol, hB51⟩)
  exact ⟨inP, catP, hcatP, hr⟩

/-- Compile any `KMPSExtReaches`-verified `CatalyticStepMachine (KMPSState × Extra)` into
`Cslib.Complexity.CSPACE` for any clean-space envelope `sSim` dominating `D * (L n + 1)`. -/
theorem kmpsExtMachine_mem_CSPACE {α Extra : Type} {enc : α ↪ List Bool}
    (encEx : Extra ↪ List Bool) (mach : CatalyticStepMachine (KMPSState × Extra))
    {A : Set α} {L cTot : ℕ → ℕ}
    (hstep : ComputableInSpaceWithOutput mach.step
      (encStepInput (encProd eKMPSState encEx)) (encStepAction (encProd eKMPSState encEx))
      fun x => (encStepInput (encProd eKMPSState encEx) x).length)
    (hreach : ∀ (a : α) (τ : List Bool), τ.length = cTot (enc a).length →
      ∃ (inP : Fin ((enc a).length + 2)) (catP : ℕ),
        catP ≤ cTot (enc a).length ∧
        KMPSExtReaches encEx mach (enc a) (L (enc a).length) (cTot (enc a).length)
          (mach.initCfg (enc a) τ)
          { state := none, out := some (open scoped Classical in decide (a ∈ A)),
            inPos := inP, catTape := catalyticTape τ, catPos := (catP : ℤ) }) :
    ∃ D : ℕ, ∀ (sSim : ℕ → ℕ), (∀ n, D * (L n + 1) ≤ sSim n) → (∀ n, cTot n ≤ 2 ^ sSim n) →
      A ∈ CSPACE enc sSim cTot := by
  obtain ⟨D, _, _, _, K, State, hFin, tm, htm⟩ :=
    mach.exists_decider_in_time_and_space (encS := encProd eKMPSState encEx) hstep
  refine ⟨D, fun sSim hsSim haddr => ⟨haddr, K, State, hFin, tm, fun a τ hlen => ?_⟩⟩
  obtain ⟨inP, catP, _, T, hEnd, hRun, hPos⟩ := hreach a τ hlen
  obtain ⟨hclean, hcat, Ttm, _, hhalt, hrest, hout⟩ :=
    htm (enc := enc) (A := A) L cTot a τ hlen T
      (fun t ht st hst => by
        obtain ⟨st', hst', _, hlen'⟩ := hRun t ht
        exact Option.some.inj (hst'.symm.trans hst) ▸ hlen')
      (fun t ht => ⟨by linarith [(hPos t ht.le).1], (hPos t ht.le).2⟩)
      (by rw [hEnd]) (by rw [hEnd])
  refine ⟨fun t i => (hclean t i).trans (hsSim (enc a).length), hcat, Ttm, hhalt, hrest, hout⟩

/-- Compile any `KMPSExtReaches`-verified quadratic-envelope `CatalyticStepMachine`
(with `L n ≤ A_L * (s n + 1) ^ 2` and `cTot n = D_c * (c n + 1)`) into
`CSPACE enc (fun n => D * (s n + 1) ^ 2) (fun n => D_c * (c n + 1))`. -/
theorem kmpsExtMachine_mem_CSPACE_sq {α Extra : Type} {enc : α ↪ List Bool}
    (encEx : Extra ↪ List Bool) (mach : CatalyticStepMachine (KMPSState × Extra))
    {A : Set α} {s c L : ℕ → ℕ} {D_c A_L : ℕ}
    (haddr : ∀ n, c n ≤ 2 ^ s n)
    (hL : ∀ n, L n + 1 ≤ A_L * (s n + 1) ^ 2)
    (hstep : ComputableInSpaceWithOutput mach.step
      (encStepInput (encProd eKMPSState encEx)) (encStepAction (encProd eKMPSState encEx))
      fun x => (encStepInput (encProd eKMPSState encEx) x).length)
    (hreach : ∀ (a : α) (τ : List Bool), τ.length = D_c * (c (enc a).length + 1) →
      ∃ (inP : Fin ((enc a).length + 2)) (catP : ℕ),
        catP ≤ D_c * (c (enc a).length + 1) ∧
        KMPSExtReaches encEx mach (enc a) (L (enc a).length) (D_c * (c (enc a).length + 1))
          (mach.initCfg (enc a) τ)
          { state := none, out := some (open scoped Classical in decide (a ∈ A)),
            inPos := inP, catTape := catalyticTape τ, catPos := (catP : ℤ) }) :
    ∃ D : ℕ, A ∈ CSPACE enc (fun n => D * (s n + 1) ^ 2) (fun n => D_c * (c n + 1)) := by
  obtain ⟨D0, hD0⟩ := kmpsExtMachine_mem_CSPACE (enc := enc) (A := A) (L := L)
    (cTot := fun n => D_c * (c n + 1)) encEx mach hstep hreach
  let D_final := D0 * A_L + D_c + 2
  refine ⟨D_final, hD0 (fun n => D_final * (s n + 1) ^ 2) (fun n => ?_) (fun n => ?_)⟩
  · have := hL n; dsimp only [D_final]; nlinarith
  · have hsq : s n + 1 ≤ (s n + 1) ^ 2 := by nlinarith
    have hexp : (D_c + 2) * (s n + 1) ≤ D_final * (s n + 1) ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D_final]; omega) hsq
    exact (kmpsGenCatFactor_addr D_c haddr n).trans (Nat.pow_le_pow_right (by decide) hexp)

end Cslib.Complexity.CatalyticStep
