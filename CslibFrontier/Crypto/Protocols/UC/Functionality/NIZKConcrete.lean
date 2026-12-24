/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security for the UC Prover-Anonymous NIZK (`fnizk`)

This module gives **original library characterizations** (no cited theorem) over
`Game.IndistinguishableWithin` and `Game.SuccWithin` for the ideal concurrent prover-anonymous
NIZK functionality `fnizk` (`CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean`),
instantiated in the **statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; `Protocol.PolyBounded`,
`Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle and private-coin calls only,
with unbounded local computation and no running-time guarantees, `#6043`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.NIZKChallenge`,
  `Cslib.Crypto.Protocols.UC.NIZKSoundnessAdv`,
  `Cslib.Crypto.Protocols.UC.nizkSoundnessProgram`,
  `Cslib.Crypto.Protocols.UC.nizkSoundnessGame`: stateful two-stage adaptive UC ideal-soundness
  experiment querying verifier party `i₀`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fnizk_permuteEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fnizk_permuteEnv_indistinguishableWithin`: permuting party identities
  via `UC.permuteEnv` while fixing `C` yields exact equality of executions and zero distinguishing
  advantage in `Game.IndistinguishableWithin` over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.fnizk_soundnessProgram_support_false`,
  `Cslib.Crypto.Protocols.UC.fnizk_soundness_succWithin`: unconditional zero-error
  (`Game.SuccWithin ... Within (fun _ _ => 0)`) UC ideal soundness (witness existence under
  `NIZKState.Inv` via `NIZKState.Inv.extractable_of_verdict_true`, without an executable
  extractor) against arbitrary adversaries `A`, corruption sets `C`, verifier parties `i₀`, and
  `{Resource : Type*}`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* J. Groth, R. Ostrovsky, and A. Sahai, *Perfect Non-interactive Zero Knowledge for NP*
  (EUROCRYPT 2006 / J. ACM 59(3), 2012): multi-instance ideal $\mathcal{F}_{\mathrm{NIZK}}$
  background; the concrete UC port characterizations in this file are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Party-permutation indistinguishability for `fnizk` -/

/-- Executing `fnizk` against any adversary `A`, corruption set `C`, and environment `Z` gives
the exact same distribution after permuting party identities with any `σ` fixing `C`. -/
theorem exec_fnizk_permuteEnv_eq {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fnizk n R stmtBound witBound proofBound).toProtocol A C (permuteEnv σ Z) κ z =
      exec (fnizk n R stmtBound witBound proofBound).toProtocol A C Z κ z := by
  refine exec_ideal_permuteEnv_eq (fnizk n R stmtBound witBound proofBound) A C σ hC
    (NIZKState.mapClients σ) κ (by simp [fnizk, NIZKState.mapClients])
    (fun i x s => ?_) (fun q s => ?_) Z z
  · dsimp only [fnizk, StateT.run]
    rw [fnizkOnInput_client_mapClients R stmtBound witBound proofBound σ i x s, map_pure]
  · dsimp only [fnizk, StateT.run]
    rw [fnizkOnBackdoor_mapClients R witBound proofBound σ q s, map_pure]

/-- Concrete zero-error party-permutation indistinguishability for `fnizk` over arbitrary
resource predicates `Within` in `Game.IndistinguishableWithin`. -/
theorem fnizk_permuteEnv_indistinguishableWithin {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i) (z : List Bool)
    (Within : ℕ → Resource → Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ =>
        (exec (fnizk n R stmtBound witBound proofBound).toProtocol A C
          (permuteEnv σ Z) κ z).eval)
      (fun Z κ =>
        (exec (fnizk n R stmtBound witBound proofBound).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ _ Z _ =>
    congrArg ProbComp.eval (exec_fnizk_permuteEnv_eq R stmtBound witBound proofBound A C σ hC Z κ z)

/-! ### Unconditional concrete ideal soundness in `Game.SuccWithin` -/

/-- Phase-1 output of `NIZKSoundnessAdv`: challenge `(stmt, proof)` together with private
inter-phase state passed to `settle`. -/
structure NIZKChallenge (St : Type) : Type where
  /-- Challenge statement submitted to verifier `i₀`. -/
  stmt : List Bool
  /-- Candidate proof submitted to verifier `i₀`. -/
  proof : List Bool
  /-- Private inter-phase state carried from `submit` into `settle`. -/
  state : St
  deriving DecidableEq, Repr

/-- Stateful two-phase adaptive UC NIZK soundness adversary with inter-phase state type `St`:
first chooses a challenge `(stmt, proof)` and private state `st` after interacting with the
functionality, then receives `(st, stmt, proof, h)` and interacts with the protocol/backdoor after
honest verifier `i₀` registers verify handle `h`. -/
structure NIZKSoundnessAdv (n : ℕ) (AdvQ AdvR St : Type) : Type where
  /-- Phase 1: choose `(stmt, proof)` and private state `st` after arbitrary UC queries. -/
  submit : ℕ → List Bool →
    ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR) (NIZKChallenge St)
  /-- Phase 2: settle or manipulate the protocol state given `(st, stmt, proof, h)` once verify
  handle `h` is registered. -/
  settle : ℕ → List Bool → St → List Bool → List Bool → ℕ →
    ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR) Unit

/-- UC soundness experiment around verifier `i₀`: the adversary chooses `(stmt, pf, st)`, `i₀`
submits `.verify stmt pf`, the adversary settles `(st, stmt, pf, h)`, `i₀` polls `.pollVerify h`,
and the experiment outputs `true` iff `i₀` accepts `(stmt, pf)` despite `stmt` having no witness of
length at most `witBound κ` (if `i₀ ∈ C`, `corruptRouter` blocks `queryParty i₀` with `none`, so
the experiment immediately outputs `false`). -/
@[expose] noncomputable def nizkSoundnessProgram {n : ℕ} {AdvQ AdvR St : Type}
    (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (i₀ : Fin (n + 1)) (κ : ℕ) (z : List Bool) (adv : NIZKSoundnessAdv n AdvQ AdvR St) :
    ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR) Bool := do
  let c ← adv.submit κ z
  let out ← queryParty i₀ (.verify c.stmt c.proof)
  match out with
  | some (.verifyHandle h) =>
    adv.settle κ z c.state c.stmt c.proof h
    let ver ← queryParty i₀ (.pollVerify h)
    match ver with
    | some (.verified true) =>
      letI := Classical.propDecidable
      return decide (¬ ∃ w, w.length ≤ witBound κ ∧ R κ c.stmt w = true)
    | _ => return false
  | _ => return false

/-- Evaluated UC soundness game for an arbitrary NIZK protocol `π`. -/
@[expose] noncomputable def nizkSoundnessGame {n : ℕ} {NetQ NetR AdvQ AdvR St : Type}
    (π : Protocol (n + 1) NIZKInput NIZKOutput NetQ NetR)
    (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NetQ NetR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (i₀ : Fin (n + 1)) (z : List Bool)
    (adv : NIZKSoundnessAdv n AdvQ AdvR St) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (nizkSoundnessProgram R witBound i₀ κ z adv)).eval

private def SoundTraceInv {n : ℕ} (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (κ : ℕ) (i₀ : Fin (n + 1)) (h : ℕ) (stmt : List Bool) (s : NIZKState n) : Prop :=
  s.Inv R witBound ∧ s.secParam = κ ∧ s.VerifyEntryOK R witBound κ i₀ h stmt

/-- Every supported output of `nizkSoundnessProgram` against `fnizk` and any verifier `i₀`
is `false`. -/
theorem fnizk_soundnessProgram_support_false {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR St : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (i₀ : Fin (n + 1)) (z : List Bool)
    (adv : NIZKSoundnessAdv n AdvQ AdvR St) (κ : ℕ) {b : Bool}
    (hb : b ∈ (nizkSoundnessGame (fnizk n R stmtBound witBound proofBound).toProtocol
      R witBound A C i₀ z adv κ).support) :
    b = false := by
  let F := fnizk n R stmtBound witBound proofBound
  obtain ⟨st₀, stFin, hs₀, _, hrun⟩ := mem_support_execMachine_run_ideal_of_init_pure rfl hb
  supp_cases hrun [nizkSoundnessProgram, Machine.runFrom_bind, Machine.closeEval_bind]
    with ⟨⟨c, st₁⟩, hsub, ⟨out, st₂⟩, hver, hafter⟩
  have hInv₁ : st₁.2.Inv R witBound ∧ st₁.2.secParam = κ :=
    execMachine_ideal_inv_of_pure F A κ C (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun s => s.Inv R witBound ∧ s.secParam = κ)
      (fun j x s ⟨hI, hs⟩ => ⟨hI.onInput j x, (fnizkOnInput_secParam _ _ _ _ j x s).trans hs⟩)
      (fun q s ⟨hI, hs⟩ => ⟨hI.onBackdoor q, (fnizkOnBackdoor_secParam _ _ _ q s).trans hs⟩)
      (adv.submit κ z) (hs₀ ▸ ⟨NIZKState.inv_init R witBound κ, rfl⟩) hsub
  by_cases hi₀ : i₀ ∈ C
  · obtain ⟨rfl, _⟩ := mem_support_execMachine_queryParty_of_mem hi₀ hver
    supp_cases hafter [Machine.runFrom_pure, Machine.closeEval_pure]
    rfl
  · obtain ⟨rfl, _, hst₂⟩ := mem_support_execMachine_ideal_queryParty_of_pure hi₀
      (r := (fnizkOnInput R stmtBound witBound proofBound i₀ (.verify c.stmt c.proof) st₁.2).1)
      (s' := (fnizkOnInput R stmtBound witBound proofBound i₀ (.verify c.stmt c.proof) st₁.2).2)
      rfl hver
    by_cases hlen : (decide (c.stmt.length ≤ stmtBound st₁.2.secParam) &&
        decide (c.proof.length ≤ proofBound st₁.2.secParam)) = true
    · simp only [fnizkOnInput, hlen, ↓reduceIte] at hst₂ hafter
      supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind]
        with ⟨⟨_, st₃⟩, hsettle, ⟨ver, st₄⟩, hpollEq, hfin⟩
      have hi := hInv₁.1.onInput (stmtBound := stmtBound) (proofBound := proofBound)
        i₀ (.verify c.stmt c.proof)
      simp only [fnizkOnInput, hlen, ↓reduceIte] at hi
      have hSound₃ :
          SoundTraceInv R witBound κ i₀ (st₁.2.partyVerifyEntries i₀).length c.stmt st₃.2 :=
        execMachine_ideal_inv_of_pure F A κ C (fun _ _ _ => rfl) (fun _ _ => rfl)
          (SoundTraceInv R witBound κ i₀ (st₁.2.partyVerifyEntries i₀).length c.stmt)
          (fun j x s hs => ⟨hs.1.onInput j x, (fnizkOnInput_secParam _ _ _ _ j x s).trans hs.2.1,
            hs.2.2.onInput j x⟩)
          (fun q s hs => ⟨hs.1.onBackdoor q, (fnizkOnBackdoor_secParam _ _ _ q s).trans hs.2.1,
            hs.2.2.onBackdoor hs.1 hs.2.1 q⟩)
          (adv.settle κ z c.state c.stmt c.proof (st₁.2.partyVerifyEntries i₀).length)
          (hst₂ ▸ ⟨hi, hInv₁.2, { owner := i₀, phase := .pending c.stmt c.proof },
            NIZKState.partyVerifyEntries_append_self st₁.2 i₀ (.pending c.stmt c.proof), rfl⟩)
          hsettle
      rcases hSound₃ with ⟨_, _, e, he, hph⟩
      obtain ⟨rfl, _⟩ := mem_support_execMachine_ideal_queryParty_of_pure hi₀
        (r := (fnizkOnInput R stmtBound witBound proofBound i₀
          (.pollVerify (st₁.2.partyVerifyEntries i₀).length) st₃.2).1)
        (s' := (fnizkOnInput R stmtBound witBound proofBound i₀
          (.pollVerify (st₁.2.partyVerifyEntries i₀).length) st₃.2).2) rfl hpollEq
      simp only [fnizkOnInput, he] at hfin
      cases hpe : e.phase with
      | pending _ _ =>
        simp only [hpe] at hfin
        supp_cases hfin [Machine.runFrom_pure, Machine.closeEval_pure]
        rfl
      | settled ok =>
        simp only [hpe] at hfin hph
        cases ok <;> supp_cases hfin [Machine.runFrom_pure, Machine.closeEval_pure]
        · rfl
        · exact @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hph)
    · simp only [fnizkOnInput, hlen, Bool.false_eq_true, ↓reduceIte] at hafter
      supp_cases hafter [Machine.runFrom_pure, Machine.closeEval_pure]
      rfl

/-- Unconditional zero ideal soundness error for `fnizk` in `Game.SuccWithin` over arbitrary
adversaries `A`, stateful environments `(submit, settle)`, corruption sets `C`, verifier parties
`i₀`, and arbitrary resource predicates `Within`. -/
theorem fnizk_soundness_succWithin {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR St : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (i₀ : Fin (n + 1)) (z : List Bool)
    (Within : ℕ → Resource → NIZKSoundnessAdv n AdvQ AdvR St → Prop) :
    Game.SuccWithin
      (nizkSoundnessGame (fnizk n R stmtBound witBound proofBound).toProtocol R witBound A C i₀ z)
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_support_false fun κ _ adv _ _ hb =>
    fnizk_soundnessProgram_support_false R stmtBound witBound proofBound A C i₀ z adv κ hb

end Cslib.Crypto.Protocols.UC
