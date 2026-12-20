/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KEM
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Information-Theoretic Secrecy and Key-Guessing Bounds for Ideal UC KEM (`fkem`)

This module proves **original library theorems** (no cited theorem) establishing multi-step
information-theoretic key secrecy and key unpredictability for `fkem` and `fkemUniform`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/KEM.lean`) at `C = ∅` in the static-corruption,
pull-port UC execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `#6043`), with
unbounded local computation and no resource-budget hypotheses:

* **Adaptive-handle real-vs-fresh secrecy (`kemHiddenFunctionality`, `kemChallengeGame_eq`):**
  Wrapping party outputs of `fkem sampleKey` through `KEMOutput.mask` preserves public keys,
  ciphertext handles, and decapsulation presence while hiding session-key bits. At `C = ∅`,
  `kemChallengeGame_eq` proves that real (`b = false`) and fresh (`b = true`) challenge
  distributions coincide identically for every `sampleKey`, adversary `A`, and adaptive two-phase
  distinguisher `D : KEMChallengeEnv AdvQ AdvR`.
* **Key-guessing bounds and tightness (`kemGuessGame`, `succProbability_kemGuessGame_le`,
  `succProbability_kemGuessGame_uniform_le`, `succProbability_kemConstGuessAttack_eq`):** At
  `C = ∅`, whenever every key atom under `(sampleKey κ).eval` has probability at most `ε`, any
  guessing environment-adversary pair wins `kemGuessGame` with probability at most `ε` (and at
  most `((2 : ℝ≥0) ^ keyLen κ)⁻¹` for `fkemUniform keyLen`). `kemConstGuessAttack k₀` attains exact
  guessing probability `((sampleKey κ).eval k₀).toNNReal`, matching the uniform bound tightly.

## Scope and corrupt-party boundaries

* All results require honest parties (`C = ∅`): when `0 ∈ C`, `fkem`'s `deliverEncap` takes the
  adversary's `kAdv` rather than sampling from `sampleKey`; when `1 ∈ C`, `corruptRouter` allows
  the adversary to submit `.inl (1, .poll)` and receive `(c, k)` in clear under `fkem`, whereas
  `kemHiddenFunctionality` masks party outputs to model external views when both parties are honest.
* No running-time or query-budget restrictions are imposed (`Within`-free pointwise bounds).

## Main definitions

* `Cslib.Crypto.Protocols.UC.KEMHiddenOutput`, `Cslib.Crypto.Protocols.UC.KEMOutput.mask`,
  `Cslib.Crypto.Protocols.UC.kemHiddenFunctionality`: output-masked ideal KEM functionality.
* `Cslib.Crypto.Protocols.UC.KEMChallengeEnv`, `Cslib.Crypto.Protocols.UC.kemChallengeGame`,
  `Cslib.Crypto.Protocols.UC.kemGuessGame`: two-phase adaptive challenge and key-guessing games.
* `Cslib.Crypto.Protocols.UC.kemConstGuessAttack`: constant-key guessing environment.

## Main results

* `Cslib.Crypto.Protocols.UC.kemChallengeGame_eq`: unconditional `0`-advantage adaptive-handle
  real-vs-fresh challenge indistinguishability at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.succProbability_kemGuessGame_le`,
  `Cslib.Crypto.Protocols.UC.succProbability_kemGuessGame_uniform_le`: information-theoretic
  key-guessing bounds for general `sampleKey` and `fkemUniform keyLen` at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.succProbability_kemConstGuessAttack_eq`: exact baseline guessing
  probability establishing tightness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2: KEM security
  context; the pull-port UC characterizations below are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Masked-output KEM functionality, challenge game, and guessing game (`C = ∅`) -/

/-- Masked party output of `kemHiddenFunctionality`: preserves public keys, ciphertext handles,
and decapsulation presence while hiding session-key bits from party outputs. -/
inductive KEMHiddenOutput : Type
  | publicKey (pk : List Bool)
  | encapped (c : List Bool)
  | key (present : Bool)
  deriving DecidableEq, Repr

/-- Erase session-key contents from `KEMOutput`. -/
@[expose] def KEMOutput.mask : KEMOutput → KEMHiddenOutput
  | .publicKey pk => .publicKey pk
  | .encapped c _ => .encapped c
  | .key k? => .key k?.isSome

/-- `fkem sampleKey` with party outputs masked via `KEMOutput.mask`. Used at `C = ∅` (both parties
honest) to state external key secrecy and unpredictability without leaking `s.table` keys through
party `poll` ports. -/
@[expose] def kemHiddenFunctionality (sampleKey : ℕ → ProbComp (List Bool)) :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMState
  init := (fkem sampleKey).init
  onInput i x s := pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  onBackdoor := (fkem sampleKey).onBackdoor

/-- Two-phase KEM distinguisher: `choose` drives `kemHiddenFunctionality` and picks a target
ciphertext handle `c`, and `distinguish` receives the challenge key option `kChal?` (real
`table.lookup c` vs. fresh draw) and continues interacting to output a bit. -/
structure KEMChallengeEnv (AdvQ AdvR : Type) : Type where
  /-- Phase 1: interact with `kemHiddenFunctionality` and output a target handle `c`. -/
  choose : ℕ → List Bool →
    ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool)
  /-- Phase 2: given `kChal? : Option (List Bool)`, output a distinguishing bit. -/
  distinguish : ℕ → List Bool → Option (List Bool) →
    ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) Bool

/-- Real-vs-fresh challenge game for `kemHiddenFunctionality sampleKey` at `C = ∅`. When
`b = false`, `kChal?` is `s.table.lookup c`; when `b = true` and `c` is recorded in `s.table`,
`kChal?` is replaced by a fresh `sampleKey κ` draw. -/
@[expose] noncomputable def kemChallengeGame
    (sampleKey : ℕ → ProbComp (List Bool)) (b : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅
  (M.init.eval).bind fun st₀ =>
    (Machine.closeEval (M.runFrom (D.choose κ z) st₀)).bind fun (c, (sA₁, s₁)) =>
      let kDist :=
        match s₁.table.lookup c with
        | none => PMF.pure none
        | some k => if b then (sampleKey κ).eval.map some else PMF.pure (some k)
      kDist.bind fun kChal? =>
        (Machine.closeEval (M.runFrom (D.distinguish κ z kChal?) (sA₁, s₁))).map Prod.fst

/-- Key-guessing game for `kemHiddenFunctionality sampleKey` at `C = ∅`: the adversary-environment
`G` outputs `(c, guess)` and wins iff `s.table.lookup c = some guess`. -/
@[expose] noncomputable def kemGuessGame
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) : Game :=
  let M := execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅
  (M.init.eval).bind fun st₀ =>
    (Machine.closeEval (M.runFrom (G κ z) st₀)).map fun ((c, guess), (_, s₁)) =>
      decide (s₁.table.lookup c = some guess)

/-! ### Shadow-state decoupling for `kemChallengeGame` and `kemGuessGame` -/

private structure KEMShadowState : Type where
  kem : KEMState
  ready1FromTable : Bool := false

private noncomputable def resampleTable (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    List (List Bool × List Bool) → PMF (List (List Bool × List Bool))
  | [] => PMF.pure []
  | (c, _) :: rest =>
    (resampleTable sampleKey κ rest).bind fun tbl =>
      (sampleKey κ).eval.map fun k => (c, k) :: tbl

private noncomputable def kemStateDist (sampleKey : ℕ → ProbComp (List Bool))
    (sh : KEMShadowState) : PMF KEMState :=
  (resampleTable sampleKey sh.kem.secParam sh.kem.table).map fun tbl =>
    let r1' :=
      if sh.ready1FromTable then
        sh.kem.ready1.map fun (c, _) => (c, (tbl.lookup c).getD [])
      else sh.kem.ready1
    { sh.kem with table := tbl, ready1 := r1' }

private theorem resampleTable_map_strip {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {sTbl tbl : List (List Bool × List Bool)}
    (htbl : tbl ∈ (resampleTable sampleKey κ sTbl).support) :
    (tbl.map fun x => (x.1, ([] : List Bool))) = sTbl.map fun x => (x.1, []) := by
  induction sTbl generalizing tbl with
  | nil =>
    supp_cases htbl [resampleTable]
    rfl
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    supp_cases htbl [resampleTable] with ⟨tbl', hrest, k, _, rfl⟩
    simp [ih hrest]

private theorem resampleTable_isSome {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {sTbl tbl : List (List Bool × List Bool)}
    (htbl : tbl ∈ (resampleTable sampleKey κ sTbl).support) (c : List Bool) :
    (tbl.lookup c).isSome = (sTbl.lookup c).isSome := by
  have hmap := congrArg (fun l : List (List Bool × List Bool) => (l.lookup c).isSome)
    (resampleTable_map_strip htbl)
  simpa only [List.lookup_map_snd (f := fun _ => ([] : List Bool)), Option.isSome_map] using hmap

private theorem resampleTable_lookup_eq (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (sTbl : List (List Bool × List Bool)) (c : List Bool) :
    (resampleTable sampleKey κ sTbl).map (fun tbl => tbl.lookup c) =
      if (sTbl.lookup c).isSome then (sampleKey κ).eval.map some else PMF.pure none := by
  induction sTbl with
  | nil => simp [resampleTable]
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    rw [resampleTable, PMF.map_bind]
    rcases eq_or_ne c c₀ with rfl | hceq
    · simp only [List.lookup_cons, beq_self_eq_true, ↓reduceIte, Option.isSome_some]
      refine (congrArg (PMF.bind _) (funext fun tbl => ?_)).trans (PMF.bind_const _ _)
      rw [PMF.map_comp]
      simp [Function.comp_def]
    · have hne : (c == c₀) = false := beq_false_of_ne hceq
      have hcongr : (fun tbl : List (List Bool × List Bool) =>
          ((sampleKey κ).eval.map fun k => (c₀, k) :: tbl).map (fun t => t.lookup c)) =
          fun tbl => PMF.pure (tbl.lookup c) := funext fun tbl => by
        rw [PMF.map_comp]
        simp only [Function.comp_def, List.lookup_cons, hne]
        exact PMF.map_const _ _
      rw [hcongr]
      change (resampleTable sampleKey κ rest).map (fun tbl => tbl.lookup c) = _
      rw [ih, List.lookup_cons, hne]

private def stripKEM (s : KEMState) : KEMState :=
  { s with
    ready1 := s.ready1.map fun x => (x.1, ([] : List Bool))
    table := s.table.map fun x => (x.1, ([] : List Bool)) }

private def KEMState.stripBackdoor (q : KEMBackQ) (s : KEMState) : KEMBackR × KEMState :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some .keyGen => (.pending0 (some .keyGen), s)
    | some (.decap c) =>
      if !s.receiverCorrupt && (s.table.lookup c).isSome then (.pending0 (some .decapRecorded), s)
      else (.pending0 (some (.decap c)), s)
  | .readPending1 => (.pending1 s.pending1, s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else (.ack, s)
  | .deliverEncap c _ =>
    match s.pending1 with
    | none => (.ack, s)
    | some pk' =>
      if !s.receiverCorrupt && s.pk == some pk' then
        if (s.table.lookup c).isSome then (.ack, s)
        else
          (.ack, { s with pending1 := none, ready1 := some (c, []), table := (c, []) :: s.table })
      else (.ack, { s with pending1 := none, ready1 := some (c, []) })
  | .deliverDecap k? =>
    match s.pending0 with
    | some (.decap c) =>
      let r0' :=
        if !s.receiverCorrupt && (s.table.lookup c).isSome then KEMReady0.decapTable c
        else KEMReady0.key k?
      (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => (.ack, s)

private def kemStripFun :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMState
  init κ C := pure { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s := pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  onBackdoor q s := pure (s.stripBackdoor q)

private def KEMShadowState.stepBackdoor (q : KEMBackQ) (sh : KEMShadowState) :
    KEMBackR × KEMShadowState :=
  match q with
  | .deliverEncap c kAdv =>
    match sh.kem.pending1 with
    | none => (.ack, sh)
    | some pk' =>
      if !sh.kem.receiverCorrupt && sh.kem.pk == some pk' then
        if (sh.kem.table.lookup c).isSome then (.ack, sh)
        else
          (.ack,
            { kem := { sh.kem with pending1 := none, ready1 := some (c, []),
                                   table := (c, []) :: sh.kem.table }
              ready1FromTable := true })
      else
        (.ack,
          { kem := { sh.kem with pending1 := none, ready1 := some (c, kAdv) }
            ready1FromTable := false })
  | q =>
    let res := sh.kem.stripBackdoor q
    (res.1, { sh with kem := res.2 })

private def kemShadowFun :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMShadowState
  init κ C := pure { kem := { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) } }
  onInput i x sh :=
    let (out, kem') := sh.kem.onInput i x
    pure (out.map KEMOutput.mask,
      { kem := kem'
        ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable })
  onBackdoor q sh := pure (sh.stepBackdoor q)

private theorem kemStateDist_bind_deliverEncap (sampleKey : ℕ → ProbComp (List Bool))
    {sh : KEMShadowState} (c kAdv : List Bool) :
    (kemStateDist sampleKey sh).bind
        (fun sR => (sR.onBackdoor sampleKey (.deliverEncap c kAdv)).eval) =
      let res := sh.stepBackdoor (.deliverEncap c kAdv)
      (kemStateDist sampleKey res.2).map fun sR' => (res.1, sR') := by
  dsimp only [kemStateDist, KEMShadowState.stepBackdoor]
  cases hp : sh.kem.pending1 with
  | none =>
    rw [PMF.bind_map, PMF.map_comp]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun tbl _ => by
      simp only [Function.comp_def, KEMState.onBackdoor, hp, ProbComp.eval_pure]
  | some pk' =>
    by_cases hH : !sh.kem.receiverCorrupt && sh.kem.pk == some pk'
    · by_cases hsome : (sh.kem.table.lookup c).isSome
      · simp only [hp, hH, ite_true, hsome, PMF.bind_map, PMF.map_comp]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => by
          simp only [Function.comp_def, KEMState.onBackdoor, hH, ite_true,
            resampleTable_isSome htbl c, hsome, ProbComp.eval_pure]
      · have hnone : (sh.kem.table.lookup c).isSome = false := Bool.eq_false_iff.mpr hsome
        simp only [hH, ite_true, hnone, Bool.false_eq_true, ite_false, resampleTable,
          PMF.bind_map, PMF.map_comp, PMF.map_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_
        have htblNone : (tbl.lookup c).isSome = false :=
          (resampleTable_isSome htbl c).trans hnone
        dsimp only [Function.comp_def, PMF.map]
        simp only [KEMState.onBackdoor, hH, ite_true, htblNone, Bool.false_eq_true, ite_false,
          ProbComp.eval_bind, ProbComp.eval_pure, List.lookup_cons, beq_self_eq_true,
          Option.getD_some, Option.map_some]
    · simp only [hH, Bool.false_eq_true, ite_false, PMF.bind_map, PMF.map_comp]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun tbl _ => by
        simp only [Function.comp_def, KEMState.onBackdoor, hH, Bool.false_eq_true, ite_false,
          ProbComp.eval_pure]

private theorem kemStateDist_bind_onBackdoor (sampleKey : ℕ → ProbComp (List Bool))
    {sh : KEMShadowState} (q : KEMBackQ) :
    (kemStateDist sampleKey sh).bind (fun sR => (sR.onBackdoor sampleKey q).eval) =
      let res := sh.stepBackdoor q
      (kemStateDist sampleKey res.2).map fun sR' => (res.1, sR') := by
  have hpure {sh' : KEMShadowState} {r : KEMBackR}
      (hpt : ∀ tbl ∈ (resampleTable sampleKey sh.kem.secParam sh.kem.table).support,
        let mk (k : KEMState) : KEMState :=
          { k with
            table := tbl
            ready1 := if sh.ready1FromTable then
              k.ready1.map fun (x : List Bool × List Bool) => (x.1, (tbl.lookup x.1).getD [])
            else k.ready1 }
        ((mk sh.kem).onBackdoor sampleKey q).eval = PMF.pure (r, mk sh'.kem))
      (hsec : sh'.kem.secParam = sh.kem.secParam := by rfl)
      (htbl : sh'.kem.table = sh.kem.table := by rfl)
      (hrf : sh'.ready1FromTable = sh.ready1FromTable := by rfl)
      (hr1 : sh'.kem.ready1 = sh.kem.ready1 := by rfl) :
      (kemStateDist sampleKey sh).bind (fun sR => (sR.onBackdoor sampleKey q).eval) =
        (kemStateDist sampleKey sh').map fun sR' => (r, sR') := by
    dsimp only [kemStateDist]
    rw [hsec, htbl, PMF.bind_map, PMF.map_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl hsupp => ?_
    simpa only [Function.comp_def, hsec, ← hrf, ← hr1] using hpt tbl hsupp
  cases q with
  | deliverEncap c kAdv => exact kemStateDist_bind_deliverEncap sampleKey c kAdv
  | readPending0 =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    rcases hp : sh.kem.pending0 with _ | (_ | c)
    · exact hpure fun _ _ => by simp [KEMState.onBackdoor, hp]
    · exact hpure fun _ _ => by simp [KEMState.onBackdoor, hp]
    · dsimp only
      split_ifs with hrec <;>
        exact hpure fun tbl htbl => by
          simp [KEMState.onBackdoor, hp, resampleTable_isSome htbl c, hrec]
  | readPending1 =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    exact hpure fun _ _ => by simp [KEMState.onBackdoor]
  | deliverKeyGen pk =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    split_ifs with hcond <;>
      exact hpure fun _ _ => by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hcond
        simp [KEMState.onBackdoor, hcond]
  | deliverDecap k? =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    rcases hp : sh.kem.pending0 with _ | (_ | c)
    · exact hpure fun _ _ => by simp [KEMState.onBackdoor, hp]
    · exact hpure fun _ _ => by simp [KEMState.onBackdoor, hp]
    · exact hpure fun tbl htbl => by
        simp only [KEMState.onBackdoor, hp, ProbComp.eval_pure]
        rw [resampleTable_isSome htbl c]

private theorem onInput_secParam_table (i : Fin 2) (x : KEMInput) (s : KEMState) :
    (s.onInput i x).2.secParam = s.secParam ∧ (s.onInput i x).2.table = s.table := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
    simp only [KEMState.onInput] <;> split_ifs <;>
    first | exact ⟨rfl, rfl⟩ | (cases s.ready0 <;> exact ⟨rfl, rfl⟩) |
      (cases s.ready1 <;> exact ⟨rfl, rfl⟩)

private theorem kemStateDist_bind_onInput (sampleKey : ℕ → ProbComp (List Bool))
    {sh : KEMShadowState} (i : Fin 2) (x : KEMInput) :
    (kemStateDist sampleKey sh).bind (fun sR =>
      PMF.pure ((sR.onInput i x).1.map KEMOutput.mask, (sR.onInput i x).2)) =
      let sh' : KEMShadowState :=
        { kem := (sh.kem.onInput i x).2
          ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable }
      (kemStateDist sampleKey sh').map
        fun sR' => ((sh.kem.onInput i x).1.map KEMOutput.mask, sR') := by
  obtain ⟨hsec, htbl⟩ := onInput_secParam_table i x sh.kem
  dsimp only [kemStateDist]
  rw [hsec, htbl, PMF.bind_map, PMF.map_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl htblS => ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
    dsimp only [KEMState.onInput]
  · simp only [↓reduceIte, show decide ((0 : Fin 2) = 1) = false by decide, Bool.false_and]
    rcases hpk : sh.kem.pk with _ | _ <;> rcases hp0 : sh.kem.pending0 with _ | _ <;>
      rcases hr0 : sh.kem.ready0 with _ | _ <;> simp [hpk, hp0, hr0]
  · simp
  · simp only [↓reduceIte, show decide ((0 : Fin 2) = 1) = false by decide, Bool.false_and]
    rcases hpk : sh.kem.pk with _ | _ <;> rcases hp0 : sh.kem.pending0 with _ | _ <;>
      rcases hr0 : sh.kem.ready0 with _ | _ <;> simp [hpk, hp0, hr0]
  · rcases hr0 : sh.kem.ready0 with _ | (pk | c | k?) <;>
      simp [hr0, KEMReady0.resolve, KEMOutput.mask, resampleTable_isSome htblS]
  · simp [show ((1 : Fin 2) = 0) ↔ False by decide]
  · cases hr1 : sh.kem.ready1 <;> cases hp1 : sh.kem.pending1 <;>
      by_cases hrf : sh.ready1FromTable <;>
      simp [hr1, hp1, hrf, show ((1 : Fin 2) = 0) ↔ False by decide]
  · simp [show ((1 : Fin 2) = 0) ↔ False by decide]
  · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
    cases hr1 : sh.kem.ready1 <;> by_cases hrf : sh.ready1FromTable <;>
      simp [hr1, hrf, KEMOutput.mask]

private theorem execMachine_ideal_kernel_empty
    {F₁ F₂ : IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR}
    (K : F₂.State → PMF F₁.State)
    (hIn : ∀ i x s₂, (K s₂).bind (fun s₁ => ((F₁.onInput i x).run s₁).eval) =
      (((F₂.onInput i x).run s₂).eval).bind fun (r, s₂') => (K s₂').map fun s₁' => (r, s₁'))
    (hBack : ∀ bq s₂, (K s₂).bind (fun s₁ => ((F₁.onBackdoor bq).run s₁).eval) =
      (((F₂.onBackdoor bq).run s₂).eval).bind fun (r, s₂') => (K s₂').map fun s₁' => (r, s₁'))
    {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA : (A κ ∅).State) (s₂ : F₂.State) :
    (K s₂).bind (fun s₁ =>
        Machine.closeEval ((execMachine F₁.toProtocol A κ ∅).runFrom prog (sA, s₁))) =
      (Machine.closeEval ((execMachine F₂.toProtocol A κ ∅).runFrom prog (sA, s₂))).bind
        fun (a, (sA', s₂')) => (K s₂').map fun s₁' => (a, (sA', s₁')) := by
  let μ : (execMachine F₂.toProtocol A κ ∅).State → PMF (execMachine F₁.toProtocol A κ ∅).State :=
    fun st => (K st.2).map fun s₁ => ((st.1, s₁) : (execMachine F₁.toProtocol A κ ∅).State)
  have hnet (sA' : (A κ ∅).State) (advQ : AdvQ) (s₂' : F₂.State) :
      (ProbOracleComp.runWith (idealNetOracle F₂ ∅) (((A κ ∅).handle advQ).run sA') s₂').bind
        (fun (a, s₂'') => (K s₂'').map fun s₁'' => (a, s₁'')) =
      (K s₂').bind fun s₁' =>
        ProbOracleComp.runWith (idealNetOracle F₁ ∅) (((A κ ∅).handle advQ).run sA') s₁' := by
    refine ProbOracleComp.runWith_simulation _ _ K (fun nq s' => ?_) _ s₂'
    rcases nq with ⟨i, x⟩ | bq
    · have hi (F : IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR) :
          idealNetOracle F ∅ (.inl (i, x)) = fun s => PMF.pure (.inl none, s) :=
        funext fun s => by
          rw [idealNetOracle_inl]
          simp [Finset.notMem_empty]
      simp only [hi, PMF.pure_bind]
      exact (PMF.bind_pure_comp _ _).symm
    · have hr (F : IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR) :
          idealNetOracle F ∅ (.inr bq) =
            fun s => ((F.onBackdoor bq).run s).eval.map fun p => (.inr p.1, p.2) :=
        funext fun s => idealNetOracle_inr F ∅ bq s
      simp only [hr]
      have h := congrArg
        (PMF.map fun (r, s₁) => ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), s₁))
        (hBack bq s').symm
      uc_norm [PMF.map_bind, PMF.bind_map, PMF.map_comp] at h
      uc_norm [PMF.map_bind, PMF.bind_map, PMF.map_comp]
      exact h
  have hkern := Machine.closeEval_runFrom_kernel
    (execMachine F₁.toProtocol A κ ∅) (execMachine F₂.toProtocol A κ ∅) (fun _ => True) μ
    (fun q st _ => by
      rcases st with ⟨sA', s₂'⟩
      rcases q with ⟨i, x⟩ | advQ
      · uc_norm! [μ, closeEval_execMachine_ideal_inl_of_notMem _ A κ (Finset.notMem_empty i) x,
          PMF.bind_map, PMF.map_bind, PMF.map_comp]
        have h := congrArg (PMF.map fun (r, s₁) => (r, (sA', s₁))) (hIn i x s₂')
        uc_norm [PMF.map_bind, PMF.bind_map, PMF.map_comp] at h
        exact h
      · uc_norm! [μ, closeEval_execMachine_ideal_inr _ A κ ∅ advQ,
          PMF.bind_map, PMF.map_bind, PMF.map_comp]
        have h := congrArg (PMF.map fun ((r, sA''), s₁) => (r, (sA'', s₁)))
          (hnet sA' advQ s₂').symm
        uc_norm [PMF.map_bind, PMF.bind_map, PMF.map_comp] at h
        exact h)
    (fun _ _ _ _ _ => trivial) prog (sA, s₂) trivial
  uc_norm! [μ, PMF.bind_map, PMF.map_comp] at hkern
  exact hkern

private theorem runFrom_execMachine_kemStateDist (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ}
    {AdvQ AdvR α : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA : (A κ ∅).State) (sh : KEMShadowState) :
    (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom prog (sA, sh))).bind
        (fun (a, (sA', sh')) =>
          (kemStateDist sampleKey sh').map fun sR' => (a, (sA', sR'))) =
      (kemStateDist sampleKey sh).bind fun sR =>
        Machine.closeEval
          ((execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).runFrom prog
            (sA, sR)) :=
  (execMachine_ideal_kernel_empty (F₁ := kemHiddenFunctionality sampleKey) (F₂ := kemShadowFun)
    (kemStateDist sampleKey)
    (fun i x sh => by
      dsimp only [kemHiddenFunctionality, kemShadowFun, StateT.run]
      rw [ProbComp.eval_pure, PMF.pure_bind]
      simpa only [ProbComp.eval_pure] using kemStateDist_bind_onInput sampleKey i x)
    (fun bq sh => by
      dsimp only [kemHiddenFunctionality, kemShadowFun, fkem, StateT.run]
      rw [ProbComp.eval_pure, PMF.pure_bind]
      exact kemStateDist_bind_onBackdoor sampleKey bq)
    A prog sA sh).symm

private theorem stripKEM_onInput_comm (s : KEMState) (i : Fin 2) (x : KEMInput) :
    ((s.onInput i x).1.map KEMOutput.mask, stripKEM (s.onInput i x).2) =
      (((stripKEM s).onInput i x).1.map KEMOutput.mask, ((stripKEM s).onInput i x).2) := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
    simp only [KEMState.onInput, stripKEM, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      Option.isNone_map]
  · split_ifs with hc <;> simp [hc]
  · split_ifs with hc <;> simp [hc]
  · rcases hr0 : s.ready0 with _ | (_ | _ | _) <;>
      simp [hr0, KEMReady0.resolve, KEMOutput.mask,
        List.lookup_map_snd (f := fun _ => ([] : List Bool)), Option.isSome_map]
  · split_ifs <;> simp
  · cases hr1 : s.ready1 <;> simp [hr1, KEMOutput.mask]

private theorem stripKEM_onBackdoor_comm (sampleKey : ℕ → ProbComp (List Bool)) {s : KEMState}
    (q : KEMBackQ) :
    (s.onBackdoor sampleKey q).eval.map (fun (r, s') => (r, stripKEM s')) =
      PMF.pure ((stripKEM s).stripBackdoor q) := by
  dsimp only [KEMState.onBackdoor, KEMState.stripBackdoor, stripKEM]
  cases q with
  | readPending0 =>
    rcases hp : s.pending0 with _ | (_ | c) <;> simp [hp]
    simp only [List.lookup_map_snd (f := fun _ => ([] : List Bool)), Option.isSome_map]
    split_ifs <;> simp [hp]
  | readPending1 => simp
  | deliverKeyGen pk => split_ifs <;> simp
  | deliverDecap k? =>
    rcases hp : s.pending0 with _ | (_ | c) <;> simp [hp]
    simp only [List.lookup_map_snd (f := fun _ => ([] : List Bool)), Option.isSome_map]
  | deliverEncap c kAdv =>
    rcases hp : s.pending1 with _ | pk' <;>
      simp only [hp, ProbComp.eval_pure, PMF.pure_map,
        List.lookup_map_snd (f := fun _ => ([] : List Bool)), Option.isSome_map]
    have hmc (p : PMF (List Bool)) (a : KEMBackR × KEMState) :
        p.map (fun _ => a) = PMF.pure a := PMF.map_const p a
    split_ifs <;> simp [hp, ProbComp.eval_pure, PMF.map_comp, Function.comp_def, hmc]

private theorem closeEval_execMachine_real_map_fst_eq_strip
    (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA : (A κ ∅).State) (s : KEMState) :
    (Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).runFrom
        prog (sA, s))).map Prod.fst =
      (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom prog
        (sA, stripKEM s))).map Prod.fst := by
  have h := congrArg (PMF.map Prod.fst) (execMachine_ideal_kernel_empty
    (F₁ := kemStripFun) (F₂ := kemHiddenFunctionality sampleKey) (fun st => PMF.pure (stripKEM st))
    (fun i x st => by
      simp only [kemStripFun, kemHiddenFunctionality, StateT.run, ProbComp.eval_pure,
        PMF.pure_bind, PMF.pure_map]
      exact congrArg PMF.pure (stripKEM_onInput_comm st i x).symm)
    (fun bq st => by
      simp only [kemStripFun, kemHiddenFunctionality, fkem, StateT.run, ProbComp.eval_pure,
        PMF.pure_bind, PMF.pure_map]
      exact (stripKEM_onBackdoor_comm sampleKey bq).symm)
    A prog sA s)
  uc_norm! [PMF.pure_bind, PMF.map_bind] at h
  refine (h.trans ?_).symm
  rw [← PMF.bind_pure_comp]
  exact congrArg (PMF.bind _) (funext fun ⟨_, _, _⟩ => PMF.pure_map _ _)

private theorem kemShadow_secParam_of_runFrom {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA₀ : (A κ ∅).State) {a : α} {sA₁ : (A κ ∅).State} {sh₁ : KEMShadowState}
    (hch : (a, (sA₁, sh₁)) ∈ (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
      prog (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).support) :
    sh₁.kem.secParam = κ := by
  refine execMachine_ideal_inv_of_pure kemShadowFun A κ ∅ (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun sh => sh.kem.secParam = κ)
    (fun i x s' hs => (onInput_secParam_table i x s'.kem).1.trans hs)
    (fun bq s' hs => ?_) prog rfl hch
  cases bq <;> dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
  · rcases s'.kem.pending0 with _ | (_ | _) <;> dsimp only <;> (try split_ifs) <;> exact hs
  · exact hs
  · split_ifs <;> exact hs
  · cases s'.kem.pending1 <;> dsimp only <;> (try split_ifs) <;> exact hs
  · rcases s'.kem.pending0 with _ | (_ | _) <;> exact hs

private theorem kemStateDist_stripKEM {sampleKey : ℕ → ProbComp (List Bool)}
    {sh : KEMShadowState} {s : KEMState} (hs : s ∈ (kemStateDist sampleKey sh).support) :
    stripKEM s = stripKEM sh.kem := by
  supp_cases hs [kemStateDist] with ⟨tbl, htbl, rfl⟩
  dsimp only [stripKEM]
  congr 1
  · split_ifs <;> cases sh.kem.ready1 <;> rfl
  · exact resampleTable_map_strip htbl

private theorem bind_execMachine_kemHidden_init (sampleKey : ℕ → ProbComp (List Bool))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (κ : ℕ) {α : Type}
    (f : (execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).State → PMF α) :
    (execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).init.eval.bind f =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        f (sA₀, ({ secParam := κ, receiverCorrupt := false } : KEMState)) := by
  rw [execMachine_ideal_init_of_pure (kemHiddenFunctionality sampleKey) A κ ∅
    (sF := { secParam := κ, receiverCorrupt := false })
    (by simp [kemHiddenFunctionality, fkem])]
  uc_norm [PMF.bind_map]

private theorem closeEval_kemHidden_runFrom_eq_shadow
    (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA₀ : (A κ ∅).State) :
    Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol A κ ∅).runFrom
        prog (sA₀, { secParam := κ, receiverCorrupt := false })) =
      (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom prog
        (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).bind
        fun (a, (sA', sh')) => (kemStateDist sampleKey sh').map fun sR' => (a, (sA', sR')) := by
  let sh₀ : KEMShadowState := { kem := { secParam := κ, receiverCorrupt := false } }
  have hsh : kemStateDist sampleKey sh₀ = PMF.pure sh₀.kem := by
    simp [kemStateDist, resampleTable, sh₀]
  have h := (runFrom_execMachine_kemStateDist sampleKey A prog sA₀ sh₀).symm
  rwa [hsh, PMF.pure_bind] at h

private theorem kemChallengeGame_eq_shadow (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) (b : Bool) :
    kemChallengeGame sampleKey b A z D κ =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
          (D.choose κ z) (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).bind
          fun (c, (sA₁, sh₁)) =>
            (if (sh₁.kem.table.lookup c).isSome then (sampleKey κ).eval.map some
             else PMF.pure none).bind fun kChal? =>
              (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom
                (D.distinguish κ z kChal?) (sA₁, stripKEM sh₁.kem))).map Prod.fst := by
  dsimp only [kemChallengeGame]
  rw [bind_execMachine_kemHidden_init]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sA₀ _ => ?_
  rw [closeEval_kemHidden_runFrom_eq_shadow sampleKey A (D.choose κ z) sA₀]
  uc_norm [PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c, sA₁, sh₁⟩ hch => ?_
  dsimp only
  have hsec := kemShadow_secParam_of_runFrom A (D.choose κ z) sA₀ hch
  uc_norm [PMF.bind_map]
  let stripRun : Option (List Bool) → PMF Bool := fun k? =>
    (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom
      (D.distinguish κ z k?) (sA₁, stripKEM sh₁.kem))).map Prod.fst
  let kDist (s₁ : KEMState) : PMF (Option (List Bool)) :=
    match s₁.table.lookup c with
    | none => PMF.pure none
    | some k => if b then (sampleKey κ).eval.map some else PMF.pure (some k)
  trans (kemStateDist sampleKey sh₁).bind fun s₁ => (kDist s₁).bind stripRun
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun k? _ => ?_
    dsimp only [stripRun]
    rw [← kemStateDist_stripKEM hs₁]
    exact closeEval_execMachine_real_map_fst_eq_strip sampleKey A (D.distinguish κ z k?) sA₁ s₁
  · cases b
    · simp only [kDist, Bool.false_eq_true, ↓reduceIte, kemStateDist, PMF.bind_map]
      have hlk (k? : Option (List Bool)) :
          (match k? with | none => PMF.pure none | some k => PMF.pure (some k)).bind stripRun =
            stripRun k? := by rcases k? with _ | _ <;> exact PMF.pure_bind _ _
      simp only [hlk]
      change (resampleTable sampleKey sh₁.kem.secParam sh₁.kem.table).bind
        (stripRun ∘ fun tbl => tbl.lookup c) = _
      rw [← PMF.bind_map _ _ stripRun, hsec, resampleTable_lookup_eq]
    · simp only [kDist, ↓reduceIte, kemStateDist, PMF.bind_map]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_).trans
        (PMF.bind_const _ _)
      cases hlt : tbl.lookup c <;> simp [hlt, ← resampleTable_isSome htbl c, stripRun]

/-- **Information-theoretic adaptive-handle secrecy for `fkem`.** At `C = ∅`, for every
`sampleKey`, adversary `A`, two-phase distinguisher `D : KEMChallengeEnv AdvQ AdvR`, `κ`, and
`z`, real and fresh challenge executions of `kemHiddenFunctionality sampleKey` have identical
distributions. -/
theorem kemChallengeGame_eq (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) :
    kemChallengeGame sampleKey false A z D κ =
      kemChallengeGame sampleKey true A z D κ :=
  (kemChallengeGame_eq_shadow sampleKey A z D κ false).trans
    (kemChallengeGame_eq_shadow sampleKey A z D κ true).symm

private theorem kemGuessGame_eq_shadow (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR) (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) :
    kemGuessGame sampleKey A z G κ =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
          (G κ z) (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).bind
          fun ((c, guess), (_, sh₁)) =>
            if (sh₁.kem.table.lookup c).isSome then
              (sampleKey κ).eval.map fun k => decide (k = guess)
            else PMF.pure false := by
  dsimp only [kemGuessGame]
  rw [bind_execMachine_kemHidden_init]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sA₀ _ => ?_
  rw [closeEval_kemHidden_runFrom_eq_shadow sampleKey A (G κ z) sA₀]
  uc_norm [PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨c, guess⟩, sA₁, sh₁⟩ hch => ?_
  have hsec := kemShadow_secParam_of_runFrom A (G κ z) sA₀ hch
  uc_norm [kemStateDist, PMF.map_comp]
  change (resampleTable sampleKey sh₁.kem.secParam sh₁.kem.table).map
    ((fun k? => decide (k? = some guess)) ∘ (fun tbl => tbl.lookup c)) = _
  rw [hsec, ← PMF.map_comp, resampleTable_lookup_eq]
  split_ifs <;> simp [PMF.map_comp, Function.comp_def]

/-- **Per-atom guessing bound for `kemGuessGame`.** At `C = ∅`, if every key `k` has probability
at most `ε` under `(sampleKey κ).eval`, then for any `A`, `G`, and `z`, the guessing success
probability is at most `ε`. -/
theorem succProbability_kemGuessGame_le (sampleKey : ℕ → ProbComp (List Bool))
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) {ε : ℝ≥0} (hBound : ∀ k, (sampleKey κ).eval k ≤ (ε : ℝ≥0∞)) :
    Game.succProbability (kemGuessGame sampleKey A z G κ) ≤ ε := by
  refine ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans ?_)
  change (kemGuessGame sampleKey A z G κ) true ≤ (ε : ℝ≥0∞)
  rw [kemGuessGame_eq_shadow sampleKey A z G κ, ← PMF.bind_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun ⟨⟨c, guess⟩, _, sh₁⟩ _ => ?_
  dsimp only
  split_ifs
  · rw [Probability.PMF.map_decide_eq_apply_true]
    exact hBound guess
  · simp

/-- **Uniform key-guessing bound for `fkemUniform keyLen`.** At `C = ∅`, any environment and
adversary guessing a `keyLen κ`-bit session key under `kemGuessGame` succeeds with probability at
most `((2 : ℝ≥0) ^ keyLen κ)⁻¹`. -/
theorem succProbability_kemGuessGame_uniform_le (keyLen : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) :
    Game.succProbability
        (kemGuessGame (fun κ => BitString.uniformBits (keyLen κ)) A z G κ) ≤
      ((2 : ℝ≥0) ^ keyLen κ)⁻¹ := by
  refine succProbability_kemGuessGame_le _ A z G κ fun k => ?_
  rw [BitString.eval_uniformBits]
  refine (BitString.uniformList_apply_le (keyLen κ) k).trans_eq ?_
  rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Constant-guess baseline strategy against `kemHiddenFunctionality`: establishes `pk`, triggers an
honest encapsulation on handle `[false]`, and outputs guess `([false], k₀)`. -/
@[expose] def kemConstGuessAttack (k₀ : List Bool) :
    ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput
        (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR))
        (List Bool × List Bool) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (.deliverEncap [false] []))
    pure ([false], k₀)

/-- Tightness of the guessing bound: at `C = ∅`, `kemConstGuessAttack k₀` succeeds with probability
`((sampleKey κ).eval k₀).toNNReal`. -/
theorem succProbability_kemConstGuessAttack_eq (sampleKey : ℕ → ProbComp (List Bool))
    (k₀ : List Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability (kemGuessGame sampleKey (dummyAdversary 2 _ _) z
        (kemConstGuessAttack k₀) κ) =
      ((sampleKey κ).eval k₀).toNNReal := by
  have hrun : kemGuessGame sampleKey (dummyAdversary 2 _ _) z (kemConstGuessAttack k₀) κ =
      (sampleKey κ).eval.map fun k => decide (k = k₀) := by
    rw [kemGuessGame_eq_shadow]
    have hq (i : Fin 2) (x : KEMInput)
        (st : (execMachine kemShadowFun.toProtocol (dummyAdversary 2 _ _) κ ∅).State) :
        ((execMachine kemShadowFun.toProtocol (dummyAdversary 2 _ _) κ ∅).handle
          (.inl (i, x))).run st =
          pure ((st.2.kem.onInput i x).1.map KEMOutput.mask, ((st.1, {
            kem := (st.2.kem.onInput i x).2
            ready1FromTable :=
              if i = 1 && x == .poll then false else st.2.ready1FromTable }) :
            (execMachine kemShadowFun.toProtocol (dummyAdversary 2 _ _) κ ∅).State)) :=
      execMachine_ideal_handle_inl_of_pure kemShadowFun (dummyAdversary 2 _ _) κ ∅
        (Finset.notMem_empty i) x st rfl
    have hb (q : KEMBackQ)
        (st : (execMachine kemShadowFun.toProtocol (dummyAdversary 2 _ _) κ ∅).State) :
        ((execMachine kemShadowFun.toProtocol (dummyAdversary 2 _ _) κ ∅).handle
          (.inr (.inr q))).run st =
          pure (.inr (st.2.stepBackdoor q).1, ((st.1, (st.2.stepBackdoor q).2) :
            (execMachine kemShadowFun.toProtocol (dummyAdversary 2 _ _) κ ∅).State)) :=
      execMachine_dummy_handle_inr_inr_of_pure kemShadowFun κ ∅ q st rfl
    uc_norm! [kemConstGuessAttack, queryParty, queryAdv, hq, hb]
    uc_norm! [dummyAdversary, Machine.id, KEMState.onInput, KEMShadowState.stepBackdoor,
      KEMState.stripBackdoor, show ((1 : Fin 2) = 0) ↔ False by decide]
  rw [hrun, Game.succProbability, Probability.PMF.map_decide_eq_apply_true]

end Cslib.Crypto.Protocols.UC
