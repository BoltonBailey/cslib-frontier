/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Notation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhost
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Emulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalBridges
import CslibFrontier.Tactic.Negligible

/-!
# Local Programmable-RO UC Realization of `PAKE-to-aPAKE`

This module packages the three-hop local programmable-RO simulation proof from
`PAKEtoAPAKE.LocalIdealGhost` and the exact zero-error structural bridges from
`PAKEtoAPAKE.LocalBridges` into headline call-bounded statistical UC realization theorems for the
salted-hash `PAKE-to-aPAKE` compiler in the local `(fpakeBundle, froBits)`-hybrid model:

1. **Unconditional static-corruption realization (`realizesWithin_pakeToApakeStatic`,
   `realizes_pakeToApakeStatic`):** Across all four static corruption sets `C : Finset (Fin 2)`,
   `pakeToApakeStaticProtocol saltLen outLen keyLen kcLen` UC-realizes `fapakeStaticUniform keyLen`
   with explicit simulator call overhead `compSimPoly (Polynomial.C 7)` and explicit `ℝ≥0`
   distinguishing error `pakeToApakeLocalError saltLen outLen kcLen`, which is `Negligible`
   whenever `saltLen`, `outLen`, and `kcLen` are eventually at least `κ`.
2. **Direct unmodified-`fapakeUniform` realization in every mathematically sound regime:**
   * **Static server compromise (`C = {0}`, primary aPAKE threat model):**
     `advantage_pakeToApakeLocal_fapake_corruptServer` and
     `advantage_pakeToApakeLocal_fapake_corruptServer_adv` prove concrete `Adv[...]` bounds for
     `pakeToApakeLocalProtocol` directly against unmodified `fapakeUniform keyLen` for *every*
     adversary and environment, with `Negligible` asymptotics.
   * **Both parties corrupted (`C = {0, 1}`):** `advantage_pakeToApakeLocal_fapake_corruptBoth`
     gives exact `0` distinguishing advantage against `fapakeUniform keyLen`.
   * **No post-registration honest-server breach (`NoCompromiseLocalEnv`, all `C`):**
     `advantage_pakeToApakeLocal_fapake_noCompromise` gives the same concrete bound against
     `fapakeUniform keyLen` on all `C : Finset (Fin 2)` (complementing the matching separation
     `not_realizes_pakeToApakeLocal_fapake` in `StolenVerifier.lean` on `C = {1}` with
     `compromiseFile`).
3. **Honest-run completeness (`eval_exec_pakeToApakeLocal_honest_complete`):** For every user
   identifier, session identifier, password, and parameter schedule, an honest registration and
   login schedule delivers identical non-abort keys to server `0` and client `1` with probability
   `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalError`: concrete `ℝ≥0` UC realization
  error bound for general adversaries with budget `pA` and environments with budget `pZ`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeHonestCompleteEnv`: concrete `13`-call honest
  execution environment checking that server `0` and client `1` output matching keys.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.emulatesDummyWithin_pakeToApakeStatic`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realizesWithin_pakeToApakeStatic`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.negligible_pakeToApakeLocalDummyError`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realizes_pakeToApakeStatic`: concrete and asymptotic
  call-bounded statistical UC realization of `fapakeStaticUniform`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.advantage_pakeToApakeLocal_fapake_corruptServer`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.advantage_pakeToApakeLocal_fapake_corruptServer_adv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.advantage_pakeToApakeLocal_fapake_corruptBoth`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.advantage_pakeToApakeLocal_fapake_noCompromise`: direct
  concrete `Adv[...]` bounds for `pakeToApakeLocalProtocol` against unmodified `fapakeUniform`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocal_honest_complete`: exact
  honest-run completeness (`PMF.pure true`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal ENNReal

/-! ### 1. Concrete error schedule and negligibility -/

/-- Concrete `ℝ≥0` distinguishing error of `pakeToApakeStaticProtocol` realizing
`fapakeStaticUniform` against an adversary of budget `pA` and an environment of budget `pZ`,
obtained by evaluating `pakeToApakeLocalDummyError` at the absorbed environment budget
`absorbPoly pZ pA`. -/
@[expose] noncomputable def pakeToApakeLocalError (saltLen outLen kcLen : ℕ → ℕ)
    (pA pZ : Polynomial ℕ) (κ : ℕ) : ℝ≥0 :=
  pakeToApakeLocalDummyError saltLen outLen kcLen ((absorbPoly pZ pA).eval κ) κ

private theorem pakeToApakeLocalDummyError_le_poly_div_two_pow
    (saltLen outLen kcLen : ℕ → ℕ) {q κ : ℕ}
    (hS : κ ≤ saltLen κ) (hO : κ ≤ outLen κ) (hK : κ ≤ kcLen κ) :
    pakeToApakeLocalDummyError saltLen outLen kcLen q κ ≤
      ((7 * (q * q) + 3 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have hch : q.choose 2 ≤ q * q :=
    Nat.choose_two_right q ▸ (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left q (Nat.sub_le q 1))
  have hpow : ∀ n, κ ≤ n → (2 : ℝ≥0) ^ κ ≤ (2 : ℝ≥0) ^ n := fun n hn =>
    pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn
  have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ κ := by positivity
  have h1 : ((3 * q.choose 2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltLen κ ≤
      ((3 * (q * q) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ :=
    div_le_div₀ (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 3 hch) h2pos (hpow _ hS)
  have h2 : ((3 * q.choose 2 + q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ outLen κ ≤
      ((3 * (q * q) + q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ :=
    div_le_div₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 3 hch) q) h2pos (hpow _ hO)
  have h3 : ((q.choose 2 + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ kcLen κ ≤
      ((q * q + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ :=
    div_le_div₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hch (2 * q)) h2pos
      (hpow _ hK)
  dsimp only [pakeToApakeLocalDummyError]
  calc _ ≤ ((3 * (q * q) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
            ((3 * (q * q) + q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
            ((q * q + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ :=
        add_le_add (add_le_add h1 h2) h3
    _ = ((7 * (q * q) + 3 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
        rw [← add_div, ← add_div]
        congr 1
        push_cast
        ring

/-- Whenever `saltLen`, `outLen`, and `kcLen` are eventually at least `κ`, the concrete
dummy-adversary error `pakeToApakeLocalDummyError` is negligible for every polynomial query budget
`pZ`. -/
theorem negligible_pakeToApakeLocalDummyError {saltLen outLen kcLen : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ)
    (pZ : Polynomial ℕ) :
    Negligible fun κ => pakeToApakeLocalDummyError saltLen outLen kcLen (pZ.eval κ) κ := by
  have hev : ∀ᶠ κ in Filter.atTop,
      pakeToApakeLocalDummyError saltLen outLen kcLen (pZ.eval κ) κ ≤
        ((7 * (pZ.eval κ * pZ.eval κ) + 3 * pZ.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
    filter_upwards [hSalt, hOut, hKc] with κ hS hO hK
    exact pakeToApakeLocalDummyError_le_poly_div_two_pow saltLen outLen kcLen hS hO hK
  negligible eventually hev

/-! ### 2. Full static-corruption UC realization (`fapakeStaticUniform`) -/

/-- Concrete dummy-adversary UC emulation of `fapakeStaticUniform` by `pakeToApakeStaticProtocol`
with constant simulator budget `Polynomial.C 7` and error `pakeToApakeLocalDummyError`. -/
theorem emulatesDummyWithin_pakeToApakeStatic (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    EmulatesDummyWithin (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (fapakeStaticUniform keyLen).toProtocol (Polynomial.C 7)
      (fun pZ κ => pakeToApakeLocalDummyError saltLen outLen kcLen (pZ.eval κ) κ) :=
  ⟨pakeToApakeSim saltLen outLen keyLen kcLen,
   pakeToApakeSim_polyBounded saltLen outLen keyLen kcLen,
   fun C Z _pZ hZ κ z =>
     advantage_pakeToApakeStatic_dummy_le saltLen outLen keyLen kcLen C Z κ z
       ((hZ κ z).of_le fun q => by cases q <;> simp)⟩

/-- Concrete call-bounded statistical UC realization of `fapakeStaticUniform` by
`pakeToApakeStaticProtocol` across all four static corruption sets `C : Finset (Fin 2)` with
simulator overhead `compSimPoly (Polynomial.C 7)` and error `pakeToApakeLocalError`. -/
theorem realizesWithin_pakeToApakeStatic (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    RealizesWithin (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (fapakeStaticUniform keyLen) (compSimPoly (Polynomial.C 7))
      (pakeToApakeLocalError saltLen outLen kcLen) :=
  (emulatesDummyWithin_pakeToApakeStatic saltLen outLen keyLen kcLen).emulatesWithin

/-- Asymptotic call-bounded statistical UC realization of `fapakeStaticUniform` by
`pakeToApakeStaticProtocol` across all four static corruption sets `C : Finset (Fin 2)` whenever
`saltLen`, `outLen`, and `kcLen` are eventually at least `κ`. -/
theorem realizes_pakeToApakeStatic {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltLen κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outLen κ)
    (hKc : ∀ᶠ κ in Filter.atTop, κ ≤ kcLen κ) :
    Realizes (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (fapakeStaticUniform keyLen) :=
  (realizesWithin_pakeToApakeStatic saltLen outLen keyLen kcLen).emulates fun pA pZ =>
    negligible_pakeToApakeLocalDummyError hSalt hOut hKc (absorbPoly pZ pA)

/-! ### 3. Direct unmodified-`fapakeUniform` bounds in all sound regimes -/

/-- Direct concrete `Adv[...]` bound for `pakeToApakeLocalProtocol` against unmodified
`fapakeUniform` under static server compromise (`C = {0}`, the primary aPAKE threat model),
holding for every `qZ`-query environment `Z`. -/
theorem advantage_pakeToApakeLocal_fapake_corruptServer
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) {qZ : ℕ} (hq : (Z κ z).IsQueryBounded qZ) :
    Adv[exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
          (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
            (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)) {0} Z κ z,
        exec (fapakeUniform keyLen).toProtocol
          (pakeToApakeSim saltLen outLen keyLen kcLen) {0} Z κ z] ≤
      pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ := by
  rw [eval_exec_pakeToApakeLocal_eq_static_of_corruptServer,
    eval_exec_fapake_eq_static_of_corruptServer]
  exact advantage_pakeToApakeStatic_dummy_le saltLen outLen keyLen kcLen {0} Z κ z hq

/-- General-adversary concrete `Adv[...]` bound for `pakeToApakeLocalProtocol` against unmodified
`fapakeUniform` under static server compromise (`C = {0}`): for every `pA`-bounded adversary `A`,
the black-box simulator `compSim (pakeToApakeSim ...) A` achieves error at most
`pakeToApakeLocalError saltLen outLen kcLen pA pZ κ` against every `pZ`-bounded environment `Z`. -/
theorem advantage_pakeToApakeLocal_fapake_corruptServer_adv
    (saltLen outLen keyLen kcLen : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) AdvQ AdvR)
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    Adv[exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen) A {0} Z κ z,
        exec (fapakeUniform keyLen).toProtocol
          (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) {0} Z κ z] ≤
      pakeToApakeLocalError saltLen outLen kcLen pA pZ κ := by
  change advantage (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
      (fapakeUniform keyLen).toProtocol A
      (compSim (pakeToApakeSim saltLen outLen keyLen kcLen) A) {0} Z κ z ≤ _
  rw [advantage_compSim]
  exact advantage_pakeToApakeLocal_fapake_corruptServer saltLen outLen keyLen kcLen
    (absorbAdversary {0} A Z) κ z
    ((absorbAdversary_polyBounded {0} hA hZ κ z).of_le fun q => by cases q <;> simp)

/-- Exact zero distinguishing advantage for `pakeToApakeLocalProtocol` against unmodified
`fapakeUniform` when both parties are corrupted (`C = {0, 1}`). -/
theorem advantage_pakeToApakeLocal_fapake_corruptBoth
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    Adv[exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
          (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
            (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)) {0, 1} Z κ z,
        exec (fapakeUniform keyLen).toProtocol
          (pakeToApakeSim saltLen outLen keyLen kcLen) {0, 1} Z κ z] = 0 := by
  rw [eval_exec_pakeToApakeLocal_corruptBoth]
  exact Game.advantage_self _

/-- Direct concrete `Adv[...]` bound for `pakeToApakeLocalProtocol` against unmodified
`fapakeUniform` across every static corruption set `C : Finset (Fin 2)` for every `qZ`-query
`NoCompromiseLocalEnv` environment `Z` (no post-registration honest-server `compromiseFile`).
Together with `not_realizes_pakeToApakeLocal_fapake` (`StolenVerifier.lean`), this isolates
post-breach honest-server client impersonation (`C = {1}` + `compromiseFile`) as the exact
gap between bare salted-hash `PAKE-to-aPAKE` and full `fapakeUniform`. -/
theorem advantage_pakeToApakeLocal_fapake_noCompromise
    (saltLen outLen keyLen kcLen : ℕ → ℕ) (C : Finset (Fin 2))
    {Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)}
    (hZ : NoCompromiseLocalEnv Z) (κ : ℕ) (z : List Bool) {qZ : ℕ}
    (hq : (Z κ z).IsQueryBounded qZ) :
    Adv[exec (pakeToApakeLocalProtocol saltLen outLen keyLen kcLen)
          (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
            (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)) C Z κ z,
        exec (fapakeUniform keyLen).toProtocol
          (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z] ≤
      pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ := by
  rw [eval_exec_pakeToApakeLocal_eq_static_of_noCompromise saltLen outLen keyLen kcLen C hZ,
    eval_exec_fapake_eq_static_of_noCompromise saltLen outLen keyLen kcLen C hZ]
  exact advantage_pakeToApakeStatic_dummy_le saltLen outLen keyLen kcLen C Z κ z hq

/-! ### 4. Honest-run completeness -/

/-- Concrete honest execution environment registering `(uid, pw)` at client `1`, initiating
matching sessions `sid` at server `0` and client `1`, relaying the salt, `fpakeBundle` key
deliveries, and directional key-confirmation tags faithfully, and checking that both honest parties
output identical non-abort keys. -/
@[expose] def pakeToApakeHonestCompleteEnv (uid : APAKEUserId) (sid : PAKESessionId)
    (pw : List Bool) :
    Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
      (.inl (1, .storePwdFile uid pw))
    let _ ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
      (.inl (0, .serverSession sid uid))
    let rSalt ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
      (.inr (.inr (.outer (.readServerSalt sid))))
    match rSalt with
    | .inr (.inl (.serverSalt (some (_, salt)))) =>
      let _ ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inl (1, .clientSession sid uid pw))
      let _ ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inr (.inr (.outer (.deliverSalt sid salt))))
      let _ ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inr (.inr (.sub 0 (.inr (.newKey sid 0 none)))))
      let _ ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inr (.inr (.sub 0 (.inr (.newKey sid 1 none)))))
      let rTagS ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inr (.inr (.outer (.readServerConfirm sid))))
      let rTagC ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
        (.inr (.inr (.outer (.readClientConfirm sid))))
      match rTagS, rTagC with
      | .inr (.inl (.confirmTag (some tagS))), .inr (.inl (.confirmTag (some tagC))) =>
        let _ ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
          (.inr (.inr (.outer (.deliverServerConfirm sid tagS))))
        let _ ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
          (.inr (.inr (.outer (.deliverClientConfirm sid tagC))))
        let out0 ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
          (.inl (0, .poll sid))
        let out1 ← ProbOracleComp.query (spec := PAKEtoAPAKELocalExecSpec)
          (.inl (1, .poll sid))
        return match out0, out1 with
          | some (.key k0), some (.key k1) => decide (k0 = k1)
          | _, _ => false
      | _, _ => return false
    | _ => return false

/-- Honest-run completeness of `pakeToApakeLocalHybrid`: under `C = ∅`, honest registration and
login with matching passwords deliver identical non-abort keys to server `0` and client `1` with
probability `1` (for both `allowEnvCompromise = true` and `false`). -/
theorem eval_exec_pakeToApakeLocal_honest_complete (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen))
      (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      ∅ (pakeToApakeHonestCompleteEnv uid sid pw) κ z).eval = PMF.pure true := by
  rw [eval_exec_pakeToApakeLocal_eq_runWith]
  unfold pakeToApakeHonestCompleteEnv
  set step := realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ ∅
  set st0 : RealLocalState := realLocalInit κ ∅
  have hstep1 : step (.inl (1, .storePwdFile uid pw)) st0 =
      (BitString.uniformList (saltLen κ)).bind fun salt =>
        (BitString.uniformList (outLen κ)).map fun rw =>
          (none,
            ⟨st0.proto.setFile uid { salt := salt, rw := rw, compromised := false },
              st0.pake, [({ uid := uid, salt := salt, pw := pw }, rw)]⟩) := by
    simp only [step, realLocalStep, realLocalStepParty, Finset.notMem_empty, ↓reduceIte, st0,
      realLocalInit, PAKEtoAPAKEState.getFile, List.lookup_nil, memoize, decide_false,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    rfl
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep1, PMF.bind_bind,
    PMF.map_bind]
  refine (congrArg (PMF.bind (BitString.uniformList (saltLen κ))) ?_).trans (PMF.bind_const _ _)
  funext salt
  rw [PMF.bind_map, PMF.map_bind]
  refine (congrArg (PMF.bind (BitString.uniformList (outLen κ))) ?_).trans (PMF.bind_const _ _)
  funext rw
  let hq : PAKEtoAPAKEHashQuery := { uid := uid, salt := salt, pw := pw }
  let mk (p : PAKEtoAPAKEState) (pk : PAKEState PAKEKeyBundle) : RealLocalState :=
    ⟨p, pk, [(hq, rw)]⟩
  let p1 := st0.proto.setFile uid { salt := salt, rw := rw, compromised := false }
  let p2 := p1.setServer sid { uid := uid, salt := salt }
  let p3 := p2.setClient sid { uid := uid, pw := pw }
  let p4 := p3.setClient sid { uid := uid, pw := pw, salt := some salt }
  let pk1 := st0.pake.setRecord 0 sid { password := rw, status := .fresh, key := none }
  let pk2 := pk1.setRecord 1 sid { password := rw, status := .fresh, key := none }
  have hst1 : step (.inl (0, .serverSession sid uid)) (mk p1 st0.pake) =
      PMF.pure (none, mk p2 pk1) := by
    simp [step, realLocalStep, realLocalStepParty, mk, p1, p2, pk1, st0, realLocalInit,
      fpakeOnInput, PAKEtoAPAKEState.getFile, PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setFile,
      ForMathlib.List.lookup_upsertAssoc, PAKEState.isCorrupt, PAKEState.getRecord]
  have hst2 : step (.inr (.inr (.outer (.readServerSalt sid)))) (mk p2 pk1) =
      PMF.pure (.inr (.inl (.serverSalt (some (uid, salt)))), mk p2 pk1) := by
    simp [step, realLocalStep, realLocalStepOuterNet, mk, p2]
  have hst3 : step (.inl (1, .clientSession sid uid pw)) (mk p2 pk1) =
      PMF.pure (none, mk p3 pk1) := by
    simp [step, realLocalStep, realLocalStepParty, mk, p3, p2, p1, st0, realLocalInit,
      PAKEtoAPAKEState.getClient, PAKEtoAPAKEState.setServer, PAKEtoAPAKEState.setFile]
  have hst4 : step (.inr (.inr (.outer (.deliverSalt sid salt)))) (mk p3 pk1) =
      PMF.pure (.inr (.inl (.ack true)), mk p4 pk2) := by
    simp [step, realLocalStep, realLocalStepOuterNet, mk, p4, p3, pk2, pk1, st0, realLocalInit,
      memoize, hq, fpakeOnInput, PAKEState.isCorrupt, PAKEState.getRecord, PAKEState.setRecord]
  have hst5 : step (.inr (.inr (.sub 0 (.inr (.newKey sid 0 none))))) (mk p4 pk2) =
      (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
        (.inr (.inr ⟨0, .inr (.keyDelivered (some { status := .fresh, completed := true }))⟩),
          mk p4 (pk2.setRecord 0 sid { password := rw, status := .fresh, key := some b })) := by
    simp [step, realLocalStep, realLocalStepSub, mk, pk2, pk1, st0, realLocalInit, fpakeOnBackdoor,
      PAKEState.freshPartnerKey, partner, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  change (ProbOracleComp.runWith step _ (mk p1 st0.pake)).map Prod.fst = PMF.pure true
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hst1, hst2, hst3, hst4,
    hst5, PMF.pure_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine (congrArg (PMF.bind (sampleKeyBundle keyLen kcLen κ).eval) ?_).trans (PMF.bind_const _ _)
  funext b
  let pk3 := pk2.setRecord 0 sid { password := rw, status := .fresh, key := some b }
  let pk4 := pk3.setRecord 1 sid { password := rw, status := .fresh, key := some b }
  let p5 := p4.setClient sid
    { uid := uid, pw := pw, salt := some salt, outcome := some (.key b.key) }
  let p6 := p5.setServer sid { uid := uid, salt := salt, outcome := some (.key b.key) }
  have hc4 : ∀ p, pk4.isCorrupt p = false := fun p => by fin_cases p <;> rfl
  have hst6 : step (.inr (.inr (.sub 0 (.inr (.newKey sid 1 none))))) (mk p4 pk3) =
      PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
        (some { status := .fresh, completed := true }))⟩), mk p4 pk4) := by
    simp [step, realLocalStep, realLocalStepSub, mk, pk4, pk3, pk2, fpakeOnBackdoor,
      PAKEState.freshPartnerKey, partner, show pk3.isCorrupt 0 = false from rfl]
  have hst7 : step (.inr (.inr (.outer (.readServerConfirm sid)))) (mk p4 pk4) =
      PMF.pure (.inr (.inl (.confirmTag (some b.kcS))), mk p4 pk4) := by
    simp [step, realLocalStep, realLocalStepOuterNet, mk, p4, p3, p2, pk4, pk3, fpakeOnInput, hc4,
      extractBundle, PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setClient,
      PAKEtoAPAKEState.setServer, ForMathlib.List.lookup_upsertAssoc]
  have hst8 : step (.inr (.inr (.outer (.readClientConfirm sid)))) (mk p4 pk4) =
      PMF.pure (.inr (.inl (.confirmTag (some b.kcC))), mk p4 pk4) := by
    simp [step, realLocalStep, realLocalStepOuterNet, mk, p4, pk4, fpakeOnInput, hc4, extractBundle]
  have hst9 : step (.inr (.inr (.outer (.deliverServerConfirm sid b.kcS)))) (mk p4 pk4) =
      PMF.pure (.inr (.inl (.ack true)), mk p5 pk4) := by
    simp [step, realLocalStep, realLocalStepOuterNet, mk, p5, p4, pk4, fpakeOnInput, hc4,
      extractBundle]
  have hst10 : step (.inr (.inr (.outer (.deliverClientConfirm sid b.kcC)))) (mk p5 pk4) =
      PMF.pure (.inr (.inl (.ack true)), mk p6 pk4) := by
    simp [step, realLocalStep, realLocalStepOuterNet, mk, p6, p5, p4, p3, p2, pk4, pk3,
      fpakeOnInput, hc4, extractBundle, PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setClient,
      PAKEtoAPAKEState.setServer, ForMathlib.List.lookup_upsertAssoc]
  have hst11 : step (.inl (0, .poll sid)) (mk p6 pk4) =
      PMF.pure (some (.key b.key), mk p6 pk4) := by
    simp [step, realLocalStep, realLocalStepParty, mk, p6]
  have hst12 : step (.inl (1, .poll sid)) (mk p6 pk4) =
      PMF.pure (some (.key b.key), mk p6 pk4) := by
    simp [step, realLocalStep, realLocalStepParty, mk, p6, p5, PAKEtoAPAKEState.getClient,
      PAKEtoAPAKEState.setServer, PAKEtoAPAKEState.setClient, ForMathlib.List.lookup_upsertAssoc]
  change (step _ (mk p4 pk3)).bind _ = PMF.pure true
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    hst6, hst7, hst8, hst9, hst10, hst11, hst12, PMF.pure_bind, PMF.pure_map, decide_true]

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
