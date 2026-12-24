/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete
public import CslibFrontier.Crypto.Computational.GPVIBE.IBE
public import CslibFrontier.Crypto.Computational.GPVIBE.WordOracle
public import CslibFrontier.Crypto.Computational.LWE.Concrete
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Abstract-Trapdoor Reduction Steps, Query-Cap Compilation, and Sharpness for `GPVIBE`

Packages the idealized Dual-Regev IBE reduction step (`gpvIBE_ideal_ind_id_cpa_advantage_le` in
`CslibFrontier.Crypto.Computational.GPVIBE.IBE`) and its uniform strict-PPT word reduction
(`CslibFrontier.Crypto.Computational.GPVIBE.WordOracle`) with:

* normalized error surface `gpvIBEConcreteError` (`gpvIBE_advantage_le_concreteError`);
* untruncated word-level query-cap compilation (`GPVWordAdversary.toTyped`) from native
  `ComputesOracleInTimeAndQueriesOn` / `ComputesOracleInTimeOn` stage certificates;
* abstract-trapdoor per-adversary existential finite-control
  (`exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin`) and asymptotic
  (`gpvIBE_negligible_of_decisionLWE`) intermediate reduction steps after
  [GentryPeikertVaikuntanathan2008] against `(m + 1)`-sample `DecisionLWE` for
  `GPVWordAdversaryFamily.IsPPT` with `κ`-dependent trapdoor families `{Trapdoor : ℕ → Type}`
  (`#13801` item 1; NOT the cited PPT IND-ID-CPA security theorem of
  [GentryPeikertVaikuntanathan2008]);
* explicit sharpness and refutation witnesses for `w = 0` correctness collapse, `kCache`
  self-query collapse, and noiseless `η = 0` (`0`-query and `(1, 0)`-query) IBE breaks.

General `DecisionLWE` finite-control recovery and noiseless-LWE refutations live in
`CslibFrontier.Crypto.Computational.LWE.Concrete`.

## Scope and honest security caveats

* `gpvIBEGame` and `gpvIBELWEAdv` (`IBESim.lean`, `IBEEager.lean`) are `noncomputable` `PMF` /
  `OracleComp` experiments parameterized by an abstract `DualRegev.GPVTrapdoor`. In this module,
  `gpvWordLWEDistinguisher` realizes the LWE distinguisher in strict polynomial time and
  `gpvIBE_negligible_of_decisionLWE` lifts it against `DecisionLWE`, while the trapdoor family `T`
  remains abstract and carries no `IsPPT` certificate (`gpvMPTrapdoorIdeal` discharges `hkey`,
  `hpre`, and `hsyn` noncomputably in `CslibFrontier.Crypto.Computational.GPVIBE.MP12Concrete`;
  polynomial-time `trapGen` / `samplePre` realization remains tracked in `#6861`, `#1213`, and
  `#640`).
* `exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin` and
  `gpvIBE_negligible_of_decisionLWE` are independent of `SamplesShortPreimages`, `0 < w`, and
  `gpvIBE_correct` (degenerate `w κ = 0` satisfies all their premises while
  `¬ (gpvIBE (T κ) (η κ) H).Correct` via `not_gpvIBE_correct_w_zero`).
* Encryption uses modulus `2 ^ w` and centered-binomial error `LWE.noiseLaw w η` instead of a
  general modulus `q` and discrete-Gaussian encryption noise as in
  [GentryPeikertVaikuntanathan2008].
* Object mismatch (open): the security reduction steps here bound advantage in the
  `kCache`-memoized game `gpvIBEGame` (`gpvIBEHandler` in `IBESim.lean`), whereas `gpvIBE_correct`
  (`IBE.lean`) proves correctness for stateless `gpvIBE.keyGen`. `KeyGenReconciliation.lean` proves
  equivalence only for distinct-`Extract` adversaries or pointwise-deterministic `samplePre`
  (incompatible with small `hpre` for non-degenerate `gpvCondPre`), proves the reverse client-side
  deduplication identity (`gpvIBEStatelessGame ... (gpvDedupExtractAdv ...) = gpvIBEGame`), and
  separates unrestricted `gpvIBEStatelessGame` from `gpvIBEGame` (including a repeated-`Extract`
  IND-ID-CPA break).
* `exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin` is a per-adversary existential
  finite-control helper (NOT a concrete finite-budget bound mapping an adversary control profile to
  a wrapper profile, `#5285`): it hoists `∃ B` before `∀ εLWE` and certifies `WithinLWEControl`
  for `gpvWordLWEDistinguisher`, but `B` is still chosen existentially after `adv` and `D_prog`.
* `exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin` and
  `gpvIBE_negligible_of_decisionLWE` construct `gpvWordLWEDistinguisher` directly for any PPT
  preimage sampler `D_prog` within statistical distance `δ_D` of the ideal preimage law `D`.
* `advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn` and
  `advantage_gpvWordAdversary_le_of_computesOracleInTimeOn` are query-cap compilation lemmas onto
  `gpvIBE_advantage_le_concreteError` leaving `noncomputable` `gpvIBELWEProb` on the right-hand
  side.

## Main definitions

* `Cslib.Crypto.GPVIBE.gpvIBEConcreteError`: normalized IND-ID-CPA error surface combining
  `ε_keyGen`, `ε_pre`, `ε_syn`, query budgets `(q₁, q₂)`, and `ε_lwe`.
* `Cslib.Crypto.GPVIBE.gpvChooseInputLen`, `Cslib.Crypto.GPVIBE.gpvGuessInputLen`:
  word-stage input-length envelopes for `GPVIBE` (alongside `encGPVChallenge`, `GPVWordAdversary`,
  `GPVWordAdversary.toTyped`, `GPVWordAdversaryFamily`, `GPVWordAdversaryFamily.atParam`, and
  `gpvWordLWEDistinguisher` re-exported from `WordOracle.lean`).
* `Cslib.Crypto.GPVIBE.gpvZeroQueryNoiselessAdv`, `Cslib.Crypto.GPVIBE.gpvSelfExtractAdv`,
  `Cslib.Crypto.GPVIBE.gpvOneQueryNoiselessAdv`: explicit sharpness and refutation witnesses.

## Main results

* `Cslib.Crypto.GPVIBE.gpvIBE_advantage_le_concreteError`: normalized form of
  `gpvIBE_ideal_ind_id_cpa_advantage_le`.
* `Cslib.Crypto.GPVIBE.exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin`,
  `Cslib.Crypto.GPVIBE.gpvIBE_negligible_of_decisionLWE`: abstract-trapdoor per-adversary
  existential finite-control and asymptotic `DecisionLWE` intermediate reduction steps for
  `kCache`-memoized `gpvIBEGame` (`#13801` item 1; not the cited PPT IND-ID-CPA security theorem of
  [GentryPeikertVaikuntanathan2008]).
* `Cslib.Crypto.GPVIBE.advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn`,
  `Cslib.Crypto.GPVIBE.advantage_gpvWordAdversary_le_of_computesOracleInTimeOn`: query-cap
  compilation bounds for untruncated `GPVWordAdversary.toTyped`.
* `Cslib.Crypto.GPVIBE.succProbability_decryptionErrorGame_w_zero`,
  `Cslib.Crypto.GPVIBE.not_gpvIBE_decryptionError_succWithin_w_zero`,
  `Cslib.Crypto.GPVIBE.not_gpvIBE_correct_w_zero`: `w = 0` correctness collapse witnesses.
* `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one`,
  `Cslib.Crypto.GPVIBE.not_gpvIBE_indistinguishableWithin_n_zero`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvSelfExtractAdv_eq_zero`,
  `Cslib.Crypto.GPVIBE.advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one`,
  `Cslib.Crypto.GPVIBE.not_gpvIBE_indistinguishableWithin_noiseless`: `kCache` self-query
  collapse and noiseless `η = 0` IBE refutations.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008].
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

/-! ### Normalized Error Surface (`#13801`) -/

section ConcreteGPVIBE

/-- Concrete IND-ID-CPA error surface combining trapdoor regularity `ε_keyGen`, preimage distance
`ε_pre`, leftover-hash syndrome error `ε_syn`, query budgets `(q₁, q₂)`, and LWE distinguishing
advantage `ε_lwe`. -/
@[expose] noncomputable def gpvIBEConcreteError
    (q₁ q₂ : ℕ) (ε_keyGen ε_pre ε_syn ε_lwe : ℝ≥0) : ℝ≥0 :=
  2 * ε_keyGen +
    2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * ε_pre +
    2 * ((2 * q₁ + q₂ + 2 : ℕ) : ℝ≥0) * ε_syn +
    2 * ((q₁ + 1 : ℕ) : ℝ≥0) * ε_lwe

/-- Normalizes `gpvIBE_ideal_ind_id_cpa_advantage_le` in terms of `gpvIBEConcreteError`. -/
theorem gpvIBE_advantage_le_concreteError {n m w η q₁ q₂ : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q₁ q₂)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      gpvIBEConcreteError q₁ q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η q₁ D adv) := by
  refine (gpvIBE_ideal_ind_id_cpa_advantage_le T D adv hq hkey hpre hsyn).trans_eq ?_
  unfold gpvIBEConcreteError
  push_cast
  ring

/-! ### Untruncated Word-Adversary Query-Cap Compilation -/

/-- Exact `choose` stage encoded input length (`m * n * w`) over `Cslib.Matrix.encBinary m n w`. -/
@[expose] def gpvChooseInputLen (n m w : ℕ) : ℕ := m * n * w

/-- Exact `guess` stage encoded input length envelope given saved-state length `≤ LO`. -/
@[expose] def gpvGuessInputLen (m w LO : ℕ) : ℕ := 2 * LO + 1 + (m + 1) * w

private theorem length_gpvGuessInput_le {m w LO : ℕ} {st : List Bool}
    (ct : DualRegev.Ciphertext m w) (hst : st.length ≤ LO) :
    (encProd encBits encBits (st, DualRegev.serializeCiphertext ct)).length ≤
      gpvGuessInputLen m w LO := by
  dsimp only [gpvGuessInputLen]
  have hlen : (encProd encBits encBits (st, DualRegev.serializeCiphertext ct)).length =
      2 * st.length + 1 + (m + 1) * w := by
    enc_len [DualRegev.length_serializeCiphertext]
  rw [hlen]
  gcongr

private theorem gpvWordOracleStep_isQueryBounded {n m w : ℕ}
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (q : Bool × List Bool) :
    ProbOracleComp.IsQueryBounded
      (if q.1 then encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool))
          (Sum.inr q.2)
       else encodePre <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool))
          (Sum.inl q.2)) 1 := by
  cases q.1 <;> exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

private theorem gpvWordTrunc_game_and_lweProb_eq {n m w η q₁ LO : ℕ} {Trapdoor : Type}
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary)
    (hchoose : ∀ {State : Type} (oracle : Bool × List Bool → StateT State PMF (List Bool))
        (s : State) (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
        {ch : GPVIBEChallenge (List Bool)} {s' : State},
      (ch, s') ∈ (ProbOracleComp.runWith oracle (adv.choose (Cslib.Matrix.toBinary A)) s).support →
        (encGPVChallenge ch).length ≤ LO) :
    let advT := adv.toTyped n m w encodePre encodeH
    let advTruncT := (GPVWordAdversary.mk adv.choose
      (fun st ct => adv.guess (st.take LO) ct)).toTyped n m w encodePre encodeH
    gpvIBEGame T η advT false = gpvIBEGame T η advTruncT false ∧
      gpvIBEGame T η advT true = gpvIBEGame T η advTruncT true ∧
      gpvIBELWEProb η q₁ D advT = gpvIBELWEProb η q₁ D advTruncT := by
  intro advT advTruncT
  have hlen {State : Type}
      (O : (q : List Bool ⊕ List Bool) → StateT State PMF (GPVIBEOracleSpec n m w (List Bool) q))
      (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (s₀ : State)
      {ch : GPVIBEChallenge (List Bool)} {s₁ : State}
      (hmem : (ch, s₁) ∈ (ProbOracleComp.runWith O (advT.choose A) s₀).support) :
      ch.state.length ≤ LO := by
    dsimp only [advT, GPVWordAdversary.toTyped] at hmem
    rw [ProbOracleComp.runWith_simulate] at hmem
    have hst : ch.state.length ≤ (encGPVChallenge ch).length := by
      simpa [encBits] using encGPVChallenge_state_length_le ch
    exact hst.trans (hchoose _ s₀ A hmem)
  have hgame (bit : Bool) : gpvIBEGame T η advT bit = gpvIBEGame T η advTruncT bit := by
    unfold gpvIBEGame gpvIBEGameCore
    refine PMF.bind_congr_on_support _ _ _ fun ⟨A, tr⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨ch, st₁⟩ hmem => ?_
    dsimp only [advT, advTruncT, GPVWordAdversary.toTyped]
    rw [List.take_of_length_le (hlen _ A _ hmem)]
  have hlwe : gpvIBELWEProb η q₁ D advT = gpvIBELWEProb η q₁ D advTruncT := by
    have hadv : gpvIBELWEAdv q₁ D advT = gpvIBELWEAdv q₁ D advTruncT := funext fun M => by
      unfold gpvIBELWEAdv gpvIBESimPhase
      refine PMF.bind_congr_on_support _ _ _ fun bit _ => congrArg (PMF.map fun x => x ^^ bit)
        (PMF.bind_congr_on_support _ _ _ fun iStar _ =>
          PMF.bind_congr_on_support _ _ _ fun ⟨ch, st₁⟩ hmem => ?_)
      dsimp only [advT, advTruncT, GPVWordAdversary.toTyped]
      rw [List.take_of_length_le (hlen _ _ _ hmem)]
    simp only [gpvIBELWEProb, hadv]
  exact ⟨hgame false, hgame true, hlwe⟩

/-- **Query-cap compilation onto `gpvIBE_advantage_le_concreteError` from stage-1
`ComputesOracleInTimeAndQueriesOn` and a stage-2 oracle query cap:** uses `hChoose.1.length_le` to
bound the untruncated saved state length `ch.state.length ≤ LO` and compiles `adv.toTyped` onto
`gpvIBEConcreteError` (leaving `noncomputable` `gpvIBELWEProb` on the right-hand side; `#13801`).
-/
theorem advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn
    {n m w η : ℕ} {Trapdoor : Type} (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) {t₁ q₁ q₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeAndQueriesOn (Cslib.Matrix.encBinary m n w) encGPVChallenge
      (fun A => t₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => q₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => adv.choose (Cslib.Matrix.encBinary m n w A)))
    (hGuess : ∀ st ct,
      (adv.guess st ct).IsQueryBounded (q₂ (encProd encBits encBits (st, ct)).length))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    let I₁ := gpvChooseInputLen n m w
    let Q₁ := stepEnvelope q₁ I₁
    let LO := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope q₂ (gpvGuessInputLen m w LO)
    let advT := adv.toTyped n m w encodePre encodeH
    Game.advantage (gpvIBEGame T η advT false) (gpvIBEGame T η advT true) ≤
      gpvIBEConcreteError Q₁ Q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η Q₁ D advT) := by
  intro I₁ Q₁ LO Q₂ advT
  let advTruncT := (GPVWordAdversary.mk adv.choose
    (fun st ct => adv.guess (st.take LO) ct)).toTyped n m w encodePre encodeH
  have hq : advTruncT.QueryBounded Q₁ Q₂ :=
    ⟨fun A => ProbOracleComp.IsQueryBounded.simulate (gpvWordOracleStep_isQueryBounded encodePre
        encodeH) ((hChoose.2 A).mono (le_stepEnvelope q₁ (by
          simp [Cslib.Matrix.encBinary, I₁, gpvChooseInputLen, Cslib.Matrix.length_toBinary]))),
     fun st ct => ProbOracleComp.IsQueryBounded.simulate (gpvWordOracleStep_isQueryBounded encodePre
        encodeH) ((hGuess (st.take LO) (DualRegev.serializeCiphertext ct)).mono
          (le_stepEnvelope q₂ (length_gpvGuessInput_le ct (List.length_take_le LO st))))⟩
  obtain ⟨hgF, hgT, hlwe⟩ := gpvWordTrunc_game_and_lweProb_eq (η := η) (q₁ := Q₁) (LO := LO) T D
    encodePre encodeH adv fun oracle s A ch s' hsupp => (hChoose.1.length_le A oracle s s'
      hsupp).trans (le_stepEnvelope t₁ (by simp [Cslib.Matrix.encBinary, I₁, gpvChooseInputLen,
        Cslib.Matrix.length_toBinary]))
  rw [hgF, hgT, hlwe]
  exact gpvIBE_advantage_le_concreteError T D advTruncT hq hkey hpre hsyn

/-- **Query-cap compilation onto `gpvIBE_advantage_le_concreteError` from native
`ComputesOracleInTimeOn` stage clocks alone:** derives stage query caps via
`ComputesOracleInTimeOn.isQueryBounded` and applies
`advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn` to untruncated `adv.toTyped`.
-/
theorem advantage_gpvWordAdversary_le_of_computesOracleInTimeOn
    {n m w η : ℕ} {Trapdoor : Type} (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (encodePre : (Fin m → ℤ) → List Bool) (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) {t₁ t₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeOn (Cslib.Matrix.encBinary m n w) encGPVChallenge
      (fun A => t₁ (Cslib.Matrix.encBinary m n w A).length)
      (fun A => adv.choose (Cslib.Matrix.encBinary m n w A)))
    (hGuess : ComputesOracleInTimeOn (encProd encBits encBits) encBool
      (fun p => t₂ (encProd encBits encBits p).length)
      (fun p => adv.guess p.1 p.2))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    let I₁ := gpvChooseInputLen n m w
    let Q₁ := stepEnvelope t₁ I₁
    let Q₂ := stepEnvelope t₂ (gpvGuessInputLen m w Q₁)
    let advT := adv.toTyped n m w encodePre encodeH
    Game.advantage (gpvIBEGame T η advT false) (gpvIBEGame T η advT true) ≤
      gpvIBEConcreteError Q₁ Q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η Q₁ D advT) :=
  advantage_gpvWordAdversary_le_of_computesOracleInTimeAndQueriesOn T D
    encodePre encodeH adv ⟨hChoose, fun _ => hChoose.isQueryBounded _⟩
    (fun st ct => hGuess.isQueryBounded (st, ct)) hkey hpre hsyn

end ConcreteGPVIBE

/-! ### Sharpness and Refutation Witnesses -/

section SharpnessAndRefutations

/-- **Width `w = 0` correctness refutation:** at modulus `2 ^ 0 = 1`, `gpvIBE.decrypt` collapses
every ciphertext to `some false` (`LWE.decode_zero`), so `IBE.decryptionErrorGame` wins with exact
probability `1`. -/
theorem succProbability_decryptionErrorGame_w_zero {n m η : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) (id₀ : ID) :
    Game.succProbability
      ((gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true))) = 1 := by
  have heval :
      (gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true)) = PMF.pure true := by
    unfold IBE.decryptionErrorGame gpvIBE
    simp only [pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    simp [DualRegev.decrypt]
  rw [heval]
  simp [Game.succProbability]

/-- Any concrete `Game.SuccWithin` bound strictly below `1` on `decryptionErrorGame` at `w = 0`
is refuted (matching `IBE.succWithin_decryptionErrorGame_of_correct`). -/
theorem not_gpvIBE_decryptionError_succWithin_w_zero {n m η : ℕ} {Trapdoor ID Resource : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) (id₀ : ID)
    {Within : ℕ → Resource →
      (ℕ → _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ 0)) → ProbComp (ID × Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hadmit : Within κ r (fun _ _ => pure (id₀, true))) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (fun A k => (gpvIBE T η H).decryptionErrorGame (A k)) Within ε := by
  intro hsucc
  have h1 := succProbability_decryptionErrorGame_w_zero T H id₀ (η := η)
  exact not_lt_of_ge ((h1.symm.le).trans (hsucc κ r _ hadmit)) hlt

/-- `w = 0` sharpness: `gpvIBE T η H` fails `(gpvIBE T η H).Correct` whenever `w = 0`. -/
theorem not_gpvIBE_correct_w_zero {n m η : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m 0 Trapdoor) (H : ID → Fin n → ZMod (2 ^ 0)) [Nonempty ID] :
    ¬ (gpvIBE T η H).Correct := by
  intro hcorr
  obtain ⟨id₀⟩ := ‹Nonempty ID›
  have h0 : Game.succProbability
      ((gpvIBE T η H).decryptionErrorGame (fun _ => pure (id₀, true))) = 0 :=
    (IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero _).mp hcorr _
  have h1 := succProbability_decryptionErrorGame_w_zero T H id₀ (η := η)
  exact absurd (h0.symm.trans h1) zero_ne_one

/-- Deterministic `0`-query adversary breaking `n = 0, η = 0` `gpvIBEGame` with exact advantage
`1` for any `w ≥ 1`. -/
@[expose] def gpvZeroQueryNoiselessAdv (m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary 0 m w ID where
  choose _ := pure ⟨id₀, false, true, []⟩
  guess _ ct := pure (decide (ct.scalar = LWE.encodeBit w true))

/-- `gpvZeroQueryNoiselessAdv` makes `0` queries in both phases. -/
theorem isQueryBounded_gpvZeroQueryNoiselessAdv (m w : ℕ) {ID : Type} (id₀ : ID) :
    (gpvZeroQueryNoiselessAdv m w id₀).QueryBounded 0 0 :=
  ⟨fun _ => .pure _ 0, fun _ _ => .pure _ 0⟩

/-- At dimension `n = 0` and noise `η = 0` (`1 ≤ w`), `gpvZeroQueryNoiselessAdv` achieves exact
advantage `1` in `gpvIBEGame` using `0` queries. -/
theorem advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one {m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor 0 m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w) :
    Game.advantage
      (gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) false)
      (gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) true) = 1 := by
  have heval (bit : Bool) :
      gpvIBEGame T 0 (gpvZeroQueryNoiselessAdv m w id₀) bit = PMF.pure bit := by
    unfold gpvIBEGame gpvIBEGameCore gpvZeroQueryNoiselessAdv
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨A, tr⟩ _ => ?_
    simp only [pmf_norm, ProbOracleComp.runWith_pure, memoize, List.lookup_nil]
    refine PMF.bind_eq_pure_of_forall_mem_support fun uStar _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
    have hx₀0 : x₀ = 0 := by omega
    have hdot : uStar ⬝ᵥ s = 0 := by simp [dotProduct]
    simp only [hx₀0, DualRegev.encryptWithCoins, LWE.encodeBit, hdot, Int.cast_zero, zero_add,
      add_zero, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero, zero_mul,
        Bool.toNat_true, Nat.cast_one, one_mul]
      exact congrArg PMF.pure (decide_eq_false (by
        simpa [LWE.encodeBit] using (LWE.encodeBit_true_ne_zero hw).symm))
    · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one, one_mul, decide_true]
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Concrete `0`-query IND-ID-CPA refutation at `n = 0, η = 0, 1 ≤ w`: no query-bounded
`IndistinguishableWithin` bound can drop strictly below `1`. -/
theorem not_gpvIBE_indistinguishableWithin_n_zero {m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor 0 m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (κ q₁ q₂ : ℕ) (hlt : ε κ (q₁, q₂) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (adv : GPVIBEAdversary 0 m w ID) _ => gpvIBEGame T 0 adv false)
      (fun (adv : GPVIBEAdversary 0 m w ID) _ => gpvIBEGame T 0 adv true)
      (fun _ q adv => adv.QueryBounded q.1 q.2) ε :=
  Game.IndistinguishableWithin.not_of_lt κ (q₁, q₂) (gpvZeroQueryNoiselessAdv m w id₀)
    ⟨fun A => ((isQueryBounded_gpvZeroQueryNoiselessAdv m w id₀).1 A).mono (Nat.zero_le _),
     fun st ct => ((isQueryBounded_gpvZeroQueryNoiselessAdv m w id₀).2 st ct).mono (Nat.zero_le _)⟩
    (by simpa [advantage_gpvIBEGame_gpvZeroQueryNoiselessAdv_eq_one T id₀ hw] using hlt)

/-- Target-identity `Extract` self-query adversary `(q₁ = 0, q₂ = 1)` exercising the `kCache` log
guard. -/
@[expose] def gpvSelfExtractAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary n m w ID where
  choose _ := pure ⟨id₀, false, true, []⟩
  guess _ _ := do
    let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec n m w ID) (Sum.inl id₀)
    return true

/-- Querying `Extract id₀` voids the adversary's challenge output via the `kCache` guard, yielding
exact `0` advantage for all parameters. -/
theorem advantage_gpvIBEGame_gpvSelfExtractAdv_eq_zero {n m w η : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) :
    Game.advantage
      (gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) false)
      (gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) true) = 0 := by
  have heval (bit : Bool) :
      gpvIBEGame T η (gpvSelfExtractAdv n m w id₀) bit = PMF.pure false := by
    simp [gpvIBEGame, gpvIBEGameCore, gpvSelfExtractAdv, gpvIBEHandler, memoize,
      Function.comp_def, PMF.map, PMF.bind_const]
  rw [heval false, heval true, Game.advantage_self]

open Classical in
/-- `(1, 0)`-query noiseless IBE adversary querying `H id₀`, forwarding `(u₀; A)` in its saved
state, and checking `∃ s, A *ᵥ s = ct.vector ∧ u₀ ⬝ᵥ s + LWE.encodeBit w true = ct.scalar`. -/
@[expose] noncomputable def gpvOneQueryNoiselessAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    GPVIBEAdversary n m w ID where
  choose A := do
    let u₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec n m w ID) (Sum.inr id₀)
    return ⟨id₀, false, true,
      Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i))⟩
  guess st ct :=
    let M := Cslib.Matrix.ofBinary (m + 1) n w st
    let A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) := fun i j => M i.succ j
    let u₀ : Fin n → ZMod (2 ^ w) := fun j => M 0 j
    pure (decide (∃ s : Fin n → ZMod (2 ^ w),
      A *ᵥ s = ct.vector ∧ u₀ ⬝ᵥ s + LWE.encodeBit w true = ct.scalar))

/-- `gpvOneQueryNoiselessAdv` makes `(1, 0)` oracle queries. -/
theorem isQueryBounded_gpvOneQueryNoiselessAdv (n m w : ℕ) {ID : Type} (id₀ : ID) :
    (gpvOneQueryNoiselessAdv n m w id₀).QueryBounded 1 0 :=
  ⟨fun _ =>
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (Sum.inr id₀)).bind fun _ => .pure _ 0,
    fun _ _ => .pure _ 0⟩

/-- Under noiseless encryption `η = 0` (`1 ≤ w`), whenever every trapdoor-generated matrix `A`
has trivial right kernel (`∀ s, A *ᵥ s = 0 → s = 0`), `gpvOneQueryNoiselessAdv` breaks
`gpvIBEGame` with exact advantage `1` in `(1, 0)` queries. -/
theorem advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one {n m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    (hinj : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ s : Fin n → ZMod (2 ^ w), keys.1 *ᵥ s = 0 → s = 0) :
    Game.advantage
      (gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) false)
      (gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) true) = 1 := by
  classical
  have heval (bit : Bool) :
      gpvIBEGame T 0 (gpvOneQueryNoiselessAdv n m w id₀) bit = PMF.pure bit := by
    unfold gpvIBEGame gpvIBEGameCore gpvOneQueryNoiselessAdv
    refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨A, tr⟩ hkeys => ?_
    simp only [pmf_norm, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, gpvIBEHandler, memoize, List.lookup]
    refine PMF.bind_eq_pure_of_forall_mem_support fun u₀ _ => ?_
    simp only [beq_self_eq_true, PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
    have hx0 : x = 0 := funext fun i => Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hx i))
    have hx₀0 : x₀ = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hx₀)
    have hcast0 : DualRegev.castVector w (0 : Fin m → ℤ) = 0 := by
      ext i; simp [DualRegev.castVector]
    have hM : Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i))) =
        _root_.Matrix.of (Fin.cons u₀ fun i => A i) := Cslib.Matrix.ofBinary_toBinary _
    have hdecA : (fun i j => (Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i)))) i.succ j) = A := by
      ext i j; simp [hM]
    have hdecU : (fun j => (Cslib.Matrix.ofBinary (m + 1) n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of (Fin.cons u₀ fun i => A i)))) 0 j) = u₀ := by
      ext j; simp [hM]
    simp only [hx0, hx₀0, DualRegev.encryptWithCoins, hcast0, Int.cast_zero, add_zero, hdecA,
      hdecU, show (fun j => u₀ j) = u₀ from rfl, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, LWE.encodeBit, Bool.toNat_false, Nat.cast_zero,
        zero_mul, add_zero, Bool.toNat_true, Nat.cast_one, one_mul]
      have hno : ¬ ∃ s' : Fin n → ZMod (2 ^ w),
          A *ᵥ s' = A *ᵥ s ∧ u₀ ⬝ᵥ s' + LWE.encodeBit w true = u₀ ⬝ᵥ s := by
        rintro ⟨s', hvec, hsc⟩
        have hdiff : A *ᵥ (s' - s) = 0 := by
          rw [Matrix.mulVec_sub, hvec, sub_self]
        have hs' : s' = s := sub_eq_zero.mp (hinj ⟨A, tr⟩ hkeys (s' - s) hdiff)
        subst hs'
        exact LWE.encodeBit_true_ne_zero hw (by simpa using hsc)
      have hno' : ¬ ∃ s' : Fin n → ZMod (2 ^ w),
          A *ᵥ s' = A *ᵥ s ∧ u₀ ⬝ᵥ s' + 2 ^ (w - 1) = u₀ ⬝ᵥ s := by
        simpa [LWE.encodeBit] using hno
      exact congrArg PMF.pure (decide_eq_false hno')
    · simp only [↓reduceIte, LWE.encodeBit, Bool.toNat_true, Nat.cast_one, one_mul]
      exact congrArg PMF.pure (decide_eq_true ⟨s, rfl, rfl⟩)
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Concrete `(1, 0)`-query refutation under noiseless `η = 0` (`1 ≤ w`) for any full-column-rank
trapdoor generator `T`: no query-bounded `IndistinguishableWithin` bound admitting at least one
stage-1 query (`1 ≤ q₁`) can drop strictly below `1`. -/
theorem not_gpvIBE_indistinguishableWithin_noiseless {n m w : ℕ} {Trapdoor ID : Type}
    [DecidableEq ID] (T : GPVTrapdoor n m w Trapdoor) (id₀ : ID) (hw : 1 ≤ w)
    (hinj : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ s : Fin n → ZMod (2 ^ w), keys.1 *ᵥ s = 0 → s = 0)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (κ q₁ q₂ : ℕ) (hq₁ : 1 ≤ q₁) (hlt : ε κ (q₁, q₂) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (adv : GPVIBEAdversary n m w ID) _ => gpvIBEGame T 0 adv false)
      (fun (adv : GPVIBEAdversary n m w ID) _ => gpvIBEGame T 0 adv true)
      (fun _ q adv => adv.QueryBounded q.1 q.2) ε :=
  Game.IndistinguishableWithin.not_of_lt κ (q₁, q₂) (gpvOneQueryNoiselessAdv n m w id₀)
    ⟨fun A => ((isQueryBounded_gpvOneQueryNoiselessAdv n m w id₀).1 A).mono hq₁,
     fun st ct => ((isQueryBounded_gpvOneQueryNoiselessAdv n m w id₀).2 st ct).mono (Nat.zero_le _)⟩
    (by simpa [advantage_gpvIBEGame_gpvOneQueryNoiselessAdv_eq_one T id₀ hw hinj] using hlt)

end SharpnessAndRefutations

/-! ### Uniform Strict-PPT Word Reduction to `(m + 1)`-Sample `DecisionLWE` (`#13801`) -/

section WordPPTReduction

private theorem closeTo_gpvIBESimHandler1PMF {n m w q₁ : ℕ} {ID : Type} [DecidableEq ID]
    {D D' : PMF (Fin m → ℤ)} {δ : ℝ≥0} (hD : CloseTo D D' (δ : ℝ≥0∞))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q₁ + 1)) (req : ID ⊕ ID) (s : GPVIBESimCache n m w ID × Bool) :
    CloseTo (gpvIBESimHandler1PMF D A uSlot iStar req s)
      (gpvIBESimHandler1PMF D' A uSlot iStar req s) (δ : ℝ≥0∞) := by
  rcases s with ⟨cache, ab⟩
  rcases req with id | id <;> simp only [gpvIBESimHandler1PMF] <;> cases hlk : cache.lookup id with
  | some val => rcases val with ⟨_, _ | _⟩ <;> exact (CloseTo.refl _).mono zero_le
  | none => dsimp only; by_cases hlen : cache.length = iStar.val <;>
      [exact (by simp only [hlen, ↓reduceIte]; exact (CloseTo.refl _).mono zero_le);
       exact (by simp only [hlen, ↓reduceIte]; exact hD.map _)]

private theorem closeTo_gpvIBESimHandler2PMF {n m w : ℕ} {ID : Type} [DecidableEq ID]
    {D D' : PMF (Fin m → ℤ)} {δ : ℝ≥0} (hD : CloseTo D D' (δ : ℝ≥0∞))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID)
    (req : ID ⊕ ID) (s : GPVIBESimCache n m w ID × Bool) :
    CloseTo (gpvIBESimHandler2PMF D A idStar req s)
      (gpvIBESimHandler2PMF D' A idStar req s) (δ : ℝ≥0∞) := by
  rcases s with ⟨cache, ab⟩
  rcases req with id | id
  · simp only [gpvIBESimHandler2PMF]
    by_cases hid : id = idStar
    · simp only [hid, ↓reduceIte]; exact (CloseTo.refl _).mono zero_le
    · simp only [hid, ↓reduceIte]
      cases hlk : cache.lookup id with
      | some val => rcases val with ⟨_, _ | _⟩ <;> exact (CloseTo.refl _).mono zero_le
      | none => exact hD.map _
  · simp only [gpvIBESimHandler2PMF]
    cases hlk : cache.lookup id with
    | some _ => exact (CloseTo.refl _).mono zero_le
    | none => exact hD.map _

private theorem gpvIBELWEProb_closeTo_le {n m w η q₁ q₂ : ℕ} {ID : Type} [DecidableEq ID]
    (D D' : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q₁ q₂)
    {δ : ℝ≥0} (hD : CloseTo D D' (δ : ℝ≥0∞)) :
    gpvIBELWEProb η q₁ D adv ≤
      gpvIBELWEProb η q₁ D' adv + 2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * δ := by
  have hadv_close (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) :
      CloseTo (gpvIBELWEAdv q₁ D adv M) (gpvIBELWEAdv q₁ D' adv M)
        (((q₁ + q₂ : ℕ) : ℝ≥0∞) * (δ : ℝ≥0∞)) := by
    unfold gpvIBELWEAdv gpvIBESimPhase
    simp only [PMF.map_bind]
    peel_binds bit iStar
    refine CloseTo.mono ?_ (le_of_eq (show (q₁ : ℝ≥0∞) * (δ : ℝ≥0∞) + (q₂ : ℝ≥0∞) * (δ : ℝ≥0∞) =
        ((q₁ + q₂ : ℕ) : ℝ≥0∞) * (δ : ℝ≥0∞) by push_cast; ring))
    refine (ProbOracleComp.closeTo_runWith_of_isQueryBounded
      (closeTo_gpvIBESimHandler1PMF hD (fun i j => M i.succ j.succ) (fun j => M 0 j.succ) iStar)
      (hq.1 (fun i j => M i.succ j.succ)) ([], false)).bind fun ⟨ch, cache₁, ab₁⟩ _ => ?_
    by_cases hcond :
        (ab₁ || !decide (gpvTargetSlot q₁ (cache₁.map Prod.fst) ch.idStar = iStar)) = true
    · simp only [hcond, ↓reduceIte]
      exact (CloseTo.refl _).mono zero_le
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ((ProbOracleComp.closeTo_runWith_of_isQueryBounded
        (closeTo_gpvIBESimHandler2PMF hD _ ch.idStar) (hq.2 ch.state _) _).map _).map _
  have hdist (law : PMF (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))) :
      Game.advantage (law.bind (gpvIBELWEAdv q₁ D adv)) (law.bind (gpvIBELWEAdv q₁ D' adv)) ≤
        ((q₁ + q₂ : ℕ) : ℝ≥0) * δ := by
    exact_mod_cast Game.closeTo_iff_coe_advantage_le.mp
      (CloseTo.bind_right law fun M _ => hadv_close M)
  unfold gpvIBELWEProb
  have h1 := hdist (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η))
  have h2 := hdist (PMF.uniformOfFintype _)
  game_trans
    [(LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind (gpvIBELWEAdv q₁ D' adv),
     (PMF.uniformOfFintype _).bind (gpvIBELWEAdv q₁ D' adv)]
    using [h1, le_rfl, h2]

private theorem gpvIBE_advantage_le_of_lweAdvantage_closeTo {n m w η q₁ q₂ : ℕ} {Trapdoor : Type}
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (D_prog : ProbComp (List ℤ)) (adv : GPVIBEAdversary n m w (List Bool))
    (hq : adv.QueryBounded q₁ q₂) {ε_keyGen ε_pre ε_syn δ_D ε_lwe : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u ∈ (gpvSyndromeDist D keys.1).support,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind
        fun A => (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind
        fun A => (gpvSyndromeDist D A).map (A, ·)) ε_syn)
    (hD_close : CloseTo D ((ProbComp.eval D_prog).map (gpvVecOfList m)) δ_D)
    (hlwe : ((q₁ + 1 : ℕ) : ℝ≥0) *
      gpvIBELWEProb η q₁ ((ProbComp.eval D_prog).map (gpvVecOfList m)) adv ≤
        2 * ((q₁ + 2 : ℕ) : ℝ≥0) * ε_lwe) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      2 * ε_keyGen +
        2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * ε_pre +
        2 * ((2 * q₁ + q₂ + 2 : ℕ) : ℝ≥0) * ε_syn +
        4 * ((q₁ + 1 : ℕ) : ℝ≥0) * ((q₁ + q₂ : ℕ) : ℝ≥0) * δ_D +
        4 * ((q₁ + 2 : ℕ) : ℝ≥0) * ε_lwe := by
  have hconc := gpvIBE_advantage_le_concreteError (η := η) T D adv hq hkey hpre hsyn
  have hcloseD := gpvIBELWEProb_closeTo_le (η := η) D
    ((ProbComp.eval D_prog).map (gpvVecOfList m)) adv hq hD_close
  have hmain : 2 * ((q₁ + 1 : ℕ) : ℝ≥0) * gpvIBELWEProb η q₁ D adv ≤
      4 * ((q₁ + 1 : ℕ) : ℝ≥0) * ((q₁ + q₂ : ℕ) : ℝ≥0) * δ_D +
        4 * ((q₁ + 2 : ℕ) : ℝ≥0) * ε_lwe := by
    calc 2 * ((q₁ + 1 : ℕ) : ℝ≥0) * gpvIBELWEProb η q₁ D adv
        ≤ 2 * ((q₁ + 1 : ℕ) : ℝ≥0) *
            (gpvIBELWEProb η q₁ ((ProbComp.eval D_prog).map (gpvVecOfList m)) adv +
              2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * δ_D) :=
          mul_le_mul_of_nonneg_left hcloseD bot_le
      _ = 2 * (((q₁ + 1 : ℕ) : ℝ≥0) *
            gpvIBELWEProb η q₁ ((ProbComp.eval D_prog).map (gpvVecOfList m)) adv) +
            4 * ((q₁ + 1 : ℕ) : ℝ≥0) * ((q₁ + q₂ : ℕ) : ℝ≥0) * δ_D := by ring
      _ ≤ 2 * (2 * ((q₁ + 2 : ℕ) : ℝ≥0) * ε_lwe) +
            4 * ((q₁ + 1 : ℕ) : ℝ≥0) * ((q₁ + q₂ : ℕ) : ℝ≥0) * δ_D := by gcongr
      _ = _ := by ring
  unfold gpvIBEConcreteError at hconc
  refine hconc.trans ?_
  calc 2 * ε_keyGen + 2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * ε_pre +
          2 * ((2 * q₁ + q₂ + 2 : ℕ) : ℝ≥0) * ε_syn +
          2 * ((q₁ + 1 : ℕ) : ℝ≥0) * gpvIBELWEProb η q₁ D adv
      ≤ 2 * ε_keyGen + 2 * ((q₁ + q₂ : ℕ) : ℝ≥0) * ε_pre +
          2 * ((2 * q₁ + q₂ + 2 : ℕ) : ℝ≥0) * ε_syn +
          (4 * ((q₁ + 1 : ℕ) : ℝ≥0) * ((q₁ + q₂ : ℕ) : ℝ≥0) * δ_D +
            4 * ((q₁ + 2 : ℕ) : ℝ≥0) * ε_lwe) := by gcongr
    _ = _ := by ring

/-- Per-adversary existential finite-control intermediate step after
[GentryPeikertVaikuntanathan2008]: NOT a concrete finite-budget bound and NOT the cited PPT
IND-ID-CPA security theorem of [GentryPeikertVaikuntanathan2008] (`#13801` item 1, `#5285`).
Scope and object disclosures:
* Post-adversary existential `B`: `B : ControlProfile` is hoisted before `∀ εLWE, hLWE →` (so `B`
  cannot depend on the concrete LWE advantage curve `εLWE`) and explicitly certified to satisfy
  `LWE.WithinLWEControl` for `gpvWordLWEDistinguisher`, but `B` is still chosen existentially after
  `adv` and `D_prog` via `exists_withinControlProfile_of_isPPTOn` without an explicit overhead map
  from an adversary control profile (because `IsOraclePPT` does not yet carry a uniform
  finite-control oracle predicate, `#5285`).
* The trapdoor family `T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) (Trapdoor κ)` is abstract here and
  carries no `IsPPT` certificate (`gpvMPTrapdoorIdeal` discharges `hkey`, `hpre`, and `hsyn`
  noncomputably in `CslibFrontier.Crypto.Computational.GPVIBE.MP12Concrete`; polynomial-time
  `trapGen` / `samplePre` realization remains tracked in `#6861`, `#1213`, and `#640`).
* The step is independent of `SamplesShortPreimages`, `0 < w`, and `gpvIBE_correct`: degenerate
  `w κ = 0` satisfies all premises while `¬ (gpvIBE (T κ) (η κ) H).Correct`
  (`not_gpvIBE_correct_w_zero`).
* Encryption uses modulus `2 ^ w κ` and centered-binomial error `LWE.noiseLaw (w κ) (η κ)` rather
  than a general modulus `q` and discrete-Gaussian noise as in [GentryPeikertVaikuntanathan2008].
* Object mismatch (open): the bound applies to the `kCache`-memoized game `gpvIBEGame`
  (`gpvIBEHandler` in `IBESim.lean`), whereas `gpvIBE_correct` (`IBE.lean`) proves correctness for
  stateless `gpvIBE.keyGen`. Unrestricted `gpvIBEStatelessGame` is separated from `gpvIBEGame`
  (including a repeated-`Extract` IND-ID-CPA break) in `KeyGenReconciliation.lean`.

For any unary polynomial-time parameters `(n, m, w, q₁)`, PPT integer-list preimage sampler
`D_prog` within `δ_D κ` of the ideal preimage law `D κ`, and `GPVWordAdversaryFamily.IsPPT`
adversary `adv` whose typed compilation is `(q₁ κ, q₂ κ)`-query bounded, this step constructs a
single polynomially bounded `ControlProfile` `B` admitting `gpvWordLWEDistinguisher` at every `κ`,
such that any `LWE.WithinLWEControl` bound `εLWE` bounds `gpvIBEGame` advantage in terms of
`εLWE κ B` and the trapdoor, preimage, syndrome, and sampler errors. -/
theorem exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin
    {n m w η q₁ q₂ : ℕ → ℕ} {Trapdoor : ℕ → Type}
    (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) (Trapdoor κ))
    (D : ∀ κ, PMF (Fin (m κ) → ℤ)) (D_prog : ℕ → ProbComp (List ℤ))
    (adv : GPVWordAdversaryFamily)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hD_ppt : IsPPTOn encUnary (encList encIntBin) D_prog) (hadv : adv.IsPPT)
    (hq : ∀ κ, ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
      (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))).QueryBounded (q₁ κ) (q₂ κ))
    {ε_keyGen ε_pre ε_syn δ_D : ℕ → ℝ≥0}
    (hkey : ∀ κ, CloseTo ((ProbComp.eval (T κ).trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
      (ε_keyGen κ))
    (hpre : ∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist (D κ) keys.1).support,
        CloseTo (ProbComp.eval ((T κ).samplePre keys.2 u))
          (gpvCondPre (D κ) keys.1 u) (ε_pre κ))
    (hsyn : ∀ κ, CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))).bind
        fun A => (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))).bind
        fun A => (gpvSyndromeDist (D κ) A).map (A, ·)) (ε_syn κ))
    (hD_close : ∀ κ, CloseTo (D κ)
      ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))) (δ_D κ)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ κ, LWE.WithinLWEControl n (fun κ => m κ + 1) w κ B
        (gpvWordLWEDistinguisher n m w D_prog q₁ adv)) ∧
      ∀ {εLWE : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (DLWE : LWE.Distinguisher n (fun κ => m κ + 1) w) κ =>
            LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
              (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ)) (DLWE κ))
          (fun (DLWE : LWE.Distinguisher n (fun κ => m κ + 1) w) κ =>
            LWE.randomGame (DLWE κ))
          (LWE.WithinLWEControl n (fun κ => m κ + 1) w) εLWE →
        ∀ κ,
          Game.advantage
              (gpvIBEGame (T κ) (η κ) ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
                (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) false)
              (gpvIBEGame (T κ) (η κ) ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
                (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) true) ≤
            2 * ε_keyGen κ +
              2 * ((q₁ κ + q₂ κ : ℕ) : ℝ≥0) * ε_pre κ +
              2 * ((2 * q₁ κ + q₂ κ + 2 : ℕ) : ℝ≥0) * ε_syn κ +
              4 * ((q₁ κ + 1 : ℕ) : ℝ≥0) * ((q₁ κ + q₂ κ : ℕ) : ℝ≥0) * δ_D κ +
              4 * ((q₁ κ + 2 : ℕ) : ℝ≥0) * εLWE κ B := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_gpvWordLWEDistinguisher hn hm hw hq₁ hD_ppt hadv)
  refine ⟨B, hBpoly, hB, fun {εLWE} hLWE κ => ?_⟩
  have hctrl : LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
      (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
      (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) ≤ εLWE κ B :=
    hLWE κ B (gpvWordLWEDistinguisher n m w D_prog q₁ adv) (hB κ)
  have hlwe : ((q₁ κ + 1 : ℕ) : ℝ≥0) *
      gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
        ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
          (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) ≤
      2 * ((q₁ κ + 2 : ℕ) : ℝ≥0) * εLWE κ B :=
    (mul_gpvIBELWEProb_le_advantage n m w η q₁ D_prog adv κ).trans (by gcongr)
  exact gpvIBE_advantage_le_of_lweAdvantage_closeTo (T κ) (D κ) (D_prog κ) _ (hq κ)
    (hkey κ) (hpre κ) (hsyn κ) (hD_close κ) hlwe

/-- Abstract-trapdoor asymptotic intermediate step after [GentryPeikertVaikuntanathan2008]:
NOT the cited PPT IND-ID-CPA security theorem of [GentryPeikertVaikuntanathan2008]
(`#13801` item 1). Scope and object disclosures:
* The trapdoor family `T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) (Trapdoor κ)` is abstract here and
  carries no `IsPPT` certificate (`gpvMPTrapdoorIdeal` discharges `hkey`, `hpre`, and `hsyn`
  noncomputably in `CslibFrontier.Crypto.Computational.GPVIBE.MP12Concrete`; polynomial-time
  `trapGen` / `samplePre` realization remains tracked in `#6861`, `#1213`, and `#640`).
* The step is independent of `SamplesShortPreimages`, `0 < w`, and `gpvIBE_correct`: degenerate
  `w κ = 0` satisfies all premises while `¬ (gpvIBE (T κ) (η κ) H).Correct`
  (`not_gpvIBE_correct_w_zero`).
* Encryption uses modulus `2 ^ w κ` and centered-binomial error `LWE.noiseLaw (w κ) (η κ)` rather
  than a general modulus `q` and discrete-Gaussian noise as in [GentryPeikertVaikuntanathan2008].
* Object mismatch (open): the bound applies to the `kCache`-memoized game `gpvIBEGame`
  (`gpvIBEHandler` in `IBESim.lean`), whereas `gpvIBE_correct` (`IBE.lean`) proves correctness for
  stateless `gpvIBE.keyGen`. Unrestricted `gpvIBEStatelessGame` is separated from `gpvIBEGame`
  (including a repeated-`Extract` IND-ID-CPA break) in `KeyGenReconciliation.lean`.

For any unary polynomial-time parameters `(n, m, w)`, PPT integer-list sampler `D_prog` within
negligible statistical distance `δ_D` of the ideal preimage law `D`, and negligible trapdoor,
preimage, and syndrome errors, `(m + 1)`-sample `DecisionLWE` implies that every
`GPVWordAdversaryFamily.IsPPT` adversary has negligible advantage in `gpvIBEGame`. -/
theorem gpvIBE_negligible_of_decisionLWE {n m w η : ℕ → ℕ} {Trapdoor : ℕ → Type}
    (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) (Trapdoor κ))
    (D : ∀ κ, PMF (Fin (m κ) → ℤ)) (D_prog : ℕ → ProbComp (List ℤ))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hD_ppt : IsPPTOn encUnary (encList encIntBin) D_prog)
    {ε_keyGen ε_pre ε_syn δ_D : ℕ → ℝ≥0}
    (hkey : ∀ κ, CloseTo ((ProbComp.eval (T κ).trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
      (ε_keyGen κ))
    (hpre : ∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist (D κ) keys.1).support,
        CloseTo (ProbComp.eval ((T κ).samplePre keys.2 u))
          (gpvCondPre (D κ) keys.1 u) (ε_pre κ))
    (hsyn : ∀ κ, CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))).bind
        fun A => (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))).bind
        fun A => (gpvSyndromeDist (D κ) A).map (A, ·)) (ε_syn κ))
    (hD_close : ∀ κ, CloseTo (D κ)
      ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))) (δ_D κ))
    (hkey_neg : Negligible ε_keyGen) (hpre_neg : Negligible ε_pre)
    (hsyn_neg : Negligible ε_syn) (hD_neg : Negligible δ_D)
    (hLWE : DecisionLWE n (fun κ => m κ + 1) w (fun κ => LWE.noiseLaw (w κ) (η κ))) :
    ∀ adv : GPVWordAdversaryFamily, adv.IsPPT →
      Negligible fun κ =>
        Game.advantage
          (gpvIBEGame (T κ) (η κ) ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) false)
          (gpvIBEGame (T κ) (η κ) ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) true) := by
  intro adv hadv
  obtain ⟨t₁, ht₁_poly, ht₁⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hadv.1
  obtain ⟨c₁, d₁, hc₁⟩ := ht₁_poly.exists_le
  let q₁ : ℕ → ℕ := fun κ => c₁ * (κ + m κ * n κ * w κ + 1) ^ d₁
  have hq₁_comp : ComputableInPolyTime q₁ encUnary encUnary := by
    unfold q₁
    fun_prop
  obtain ⟨c₂, d₂, hc₂⟩ := hadv.2.query_bounds
  let q₂ : ℕ → ℕ := fun κ => c₂ * (2 * κ + 2 * q₁ κ + (m κ + 1) * w κ + 4) ^ d₂
  have hq₂_comp : ComputableInPolyTime q₂ encUnary encUnary := by
    unfold q₂
    fun_prop
  have hq₁_poly := hq₁_comp.polynomiallyBounded
  have hq₂_poly := hq₂_comp.polynomiallyBounded
  have hlwe_neg : Negligible fun κ => LWE.advantage _ _
      (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) :=
    hLWE _ (isPPT_gpvWordLWEDistinguisher hn hm hw hq₁_comp hD_ppt hadv)
  have hbound (κ : ℕ) :
      Game.advantage
          (gpvIBEGame (T κ) (η κ) ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) false)
          (gpvIBEGame (T κ) (η κ) ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) true) ≤
        2 * ε_keyGen κ + 2 * ((q₁ κ + q₂ κ : ℕ) : ℝ≥0) * ε_pre κ +
          2 * ((2 * q₁ κ + q₂ κ + 2 : ℕ) : ℝ≥0) * ε_syn κ +
          4 * ((q₁ κ + 1 : ℕ) : ℝ≥0) * ((q₁ κ + q₂ κ : ℕ) : ℝ≥0) * δ_D κ +
          4 * ((q₁ κ + 2 : ℕ) : ℝ≥0) * LWE.advantage
            (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
            (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
            (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) := by
    let advTrunc : GPVIBEAdversary (n κ) (m κ) (w κ) (List Bool) :=
      (GPVWordAdversary.mk (adv.choose κ)
        (fun st ct => adv.guess κ (st.take (q₁ κ)) ct)).toTyped (n κ) (m κ) (w κ)
        (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))
    have hqb : advTrunc.QueryBounded (q₁ κ) (q₂ κ) :=
      ⟨fun A => ProbOracleComp.IsQueryBounded.simulate (gpvWordOracleStep_isQueryBounded _ _)
          ((ht₁.isQueryBounded κ (Cslib.Matrix.toBinary A)).mono
            ((hc₁ (κ, (Cslib.Matrix.toBinary A).length)).trans_eq
              (by rw [Cslib.Matrix.length_toBinary]))),
       fun st ct => by
          have hinp_len : (encProd encUnary (encProd encBits encBits)
              (κ, st.take (q₁ κ), DualRegev.serializeCiphertext ct)).length + 1 ≤
              2 * κ + 2 * q₁ κ + (m κ + 1) * w κ + 4 := by
            have := List.length_take_le (q₁ κ) st
            have : (DualRegev.serializeCiphertext ct).length = (m κ + 1) * w κ := by
              rw [DualRegev.serializeCiphertext, Cslib.Matrix.length_toBinary, one_mul]
            enc_len
          exact ProbOracleComp.IsQueryBounded.simulate (gpvWordOracleStep_isQueryBounded _ _)
            (((hc₂ _).1).mono (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hinp_len d₂)))⟩
    obtain ⟨hgF, hgT, hlwe⟩ := gpvWordTrunc_game_and_lweProb_eq (η := η κ) (q₁ := q₁ κ)
      (LO := q₁ κ) (T κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
      (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ)) (adv.atParam κ) fun _ _ A _ _ hs =>
        (ht₁.length_le κ _ _ _ _ hs).trans ((hc₁ (κ, (Cslib.Matrix.toBinary A).length)).trans_eq
          (by simp [q₁, Cslib.Matrix.length_toBinary]))
    dsimp only [GPVWordAdversaryFamily.atParam] at hgF hgT hlwe ⊢
    rw [hgF, hgT]
    exact gpvIBE_advantage_le_of_lweAdvantage_closeTo (T κ) (D κ) (D_prog κ) advTrunc hqb
      (hkey κ) (hpre κ) (hsyn κ) (hD_close κ)
      (hlwe ▸ mul_gpvIBELWEProb_le_advantage n m w η q₁ D_prog adv κ)
  negligible using hbound

end WordPPTReduction

end Cslib.Crypto.GPVIBE
