/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CramerShoup.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Hybrid
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.Encryption.DecryptionBound
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Admissible-Tester and Execution-Bounded UC Emulation of Public-Key Encryption from IND-CCA2

This module establishes simulator-independent computational UC emulation over `pkeSourceProfile` for
the canonical public-key encryption protocol `pkeProtocol E` against `fpke E.validMsg E.dummy` (the
`cslib-frontier` single-session, pull-port variant of plain $\mathcal{F}_{\mathrm{pke}}$; see
`CslibFrontier.Crypto.Protocols.UC.Functionality.PKE` for exact observable differences from the
Canetti-Herzog 2011, Appendix B.2, Figure 14 functionality: first-write-wins ciphertext collisions,
recording only honest-owner encryptions under the registered key, per-request backdoor delivery
where `pkeSim E` serves unrecorded decryption misses with its saved secret key, and
corrupt-encryptor (`C = {1}`) masking and recording under an honest decryptor). The emulation
theorems here are original results in `cslib-frontier`'s pull-based strict-PPT UC model, motivated
by the IND-CCA2 characterization of $\mathcal{F}_{\mathrm{pke}}$; no unrestricted ITM UC theorem is
claimed (#5293, #8377).

Given a perfectly correct, strict-PPT `WordPKEScheme` `E` satisfying `E.LeakagePPT` and
single-challenge `Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt`:

* Every strict-PPT adversary `A` is eligible in `pkeSourceProfile E control`.
* **Sealed-coin black-box port corruption (`0 ∈ C` and `C = {1}`):** `pkeProtocol E` ignores `C`,
  seals `(pk, sk)` inside `RealPKEState` (`pending0` before `.deliver0`, `keys` thereafter), and
  discards both key-generation coins (party `0`) and encryption coins (party `1`) without exposing
  them on any port. When `(0 : Fin 2) ∈ C` (`{0}` and `{0, 1}`), every strict-PPT environment `Z`
  is admitted unconditionally, and real and ideal output laws agree identically (`advantage = 0`)
  by `eval_exec_pkeProtocol_of_mem` (without using `E.Correct`, `INDCCA2On`, or `ExecCap`); the
  corrupted decryptor neither learns `sk` or key-generation coins nor chooses `pk`. When `C = {1}`,
  party `1` is likewise controlled only through its typed port while its encryption coins remain
  sealed and `fpke` still masks/records party `1`'s encryptions under the registered key (strictly
  weaker than Canetti-Herzog coin-exposing static corruption).
* **Purely source-side `ExecCap` for `(0 : Fin 2) ∉ C` (`∅` and `{1}`):** `pkeSourceProfile E
  control` restricts testers solely by `Computational.ExecCap` on the real protocol `pkeProtocol E`
  (no simulator-dependent ideal reply cap). Given a real-side cap `LR`,
  `close_pkeProtocol_of_notMem` bounds both the truncated hybrid gap and the ideal-side
  first-reply-exceeds-`LR` overflow event (which has probability `0` in the real world) via
  `INDCCA2On`, eliminating any ideal-side `RepliesFitOn` assumption on `pkeSim E`.
* **Target profile caveat (`#10521`) vs. `Computational.BoundedEmulation`:** For general
  unbounded-length schemes `E`, `pkeTargetProfile := Computational.Profile.all pkeIdealNetPort` is
  uncapped (it does not enforce ideal-side `ExecCap`, does not rule out `#10521` self-echo
  simulators on `C = {1}` or `C = {0}`, and does not by itself supply `Witness.isPPT_ideal_exec`);
  designated witnesses `witness_pkeProtocol`, `witness_pkeProtocol_wordINDCCA2`, and
  `witness_cramerShoup` expose the concrete simulator `compSim (pkeSim E) A`. Whenever `E` has a
  `κ`-only polynomial output-length bound (`WordPKEScheme.OutputBounded`), `pkeProtocol E`
  satisfies `ProtocolCap` unconditionally, `pkeSourceProfile` and `Profile.execCut` admit every
  strict-PPT environment under `dummyAdversary` across all `C`, `compSim (pkeSim E) A` carries
  ideal-side `ExecCap` onto `fpke`, and `boundedEmulation_pkeProtocol_of_outputBounded`
  (instantiated for multiplicative Cramer-Shoup over `schnorrDecodableGroups` in
  `boundedEmulation_cramerShoup`) establishes full `Computational.BoundedEmulation` (closing
  `#10521` and certifying strict-PPT untruncated ideal executions via
  `BoundedEmulation.exists_efficient_exec`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.pkeTargetProfile`: uncapped ideal-world computational UC profile for
  `fpke` (`Profile.all pkeIdealNetPort`, `#10521`).
* `Cslib.Crypto.Protocols.UC.WordPKEScheme.OutputBounded`: uniform `κ`-only polynomial length bound
  on generated public keys, valid plaintexts, ciphertexts of valid plaintexts, and decrypted
  plaintexts.
* `Cslib.Crypto.Protocols.UC.cramerShoupWordPKEScheme`: bundles multiplicative Cramer-Shoup over a
  `DecodablePrimeOrderGroupFamily` as a `WordPKEScheme` with `F.isElem` validity and constant
  generator-encoding leakage `dummy`.

## Main results

* `Cslib.Crypto.Protocols.UC.witness_pkeProtocol`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_pkeProtocol_admissibleTesters`: designated witness and
  simulator-independent `Computational.EmulatesOn` over `pkeSourceProfile` for any perfectly
  correct, strict-PPT, `INDCCA2On`-secure `WordPKEScheme`.
* `Cslib.Crypto.Protocols.UC.witness_pkeProtocol_wordINDCCA2`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`: direct
  specializations to `Encryption.WordINDCCA2` and `fpkeWord`.
* `Cslib.Crypto.Protocols.UC.protocolCap_pkeProtocol_of_outputBounded`,
  `Cslib.Crypto.Protocols.UC.pkeSourceProfile_tests_dummy_of_outputBounded`,
  `Cslib.Crypto.Protocols.UC.execCut_pkeProtocol_tests_dummy_of_outputBounded`,
  `Cslib.Crypto.Protocols.UC.witness_pkeProtocol_execCut_of_outputBounded`,
  `Cslib.Crypto.Protocols.UC.boundedEmulation_pkeProtocol_of_outputBounded`: unconditional
  dummy-adversary tester admission, ideal-side `ExecCap` transfer, and full
  `Computational.BoundedEmulation` for `OutputBounded` schemes.
* `Cslib.Crypto.Protocols.UC.cramerShoupWordPKEScheme_isPPT`,
  `Cslib.Crypto.Protocols.UC.cramerShoupWordPKEScheme_leakagePPT`,
  `Cslib.Crypto.Protocols.UC.cramerShoupWordPKEScheme_correct`,
  `Cslib.Crypto.Protocols.UC.schnorrDecodableGroups_cramerShoup_outputBounded`: efficiency,
  leakage, correctness, and `OutputBounded` certificates for `cramerShoupWordPKEScheme`.
* `Cslib.Crypto.Protocols.UC.witness_cramerShoup`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_cramerShoup_admissibleTesters`,
  `Cslib.Crypto.Protocols.UC.pkeSourceProfile_tests_dummy_cramerShoup`,
  `Cslib.Crypto.Protocols.UC.execCut_cramerShoup_tests_dummy`,
  `Cslib.Crypto.Protocols.UC.boundedEmulation_cramerShoup`: concrete standard-model witness,
  `EmulatesOn`, all-PPT dummy-adversary tester admission, and full `BoundedEmulation` for
  multiplicative Cramer-Shoup.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74), for the
  PID-wise static-corruption and delayed-output conventions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83-147, 2011 (full manuscript, Appendix B.2, Figure 14), for the plain
  $\mathcal{F}_{\mathrm{pke}}$ functionality that `fpke` adapts.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 12.1 and 12.5, and Exercise 12.27 (printed pp. 467-469,
  489-493, 521-522).
* [R. Cramer, V. Shoup, *A Practical Public Key Cryptosystem Provably Secure against Adaptive
  Chosen Ciphertext Attack*][CramerShoup1998], Section 3.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Sections 6.1-6.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ideal-world target profile -/

/-- Library construction (no cited definition): uncapped ideal-world computational UC profile for
`fpke` (`Profile.all pkeIdealNetPort`). Because it drops ideal-side `ExecCap` (`#10521`),
`EmulatesOn` targeting `pkeTargetProfile` does not by itself exclude self-echo simulators on
`C = {1}` or `C = {0}` or supply `Witness.isPPT_ideal_exec`. For `OutputBounded` schemes (including
multiplicative Cramer-Shoup over `schnorrDecodableGroups`), use the matched `Profile.execCut`
profile via `boundedEmulation_pkeProtocol_of_outputBounded` and `boundedEmulation_cramerShoup`. -/
@[expose] def pkeTargetProfile (Q R : Type) :
    Computational.Profile 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R :=
  Computational.Profile.all pkeIdealNetPort

/-! ### Overflow-event reduction eliminating ideal-side `RepliesFitOn` -/

private noncomputable def overflowFlagOracle {ι S : Type} (limit : ℕ)
    (wo : ι × List Bool → StateT S PMF (List Bool)) :
    ι × List Bool → StateT (S × Bool) PMF (List Bool) :=
  fun q st =>
    if st.2 then PMF.pure ([], (st.1, true))
    else (wo q st.1).map fun p =>
      if limit < p.1.length then ([], (p.2, true)) else (p.1, (p.2, false))

private theorem overflowFlagOracle_true {ι S α : Type} (limit : ℕ)
    (wo : ι × List Bool → StateT S PMF (List Bool))
    (wprog : FunctionOracleComp ι α) (s : S) :
    (ProbOracleComp.runWith (overflowFlagOracle limit wo) wprog (s, true)).map (fun x => x.2.2) =
      PMF.pure true := by
  induction wprog generalizing s with
  | pure a =>
    change (ProbOracleComp.runWith _ (Pure.pure a) (s, true)).map _ = _
    rw [ProbOracleComp.runWith_pure, PMF.pure_map]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change (ProbOracleComp.runWith (overflowFlagOracle limit wo)
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) (s, true)).map _ = _
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map]
      simp_rw [Function.comp_def, ih, PMF.bind_const]
    | inr req =>
      change (ProbOracleComp.runWith (overflowFlagOracle limit wo)
        (ProbOracleComp.query req >>= cont) (s, true)).map _ = _
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, overflowFlagOracle]
      simp only [↓reduceIte, PMF.pure_bind]
      exact ih [] s

private theorem overflowFlagOracle_encodeOracle {ιE S : Type} {E : ιE → Type}
    (iE : WordInterface E) (o : (q : ιE) → StateT S PMF (E q)) (L : ℕ) (q : ιE) (s : S) :
    overflowFlagOracle L (iE.encodeOracle o) (iE.channel q, iE.request q) (s, false) =
      (o q s).map fun p =>
        if L < (iE.reply q p.1).length then ([], (p.2, true))
        else (iE.reply q p.1, (p.2, false)) := by
  simp only [overflowFlagOracle, Bool.false_eq_true, ↓reduceIte, iE.encodeOracle_apply]
  rw [iE.decodeQuery_request, PMF.map_comp]
  rfl

private theorem overflowFlagOracle_query_step {ιE S α : Type} {E : ιE → Type}
    (iE : WordInterface E) (o : (q : ιE) → StateT S PMF (E q)) (L : ℕ)
    (q : ιE) (cont : E q → ProbOracleComp E α) (s : S) :
    (ProbOracleComp.runWith (overflowFlagOracle L (iE.encodeOracle o))
      ((ProbOracleComp.query q >>= cont).lowerWith iE L) (s, false)).map (fun x => x.2.2) =
      (o q s).bind fun p =>
        if L < (iE.reply q p.1).length then PMF.pure true
        else (ProbOracleComp.runWith (overflowFlagOracle L (iE.encodeOracle o))
          ((cont (iE.decodeReply q (List.take L (iE.reply q p.1)))).lowerWith iE L)
          (p.2, false)).map fun x => x.2.2 := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, overflowFlagOracle_encodeOracle]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun p => ?_)
  by_cases hlt : L < (iE.reply q p.1).length
  · simp only [hlt, ↓reduceIte, Prod.map, id_eq, overflowFlagOracle_true]
  · simp only [hlt, ↓reduceIte, Prod.map, id_eq]
    rfl

private theorem overflowFlagOracle_coin_step {ιE S α : Type} {E : ιE → Type}
    (iE : WordInterface E) (o : (q : ιE) → StateT S PMF (E q)) (L m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp E α) (s : S) :
    (ProbOracleComp.runWith (overflowFlagOracle L (iE.encodeOracle o))
      ((ProbOracleComp.sample (ProbComp.unifFin m) >>= cont).lowerWith iE L) (s, false)).map
        (fun x => x.2.2) =
      (ProbComp.unifFin m).eval.bind fun i =>
        (ProbOracleComp.runWith (overflowFlagOracle L (iE.encodeOracle o))
          ((cont i).lowerWith iE L) (s, false)).map fun x => x.2.2 := by
  uc_norm [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.runWith_sample_bind]

private theorem overflowFlagOracle_of_repliesFit {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (iE : WordInterface E) (L : ℕ)
    (prog : ProbOracleComp E α) (s0 : M.State) (u : Unit)
    (hfit : RepliesFitOn M WordInterface.empty iE 0 L (fun q => q.1.elim) prog s0 u) :
    (ProbOracleComp.runWith
      (overflowFlagOracle L (iE.encodeOracle fun q st => Machine.closeEval ((M.handle q).run st)))
      (prog.lowerWith iE L) (s0, false)).map (fun x => x.2.2) = PMF.pure false := by
  induction hfit with
  | pure a _ _ => exact ProbOracleComp.runWith_pure _ a _ ▸ PMF.pure_map _ _
  | @coin k cont _ _ _ ih =>
    rw [show PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
      (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) from rfl, overflowFlagOracle_coin_step]
    exact (congrArg _ (funext ih)).trans (PMF.bind_const _ _)
  | @query q cont s _ fits _ ih =>
    rw [show PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) from rfl, overflowFlagOracle_query_step]
    refine (PMF.bind_congr_on_support _ _ _ fun p hp => ?_).trans (PMF.bind_const _ _)
    have hmem := (runWith_lowerWith_empty 0 (fun r => r.1.elim) ((M.handle q).run s) ()).symm ▸
      (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩
    simpa only [not_lt.mpr (fits _ hmem), ↓reduceIte, List.take_of_length_le (fits _ hmem),
      iE.decodeReply_reply] using ih _ hmem

private theorem untrunc_lowerWith_le_overflow {ιE S : Type} {E : ιE → Type}
    (iE : WordInterface E) (o : (q : ιE) → StateT S PMF (E q)) (L : ℕ)
    (prog : ProbOracleComp E Bool) (s : S) :
    ((ProbOracleComp.runWith o prog s).map Prod.fst) true ≤
      ((ProbOracleComp.runWith (iE.encodeOracle o) (prog.lowerWith iE L) s).map Prod.fst) true +
      ((ProbOracleComp.runWith (overflowFlagOracle L (iE.encodeOracle o))
        (prog.lowerWith iE L) (s, false)).map fun x => x.2.2) true ∧
    ((ProbOracleComp.runWith (iE.encodeOracle o) (prog.lowerWith iE L) s).map Prod.fst) true ≤
      ((ProbOracleComp.runWith o prog s).map Prod.fst) true +
      ((ProbOracleComp.runWith (overflowFlagOracle L (iE.encodeOracle o))
        (prog.lowerWith iE L) (s, false)).map fun x => x.2.2) true := by
  induction prog generalizing s with
  | pure b =>
    have hp : (PFunctor.FreeM.pure b : ProbOracleComp E Bool) = Pure.pure b := rfl
    rw [hp]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
      PMF.pure_map, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, add_zero, le_rfl, and_self]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      rw [show PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE) cont =
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) from rfl,
        overflowFlagOracle_coin_step]
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact ⟨PMF.bind_apply_le_add_on_support _ true fun i _ => (ih i s).1,
        PMF.bind_apply_le_add_on_support _ true fun i _ => (ih i s).2⟩
    | inr q =>
      have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
          (ProbOracleComp.query q >>= cont) := rfl
      rw [hq, overflowFlagOracle_query_step, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, iE.encodeOracle_apply]
      rw [iE.decodeQuery_request]
      simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
      refine ⟨PMF.bind_apply_le_add_on_support _ true fun p _ => ?_,
        PMF.bind_apply_le_add_on_support _ true fun p _ => ?_⟩ <;>
      · by_cases hlt : L < (iE.reply q p.1).length
        · simp only [hlt, ↓reduceIte, PMF.pure_apply_self]
          exact (PMF.coe_le_one _ _).trans le_add_self
        · have hle : (iE.reply q p.1).length ≤ L := by omega
          simp only [hlt, ↓reduceIte, List.take_of_length_le hle, iE.decodeReply_reply]
          first | exact (ih p.1 p.2).1 | exact (ih p.1 p.2).2

private noncomputable def detectOverflowHandler (L : ℕ)
    (q : pkeExecWire.Channel × List Bool) :
    StateT Bool (FunctionOracleComp pkeExecWire.Channel) (List Bool) :=
  fun hit =>
    if hit then pure ([], true)
    else do
      let w ← List.take (L + 1) <$>
        ProbOracleComp.query (spec := fun _ : pkeExecWire.Channel × List Bool => List Bool) q
      pure (if L < w.length then ([], true) else (w, false))

private noncomputable def detectOverflowProg (L : ℕ)
    (wprog : FunctionOracleComp pkeExecWire.Channel Bool) :
    FunctionOracleComp pkeExecWire.Channel Bool :=
  Prod.snd <$>
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (detectOverflowHandler L))
      wprog).run false

private def detectOverflowPost (L : ℕ → List Bool → ℕ)
    (p : ((ℕ × List Bool) × (pkeExecWire.Channel × List Bool) × Bool) × List Bool) :
    List Bool × Bool :=
  if L p.1.1.1 p.1.1.2 < p.2.length then ([], true) else (p.2, false)

private theorem isOraclePPTOn_detectOverflowProg {L : ℕ → List Bool → ℕ}
    {wprog : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool}
    (hL : ComputableInPolyTime (fun p : ℕ × List Bool => L p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hwprog : IsOraclePPTOn (encProd encUnary encBits) encBool wprog) :
    IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p => detectOverflowProg (L p.1 p.2) (wprog p)) :=
  (hwprog.run_interpret_preprocess_open_of_bounded_growth (prepare := id) (growth := fun _ _ => 1)
    (operationEncoding := encFinite pkeExecWire.Channel) (initial := fun _ => false)
    (handler := fun p q h => detectOverflowHandler (L p.1 p.2) q h) .id'
    ((IsOraclePPTOn.cond (condition := fun x => x.2.2) (no := fun x => detectOverflowHandler
      (L x.1.1 x.1.2) x.2.1 false) (by realize_ppt [encHandlerCall])
      (ComputableInPolyTime.const ([], true)).isOraclePPTOn (((IsOraclePPTOn.query_take_with
      (op := fun x => x.2.1.1) (request := fun x => x.2.1.2) (limit := fun x => L x.1.1 x.1.2 + 1)
      (by realize_ppt [encHandlerCall]) (by realize_ppt [encHandlerCall])
      (by realize_ppt [encHandlerCall])).map_with (f := fun x w => detectOverflowPost L (x, w))
      (by realize_ppt [detectOverflowPost, encHandlerCall])).congr fun _ _ _ _ => by
        simp [detectOverflowHandler, detectOverflowPost, map_eq_bind_pure_comp])).congr
      (fun x _ _ _ => by cases h : x.2.2 <;> simp [h, detectOverflowHandler]))
    (.const false) (fun _ _ => True) (fun _ => ⟨⟩) (.const 1)
    fun _ _ _ _ _ _ => ⟨⟨⟩, by simp [encBool_apply]⟩).map (.snd encBool encBool)

private theorem runWith_detectOverflowProg_eq {S : Type} (L : ℕ)
    (wo : pkeExecWire.Channel × List Bool → StateT S PMF (List Bool))
    (wprog : FunctionOracleComp pkeExecWire.Channel Bool) (s : S) :
    (ProbOracleComp.runWith wo (detectOverflowProg L wprog) s).map Prod.fst =
      (ProbOracleComp.runWith (overflowFlagOracle L wo) wprog (s, false)).map fun x => x.2.2 := by
  have hstep : ∀ (q : pkeExecWire.Channel × List Bool) (st : S × Bool),
      (overflowFlagOracle L wo q st).map (fun p => (p.1, (p.2.2, p.2.1))) =
        (ProbOracleComp.runWith wo ((detectOverflowHandler L q).run st.2) st.1).map
          (fun p => (p.1.1, (p.1.2, p.2))) := by
    intro q ⟨st, hit⟩
    cases hit
    · simp only [overflowFlagOracle, detectOverflowHandler, StateT.run, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_comp, PMF.bind_map,
        PMF.map_bind]
      refine congrArg _ (funext fun ⟨w, st'⟩ => ?_)
      simp only [Function.comp_def, Prod.map, id_eq]
      by_cases hlt : L < w.length
      · have h1 : L < (List.take (L + 1) w).length := by rw [List.length_take]; omega
        simp only [hlt, h1, ↓reduceIte, PMF.pure_map]
      · have h2 : List.take (L + 1) w = w := List.take_of_length_le (by omega)
        simp only [hlt, h2, ↓reduceIte, PMF.pure_map]
    · simp only [overflowFlagOracle, detectOverflowHandler, StateT.run, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map]
  have hmap := ProbOracleComp.runWith_run_interpret_map (detectOverflowHandler L) wo
    (overflowFlagOracle L wo) Prod.snd Prod.fst hstep wprog (s, false)
  dsimp only [detectOverflowProg]
  rw [ProbOracleComp.runWith_map, PMF.map_comp, hmap, PMF.map_comp]
  rfl

private noncomputable abbrev pkeRunGame
    (M : ℕ → Machine OracleSpec.empty (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)))
    (wprog : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool)
    (draw : Computational.Sampler) (κ : ℕ) : Game :=
  (draw κ).eval.bind fun aux => (M κ).init.eval.bind fun s0 =>
    (ProbOracleComp.runWith (pkeExecWire.encodeOracle fun q st =>
      Machine.closeEval (((M κ).handle q).run st)) (wprog (κ, aux)) s0).map Prod.fst

private theorem negligible_hybrid_endpoints {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (wprog : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool)
    (hwprog : IsOraclePPTOn (encProd encUnary encBits) encBool wprog)
    (draw : Computational.Sampler) (hdraw : IsPPTOn encUnary encBits draw) :
    Negligible fun κ =>
      Game.advantage
        (pkeRunGame (fun κ => corruptRouter C (pkeProtocol E κ C)) wprog draw κ)
        (pkeRunGame (fun κ => execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C)
          wprog draw κ) := by
  obtain ⟨cq, dq, hqProg⟩ := hwprog.query_bounds
  obtain ⟨k, Control, _, machine, cm, dm, _, hsaved⟩ := hwprog.exists_savedCoins
  obtain ⟨decBound, hdecB, hdecSat⟩ :=
    Encryption.exists_decryption_length_bound hPPT.keyGen hPPT.decrypt
  obtain ⟨cz, dz, hauxLen⟩ := hdraw.length_le
  let clk : ℕ → List Bool → ℕ :=
    fun κ aux => cm * ((encProd encUnary encBits (κ, aux)).length + 1) ^ dm
  have hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encProd encUnary encBits) encUnary := by
    have _ := ComputableInPolyTime.encoding_length (encProd encUnary encBits)
    realize_ppt [clk]
  let hops : ℕ → ℕ := savedCoinBudget cq dq cz dz
  have hhopsPB : PolynomiallyBounded (fun κ => dyadicSize (hops κ)) :=
    dyadicSize_polynomiallyBounded.comp (polynomiallyBounded_savedCoinBudget cq dq cz dz)
  let adv := pkeCCA2Adversary E C draw clk decBound machine hops
  have hneg := hCCA adv (isPPT_pkeCCA2Adversary hPPT hLeak C machine hdraw hclk hdecB
    (computableInPolyTime_savedCoinBudget cq dq cz dz))
  have hadvEq : ∀ κ, Game.advantage
        (pkeRunGame (fun κ => corruptRouter C (pkeProtocol E κ C)) wprog draw κ)
        (pkeRunGame (fun κ => execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C)
          wprog draw κ) =
      dyadicSize (hops κ) * Game.advantage
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt adv false κ).eval
        (Encryption.cca2GameOn E.validPair encBits E.keyGen E.encrypt E.decrypt
          adv true κ).eval := fun κ => by
    have hR : pkeRunGame (fun κ => corruptRouter C (pkeProtocol E κ C)) wprog draw κ =
        hybridWordGame E C draw clk machine 0 κ := by
      rw [← eval_runWith_hybridOracle_eq_hybridWordGame E C draw clk machine wprog 0 κ
        (fun aux _ => hsaved (κ, aux))]
      refine PMF.bind_congr_on_support _ _ _ fun aux _ => ?_
      have hinit : (corruptRouter C (pkeProtocol E κ C)).init.eval =
          PMF.pure (show (corruptRouter C (pkeProtocol E κ C)).State from
            ⟨none, none, none, none, none⟩) := by simp [corruptRouter, pkeProtocol]
      rw [hinit, PMF.pure_bind]
      exact (eval_runWith_hybrid_zero_eq_real hCorr κ C (wprog (κ, aux))).symm
    have hI : pkeRunGame
        (fun κ => execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C) wprog draw κ =
        hybridWordGame E C draw clk machine (hops κ) κ := by
      rw [← eval_runWith_hybridOracle_eq_hybridWordGame E C draw clk machine wprog (hops κ) κ
        (fun aux _ => hsaved (κ, aux))]
      exact PMF.bind_congr_on_support _ _ _ fun aux haux =>
        (eval_runWith_hybrid_eq_ideal_of_queryBounded E (hops κ) κ h0 (wprog (κ, aux))
          ((hqProg (κ, aux)).1.mono (clock_le_savedCoinBudget cq dq cz dz κ
            (by simpa using hauxLen κ aux haux)))).symm
    rw [hR, hI]
    exact advantage_hybridWordGame_endpoints_eq_cca2 E C draw clk decBound machine hops κ
      (hLeak.dummy_valid κ) (hLeak.dummy_idem κ) (hdecSat κ)
  simp_rw [hadvEq]
  negligible

private theorem sampled_untrunc_lowerWith_advantage_le
    {ιE : Type} {E : ιE → Type} (iE : WordInterface E)
    (M : ℕ → Machine OracleSpec.empty E) (Z : ℕ → List Bool → ProbOracleComp E Bool)
    (L : ℕ → List Bool → ℕ) (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun aux => ((M κ).run (Z κ aux)).eval)
      ((draw κ).eval.bind fun aux => (M κ).init.eval.bind fun s0 =>
        (ProbOracleComp.runWith (iE.encodeOracle fun q st =>
          Machine.closeEval (((M κ).handle q).run st))
          ((Z κ aux).lowerWith iE (L κ aux)) s0).map Prod.fst) ≤
      Game.succProbability
        ((draw κ).eval.bind fun aux => (M κ).init.eval.bind fun s0 =>
          (ProbOracleComp.runWith (overflowFlagOracle (L κ aux) (iE.encodeOracle fun q st =>
            Machine.closeEval (((M κ).handle q).run st)))
            ((Z κ aux).lowerWith iE (L κ aux)) (s0, false)).map fun x => x.2.2) := by
  have hstep : ∀ aux, ((M κ).run (Z κ aux)).eval = (M κ).init.eval.bind fun s0 =>
      (ProbOracleComp.runWith (fun q st => Machine.closeEval (((M κ).handle q).run st))
        (Z κ aux) s0).map Prod.fst := fun aux => Protocols.SSP.eval_run_eq_runWith _ _
  simp_rw [hstep]
  exact Game.advantage_bind_le_succProbability_bind _ _ _ _ fun aux =>
    Game.bind_apply_le_add_bind_apply _ _ _ _ true fun s0 =>
      untrunc_lowerWith_le_overflow iE _ (L κ aux) (Z κ aux) s0

/-! ### Generic simulator-independent UC emulation from single-challenge IND-CCA2 -/

private theorem close_pkeProtocol_of_notMem {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : A.IsPPT pkeRealNetPort control)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEInput PKEOutput Q R)
    (hZ : (pkeSourceProfile E control).Tests pkePartyPort control A C Z) :
    Computational.Close (exec (pkeProtocol E) A C Z)
      (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) := by
  obtain ⟨hZ_ppt, hZ_adm⟩ := hZ
  obtain ⟨hcapA, LR, hLR, hfitR⟩ := hZ_adm h0
  let Z' := absorbAdversary C A Z
  have hZ'_ppt : Z'.IsPPT pkePartyPort pkeRealNetPort :=
    hZ_ppt.absorbAdversary_of_reachable hA C hcapA
  let L : ℕ → List Bool → ℕ := fun κ aux => LR ⟨κ, 0, aux⟩
  have hL : ComputableInPolyTime (fun p : ℕ × List Bool => L p.1 p.2)
      (encProd encUnary encBits) encUnary := by realize_ppt [L]
  let progL : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool :=
    fun p => (Z' p.1 p.2).lowerWith pkeExecWire (L p.1 p.2)
  have hprog : IsOraclePPTOn (encProd encUnary encBits) encBool progL :=
    hZ'_ppt.preprocess (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => ⟨p.1, L p.1 p.2, p.2⟩) (by realize_ppt [L])
  let overProg : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool :=
    fun p => detectOverflowProg (L p.1 p.2) (progL p)
  let MR := fun κ => corruptRouter C (pkeProtocol E κ C)
  let MI := fun κ => execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C
  intro draw hdraw
  have hmain := negligible_hybrid_endpoints hPPT hLeak hCorr hCCA h0 progL hprog draw hdraw
  have hover := negligible_hybrid_endpoints hPPT hLeak hCorr hCCA h0 overProg
    (isOraclePPTOn_detectOverflowProg hL hprog) draw hdraw
  refine negligible_of_le (hmain.add hover) fun κ => ?_
  have hRealEq : Computational.sampled (exec (pkeProtocol E) A C Z) draw κ =
      pkeRunGame MR progL draw κ := by
    refine PMF.bind_congr_on_support _ _ _ fun aux _ => ?_
    have hinit : (MR κ).init.eval = PMF.pure (show (MR κ).State from
        ⟨none, none, none, none, none⟩) := by simp [MR, corruptRouter, pkeProtocol]
    rw [hinit, PMF.pure_bind, exec_eq_exec_dummy (pkeProtocol E) A, exec_dummyAdversary,
      eval_run_pkeProtocol_eq_runWith_hybrid_zero hCorr κ C 0 (L κ aux) (Z' κ aux)
        (fun s0 hs0 => hfitR ⟨κ, 0, aux⟩ Unit (fun q => q.1.elim) () s0 hs0),
      eval_runWith_hybrid_zero_eq_real hCorr κ C (progL (κ, aux))]
  have hOverReal : pkeRunGame MR overProg draw κ = PMF.pure false := by
    refine (PMF.bind_congr_on_support _ _ _ fun aux _ =>
      (PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)
    rw [runWith_detectOverflowProg_eq]
    exact overflowFlagOracle_of_repliesFit _ pkeExecWire (L κ aux) (Z' κ aux) s0 ()
      (hfitR ⟨κ, 0, aux⟩ Unit (fun q => q.1.elim) () s0 hs0)
  have hOverIdeal : Game.advantage (pkeRunGame MI progL draw κ)
      (Computational.sampled
        (exec (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z) draw κ) ≤
      Game.advantage (pkeRunGame MR overProg draw κ) (pkeRunGame MI overProg draw κ) := by
    rw [Game.advantage_comm (pkeRunGame MI progL draw κ), hOverReal,
      Game.advantage_comm (PMF.pure false), Game.advantage_pure_false]
    simp_rw [pkeRunGame, overProg, runWith_detectOverflowProg_eq, Computational.sampled,
      exec_compSim]
    exact sampled_untrunc_lowerWith_advantage_le pkeExecWire MI Z' L draw κ
  rw [hRealEq]
  exact (Game.advantage_triangle _ (pkeRunGame MI progL draw κ) _).trans
    (add_le_add le_rfl hOverIdeal)

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): designated simulator witness showing `compSim (pkeSim E) A` witnesses
emulation of `fpke E.validMsg E.dummy` (a single-session pull-port variant of the Canetti-Herzog
2011, Appendix B.2, Figure 14 functionality) by `pkeProtocol E` for every strict-PPT `WordPKEScheme`
`E` satisfying `E.LeakagePPT`, `E.Correct`, and `Encryption.INDCCA2On`, and every strict-PPT
adversary `A` across all static corruption sets `C ⊆ Fin 2`.

* **Sealed-coin black-box port corruption (`0 ∈ C` and `C = {1}`):** `pkeProtocol E` ignores `C`,
  seals `(pk, sk)` inside `RealPKEState`, and discards both key-generation and encryption coins
  without exposing them on any port. When `0 ∈ C`, every strict-PPT environment `Z` is admitted
  unconditionally with zero advantage (`eval_exec_pkeProtocol_of_mem`). When `C = {1}`, party `1`
  is likewise controlled only through its typed port while `fpke` still masks/records party `1`'s
  encryptions under the registered key.
* **Simulator-independent source profile (`0 ∉ C`):** `pkeSourceProfile E control` requires only
  source-side `Computational.ExecCap` on `pkeProtocol E` (no `pkeSim E` dependency).
* **Uncapped target profile (`#10521`):** `pkeTargetProfile` is `Profile.all pkeIdealNetPort`, so
  this general witness does not enforce ideal-side `ExecCap` or supply `Witness.isPPT_ideal_exec`;
  for `OutputBounded` schemes, use `witness_pkeProtocol_execCut_of_outputBounded`. -/
theorem witness_pkeProtocol {E : WordPKEScheme} (hPPT : E.IsPPT) (hLeak : E.LeakagePPT)
    (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeSourceProfile E control).Eligible control A) :
    Computational.Witness pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol
      A (compSim (pkeSim E) A) where
  eligible := ⟨compSim_pkeSim_isPPT hPPT hA.1, trivial⟩
  carry _ _ hZ := ⟨hZ.1, trivial⟩
  close C Z hZ := by
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact Computational.Close.of_eval_eq fun κ aux =>
        eval_exec_pkeProtocol_of_mem E A h0 Z κ aux
    · exact close_pkeProtocol_of_notMem hPPT hLeak hCorr hCCA control A hA.1 h0 Z hZ

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): every perfectly correct, strict-PPT `WordPKEScheme` `E` with `E.LeakagePPT`
and single-challenge `INDCCA2On` security computationally emulates `fpke E.validMsg E.dummy`
against the simulator-independent source profile `pkeSourceProfile E control` (all strict-PPT
adversaries; all strict-PPT environments unconditionally when `0 ∈ C`; strict-PPT environments
satisfying source-side `Computational.ExecCap` on `pkeProtocol E` when `0 ∉ C`). Uses sealed-coin
black-box port corruption for both `0 ∈ C` and `C = {1}` (strictly weaker than Canetti-Herzog
coin-exposing static corruption). Because `pkeTargetProfile` is uncapped `Profile.all` (`#10521`),
this statement does not exclude ideal-side self-echo simulators on `C = {1}` or `C = {0}` or supply
`Witness.isPPT_ideal_exec`; see `witness_pkeProtocol` for the designated simulator and
`boundedEmulation_pkeProtocol_of_outputBounded` for full `BoundedEmulation` on `OutputBounded`
schemes. -/
theorem emulatesOn_pkeProtocol_admissibleTesters {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (hCorr : E.Correct)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol :=
  fun A hA => ⟨compSim (pkeSim E) A, witness_pkeProtocol hPPT hLeak hCorr hCCA control A hA⟩

/-! ### Specialization to bit-word `WordINDCCA2` and `fpkeWord` -/

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): designated simulator witness specializing `witness_pkeProtocol` to
`Encryption.WordINDCCA2` and `fpkeWord` (all bit strings valid, length-only leakage). Inherits
simulator-independent source-side `ExecCap` (`0 ∉ C`), sealed-coin black-box port corruption for
`0 ∈ C` and `C = {1}`, and uncapped `pkeTargetProfile` (`#10521`). -/
theorem witness_pkeProtocol_wordINDCCA2
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hDecrypt : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    (hCCA : Encryption.WordINDCCA2 keyGen encrypt decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeSourceProfile { keyGen, encrypt, decrypt } control).Eligible control A) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Computational.Witness pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E) fpkeWord.toProtocol A (compSim (pkeSim E) A) := by
  let E : WordPKEScheme := { keyGen, encrypt, decrypt }
  have hPPT : E.IsPPT := ⟨hKeyGen, hEncrypt, hDecrypt⟩
  have hLeak : E.LeakagePPT :=
    ⟨.const true, by realize_ppt [E], fun _ _ _ => rfl, fun _ m _ => by simp [E]⟩
  exact witness_pkeProtocol hPPT hLeak hCorr
    ((wordPKEScheme_validPair (keyGen := keyGen) (encrypt := encrypt) (decrypt := decrypt)) ▸ hCCA)
    control A hA

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): specializes `emulatesOn_pkeProtocol_admissibleTesters` to
`Encryption.WordINDCCA2` and `fpkeWord` (all bit strings valid, length-only leakage). Uses
simulator-independent source-side `ExecCap` (`0 ∉ C`), sealed-coin black-box port corruption for
both `0 ∈ C` and `C = {1}`, and uncapped `pkeTargetProfile` (`#10521`; see
`witness_pkeProtocol_wordINDCCA2` for the designated simulator `compSim (pkeSim E) A`). -/
theorem emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncrypt : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m))
    (hDecrypt : ComputableInPolyTime (fun ⟨n, sk, c⟩ => decrypt n sk c)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hCorr : ({ keyGen, encrypt, decrypt } : WordPKEScheme).Correct)
    (hCCA : Encryption.WordINDCCA2 keyGen encrypt decrypt)
    {Q R : Type} (control : WordPort Q R) :
    let E : WordPKEScheme := { keyGen, encrypt, decrypt }
    Computational.EmulatesOn pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E) fpkeWord.toProtocol :=
  fun A hA => ⟨compSim (pkeSim _) A,
    witness_pkeProtocol_wordINDCCA2 hKeyGen hEncrypt hDecrypt hCorr hCCA control A hA⟩

/-! ### Output-bounded schemes, all-PPT dummy admission, and `BoundedEmulation` -/

/-- Uniform `κ`-only polynomial output-length bound for a `WordPKEScheme` `E`: there is a unary
polynomial-time bound `bound : ℕ → ℕ` capping generated public keys, valid plaintexts, ciphertexts
of valid plaintexts (under any public key), and decrypted plaintexts under generated secret keys. -/
@[expose] def WordPKEScheme.OutputBounded (E : WordPKEScheme) : Prop :=
  ∃ bound : ℕ → ℕ,
    ComputableInPolyTime bound encUnary encUnary ∧
    (∀ κ keys, keys ∈ (E.keyGen κ).eval.support → keys.1.length ≤ bound κ) ∧
    (∀ κ m, E.validMsg κ m = true → m.length ≤ bound κ) ∧
    (∀ κ pk m c, E.validMsg κ m = true →
      c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ bound κ) ∧
    (∀ κ keys c m, keys ∈ (E.keyGen κ).eval.support →
      E.decrypt κ keys.2 c = some m → m.length ≤ bound κ)

private theorem repliesFitOn_sample {ιI ιE α β State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    (pc : ProbComp α) (cont : α → ProbOracleComp E β) (s0 : m.State) (s : State)
    (h : ∀ a ∈ pc.eval.support, RepliesFitOn m iI iE b L oracle (cont a) s0 s) :
    RepliesFitOn m iI iE b L oracle (ProbOracleComp.sample pc >>= cont) s0 s := by
  induction pc with
  | pure a =>
    change RepliesFitOn m iI iE b L oracle (Pure.pure a >>= cont) s0 s
    rw [pure_bind]
    exact h a (by simp)
  | liftBind k f ih =>
    change RepliesFitOn m iI iE b L oracle
      (PFunctor.FreeM.liftBind (Sum.inl k) fun i => ProbOracleComp.sample (f i) >>= cont) s0 s
    refine RepliesFitOn.coin fun i => ih i fun a ha => h a ?_
    change a ∈ ((PMF.uniformOfFintype (Fin (k + 1))).bind fun j => ProbComp.eval (f j)).support
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨i, by simp, ha⟩

private theorem length_pkeParty_reply_le {B : ℕ} {r : Option PKEOutput}
    (hr : match r with
      | none => True
      | some (.publicKey pk) => pk.length ≤ B
      | some (.ciphertext c) => c.length ≤ B
      | some (.plaintext none) => True
      | some (.plaintext (some m)) => m.length ≤ B) :
    (pkePartyPort.reply r).length ≤ B + 6 := by
  rcases r with _ | (pk | c | (_ | m))
  · change ([] : List Bool).length ≤ B + 6; simp only [List.length_nil]; omega
  · change (true :: false :: pk).length ≤ B + 6; simp only [List.length_cons]; omega
  · change (true :: true :: false :: c).length ≤ B + 6; simp only [List.length_cons]; omega
  · change ([true, true, true]).length ≤ B + 6; simp only [List.length_cons, List.length_nil]
    omega
  · change (true :: true :: true :: true :: m).length ≤ B + 6; simp only [List.length_cons]; omega

private theorem length_pkeBack_reply_le {B Q : ℕ} {r : PKEBackR}
    (hr : match r with
      | .ack => True
      | .pending0 none => True
      | .pending0 (some .keyGen) => True
      | .pending0 (some .decryptRecorded) => True
      | .pending0 (some (.decrypt c)) => c.length ≤ Q
      | .pending1 none => True
      | .pending1 (some (pk', m)) => pk'.length ≤ Q ∧ m.length ≤ B) :
    (pkeBackPort.reply r).length ≤ 2 * Q + B + 12 := by
  rcases r with (_ | (_ | c | _)) | (_ | ⟨pk', m⟩) | _
  · change ([false]).length ≤ _; simp only [List.length_singleton]; omega
  · change ([false, true, false]).length ≤ _; simp only [List.length_cons, List.length_nil]; omega
  · change (false :: true :: true :: false :: c).length ≤ _; simp only [List.length_cons]; omega
  · change ([false, true, true, true]).length ≤ _; simp only [List.length_cons, List.length_nil]
    omega
  · change ([true, false]).length ≤ _; simp only [List.length_cons, List.length_nil]; omega
  · change (true :: false :: true :: (delimit pk' ++ m)).length ≤ _
    simp only [List.length_cons, List.length_append, length_delimit]; omega
  · change ([true, true]).length ≤ _; simp only [List.length_cons, List.length_nil]; omega

private theorem length_pkeParty_query_bounds {i : Fin 2} {x : PKEInput} :
    (∀ c, x = .decrypt c → c.length ≤ (pkePartyPort.query (i, x)).length) ∧
    (∀ pk' m, x = .encrypt pk' m → pk'.length ≤ (pkePartyPort.query (i, x)).length) := by
  cases x with
  | decrypt c =>
    refine ⟨fun _ h => ?_, (fun _ _ h => nomatch h)⟩
    cases h
    change c.length ≤ (delimit (encFinEnum (Fin 2) i) ++ (true :: true :: false :: c)).length
    simp only [List.length_append, List.length_cons]; omega
  | encrypt pk' m =>
    refine ⟨(fun _ h => nomatch h), fun _ _ h => ?_⟩
    cases h
    change pk'.length ≤
      (delimit (encFinEnum (Fin 2) i) ++ (true :: false :: (delimit pk' ++ m))).length
    simp only [List.length_append, List.length_cons, length_delimit]; omega
  | keyGen => exact ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | poll => exact ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩

private def RealBoundedInv (E : WordPKEScheme) (B : ℕ → ℕ) (κ : ℕ) (s : RealPKEState) : Prop :=
  (∀ keys, s.keys = some keys → keys ∈ (E.keyGen κ).eval.support) ∧
  (∀ keys, s.pending0 = some (.keyGen keys) → keys ∈ (E.keyGen κ).eval.support) ∧
  (∀ c, s.pending1 = some c → c.length ≤ B κ) ∧
  (∀ o, s.ready1 = some o → ∃ c, o = .ciphertext c ∧ c.length ≤ B κ)

private theorem realBoundedInv_party_step {E : WordPKEScheme} {B : ℕ → ℕ}
    (hKey : ∀ κ keys, keys ∈ (E.keyGen κ).eval.support → keys.1.length ≤ B κ)
    (hEnc : ∀ κ pk m c, E.validMsg κ m = true →
      c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ B κ)
    (hDec : ∀ κ keys c m, keys ∈ (E.keyGen κ).eval.support →
      E.decrypt κ keys.2 c = some m → m.length ≤ B κ)
    (κ b : ℕ) (i : Fin 2) (x : PKEInput) (s : RealPKEState)
    (hs : RealBoundedInv E B κ s) {r : Option PKEOutput} {s' : RealPKEState}
    (hx : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((pkeProtocol E κ ∅).handle (.inl (i, x))).run s))) :
    (pkePartyPort.reply r).length ≤ B κ + 6 ∧ RealBoundedInv E B κ s' := by
  obtain ⟨hk, hp0, hp1, hr1⟩ := hs
  have hnoop : (pkePartyPort.reply none).length ≤ B κ + 6 ∧ RealBoundedInv E B κ s :=
    ⟨length_pkeParty_reply_le trivial, hk, hp0, hp1, hr1⟩
  by_cases hi : i = 0
  · rcases x with _ | ⟨pk', m⟩ | c | _ <;>
      simp only [pkeProtocol, hi, ↓reduceIte, StateT.run] at hx
    · split_ifs at hx
      · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
          ProbOracleComp.support_sample] with ⟨keys, hkeys, rfl, rfl⟩
        exact ⟨length_pkeParty_reply_le trivial, hk,
          (fun _ h => RealPending0.keyGen.inj (Option.some.inj h) ▸ hkeys), hp1, hr1⟩
      · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
        exact hnoop
    · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact hnoop
    · split_ifs at hx <;>
        supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      · exact ⟨length_pkeParty_reply_le trivial, hk, (fun _ h => nomatch h), hp1, hr1⟩
      · exact hnoop
    · rcases hr0 : s.ready0 with _ | _ | c
      · supp_cases hx [hr0, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
        exact hnoop
      · supp_cases hx [hr0, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
        refine ⟨length_pkeParty_reply_le ?_, hk, hp0, hp1, hr1⟩
        cases hks : s'.keys with
        | none => trivial
        | some keys => exact hKey κ keys (hk keys hks)
      · rcases hks : s.keys with _ | ⟨pk, sk⟩
        · supp_cases hx [hr0, hks, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
          exact hnoop
        · supp_cases hx [hr0, hks, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
          refine ⟨length_pkeParty_reply_le ?_, hk, hp0, hp1, hr1⟩
          cases hdec : E.decrypt κ sk c with
          | none => trivial
          | some m => exact hDec κ (pk, sk) c m (hk _ hks) hdec
  · rcases x with _ | ⟨pk', m⟩ | c | _ <;>
      simp only [pkeProtocol, hi, ↓reduceIte, StateT.run] at hx
    · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact hnoop
    · split_ifs at hx with hcond
      · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
          ProbOracleComp.support_sample] with ⟨c, hc, rfl, rfl⟩
        exact ⟨length_pkeParty_reply_le trivial, hk, hp0,
          (fun _ h => Option.some.inj h ▸
            hEnc κ pk' m c (Bool.and_eq_true_iff.mp hcond).2 hc), hr1⟩
      · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
        exact hnoop
    · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact hnoop
    · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      refine ⟨length_pkeParty_reply_le ?_, hk, hp0, hp1, hr1⟩
      cases hr : s'.ready1 with
      | none => trivial
      | some o =>
        obtain ⟨c, rfl, hc⟩ := hr1 o hr
        exact hc

private theorem realBoundedInv_net_step {E : WordPKEScheme} {B : ℕ → ℕ}
    (κ b : ℕ) (nq : PKENetQ) (s : RealPKEState)
    (hs : RealBoundedInv E B κ s) {s' : RealPKEState}
    (hx : ((), s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((pkeProtocol E κ ∅).handle (.inr nq)).run s))) :
    RealBoundedInv E B κ s' := by
  cases nq with
  | deliver0 =>
    rcases hp : s.pending0 with _ | (keys | c) <;> supp_cases hx [pkeProtocol, hp, StateT.run,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    · exact hs
    · exact ⟨(fun _ h => Option.some.inj h ▸ hs.2.1 keys hp), (fun _ h => nomatch h), hs.2.2⟩
    · exact ⟨hs.1, (fun _ h => nomatch h), hs.2.2⟩
  | deliver1 =>
    rcases hp : s.pending1 with _ | c <;> supp_cases hx [pkeProtocol, hp, StateT.run,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    · exact hs
    · exact ⟨hs.1, hs.2.1, (fun _ h => nomatch h),
        (fun _ h => Option.some.inj h ▸ ⟨c, rfl, hs.2.2.1 c hp⟩)⟩

/-- Every `OutputBounded` scheme `E` satisfies `Computational.ProtocolCap` on `pkeProtocol E`
unconditionally for all adversaries `A`, corruption sets `C`, and environments `Z`. -/
theorem protocolCap_pkeProtocol_of_outputBounded {E : WordPKEScheme} (hOB : E.OutputBounded)
    {Q R : Type} (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 PKEInput PKEOutput Q R) :
    Computational.ProtocolCap pkePartyPort pkeNetPort (pkeProtocol E) A C Z := by
  obtain ⟨B, hB_poly, hKey, _, hEnc, hDec⟩ := hOB
  refine ⟨fun e => B e.secParam + 7,
    (hB_poly.comp (by fun_prop)).unary_add' (.const 7), fun e State oracle sO s0 hs0 => ?_⟩
  have hinv0 : RealBoundedInv E B e.secParam s0 := by
    have hinit : (corruptRouter C (pkeProtocol E e.secParam C)).init.eval =
        PMF.pure (⟨none, none, none, none, none⟩ : RealPKEState) := by
      simp [corruptRouter, pkeProtocol]
    have hs0' : (s0 : RealPKEState) = ⟨none, none, none, none, none⟩ :=
      (PMF.mem_support_pure_iff _ _).mp (hinit ▸ hs0)
    rw [hs0']
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ h => nomatch h)⟩
  refine RepliesFitOn.of_inv _ WordInterface.empty pkeExecWire e.replyBound (B e.secParam + 7)
    (RealBoundedInv E B e.secParam) (fun q s x hs hx => ?_) oracle _ s0 hinv0 sO
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | nq
  · dsimp only [corruptRouter, routeCorrupt] at hx
    split_ifs at hx
    · change x ∈ OracleComp.support
        (ProbOracleComp.simulate (WordInterface.empty.lowerQuery e.replyBound)
          (pure (none, s))) at hx
      supp_cases hx [ProbOracleComp.simulate_pure]
      exact ⟨(length_pkeParty_reply_le (B := B e.secParam) trivial).trans (by omega), hs⟩
    · have hst := realBoundedInv_party_step hKey hEnc hDec e.secParam e.replyBound i inp s hs hx
      exact ⟨hst.1.trans (by omega), hst.2⟩
  · dsimp only [corruptRouter, routeCorrupt, routeNet] at hx
    split_ifs at hx
    · change x ∈ OracleComp.support
        (ProbOracleComp.simulate (WordInterface.empty.lowerQuery e.replyBound)
          (((pkeProtocol E e.secParam C).handle (.inl (i, inp))).run s >>=
            fun p => pure (Sum.inl p.1, p.2))) at hx
      supp_cases hx [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with ⟨y, hy, rfl⟩
      have hst := realBoundedInv_party_step hKey hEnc hDec e.secParam e.replyBound i inp s hs hy
      refine ⟨?_, hst.2⟩
      change (false :: pkePartyPort.reply y.1).length ≤ _
      rw [List.length_cons]; exact Nat.succ_le_succ hst.1
    · change x ∈ OracleComp.support
        (ProbOracleComp.simulate (WordInterface.empty.lowerQuery e.replyBound)
          (pure (Sum.inl none, s))) at hx
      supp_cases hx [ProbOracleComp.simulate_pure]
      refine ⟨?_, hs⟩
      change (false :: pkePartyPort.reply none).length ≤ _
      rw [List.length_cons]
      exact Nat.succ_le_succ (length_pkeParty_reply_le (B := B e.secParam) trivial)
  · change x ∈ OracleComp.support
      (ProbOracleComp.simulate (WordInterface.empty.lowerQuery e.replyBound)
        (((pkeProtocol E e.secParam C).handle (.inr nq)).run s >>=
          fun p => pure (Sum.inr p.1, p.2))) at hx
    supp_cases hx [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with ⟨y, hy, rfl⟩
    refine ⟨?_, realBoundedInv_net_step e.secParam e.replyBound nq s hs hy⟩
    change (true :: ([] : List Bool)).length ≤ _
    simp only [List.length_singleton]; omega

/-- For any `OutputBounded` scheme `E`, `pkeSourceProfile E pkeRealNetPort` admits every strict-PPT
environment `Z` paired with `dummyAdversary`, across all static corruption sets `C ⊆ Fin 2`. -/
theorem pkeSourceProfile_tests_dummy_of_outputBounded {E : WordPKEScheme} (hOB : E.OutputBounded)
    (C : Finset (Fin 2))
    {Z : Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
      (RoutedNetR PKEOutput Unit)}
    (hZ : Z.IsPPT pkePartyPort pkeRealNetPort) :
    (pkeSourceProfile E pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 _ _) C Z :=
  ⟨hZ, fun _ => ⟨Computational.ReplyCap.of_global Z C
      ((Machine.isReplyBounded_id (WordInterface.net pkeRealNetPort)).liftRight),
    protocolCap_pkeProtocol_of_outputBounded hOB _ C Z⟩⟩

/-- For any `OutputBounded` scheme `E`, the matched execution-cut profile
`Profile.execCut pkePartyPort pkeNetPort pkeRealNetPort (pkeProtocol E)` admits every strict-PPT
environment `Z` paired with `dummyAdversary`, across all static corruption sets `C ⊆ Fin 2`. -/
theorem execCut_pkeProtocol_tests_dummy_of_outputBounded {E : WordPKEScheme}
    (hOB : E.OutputBounded) (C : Finset (Fin 2))
    {Z : Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
      (RoutedNetR PKEOutput Unit)}
    (hZ : Z.IsPPT pkePartyPort pkeRealNetPort) :
    (Computational.Profile.execCut pkePartyPort pkeNetPort pkeRealNetPort
      (pkeProtocol E)).Tests pkePartyPort pkeRealNetPort (dummyAdversary 2 _ _) C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
    ((Machine.isReplyBounded_id (WordInterface.net pkeRealNetPort)).liftRight),
    protocolCap_pkeProtocol_of_outputBounded hOB _ C Z⟩

/-! ### Ideal-side `ProtocolCap` carry and `BoundedEmulation` for `OutputBounded` schemes -/

private def IdealBoundedInv (E : WordPKEScheme) (B : ℕ → ℕ) (Qmax κ : ℕ)
    (sSim : Option (List Bool × List Bool)) (sF : PKEState) : Prop :=
  sF.secParam = κ ∧
  (∀ keys, sSim = some keys → keys ∈ (E.keyGen κ).eval.support) ∧
  (∀ pk, sF.pk = some pk → pk.length ≤ B κ) ∧
  (∀ c, sF.pending0 = some (.decrypt c) → c.length ≤ Qmax) ∧
  (∀ pk' m, sF.pending1 = some (pk', m) → pk'.length ≤ Qmax ∧ E.validMsg κ m = true) ∧
  (∀ pk, sF.ready0 = some (.publicKey pk) → pk.length ≤ B κ) ∧
  (∀ m, sF.ready0 = some (.plaintext (some m)) → m.length ≤ B κ) ∧
  (∀ o, sF.ready1 = some o → ∃ c, o = .ciphertext c ∧ c.length ≤ B κ) ∧
  (∀ c m, sF.table.lookup c = some m → E.validMsg κ m = true)

private theorem idealInv_input {E : WordPKEScheme} {B : ℕ → ℕ}
    (hMsg : ∀ κ m, E.validMsg κ m = true → m.length ≤ B κ)
    {Qmax κ : ℕ} {sSim : Option (List Bool × List Bool)} {sF : PKEState}
    (hinv : IdealBoundedInv E B Qmax κ sSim sF) (i : Fin 2) (x : PKEInput)
    (hreq : (pkePartyPort.query (i, x)).length ≤ Qmax) :
    let res := PKEState.input E.validMsg i x sF
    (pkePartyPort.reply res.1).length ≤ B κ + 6 ∧
      IdealBoundedInv E B Qmax κ sSim res.2 := by
  obtain ⟨hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩ := hinv
  have hqb := length_pkeParty_query_bounds (i := i) (x := x)
  by_cases hi : i = 0
  · cases x with
    | keyGen =>
      simp only [PKEState.input, hi, ↓reduceIte]
      split_ifs
      · exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, (fun _ h => nomatch h),
          hp1, hr0p, hr0m, hr1, htab⟩
      · exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
    | decrypt c =>
      simp only [PKEState.input, hi, ↓reduceIte]
      split_ifs
      · exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk,
          (fun _ h => by cases h; exact (hqb.1 c rfl).trans hreq), hp1, hr0p, hr0m, hr1, htab⟩
      · exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
    | poll =>
      simp only [PKEState.input, hi, ↓reduceIte]
      rcases hr : sF.ready0 with _ | (pk | c | (_ | m))
      · exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
      · exact ⟨length_pkeParty_reply_le (hr0p pk hr), hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1,
          htab⟩
      · refine ⟨length_pkeParty_reply_le ?_, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
        dsimp only
        cases hlu : sF.table.lookup c with
        | none => trivial
        | some m => exact hMsg κ m (htab c m hlu)
      · exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
      · exact ⟨length_pkeParty_reply_le (hr0m m hr), hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1,
          htab⟩
    | encrypt _ _ =>
      simp only [PKEState.input, hi, ↓reduceIte]
      exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
  · cases x with
    | encrypt pk' m =>
      simp only [PKEState.input, hi, ↓reduceIte]
      split_ifs with hcond
      · exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0,
          (fun _ _ h => by
            cases h; exact ⟨(hqb.2 pk' m rfl).trans hreq, hsp ▸ (Bool.and_eq_true_iff.mp hcond).2⟩),
          hr0p, hr0m, hr1, htab⟩
      · exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
    | poll =>
      simp only [PKEState.input, hi, ↓reduceIte]
      refine ⟨length_pkeParty_reply_le ?_, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
      cases hr : sF.ready1 with
      | none => trivial
      | some o =>
        obtain ⟨c, rfl, hc⟩ := hr1 o hr
        exact hc
    | keyGen =>
      simp only [PKEState.input, hi, ↓reduceIte]
      exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
    | decrypt _ =>
      simp only [PKEState.input, hi, ↓reduceIte]
      exact ⟨length_pkeParty_reply_le trivial, hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩

private theorem idealInv_readPending0 {E : WordPKEScheme} {B : ℕ → ℕ}
    {Qmax κ : ℕ} {sSim : Option (List Bool × List Bool)} {sF : PKEState}
    (hinv : IdealBoundedInv E B Qmax κ sSim sF) :
    (pkeBackPort.reply (PKEState.backdoor E.dummy .readPending0 sF).1).length ≤
      2 * Qmax + B κ + 12 := by
  refine length_pkeBack_reply_le ?_
  rcases hp0 : sF.pending0 with _ | (_ | c)
  · simp only [PKEState.backdoor, hp0]
  · simp only [PKEState.backdoor, hp0]
  · simp only [PKEState.backdoor, hp0]
    split_ifs
    · trivial
    · exact hinv.2.2.2.1 c hp0

private theorem idealInv_readPending1 {E : WordPKEScheme} {B : ℕ → ℕ}
    (hMsg : ∀ κ m, E.validMsg κ m = true → m.length ≤ B κ)
    (hLeak : E.LeakagePPT) {Qmax κ : ℕ} {sSim : Option (List Bool × List Bool)} {sF : PKEState}
    (hinv : IdealBoundedInv E B Qmax κ sSim sF) :
    (pkeBackPort.reply (PKEState.backdoor E.dummy .readPending1 sF).1).length ≤
      2 * Qmax + B κ + 12 ∧
    ∀ pk' m', (PKEState.backdoor E.dummy .readPending1 sF).1 = .pending1 (some (pk', m')) →
      E.validMsg κ m' = true := by
  rcases hp1 : sF.pending1 with _ | ⟨pk', m⟩
  · refine ⟨length_pkeBack_reply_le (by simp only [PKEState.backdoor, hp1]),
      fun _ _ h => by simp [PKEState.backdoor, hp1] at h⟩
  · obtain ⟨hpk', hm⟩ := hinv.2.2.2.2.1 pk' m hp1
    have hsp := hinv.1
    simp only [PKEState.backdoor, hp1, hsp]
    split_ifs
    · have hdv := hLeak.dummy_valid κ m hm
      exact ⟨length_pkeBack_reply_le ⟨hpk', hMsg κ _ hdv⟩, fun _ _ h => by cases h; exact hdv⟩
    · exact ⟨length_pkeBack_reply_le ⟨hpk', hMsg κ _ hm⟩, fun _ _ h => by cases h; exact hm⟩

private theorem idealInv_deliver {E : WordPKEScheme} {B : ℕ → ℕ}
    (hKey : ∀ κ keys, keys ∈ (E.keyGen κ).eval.support → keys.1.length ≤ B κ)
    {Qmax κ : ℕ} {sSim : Option (List Bool × List Bool)} {sF : PKEState}
    (hinv : IdealBoundedInv E B Qmax κ sSim sF) :
    (∀ keys, keys ∈ (E.keyGen κ).eval.support →
      IdealBoundedInv E B Qmax κ (some keys)
        (PKEState.backdoor E.dummy (.deliverKeyGen keys.1) sF).2) ∧
    (∀ c, c.length ≤ B κ →
      IdealBoundedInv E B Qmax κ sSim
        (PKEState.backdoor E.dummy (.deliverEncrypt c) sF).2) ∧
    (∀ om, (∀ m, om = some m → m.length ≤ B κ) →
      IdealBoundedInv E B Qmax κ sSim
        (PKEState.backdoor E.dummy (.deliverDecrypt om) sF).2) := by
  obtain ⟨hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩ := hinv
  refine ⟨fun keys hkeys => ?_, fun c hc => ?_, fun om hom => ?_⟩
  · simp only [PKEState.backdoor]
    split_ifs
    · exact ⟨hsp, (fun _ h => Option.some.inj h ▸ hkeys),
        (fun _ h => Option.some.inj h ▸ hKey κ keys hkeys), (fun _ h => nomatch h), hp1,
        (fun _ h => PKEReady0.publicKey.inj (Option.some.inj h) ▸ hKey κ keys hkeys),
        (fun _ h => nomatch h), hr1, htab⟩
    · exact ⟨hsp, (fun _ h => Option.some.inj h ▸ hkeys), hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
  · rcases hp : sF.pending1 with _ | ⟨pk', m⟩
    · simp only [PKEState.backdoor, hp]
      exact ⟨hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
    · simp only [PKEState.backdoor, hp]
      refine ⟨hsp, hks, hpk, hp0, (fun _ _ h => nomatch h), hr0p, hr0m,
        (fun _ h => Option.some.inj h ▸ ⟨c, rfl, hc⟩), fun c' m' hlu => ?_⟩
      split_ifs at hlu
      · rw [lookup_insertTableIfAbsent] at hlu
        split_ifs at hlu
        · exact htab c' m' hlu
        · exact Option.some.inj hlu ▸ (hp1 pk' m hp).2
        · exact htab c' m' hlu
      · exact htab c' m' hlu
  · rcases hp : sF.pending0 with _ | (_ | c)
    · simp only [PKEState.backdoor, hp]
      exact ⟨hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
    · simp only [PKEState.backdoor, hp]
      exact ⟨hsp, hks, hpk, hp0, hp1, hr0p, hr0m, hr1, htab⟩
    · simp only [PKEState.backdoor, hp]
      refine ⟨hsp, hks, hpk, (fun _ h => nomatch h), hp1, ?_, ?_, hr1, htab⟩
      · intro pk h
        split_ifs at h <;> cases h
      · intro m h
        split_ifs at h
        · cases h
        · exact hom m (PKEReady0.plaintext.inj (Option.some.inj h))

private theorem fpke_handle_backdoor (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (bq : PKEBackQ) (sF : PKEState) :
    ((corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)).handle (.inr (.inr bq))).run sF =
      pure (.inr (PKEState.backdoor E.dummy bq sF).1,
        show (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)).State from
          (PKEState.backdoor E.dummy bq sF).2) := by
  simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fpke, StateT.run_map]
  simp only [StateT.run, ProbOracleComp.sample_pure, map_pure]

private theorem fpke_readPending_state (E : WordPKEScheme) (sF : PKEState) :
    (PKEState.backdoor E.dummy .readPending0 sF).2 = sF ∧
    (PKEState.backdoor E.dummy .readPending1 sF).2 = sF := by
  constructor
  · rcases h : sF.pending0 with _ | (_ | c) <;> simp only [PKEState.backdoor, h]
    split_ifs <;> rfl
  · rcases h : sF.pending1 with _ | ⟨pk', m⟩ <;> simp only [PKEState.backdoor, h]
    split_ifs <;> rfl

private theorem fpke_backdoor_ack_step {E : WordPKEScheme} {B : ℕ → ℕ}
    {C : Finset (Fin 2)} {Qmax κ b L : ℕ} (hL : 2 * Qmax + B κ + 13 ≤ L)
    {bq : PKEBackQ} {sF : PKEState} (hack : (PKEState.backdoor E.dummy bq sF).1 = .ack)
    {β State : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)} {sO : State}
    {k : RoutedNetR PKEOutput PKEBackR → ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) β}
    (hk : RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
      WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
      (k (.inr .ack)) (PKEState.backdoor E.dummy bq sF).2 sO) :
    RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
      WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
      (ProbOracleComp.query (.inr (.inr bq)) >>= k) sF sO := by
  have hstep := fpke_handle_backdoor E κ C bq sF
  rw [hack] at hstep
  refine RepliesFitOn.query_of_run_eq_pure _ _ _ hstep ?_ hk
  change (true :: pkeBackPort.reply .ack).length ≤ L
  rw [List.length_cons]
  exact (Nat.succ_le_succ (length_pkeBack_reply_le (B := B κ) (Q := Qmax) trivial)).trans hL

private theorem fpke_backdoor_deliver_ack (E : WordPKEScheme) (sF : PKEState) :
    (∀ pk, (PKEState.backdoor E.dummy (.deliverKeyGen pk) sF).1 = .ack) ∧
    (∀ c, (PKEState.backdoor E.dummy (.deliverEncrypt c) sF).1 = .ack) ∧
    (∀ om, (PKEState.backdoor E.dummy (.deliverDecrypt om) sF).1 = .ack) :=
  ⟨fun _ => by dsimp only [PKEState.backdoor]; split_ifs <;> rfl,
    fun _ => by rcases h : sF.pending1 with _ | ⟨_, _⟩ <;> simp [PKEState.backdoor, h],
    fun _ => by rcases h : sF.pending0 with _ | (_ | _) <;> simp [PKEState.backdoor, h]⟩

private theorem fpke_readPending_handle (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (sF : PKEState) :
    ((corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)).handle
        (.inr (.inr .readPending0))).run sF =
      pure (.inr (PKEState.backdoor E.dummy .readPending0 sF).1,
        show (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)).State from sF) ∧
    ((corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)).handle
        (.inr (.inr .readPending1))).run sF =
      pure (.inr (PKEState.backdoor E.dummy .readPending1 sF).1,
        show (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)).State from sF) :=
  ⟨by simpa only [(fpke_readPending_state E sF).1] using
      fpke_handle_backdoor E κ C .readPending0 sF,
    by simpa only [(fpke_readPending_state E sF).2] using
      fpke_handle_backdoor E κ C .readPending1 sF⟩

private theorem repliesFitOn_fpke_sample {E : WordPKEScheme} {C : Finset (Fin 2)} {κ b L : ℕ}
    {α β State : Type} {c : ProbComp α}
    {k : α → ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) β}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {sF : PKEState} {sO : State}
    (hk : ∀ a ∈ c.eval.support, RepliesFitOn
      (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle (k a) sF sO) :
    RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
      (ProbOracleComp.sample c >>= k) sF sO :=
  repliesFitOn_sample (m := corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)) _ _ sF sO hk

private theorem repliesFitOn_fpke_deliver0 {E : WordPKEScheme} {B : ℕ → ℕ}
    (hKey : ∀ κ keys, keys ∈ (E.keyGen κ).eval.support → keys.1.length ≤ B κ)
    (hDec : ∀ κ keys c m, keys ∈ (E.keyGen κ).eval.support →
      E.decrypt κ keys.2 c = some m → m.length ≤ B κ)
    {C : Finset (Fin 2)} {Qmax κ b L : ℕ} (hL : 2 * Qmax + B κ + 13 ≤ L)
    {sSim : Option (List Bool × List Bool)} {sF : PKEState}
    (hinv : IdealBoundedInv E B Qmax κ sSim sF)
    {β : Type} {k : RoutedNetR PKEOutput Unit × Option (List Bool × List Bool) →
      ProbOracleComp (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) β}
    {State : Type} (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State)
    (hk : ∀ sSim' sF', IdealBoundedInv E B Qmax κ sSim' sF' →
      RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
        WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
        (k (.inr (), sSim')) sF' sO) :
    RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
      WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
      (Machine.liftRightProgram (partySpec 2 PKEInput PKEOutput)
        (((pkeSim E κ C).handle (.inr .deliver0)).run sSim) >>= k) sF sO := by
  uc_norm [pkeSim, StateT.run, queryNet]
  refine RepliesFitOn.query_of_run_eq_pure _ _ _ (fpke_readPending_handle E κ C sF).1
    ((Nat.succ_le_succ (idealInv_readPending0 hinv)).trans hL) ?_
  rcases hbp : (PKEState.backdoor E.dummy .readPending0 sF).1 with (_ | (_ | c | _)) | _ | _ <;>
    uc_norm <;> try exact hk sSim sF hinv
  · exact repliesFitOn_fpke_sample fun ks hks => fpke_backdoor_ack_step hL
      ((fpke_backdoor_deliver_ack E sF).1 _) (hk _ _ ((idealInv_deliver hKey hinv).1 ks hks))
  · rcases hs : sSim with _ | ks
    · exact fpke_backdoor_ack_step hL ((fpke_backdoor_deliver_ack E sF).2.2 none)
        (hk none _ ((idealInv_deliver hKey (hs ▸ hinv)).2.2 none fun _ h => nomatch h))
    · exact fpke_backdoor_ack_step hL ((fpke_backdoor_deliver_ack E sF).2.2 _)
        (hk _ _ ((idealInv_deliver hKey (hs ▸ hinv)).2.2 _ (hDec κ ks c · (hinv.2.1 ks hs))))
  · exact fpke_backdoor_ack_step hL ((fpke_backdoor_deliver_ack E sF).2.2 none)
      (hk sSim _ ((idealInv_deliver hKey hinv).2.2 none fun _ h => nomatch h))

private theorem repliesFitOn_fpke_deliver1 {E : WordPKEScheme} {B : ℕ → ℕ}
    (hKey : ∀ κ keys, keys ∈ (E.keyGen κ).eval.support → keys.1.length ≤ B κ)
    (hMsg : ∀ κ m, E.validMsg κ m = true → m.length ≤ B κ)
    (hEnc : ∀ κ pk m c, E.validMsg κ m = true →
      c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ B κ)
    (hLeak : E.LeakagePPT) {C : Finset (Fin 2)} {Qmax κ b L : ℕ}
    (hL : 2 * Qmax + B κ + 13 ≤ L)
    {sSim : Option (List Bool × List Bool)} {sF : PKEState}
    (hinv : IdealBoundedInv E B Qmax κ sSim sF)
    {β : Type} {k : RoutedNetR PKEOutput Unit × Option (List Bool × List Bool) →
      ProbOracleComp (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) β}
    {State : Type} (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State)
    (hk : ∀ sF', IdealBoundedInv E B Qmax κ sSim sF' →
      RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
        WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
        (k (.inr (), sSim)) sF' sO) :
    RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
      WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
      (Machine.liftRightProgram (partySpec 2 PKEInput PKEOutput)
        (((pkeSim E κ C).handle (.inr .deliver1)).run sSim) >>= k) sF sO := by
  have hrp1 := idealInv_readPending1 hMsg hLeak hinv
  uc_norm [pkeSim, StateT.run, queryNet]
  refine RepliesFitOn.query_of_run_eq_pure _ _ _ (fpke_readPending_handle E κ C sF).2
    ((Nat.succ_le_succ hrp1.1).trans hL) ?_
  rcases hbp : (PKEState.backdoor E.dummy .readPending1 sF).1 with _ | (_ | ⟨pk', m'⟩) | _ <;>
    uc_norm <;> try exact hk sF hinv
  exact repliesFitOn_fpke_sample fun c hc => fpke_backdoor_ack_step hL
    ((fpke_backdoor_deliver_ack E sF).2.1 c)
    (hk _ ((idealInv_deliver hKey hinv).2.1 c (hEnc κ pk' m' c (hrp1.2 pk' m' hbp) hc)))

private theorem queriesSatisfy_lowerWith_coin {ιE α : Type} {E : ιE → Type} (iE : WordInterface E)
    (L Qmax m : ℕ) (cont : Fin (m + 1) → ProbOracleComp E α)
    (hqs : (ProbOracleComp.lowerWith iE L
      (PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE) cont : ProbOracleComp E α)).QueriesSatisfy
      fun req => req.2.length ≤ Qmax) (a : Fin (m + 1)) :
    ((cont a).lowerWith iE L).QueriesSatisfy fun req => req.2.length ≤ Qmax := by
  have hk : (PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE) cont : ProbOracleComp E α) =
      (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) := rfl
  rw [hk, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample] at hqs
  exact (OracleComp.QueriesSatisfy.liftBind_iff.mp hqs).2 a

private theorem queriesSatisfy_lowerWith_query {ιE α : Type} {E : ιE → Type} (iE : WordInterface E)
    (L Qmax : ℕ) (q : ιE) (cont : E q → ProbOracleComp E α)
    (hqs : (ProbOracleComp.lowerWith iE L
      (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont : ProbOracleComp E α)).QueriesSatisfy
      fun req => req.2.length ≤ Qmax) :
    (iE.request q).length ≤ Qmax ∧ ∀ r, (iE.reply q r).length ≤ L →
      ((cont r).lowerWith iE L).QueriesSatisfy fun req => req.2.length ≤ Qmax := by
  have hq : (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont : ProbOracleComp E α) =
      (ProbOracleComp.query q >>= cont) := rfl
  rw [hq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery] at hqs
  have h1 := OracleComp.QueriesSatisfy.liftBind_iff.mp hqs
  refine ⟨h1.1, fun r hr => ?_⟩
  have h2 := h1.2 (iE.reply q r)
  change OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun req => req.2.length ≤ Qmax)
    (pure (iE.decodeReply q (List.take L (iE.reply q r))) >>=
      fun a => ProbOracleComp.simulate (iE.lowerQuery L) (cont a)) at h2
  rw [List.take_of_length_le hr, iE.decodeReply_reply, pure_bind] at h2
  exact h2

private theorem repliesFitOn_fpke_party_step {E : WordPKEScheme} {B : ℕ → ℕ}
    (hMsg : ∀ κ m, E.validMsg κ m = true → m.length ≤ B κ)
    {C : Finset (Fin 2)} {Qmax κ b L : ℕ} (hL : 2 * Qmax + B κ + 13 ≤ L)
    {sSim : Option (List Bool × List Bool)} {sF : PKEState}
    (hinv : IdealBoundedInv E B Qmax κ sSim sF) (i : Fin 2) (x : PKEInput)
    (hreq : (pkePartyPort.query (i, x)).length ≤ Qmax)
    {β : Type} {State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
    {k : Option PKEOutput → ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) β}
    (hk : ∀ r sF', (pkePartyPort.reply r).length ≤ B κ + 6 →
      IdealBoundedInv E B Qmax κ sSim sF' →
      RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
        WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
        (k r) sF' sO) :
    RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
      WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
      (ProbOracleComp.query (.inl (i, x)) >>= k) sF sO ∧
    RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
      WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
      (ProbOracleComp.query (.inr (.inl (i, x))) >>= fun r =>
        k (match (r : RoutedNetR PKEOutput PKEBackR) with
          | .inl o? => o? | .inr _ => none)) sF sO := by
  let F := corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C)
  have hrNone : (pkePartyPort.reply none).length ≤ B κ + 6 :=
    length_pkeParty_reply_le (B := B κ) trivial
  have hrepNone : ((WordInterface.exec pkePartyPort pkeIdealNetPort).reply
      (.inr (.inl (i, x))) (.inl none)).length ≤ L := by
    change (false :: pkePartyPort.reply none).length ≤ L
    rw [List.length_cons]; omega
  constructor
  · by_cases hi : i ∈ C
    · have hstep : (F.handle (.inl (i, x))).run sF = pure (none, show F.State from sF) := by
        simp only [F, corruptRouter, hi, ↓reduceIte]; rfl
      exact RepliesFitOn.query_of_run_eq_pure _ _ _ hstep (hrNone.trans (by omega))
        (hk none sF hrNone hinv)
    · have hstep : (F.handle (.inl (i, x))).run sF =
          pure ((PKEState.input E.validMsg i x sF).1,
            show F.State from (PKEState.input E.validMsg i x sF).2) := by
        simp [F, corruptRouter, hi, IdealFunctionality.toProtocol, fpke, StateT.run,
          ProbOracleComp.sample_pure]
      have hin := idealInv_input hMsg hinv i x hreq
      exact RepliesFitOn.query_of_run_eq_pure _ _ _ hstep (hin.1.trans (by omega))
        (hk _ _ hin.1 hin.2)
  · by_cases hi : i ∈ C
    · have hstep : (F.handle (.inr (.inl (i, x)))).run sF =
          pure (.inl (PKEState.input E.validMsg i x sF).1,
            show F.State from (PKEState.input E.validMsg i x sF).2) := by
        simp [F, corruptRouter, routeNet, hi, IdealFunctionality.toProtocol, fpke, StateT.run,
          Functor.map, StateT.map, ProbOracleComp.sample_pure]
      have hin := idealInv_input hMsg hinv i x hreq
      have hrep : ((WordInterface.exec pkePartyPort pkeIdealNetPort).reply
          (.inr (.inl (i, x))) (.inl (PKEState.input E.validMsg i x sF).1)).length ≤ L := by
        change (false :: pkePartyPort.reply _).length ≤ L
        rw [List.length_cons]; omega
      exact RepliesFitOn.query_of_run_eq_pure _ _ _ hstep hrep (hk _ _ hin.1 hin.2)
    · have hstep : (F.handle (.inr (.inl (i, x)))).run sF =
          pure (.inl none, show F.State from sF) := by
        simp only [F, corruptRouter, routeNet, hi, ↓reduceIte]; rfl
      exact RepliesFitOn.query_of_run_eq_pure _ _ _ hstep hrepNone (hk none sF hrNone hinv)

private theorem repliesFitOn_fpke_runFrom_pkeSim {E : WordPKEScheme} {B : ℕ → ℕ}
    (hKey : ∀ κ keys, keys ∈ (E.keyGen κ).eval.support → keys.1.length ≤ B κ)
    (hMsg : ∀ κ m, E.validMsg κ m = true → m.length ≤ B κ)
    (hEnc : ∀ κ pk m c, E.validMsg κ m = true →
      c ∈ (E.encrypt κ pk m).eval.support → c.length ≤ B κ)
    (hDec : ∀ κ keys c m, keys ∈ (E.keyGen κ).eval.support →
      E.decrypt κ keys.2 c = some m → m.length ≤ B κ)
    (hLeak : E.LeakagePPT) {C : Finset (Fin 2)} {Qmax κ b L : ℕ}
    (hL : 2 * Qmax + B κ + 13 ≤ L)
    {α β : Type} (prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) α)
    (hqs : (prog.lowerWith pkeExecWire (B κ + 7)).QueriesSatisfy
      fun req => req.2.length ≤ Qmax)
    (sSim : (liftAdversary (pkeSim E κ C)).State) (sF : PKEState)
    (hinv : IdealBoundedInv E B Qmax κ sSim sF)
    (k : α × (liftAdversary (pkeSim E κ C)).State → ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) β)
    {State : Type} (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State)
    (hk : ∀ a sSim' sF', IdealBoundedInv E B Qmax κ sSim' sF' →
      RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
        WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
        (k (a, sSim')) sF' sO) :
    RepliesFitOn (corruptRouter C ((fpke E.validMsg E.dummy).toProtocol κ C))
      WordInterface.empty (WordInterface.exec pkePartyPort pkeIdealNetPort) b L oracle
      ((liftAdversary (pkeSim E κ C)).runFrom prog sSim >>= k) sF sO := by
  induction prog generalizing sSim sF with
  | pure a =>
    uc_norm [show (PFunctor.FreeM.pure a : ProbOracleComp _ α) = Pure.pure a from rfl]
    exact hk a sSim sF hinv
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      uc_norm [show PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ _) cont =
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) from rfl]
      exact .coin fun a => ih a (queriesSatisfy_lowerWith_coin _ _ _ _ _ hqs a) sSim sF hinv
    | inr q =>
      have hqsQ := queriesSatisfy_lowerWith_query pkeExecWire (B κ + 7) Qmax q cont hqs
      uc_norm [show PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ _) cont =
        (ProbOracleComp.query q >>= cont) from rfl]
      rcases q with ⟨i, x⟩ | ⟨i, x⟩ | (_ | _)
      · exact (repliesFitOn_fpke_party_step hMsg hL hinv i x hqsQ.1 oracle sO
          fun r sF' hr hinv' => ih r (hqsQ.2 r (hr.trans (by omega))) sSim sF' hinv').1
      · rw [show (((liftAdversary (pkeSim E κ C)).handle (.inr (.inl (i, x)))).run sSim >>=
              fun p => (liftAdversary (pkeSim E κ C)).runFrom (cont p.1) p.2 >>= k) =
            (ProbOracleComp.query (.inr (.inl (i, x))) >>=
              fun (r : RoutedNetR PKEOutput PKEBackR) => (liftAdversary (pkeSim E κ C)).runFrom
                (cont (.inl (match r with | .inl o? => o? | .inr _ => none))) sSim >>= k) by
          conv_lhs => simp only [liftAdversary, Machine.liftRight, pkeSim, StateT.run,
            Machine.liftRightProgram_bind, Machine.liftRightProgram_query, queryNet, bind_assoc]
          exact congrArg (Bind.bind _) (funext fun r => by cases r <;> uc_norm)]
        exact (repliesFitOn_fpke_party_step hMsg hL hinv i x ((Nat.le_succ _).trans hqsQ.1)
          oracle sO (k := fun o? => (liftAdversary (pkeSim E κ C)).runFrom (cont (.inl o?))
            sSim >>= k)
          fun r sF' hr h' => ih (.inl r) (hqsQ.2 (.inl r) (Nat.succ_le_succ hr)) sSim sF' h').2
      · exact repliesFitOn_fpke_deliver0 hKey hDec hL hinv oracle sO fun sSim' sF' hinv' =>
          ih (.inr ()) (hqsQ.2 (.inr ()) (by change 1 ≤ B κ + 7; omega)) sSim' sF' hinv'
      · exact repliesFitOn_fpke_deliver1 hKey hMsg hEnc hLeak hL hinv oracle sO fun sF' hinv' =>
          ih (.inr ()) (hqsQ.2 (.inr ()) (by change 1 ≤ B κ + 7; omega)) sSim sF' hinv'

/-- For any `OutputBounded` scheme `E` with `E.LeakagePPT`, `compSim (pkeSim E) A` satisfies
ideal-side `Computational.ProtocolCap` against `(fpke E.validMsg E.dummy).toProtocol` for every
strict-PPT adversary `A`, every strict-PPT environment `Z` with `AdversaryCap`, and every static
corruption set `C ⊆ Fin 2`. -/
private theorem protocolCap_fpke_compSim_of_outputBounded {E : WordPKEScheme}
    (hOB : E.OutputBounded) (hLeak : E.LeakagePPT)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : A.IsPPT pkeRealNetPort control)
    (C : Finset (Fin 2)) (Z : Environment 2 PKEInput PKEOutput Q R)
    (hZ : Z.IsPPT pkePartyPort control)
    (hcapA : Computational.AdversaryCap pkePartyPort pkeRealNetPort control A C Z) :
    Computational.ProtocolCap pkePartyPort pkeBackPort
      (fpke E.validMsg E.dummy).toProtocol (compSim (pkeSim E) A) C Z := by
  obtain ⟨B, hB_poly, hKey, hMsg, hEnc, hDec⟩ := hOB
  obtain ⟨cq, dq, hqProg⟩ := ((hZ.absorbAdversary_of_reachable hA C hcapA).preprocess
    (input := encProd encUnary encBits) (prepare := fun p : ℕ × List Bool => ⟨p.1, B p.1 + 7, p.2⟩)
    (by realize_ppt)).query_bounds
  let Qmax (e : EnvParam) := cq * ((encProd encUnary encBits (e.secParam, e.aux)).length + 1) ^ dq
  let cap (e : EnvParam) := 2 * Qmax e + B e.secParam + 13
  have _ := ComputableInPolyTime.encoding_length (encProd encUnary encBits)
  refine ⟨cap, by realize_ppt [cap, Qmax], fun e State oracle sO s0 hs0 => ?_⟩
  obtain rfl : s0 = { secParam := e.secParam, decryptorCorrupt := decide (0 ∈ C) } :=
    (PMF.mem_support_pure_iff _ _).mp (by
      simpa only [corruptRouter, IdealFunctionality.toProtocol, fpke, ProbComp.eval_pure] using hs0)
  rw [show absorbAdversary C (compSim (pkeSim E) A) Z e.secParam e.aux =
      (liftAdversary (pkeSim E e.secParam C)).runFrom (absorbAdversary C A Z e.secParam e.aux)
        none >>= fun p => pure p.1 by
    dsimp only [absorbAdversary, compSim, liftAdversary]
    rw [Machine.liftRight_comp, Machine.link_comp, Machine.link]
    uc_norm [Machine.liftRight, pkeSim, map_eq_bind_pure_comp, Function.comp_def]]
  exact repliesFitOn_fpke_runFrom_pkeSim hKey hMsg hEnc hDec hLeak (b := e.replyBound)
    (le_rfl : cap e ≤ cap e) _ (hqProg (e.secParam, e.aux)).2 none _ (by simp [IdealBoundedInv])
    (fun p => pure p.1) oracle sO fun _ _ _ _ => by apply RepliesFitOn.pure

/-- Designated witness on matched `Profile.execCut` profiles for any `OutputBounded`, perfectly
correct, strict-PPT, `INDCCA2On`-secure `WordPKEScheme` `E` with `E.LeakagePPT`: carries both
`AdversaryCap` and ideal-side `ProtocolCap` onto `fpke` (certifying strict-PPT untruncated ideal
executions via `Witness.isPPT_ideal_exec`). -/
theorem witness_pkeProtocol_execCut_of_outputBounded {E : WordPKEScheme}
    (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct) (hOB : E.OutputBounded)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (Computational.Profile.execCut pkePartyPort pkeNetPort control
      (pkeProtocol E)).Eligible control A) :
    Computational.Witness pkePartyPort control
      (Computational.Profile.execCut pkePartyPort pkeNetPort control (pkeProtocol E))
      (Computational.Profile.execCut pkePartyPort pkeBackPort control
        (fpke E.validMsg E.dummy).toProtocol)
      (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol A (compSim (pkeSim E) A) where
  eligible := ⟨compSim_pkeSim_isPPT hPPT hA.1, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, Computational.adversaryCap_compSim (pkeSim_isReplyBounded E) hZ.2.1,
      protocolCap_fpke_compSim_of_outputBounded hOB hLeak control A hA.1 C Z hZ.1 hZ.2.1⟩
  close C Z hZ :=
    (witness_pkeProtocol hPPT hLeak hCorr hCCA control A ⟨hA.1, trivial⟩).close C Z
      ⟨hZ.1, fun _ => hZ.2⟩

/-- Full execution-bounded computational UC emulation (`Computational.BoundedEmulation`) for any
`OutputBounded`, perfectly correct, strict-PPT, `INDCCA2On`-secure `WordPKEScheme` `E` with
`E.LeakagePPT`: certifies `pkeProtocol_isPPT`, `fpke_isPPT`, party-index routing, and `EmulatesOn`
between matched `Profile.execCut` profiles (ruling out `#10521` self-echo simulators and yielding
strict-PPT untruncated ideal executions via `BoundedEmulation.exists_efficient_exec`). Uses
sealed-coin black-box port corruption for `0 ∈ C` and `C = {1}`. -/
theorem boundedEmulation_pkeProtocol_of_outputBounded {E : WordPKEScheme}
    (hPPT : E.IsPPT) (hLeak : E.LeakagePPT) (hCorr : E.Correct) (hOB : E.OutputBounded)
    (hCCA : Encryption.INDCCA2On E.validPair encBits encBits E.keyGen E.encrypt E.decrypt)
    {Q R : Type} (control : WordPort Q R) :
    Computational.BoundedEmulation pkePartyPort control pkeNetPort pkeBackPort
      (pkeProtocol E) (fpke E.validMsg E.dummy).toProtocol where
  routing := WordPort.computable_partyIndex pkeInputPort
  real := pkeProtocol_isPPT hPPT hLeak.validMsg
  ideal := (fpke_isPPT E.validMsg E.dummy hLeak.validMsg hLeak.dummy).toProtocol
  emulates A hA :=
    ⟨compSim (pkeSim E) A,
      witness_pkeProtocol_execCut_of_outputBounded hPPT hLeak hCorr hOB hCCA control A hA⟩

/-! ### Standard-model instantiation: multiplicative Cramer-Shoup -/

/-- Library construction (no cited definition): multiplicative Cramer-Shoup over a
`DecodablePrimeOrderGroupFamily` packaged as a `WordPKEScheme`, with `F.isElem` message
validity and fixed encoded generator `F.encode (d n) (F.generator (d n))` leakage `dummy`. -/
@[expose] noncomputable def cramerShoupWordPKEScheme (F : DecodablePrimeOrderGroupFamily)
    (H : F.withKey.Desc × List Bool → List Bool) (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) :
    WordPKEScheme where
  keyGen := F.cramerShoupKeyGenProb d keyLen
  encrypt := F.cramerShoupEncryptProb H d
  decrypt := F.cramerShoupDecryptOpt H d
  validMsg n m := F.isElem (d n, m)
  dummy n _ := F.encode (d n) (F.generator (d n))

/-- Uniform strict-PPT certificate for `cramerShoupWordPKEScheme` whenever `H`, `d`, and `keyLen`
are computable in polynomial time. -/
theorem cramerShoupWordPKEScheme_isPPT {F : DecodablePrimeOrderGroupFamily}
    {H : F.withKey.Desc × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    (cramerShoupWordPKEScheme F H d keyLen).IsPPT :=
  ⟨F.toPrimeOrderGroupFamily.isPPTOn_cramerShoupKeyGenProb hd hkeyLen,
   F.toPrimeOrderGroupFamily.isPPTOn_cramerShoupEncryptProb hH hd,
   F.toPrimeOrderGroupFamily.computableInPolyTime_cramerShoupDecryptOpt hH
     F.computableInPolyTime_isElem hd⟩

/-- Leakage efficiency and self-consistency (`LeakagePPT`) for `cramerShoupWordPKEScheme` whenever
the group-description selector `d` is computable in polynomial time. -/
theorem cramerShoupWordPKEScheme_leakagePPT {F : DecodablePrimeOrderGroupFamily}
    (H : F.withKey.Desc × List Bool → List Bool) {d : ℕ → F.Desc} (keyLen : ℕ → ℕ)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (cramerShoupWordPKEScheme F H d keyLen).LeakagePPT := by
  exact ⟨by realize_ppt [cramerShoupWordPKEScheme], by realize_ppt [cramerShoupWordPKEScheme],
    fun n _ _ => (F.isElem_eq_true_iff (d n) _).mpr ⟨F.generator (d n), rfl⟩, fun _ _ _ => rfl⟩

/-- Perfect decryption correctness (`WordPKEScheme.Correct`) for `cramerShoupWordPKEScheme` on all
supported keys and valid encoded group elements. -/
theorem cramerShoupWordPKEScheme_correct (F : DecodablePrimeOrderGroupFamily)
    (H : F.withKey.Desc × List Bool → List Bool) (d : ℕ → F.Desc) (keyLen : ℕ → ℕ) :
    (cramerShoupWordPKEScheme F H d keyLen).Correct := by
  intro n keys hkeys m hm c hc
  dsimp only [cramerShoupWordPKEScheme] at hkeys hm hc ⊢
  obtain ⟨mVal, rfl⟩ := (F.isElem_eq_true_iff (d n) m).mp hm
  supp_cases hkeys [PrimeOrderGroupFamily.cramerShoupKeyGenProb] with ⟨hk, -, a, ha, sk, hsk, rfl⟩
  have hpkWF := F.toPrimeOrderGroupFamily.isWellFormedCramerShoupPublicKey_of_mem_support ha hsk
  have hskValid : F.toPrimeOrderGroupFamily.isValidCramerShoupSK (d n) sk = true :=
    F.toPrimeOrderGroupFamily.withKey.isValidCramerShoupSK_of_mem_support_sampleCramerShoupNonzeroSK
      hsk
  have ha0 : (a : ZMod (F.order (d n))) ≠ 0 :=
    F.toPrimeOrderGroupFamily.withKey.natCast_ne_zero_of_mem_sampleNonzeroExp n _ ha
  supp_cases hc [PrimeOrderGroupFamily.cramerShoupEncryptProb, hpkWF, ↓reduceIte] with ⟨b, hb, rfl⟩
  have hb0 : (b : ZMod (F.order (d n))) ≠ 0 :=
    F.toPrimeOrderGroupFamily.withKey.natCast_ne_zero_of_mem_sampleNonzeroExp n _ hb
  simp only [DecodablePrimeOrderGroupFamily.cramerShoupDecryptOpt,
    PrimeOrderGroupFamily.cramerShoupDecryptOpt, PrimeOrderGroupFamily.cramerShoupADDecryptOpt,
    encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    PrimeOrderGroupFamily.decodeCramerShoupSK_encCramerShoupSK, beq_self_eq_true, hskValid,
    Bool.and_self, ↓reduceIte,
    PrimeOrderGroupFamily.cramerShoupPkHashKey_encodeCramerShoupPublicKey]
  rw [show F.smul (d n, a, F.encode (d n) (F.generator (d n))) =
      F.withKey.encode (d n, hk) ((a : ZMod (F.order (d n))) • F.withKey.generator (d n, hk)) from
      F.smul_encode (d n) a (F.generator (d n)),
    PrimeOrderGroupFamily.encodeCramerShoupPublicKey_encode]
  simp only [PrimeOrderGroupFamily.encodeCramerShoupPublicKeyValues, encProd_apply,
    dropDelimited_delimit_append,
    PrimeOrderGroupFamily.decodeCramerShoupPublicKeyWords_encCramerShoupPublicKeyWords]
  rw [show F.encode (d n) mVal = F.withKey.encode (d n, hk) mVal from rfl,
    PrimeOrderGroupFamily.encodeCramerShoupEncrypt_encode]
  have hmem : ∀ dp x, F.toPrimeOrderGroupFamily.isElemWithKey F.isElem (dp, x) = true ↔
      x ∈ Set.range (F.withKey.encode dp) := fun ⟨d', _⟩ x => F.isElem_eq_true_iff d' x
  exact F.withKey.decodeCramerShoup_cramerShoupEncrypt H
    (F.toPrimeOrderGroupFamily.isElemWithKey F.isElem) hmem (d n, hk)
    (a : ZMod (F.order (d n))) (b : ZMod (F.order (d n))) ha0 hb0 sk mVal []

/-- `OutputBounded` certificate for `cramerShoupWordPKEScheme` over any
`DecodablePrimeOrderGroupFamily` whose encoded elements, `add`, and `smul` outputs stay within a
polynomial-time `desc`-only length bound `opBound` (independent of `H` and malformed `pk`). -/
private theorem cramerShoupWordPKEScheme_outputBounded {F : DecodablePrimeOrderGroupFamily}
    {H : F.withKey.Desc × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {opBound : F.Desc → ℕ}
    (hopBound : ComputableInPolyTime opBound F.encDesc encUnary)
    (henc : ∀ desc (x : F.Carrier desc), (F.encode desc x).length ≤ opBound desc)
    (hadd : ∀ desc x y, (F.add (desc, x, y)).length ≤ opBound desc)
    (hsmul : ∀ desc a x, (F.smul (desc, a, x)).length ≤ opBound desc) :
    (cramerShoupWordPKEScheme F H d keyLen).OutputBounded := by
  refine ⟨fun κ => 4 * (F.encDesc (d κ)).length + 2 * keyLen κ + 7 * opBound (d κ) + 14, ?_,
    ?_, ?_, ?_, ?_⟩
  · have _ := (ComputableInPolyTime.encoding_length F.encDesc).comp hd
    have _ := hopBound.comp hd
    realize_ppt
  · intro κ keys hkeys
    dsimp only [cramerShoupWordPKEScheme] at hkeys
    supp_cases hkeys [PrimeOrderGroupFamily.cramerShoupKeyGenProb] with ⟨hk, hhk, a, -, sk, -, rfl⟩
    have hhkLen : hk.length = keyLen κ :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (keyLen κ) ▸ hhk)
    dsimp only [PrimeOrderGroupFamily.encodeCramerShoupPublicKey,
      PrimeOrderGroupFamily.encodeProjHashAux, PrimeOrderGroupFamily.encodeProjHash]
    have h1 := hsmul (d κ) a (F.encode (d κ) (F.generator (d κ)))
    have h2 := hadd (d κ) (F.smul (d κ, sk.s, F.encode (d κ) (F.generator (d κ))))
      (F.smul (d κ, sk.t, F.smul (d κ, a, F.encode (d κ) (F.generator (d κ)))))
    have h3 := hadd (d κ) (F.smul (d κ, sk.s₁, F.encode (d κ) (F.generator (d κ))))
      (F.smul (d κ, sk.t₁, F.smul (d κ, a, F.encode (d κ) (F.generator (d κ)))))
    have h4 := hadd (d κ) (F.smul (d κ, sk.s₂, F.encode (d κ) (F.generator (d κ))))
      (F.smul (d κ, sk.t₂, F.smul (d κ, a, F.encode (d κ) (F.generator (d κ)))))
    have hencPK (w : PrimeOrderGroupFamily.CramerShoupPublicKey (List Bool)) :
        PrimeOrderGroupFamily.encCramerShoupPublicKeyWords w =
          encProd encBits (encProd encBits (encProd encBits encBits)) (w.u, w.h, w.h₁, w.h₂) := rfl
    rw [encProd_apply, hencPK]
    enc_len
  · intro κ m hm
    obtain ⟨x, rfl⟩ := (F.isElem_eq_true_iff (d κ) m).mp hm
    exact (henc (d κ) x).trans (by dsimp only; omega)
  · intro κ pk m c _ hc
    dsimp only [cramerShoupWordPKEScheme] at hc
    by_cases hpk : F.toPrimeOrderGroupFamily.isWellFormedCramerShoupPublicKey (d κ) pk = true
    · supp_cases hc [PrimeOrderGroupFamily.cramerShoupEncryptProb, hpk, ↓reduceIte] with ⟨b, -, rfl⟩
      dsimp only [PrimeOrderGroupFamily.encodeCramerShoupEncrypt]
      have hct (u1 u2 e v : List Bool)
          (hu1 : u1.length ≤ opBound (d κ)) (hu2 : u2.length ≤ opBound (d κ))
          (he : e.length ≤ opBound (d κ)) (hv : v.length ≤ opBound (d κ)) :
          (PrimeOrderGroupFamily.encCramerShoupCiphertextWords ⟨u1, u2, e, v⟩).length ≤
            4 * (F.encDesc (d κ)).length + 2 * keyLen κ + 7 * opBound (d κ) + 14 := by
        rw [show PrimeOrderGroupFamily.encCramerShoupCiphertextWords ⟨u1, u2, e, v⟩ =
            encProd encBits (encProd encBits (encProd encBits encBits)) (u1, u2, e, v) from rfl]
        enc_len
      exact hct _ _ _ _ (hsmul _ _ _) (hsmul _ _ _) (hadd _ _ _) (hsmul _ _ _)
    · supp_cases hc [PrimeOrderGroupFamily.cramerShoupEncryptProb, hpk, Bool.false_eq_true,
        ↓reduceIte] with ⟨_, _, rfl⟩
      exact Nat.zero_le _
  · intro κ _ c m _ hdec
    simp only [cramerShoupWordPKEScheme, DecodablePrimeOrderGroupFamily.cramerShoupDecryptOpt,
      PrimeOrderGroupFamily.cramerShoupDecryptOpt, PrimeOrderGroupFamily.cramerShoupADDecryptOpt,
      PrimeOrderGroupFamily.decodeCramerShoup] at hdec
    split_ifs at hdec
    cases hdec
    exact (hadd (d κ) _ _).trans (by dsimp only; omega)

/-- `OutputBounded` certificate for multiplicative Cramer-Shoup over `schnorrDecodableGroups`,
using modular reduction (`% d.modulus`) so every group element, `add`, and `smul` output has
length at most `(d κ).modulus.bits.length`. -/
theorem schnorrDecodableGroups_cramerShoup_outputBounded
    {H : schnorrDecodableGroups.withKey.Desc × List Bool → List Bool}
    {d : ℕ → schnorrDecodableGroups.Desc} {keyLen : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary schnorrDecodableGroups.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    (cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen).OutputBounded :=
  cramerShoupWordPKEScheme_outputBounded hd hkeyLen
    (opBound := fun desc => desc.modulus.bits.length)
    ((ComputableInPolyTime.encoding_length encNat).comp SchnorrGroup.computableInPolyTime_modulus)
    (fun desc x => by
      have : NeZero desc.modulus := ⟨desc.prime_modulus.ne_zero⟩
      exact length_encNat_mono (ZMod.val_lt _).le)
    (fun desc x y => length_encNat_mono (Nat.mod_lt _ desc.prime_modulus.pos).le)
    (fun desc a x => length_encNat_mono <|
      (Nat.powMod_def ..).symm ▸ (Nat.mod_lt _ desc.prime_modulus.pos).le)

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): designated simulator witness instantiating `witness_pkeProtocol` with
multiplicative Cramer-Shoup over any `DecodablePrimeOrderGroupFamily` under DDH and keyed-hash
collision resistance on well-formed inputs. Uses simulator-independent source-side `ExecCap`
(`0 ∉ C`), sealed-coin black-box port corruption for `0 ∈ C` and `C = {1}`, and uncapped
`pkeTargetProfile` (`#10521`; see `boundedEmulation_cramerShoup` for matched `Profile.execCut` on
`schnorrDecodableGroups`). -/
theorem witness_cramerShoup {F : DecodablePrimeOrderGroupFamily}
    {H : (F.Desc × List Bool) × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd F.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
      (fun _ p => F.toPrimeOrderGroupFamily.isCramerShoupHashInput false F.isElem p.1))
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : (pkeSourceProfile (cramerShoupWordPKEScheme F H d keyLen) control).Eligible control A) :
    let E := cramerShoupWordPKEScheme F H d keyLen
    Computational.Witness pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E)
      (fpke (fun n x => F.isElem (d n, x))
        (fun n _ => F.encode (d n) (F.generator (d n)))).toProtocol A (compSim (pkeSim E) A) := by
  let E := cramerShoupWordPKEScheme F H d keyLen
  have hinv : Negligible fun n => (1 / F.order (d n) : ℝ≥0) := by
    simpa only [one_div] using hDDH.negligible_inv_order
  have hCCA := DecodablePrimeOrderGroupFamily.DDH.indcca2On_cramerShoup
    hH hd hkeyLen hDDH hCR (fun n => (F.prime_order (d n)).pos) (fun _ => le_rfl) hinv
  have hval : E.validPair = F.cramerShoupValid d := by
    funext n pk m₀ m₁
    simp [WordPKEScheme.validPair, E, cramerShoupWordPKEScheme,
      DecodablePrimeOrderGroupFamily.cramerShoupValid, PrimeOrderGroupFamily.cramerShoupValid]
  exact witness_pkeProtocol
    (cramerShoupWordPKEScheme_isPPT hH hd hkeyLen)
    (cramerShoupWordPKEScheme_leakagePPT H keyLen hd)
    (cramerShoupWordPKEScheme_correct F H d keyLen) (hval ▸ hCCA) control A hA

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): standard-model instantiation of `emulatesOn_pkeProtocol_admissibleTesters`
with multiplicative Cramer-Shoup over any `DecodablePrimeOrderGroupFamily` with polynomial-time
group selector `d`, key length `keyLen`, and keyed hash `H`. Assumes (1) DDH for
`fun n => PMF.pure (d n)` and (2) full collision resistance of the keyed hash
`(p, x) ↦ (ofBits (H (p, x)) : ZMod (F.order p.1))` on well-formed inputs ([BonehShoup2023],
Exercise 12.27, stronger than target collision resistance in [CramerShoup1998]/[CramerShoup2003]).
Uses simulator-independent source-side `ExecCap` (`0 ∉ C`), sealed-coin black-box port corruption
for `0 ∈ C` and `C = {1}`, and uncapped `pkeTargetProfile` (`#10521`; see `witness_cramerShoup` for
the designated simulator and `boundedEmulation_cramerShoup` for full `BoundedEmulation` over
`schnorrDecodableGroups`). -/
theorem emulatesOn_cramerShoup_admissibleTesters {F : DecodablePrimeOrderGroupFamily}
    {H : (F.Desc × List Bool) × List Bool → List Bool} {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd F.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
      (fun _ p => F.toPrimeOrderGroupFamily.isCramerShoupHashInput false F.isElem p.1))
    {Q R : Type} (control : WordPort Q R) :
    let E := cramerShoupWordPKEScheme F H d keyLen
    Computational.EmulatesOn pkePartyPort control (pkeSourceProfile E control)
      (pkeTargetProfile Q R) (pkeProtocol E)
      (fpke (fun n x => F.isElem (d n, x))
        (fun n _ => F.encode (d n) (F.generator (d n)))).toProtocol :=
  fun A hA => ⟨compSim (pkeSim _) A, witness_cramerShoup hH hd hkeyLen hDDH hCR control A hA⟩

/-- Every strict-PPT environment `Z` is admitted by `pkeSourceProfile` under `dummyAdversary` for
multiplicative Cramer-Shoup over `schnorrDecodableGroups` across all static corruption sets
`C ⊆ Fin 2` (in particular at `C = ∅`), with no simulator-dependent reply-cap premise. -/
theorem pkeSourceProfile_tests_dummy_cramerShoup
    {H : schnorrDecodableGroups.withKey.Desc × List Bool → List Bool}
    {d : ℕ → schnorrDecodableGroups.Desc} {keyLen : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary schnorrDecodableGroups.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (C : Finset (Fin 2))
    {Z : Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
      (RoutedNetR PKEOutput Unit)}
    (hZ : Z.IsPPT pkePartyPort pkeRealNetPort) :
    (pkeSourceProfile (cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen)
      pkeRealNetPort).Tests pkePartyPort pkeRealNetPort (dummyAdversary 2 _ _) C Z :=
  pkeSourceProfile_tests_dummy_of_outputBounded
    (schnorrDecodableGroups_cramerShoup_outputBounded hd hkeyLen) C hZ

/-- Every strict-PPT environment `Z` is admitted by the matched execution-cut source profile
`Profile.execCut` under `dummyAdversary` for multiplicative Cramer-Shoup over
`schnorrDecodableGroups` across all static corruption sets `C ⊆ Fin 2`. -/
theorem execCut_cramerShoup_tests_dummy
    {H : schnorrDecodableGroups.withKey.Desc × List Bool → List Bool}
    {d : ℕ → schnorrDecodableGroups.Desc} {keyLen : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary schnorrDecodableGroups.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (C : Finset (Fin 2))
    {Z : Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
      (RoutedNetR PKEOutput Unit)}
    (hZ : Z.IsPPT pkePartyPort pkeRealNetPort) :
    (Computational.Profile.execCut pkePartyPort pkeNetPort pkeRealNetPort
      (pkeProtocol (cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen))).Tests
        pkePartyPort pkeRealNetPort (dummyAdversary 2 _ _) C Z :=
  execCut_pkeProtocol_tests_dummy_of_outputBounded
    (schnorrDecodableGroups_cramerShoup_outputBounded hd hkeyLen) C hZ

/-- Original library theorem in `cslib-frontier`'s pull-based strict-PPT UC model (no ITM UC
theorem is claimed): full execution-bounded computational UC emulation
(`Computational.BoundedEmulation`) for multiplicative Cramer-Shoup over `schnorrDecodableGroups`
under DDH for `fun n => PMF.pure (d n)` and keyed-hash collision resistance on well-formed inputs.
Certifies `pkeProtocol_isPPT`, `fpke_isPPT`, party-index routing, matched `Profile.execCut`
source/target profiles (ruling out `#10521` self-echo simulators and yielding strict-PPT
untruncated ideal executions via `BoundedEmulation.exists_efficient_exec`), and admits all
strict-PPT environments under `dummyAdversary` (`execCut_cramerShoup_tests_dummy`). Uses
sealed-coin black-box port corruption for `0 ∈ C` and `C = {1}`. -/
theorem boundedEmulation_cramerShoup
    {H : (schnorrDecodableGroups.Desc × List Bool) × List Bool → List Bool}
    {d : ℕ → schnorrDecodableGroups.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd schnorrDecodableGroups.withKey.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary schnorrDecodableGroups.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hDDH : schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd schnorrDecodableGroups.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : schnorrDecodableGroups.Desc × List Bool) x =>
        (ofBits (H (p, x)) : ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1))
    {Q R : Type} (control : WordPort Q R) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen
    Computational.BoundedEmulation pkePartyPort control pkeNetPort pkeBackPort
      (pkeProtocol E)
      (fpke (fun n x => schnorrDecodableGroups.isElem (d n, x))
        (fun n _ => schnorrDecodableGroups.encode (d n)
          (schnorrDecodableGroups.generator (d n)))).toProtocol := by
  let E := cramerShoupWordPKEScheme schnorrDecodableGroups H d keyLen
  have hinv : Negligible fun n => (1 / schnorrDecodableGroups.order (d n) : ℝ≥0) := by
    simpa only [one_div] using hDDH.negligible_inv_order
  have hCCA := DecodablePrimeOrderGroupFamily.DDH.indcca2On_cramerShoup
    hH hd hkeyLen hDDH hCR
    (fun n => (schnorrDecodableGroups.prime_order (d n)).pos) (fun _ => le_rfl) hinv
  have hval : E.validPair = schnorrDecodableGroups.cramerShoupValid d := by
    funext n pk m₀ m₁
    simp [WordPKEScheme.validPair, E, cramerShoupWordPKEScheme,
      DecodablePrimeOrderGroupFamily.cramerShoupValid, PrimeOrderGroupFamily.cramerShoupValid]
  exact boundedEmulation_pkeProtocol_of_outputBounded
    (cramerShoupWordPKEScheme_isPPT hH hd hkeyLen)
    (cramerShoupWordPKEScheme_leakagePPT H keyLen hd)
    (cramerShoupWordPKEScheme_correct schnorrDecodableGroups H d keyLen)
    (schnorrDecodableGroups_cramerShoup_outputBounded hd hkeyLen)
    (hval ▸ hCCA) control

end Cslib.Crypto.Protocols.UC
