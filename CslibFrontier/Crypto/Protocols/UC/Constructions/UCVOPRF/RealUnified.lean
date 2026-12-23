/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Unified
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnifiedRO
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.GhostKernel
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Real-Side Unified Flagged Coupling and Until-Bad Bound for Verifiable `2HashDH` UC VOPRF

This module couples the function-table real execution `voprfRealFnHandler` (`Model.lean`) of
`voprfReal` to the `isReal = true` branch of
`OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k true)` (`Unified.lean`) for every
static corruption set `C : Finset (Fin 2)` (`eval_voprfRealFn_eq_unified`), and derives:

* Exact `0`-error UC execution equality whenever both parties are corrupted (`C = {0, 1}`):
  `eval_exec_voprf_of_bothCorrupt`.
* The universal until-bad advantage bound `advantage_voprf_le_bad`, bounding real-vs-ideal UC
  distinguishing advantage across arbitrary static corruption sets `C : Finset (Fin 2)` by
  `Game.succProbability` of the unified `FlagBad` event via `voprfUnified_identicalUntilBad` and
  `ProbOracleComp.IdenticalUntilBad`.

These results are original local-model couplings in `cslib-frontier`'s call-bounded, pull-based,
static-corruption, programmable-RO UC port model (mirroring
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.RealUnified`); no cited theorem is claimed.
Concrete corrupted-server Fiat–Shamir DLEQ soundness (`0 ∈ C`) and auxiliary algebraic DLEQ
bounds are proved in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.eval_voprfRealFn_eq_unified`: for every `C`, `d`, and `k`,
  `voprfRealFnHandler` matches `withBadFlag (voprfUnifiedStep F outBits κ C d k true)` in output
  law.
* `Cslib.Crypto.Protocols.UC.VOPRF.eval_exec_voprf_of_bothCorrupt`: exact real/ideal UC execution
  equality when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`).
* `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_le_bad`: universal bound on real-vs-ideal UC
  distinguishing advantage by the unified `FlagBad` success probability.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.4.3, Theorem 4.7 (Difference Lemma / `IdenticalUntilBad`, printed p. 136, PDF p. 152),
  Section 11.6.3 (printed pp. 454-456, PDF pp. 470-472), and Section 19.5.2 (printed pp. 777-778,
  PDF pp. 791-792): background for the until-bad difference framework (no cited theorem is
  claimed).
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF background.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
* IETF RFC 9497 (2023), mode `0x01` (VOPRF; locator not verified): protocol background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

private theorem vRealU_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (inp : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) (hi : (0 : Fin 2) ∉ C) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsed F outBits κ C d k (.inl (0, .serverEval inp)) e) =
      (vRealGhostHandler F outBits κ C d (.inl (0, .serverEval inp)) g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, hi, ↓reduceIte,
    vRealGhostHandler, voprfRealFnHandler_inl_serverEval F outBits κ hi inp g.st.1 g.st.2,
    hinv.desc_eq, hinv.key_eq hi, vRealGhostNext, pmf_norm]
  have hh1 := vRealU_step_ro_hashGroup F outBits κ C d d k inp g hinv
  trans ((vRealUKernel F C d k g).bind fun e =>
      voprfUnifiedNoUsedRO F outBits κ C d k (.hashGroup d inp) e).bind
      fun (_, e₁) => (stepTableFn outBits κ (none, inp) e₁.table).map fun (y, tab') =>
        (some (VOPRFOutput.value y), { e₁ with table := tab' })
  · simp only [vRealUKernel, voprfUnifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, pmf_norm]; rfl
  · rw [hh1, PMF.bind_bind]
    peel_binds p
    obtain ⟨t, hpeq, ht0⟩ := stepVROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp p_mem
    have heval : F.smul (d, (k : ZMod (F.order d)).val, F.encode d (t • F.generator d)) =
        F.encode d (((k : ZMod (F.order d)) * t) • F.generator d) := by
      rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]
    dsimp only [extractVGroupElem]
    rw [hpeq, heval]
    have hinv₁ := vRealU_keep_ro_hashGroup F outBits κ C d d k inp g hinv p_mem
    have hint := vRealU_step_internal_hashOut F outBits κ C d k _ hinv₁ inp _ t ht0 none
      (Or.inl ⟨hi, rfl, rfl⟩)
    simpa only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] using
      congrArg (PMF.map fun p => (some (VOPRFOutput.value p.1), p.2)) hint

private theorem vRealU_step_inl_eval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (inp : List Bool)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) (hi : (1 : Fin 2) ∉ C) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsed F outBits κ C d k (.inl (1, .eval inp)) e) =
      (vRealGhostHandler F outBits κ C d (.inl (1, .eval inp)) g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  have h0 : (1 : Fin 2) ≠ 0 := by decide
  simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, h0, vRealGhostHandler,
    hi, ↓reduceIte]
  cases hp : g.st.1.clientPending with
  | some _ =>
    simp [vRealUKernel, vRealToUnified, voprfRealFnHandler, voprfHybridHandle, vRealGhostNext,
      hi, h0, hp, ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
      Function.comp_def]
  | none =>
    have hfn := voprfRealFnHandler_inl_eval_none F outBits κ hi inp hp g.st.2
    rw [hinv.desc_eq] at hfn
    rw [hfn]
    simp only [vRealGhostNext, pmf_norm]
    have hh1 := vRealU_step_ro_hashGroup F outBits κ C d d k inp g hinv
    trans ((vRealUKernel F C d k g).bind fun e =>
        voprfUnifiedNoUsedRO F outBits κ C d k (.hashGroup d inp) e).bind
        (fun (_, e₁) => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
          ((none : Option (VOPRFOutput F.Desc (List Bool))),
            { e₁ with pending := some (inp, rSim), ready := none }))
    · simp only [vRealUKernel, voprfUnifiedNoUsedRO, vRealToUnified, hp, Option.map_none,
        beq_self_eq_true, ↓reduceIte, pmf_norm]; rfl
    · rw [hh1, PMF.bind_bind]
      peel_binds p
      obtain ⟨t, _, ht0⟩ := stepVROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp p_mem
      dsimp only [vRealUKernel]
      simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      relabel_uniform ← (· * t) with r
      peel_binds h1'
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 inp t ht0
      simp [vRealToUnified, hp, ht', decodeUnit_ofUnit]

private theorem vRealU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (i : Fin 2) (x : VOPRFInput)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsed F outBits κ C d k (.inl (i, x)) e) =
      (vRealGhostHandler F outBits κ C d (.inl (i, x)) g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · simp [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, vRealGhostNext, hi, ← PMF.bind_pure_comp, Function.comp_def]
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | allow | eval _ | poll =>
        simp [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
          voprfRealFnHandler, voprfHybridHandle, vRealGhostNext, hi, hinv.desc_eq, vRealUKernel,
          vRealToUnified, ProbOracleComp.runWith_pure, pmf_norm, ← PMF.bind_pure_comp]
      | serverEval inp => exact vRealU_step_inl_serverEval F outBits κ C d k inp g hinv hi
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        simp [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, h0, vRealGhostHandler,
          voprfRealFnHandler, voprfHybridHandle, vRealGhostNext, hi, hinv.desc_eq, vRealUKernel,
          vRealToUnified, ProbOracleComp.runWith_pure, PMF.pure_bind, ← PMF.bind_pure_comp,
          Function.comp_def]
      | eval inp => exact vRealU_step_inl_eval F outBits κ C d k inp g hinv hi

private theorem vDeliverClient_honest_unblind (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (g : VRealGhost F)
    (hinv : VRealUInv F C d k g) {sess : ClientSession} (hp : g.st.1.clientPending = some sess)
    {r t : (ZMod (F.order d))ˣ} (hr : sess.blind = .ofUnit r)
    (ht : vRealH1Of F d g.st.2 sess.input = some t)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {resp : VOPRFServerResp}
    (hresp : g.st.1.serverResp = some resp) :
    unblindWord F d (.ofUnit r) resp.evalElem =
      F.encode d (((k : ZMod (F.order d)) * t) • F.generator d) := by
  obtain ⟨sess', r', t', hp', hr', ht0', hbEq⟩ := hinv.honest_resp ⟨h0, h1⟩ resp hresp
  have hse : sess' = sess := Option.some.inj (hp'.symm.trans hp)
  subst hse
  have hr_eq : r' = r := by
    have := congrArg (decodeUnit F d) (hr'.symm.trans hr)
    simpa only [decodeUnit_ofUnit] using this
  have hte : t' = t := Option.some.inj (ht0'.symm.trans ht)
  rw [hr_eq, hte] at hbEq
  rw [hbEq, unblindWord_ofUnit_encode, Units.smul_def, smul_smul]
  congr 2
  rw [Units.val_mul, mul_left_comm _ (k : ZMod (F.order d))]
  congr 1
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem stepVROFn_hashChal_h1 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (tr : DLEQTranscript) (ro : VOPRFROQuery F → Option VOPRFROValue)
    {vc : VOPRFROValue} {ro₁ : VOPRFROQuery F → Option VOPRFROValue}
    (hm : (vc, ro₁) ∈ (stepVROFn F outBits κ (.hashChal d tr) ro).support) :
    vRealH1Of F d ro₁ = vRealH1Of F d ro := by
  classical
  cases hro : ro (.hashChal d tr) with
  | some v₀ =>
    rw [stepVROFn, RandomOracle.answer_of_some _ _ _ v₀ hro] at hm
    supp_cases hm; rfl
  | none =>
    rw [stepVROFn, RandomOracle.answer_of_none _ _ _ hro] at hm
    supp_cases hm [voprfROSample] with ⟨_, ⟨_, rfl⟩, _, hro₁⟩
    rw [← hro₁, vRealH1Of_update_hashChal]

private theorem vRealU_step_net_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (a : List Bool) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (hmsgEq : ∀ h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support,
      Option.map (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
        (vRealToUnified F C d k g h1').pending = Option.map (·.blindedMsg) g.st.1.clientPending) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsed F outBits κ C d k
        (.inr (.inr (.inl (.deliverToServer a)))) e) =
      (vRealGhostHandler F outBits κ C d (.inr (.inr (.inl (.deliverToServer a)))) g).bind
        fun y => (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  cases hpk : g.st.1.pubKey with
  | none =>
    simp [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
      vRealGhostNext, vRealUKernel, vRealToUnified, hpk, ProbOracleComp.runWith_pure,
      PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
  | some pk =>
    by_cases hallow : allowVDeliverToServer F C d g.st.1.used g.st.1.allowed g.st.1.serverResp
        (g.st.1.clientPending.map (·.blindedMsg)) a = true
    · have h0 : (0 : Fin 2) ∉ C := (allowVDeliverToServer_honest hallow).1
      have hkey : g.st.1.key = (k : ZMod (F.order d)).val := hinv.key_eq h0
      have hfn := voprfRealFnHandler_net_deliverServer F outBits κ C a hpk
        (hinv.desc_eq ▸ hallow) g.st.2
      rw [hinv.desc_eq, hkey] at hfn
      simp only [vRealGhostHandler, hfn, vRealGhostNext, PMF.map_bind, PMF.map_comp,
        PMF.bind_bind, Function.comp_def]
      let upd : ZMod (F.order d) → ZMod (F.order d) → VOPRFUnifiedState F d →
          RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F) × VOPRFUnifiedState F d :=
        fun r cz e' =>
          (.inr (.inl .ack),
            { e' with
              serverUsed := e'.serverUsed + 1
              resp := some
                { evalElem := F.smul (d, (k : ZMod (F.order d)).val, a),
                  proof := { chal := cz.val
                             resp := dleqRespond F d r cz (k : ZMod (F.order d)) } } })
      trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        ((vRealUKernel F C d k g).bind fun e =>
          (stepVHChalFn F d (dleqCommitTranscript F d pk a
              (F.smul (d, (k : ZMod (F.order d)).val, a)) r) e.hChal).map
            fun (cz, hc') => (cz, { e with hChal := hc' })).map fun (cz, e') => upd r cz e'
      · rw [vRealUKernel, PMF.bind_map]
        have hstep : ∀ h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support,
            voprfUnifiedNoUsed F outBits κ C d k (.inr (.inr (.inl (.deliverToServer a))))
              (vRealToUnified F C d k g h1') =
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
              (stepVHChalFn F d (dleqCommitTranscript F d pk a
                  (F.smul (d, (k : ZMod (F.order d)).val, a)) r)
                (vRealHChalOf F d g.st.2)).map fun (cz, hc') =>
                  upd r cz { vRealToUnified F C d k g h1' with hChal := hc' } := fun h1' hm1 => by
          have hm := hmsgEq h1' hm1
          simp only [voprfUnifiedNoUsed, vRealToUnified, hpk] at hm ⊢
          simp only [hm, hallow, ↓reduceIte, upd]
        dsimp only [Function.comp_def]
        rw [Probability.PMF.bind_congr_on_support _ _ _ hstep]
        simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, vRealToUnified]
        pmf_swap
      · refine congrArg (PMF.bind _) (funext fun r => ?_)
        rw [vRealU_step_internal_hashChal F outBits κ C d k _ g hinv, PMF.map_bind]
        peel_binds p
        obtain ⟨cz, hveq, -⟩ := stepVROFn_hashChal_mem F outBits κ d g.st.2 hinv.hChal_inv _ p_mem
        simp only [hveq, extractVChal, ZMod.natCast_zmod_val, PMF.map_comp, Function.comp_def,
          vRealUKernel, vRealToUnified, upd]
    · simp only [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
        vRealGhostNext, vRealUKernel, hpk, hinv.desc_eq, hallow, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
        Function.comp_def]
      peel_binds h1'
      have hm := hmsgEq h1' h1'_mem
      simp only [vRealToUnified, hpk] at hm ⊢
      simp [hm, hallow]

private theorem vRealU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (resp : VOPRFServerResp) (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsed F outBits κ C d k
        (.inr (.inr (.inl (.deliverToClient resp)))) e) =
      (vRealGhostHandler F outBits κ C d (.inr (.inr (.inl (.deliverToClient resp)))) g).bind
        fun y => (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  cases hpk : g.st.1.pubKey with
  | none =>
    simp [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
      vRealGhostNext, vRealUKernel, vRealToUnified, hpk, ProbOracleComp.runWith_pure,
      PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
  | some pk =>
    cases hp : g.st.1.clientPending with
    | none =>
      simp [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
        vRealGhostNext, vRealUKernel, vRealToUnified, hpk, hp, ProbOracleComp.runWith_pure,
        PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    | some sess =>
      obtain ⟨r, hr, t, ht0, hmsg⟩ := hinv.pending_inv sess hp
      by_cases hallow : allowVDeliverToClient F C d g.st.1.serverResp resp = true
      · obtain ⟨h1, hresp_of, hfb⟩ := allowVDeliverToClient_parts hallow
        have hfn := voprfRealFnHandler_net_deliverClient F outBits κ C resp hpk hp
          (hinv.desc_eq ▸ hallow) g.st.2
        rw [hinv.desc_eq] at hfn
        simp only [vRealGhostHandler, hfn, vRealGhostNext, PMF.map_bind, PMF.bind_bind]
        let tr := dleqVerifyTranscript F d pk sess.blindedMsg resp.evalElem resp.proof
        let tag : Option (List Bool) :=
          if (0 : Fin 2) ∈ C then some (unblindWord F d (.ofUnit (r * t)) resp.evalElem) else none
        trans ((vRealUKernel F C d k g).bind fun e =>
            (stepVHChalFn F d tr e.hChal).map fun (cz, hc') => (cz, { e with hChal := hc' })).bind
            fun (cz, e₁) =>
              if (cz.val == resp.proof.chal) = true then
                (stepTableFn outBits κ (tag, sess.input) e₁.table).map fun (y, tab') =>
                  ((.inr (.inl .ack) :
                      RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)),
                    { e₁ with
                      pending := none
                      resp := if (0 : Fin 2) ∈ C then e₁.resp else none
                      ready := some y
                      table := tab' })
              else PMF.pure (.inr (.inl .ack), e₁)
        · rw [vRealUKernel, PMF.bind_map, PMF.bind_bind]
          peel_binds h1'
          have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 sess.input t ht0
          simp only [Function.comp_def, voprfUnifiedNoUsed, vRealToUnified, hpk, hp,
            Option.map_some, hr, decodeUnit_ofUnit, ht', Option.getD_some, hmsg, hallow,
            ↓reduceIte, tr, tag, PMF.bind_map]
        · rw [vRealU_step_internal_hashChal F outBits κ C d k tr g hinv, PMF.bind_bind]
          peel_binds p
          rcases p with ⟨vc, ro₁⟩
          obtain ⟨cz, hveq, -⟩ :=
            stepVROFn_hashChal_mem F outBits κ d g.st.2 hinv.hChal_inv tr p_mem
          have hbe : (some vc == some (.chal resp.proof.chal)) = (cz.val == resp.proof.chal) := by
            simp [hveq]
          rw [hbe]
          simp only [hveq, extractVChal, ZMod.natCast_zmod_val, PMF.bind_map, Function.comp_def]
          by_cases hch : (cz.val == resp.proof.chal) = true
          · simp only [hch, ↓reduceIte, PMF.bind_map, Function.comp_def]
            have hinv₁ := vRealU_keep_ro_hashChal F outBits κ C d d k tr g hinv p_mem
            have ht₁ : vRealH1Of F d ro₁ sess.input = some t :=
              congrFun (stepVROFn_hashChal_h1 F outBits κ d tr g.st.2 p_mem) sess.input ▸ ht0
            have htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧
                  unblindWord F d (.ofUnit r) resp.evalElem =
                    F.encode d (((k : ZMod (F.order d)) * t) • F.generator d)) ∨
                ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧
                  F.isElem (d, unblindWord F d (.ofUnit r) resp.evalElem) = true ∧
                  tag = some (unblindWord F d (.ofUnit t)
                    (unblindWord F d (.ofUnit r) resp.evalElem))) := by
              by_cases h0 : (0 : Fin 2) ∈ C
              · exact Or.inr ⟨h0, h1, isElem_unblindWord F d (.ofUnit r) hfb, by
                  simp [tag, h0, unblindWord_unblindWord F d r t hfb]⟩
              · exact Or.inl ⟨h0, by simp [tag, h0],
                  vDeliverClient_honest_unblind F C d k g hinv hp hr ht0 h0 h1 (hresp_of h0)⟩
            have hint := vRealU_step_internal_hashOut F outBits κ C d k
              { g with st := (g.st.1, ro₁) } hinv₁ sess.input
              (unblindWord F d (.ofUnit r) resp.evalElem) t ht₁ tag htag
            have hwrap := congrArg (PMF.map fun (y, e') =>
              ((.inr (.inl .ack) :
                  RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)),
                { e' with
                  pending := none, resp := if (0 : Fin 2) ∈ C then e'.resp else none,
                  ready := some y })) hint
            simpa only [hr, PMF.map_bind, PMF.map_comp, Function.comp_def, vRealUKernel,
              vRealToUnified, Option.map_none] using hwrap
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
              ← PMF.bind_pure_comp, Function.comp_def]
      · simp only [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, voprfHybridHandle,
          vRealGhostNext, vRealUKernel, vRealToUnified, hpk, hp, Option.map_some, hinv.desc_eq,
          hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
          PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
        exact PMF.bind_pure_comp _ _

private theorem vRealU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (netQ : VOPRFNetQ)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind
        (fun e => voprfUnifiedNoUsed F outBits κ C d k (.inr (.inr (.inl netQ))) e) =
      (vRealGhostHandler F outBits κ C d (.inr (.inr (.inl netQ))) g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  classical
  have hmsgEq : ∀ h1' ∈ (preH1 F d g.h2Xs (vRealH1Of F d g.st.2)).support,
      Option.map (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
        (vRealToUnified F C d k g h1').pending =
      Option.map (·.blindedMsg) g.st.1.clientPending := by
    intro h1' hm
    cases hp : g.st.1.clientPending with
    | none => simp [vRealToUnified, hp]
    | some sess =>
      obtain ⟨r, hr, t, ht0, hmsg⟩ := hinv.pending_inv sess hp
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ hm).1 sess.input t ht0
      simp [vRealToUnified, hp, hr, decodeUnit_ofUnit, ht', hmsg]
  cases netQ with
  | deliverToServer a => exact vRealU_step_net_deliverServer F outBits κ C d k a g hinv hmsgEq
  | deliverToClient resp => exact vRealU_step_net_deliverClient F outBits κ C d k resp g hinv
  | readParams | readResponse =>
    simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, voprfHybridHandle, hinv.desc_eq, vRealGhostNext,
      ProbOracleComp.runWith_pure, vRealUKernel, vRealToUnified, PMF.bind_map, PMF.pure_bind,
      PMF.map_comp, PMF.pure_map, Prod.map, id_eq, Function.comp_def]
    exact PMF.bind_pure_comp _ _
  | readBlinded =>
    simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, voprfHybridHandle, vRealGhostNext, ProbOracleComp.runWith_pure,
      vRealUKernel, PMF.bind_map, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    peel_binds h1'
    rw [hmsgEq h1' h1'_mem]
    simp only [vRealToUnified, PMF.pure_map, Prod.map, id_eq]
  | publishPK =>
    have hpkEq : F.encode g.st.1.desc
          ((g.st.1.key : ZMod (F.order g.st.1.desc)) • F.generator g.st.1.desc) =
        F.encode d ((g.st.1.key : ZMod (F.order d)) • F.generator d) :=
      congrArg (fun d' => F.encode d' ((g.st.1.key : ZMod (F.order d')) • F.generator d'))
        hinv.desc_eq
    simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, voprfHybridHandle, hpkEq, vRealGhostNext, vRealUKernel,
      vRealToUnified, PMF.bind_map, Function.comp_def]
    by_cases hcond : (0 : Fin 2) ∉ C ∧ g.st.1.pubKey.isNone = true
    · obtain ⟨h0, hnone⟩ := hcond
      simp only [h0, hnone, not_false_eq_true, and_self, ↓reduceIte, hinv.key_eq h0,
        ZMod.natCast_zmod_val, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
        PMF.map_comp, Prod.map, id_eq, Function.comp_def]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext x
      simp [vRealToUnified, h0]
    · simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
        PMF.map_comp, Prod.map, id_eq, Function.comp_def]
      exact PMF.bind_pure_comp _ _
  | registerPK pk =>
    have hzero : F.encode g.st.1.desc 0 = F.encode d 0 :=
      congrArg (fun d' => F.encode d' 0) hinv.desc_eq
    simp only [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, voprfHybridHandle, hinv.desc_eq, hzero, vRealGhostNext, vRealUKernel,
      vRealToUnified, PMF.bind_map, Function.comp_def]
    by_cases hcond : (0 : Fin 2) ∈ C ∧ g.st.1.pubKey.isNone = true ∧
        F.isElem (d, pk) = true ∧ pk ≠ F.encode d 0
    · obtain ⟨h0, hnone, helem, hne⟩ := hcond
      simp only [h0, hnone, helem, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, PMF.map_comp, Prod.map, id_eq,
        Function.comp_def]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext x
      simp [vRealToUnified, h0]
    · simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
        PMF.map_comp, Prod.map, id_eq, Function.comp_def]
      exact PMF.bind_pure_comp _ _

private theorem vRealU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (g : VRealGhost F) (hinv : VRealUInv F C d k g) :
    (vRealUKernel F C d k g).bind (fun e => voprfUnifiedNoUsed F outBits κ C d k q e) =
      (vRealGhostHandler F outBits κ C d q g).bind fun y =>
        (vRealUKernel F C d k y.2).map fun e' => (y.1, e') := by
  have hroStep : ∀ (roQ : VOPRFROQuery F)
      (wrap : VOPRFROValue → RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)),
      (vRealUKernel F C d k g).bind (fun e =>
        (voprfUnifiedNoUsedRO F outBits κ C d k roQ e).map fun p => (wrap p.1, p.2)) =
      (stepVROFn F outBits κ roQ g.st.2).bind fun (v, ro') =>
        (vRealUKernel F C d k (vRealGhostUpdate F C d roQ v (g.st.1, ro') g)).map
          fun e' => (wrap v, e') := fun roQ wrap => by
    have hro : (vRealUKernel F C d k g).bind
          (fun e => voprfUnifiedNoUsedRO F outBits κ C d k roQ e) =
        (stepVROFn F outBits κ roQ g.st.2).bind fun (v, ro') =>
          (vRealUKernel F C d k (vRealGhostUpdate F C d roQ v (g.st.1, ro') g)).map
            fun e' => (v, e') := by
      cases roQ with
      | hashGroup d' x => exact vRealU_step_ro_hashGroup F outBits κ C d d' k x g hinv
      | hashChal d' tr => exact vRealU_step_ro_hashChal F outBits κ C d d' k tr g hinv
      | hashOut x u => exact vRealU_step_ro_hashOut F outBits κ C d k x u g hinv
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun p => (wrap p.1, p.2)) hro
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact vRealU_step_inl F outBits κ C d k i x g hinv
  · simp [voprfUnifiedNoUsed, voprfUnifiedUnflagged, voprfUnifiedStep, vRealGhostHandler,
      voprfRealFnHandler, vRealGhostNext, ← PMF.bind_pure_comp, Function.comp_def]
  · exact vRealU_step_net F outBits κ C d k netQ g hinv
  · by_cases hi : i ∈ C
    · simpa only [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, hi, ↓reduceIte,
        vRealGhostNext, PMF.bind_map, PMF.map_comp, Function.comp_def] using
        hroStep roQ fun v => .inr (.inr (.inl (some v)))
    · simp [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, vRealGhostNext, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · simpa only [voprfUnifiedNoUsed, vRealGhostHandler, voprfRealFnHandler, vRealGhostNext,
      PMF.bind_map, PMF.map_comp, Function.comp_def] using hroStep roQ fun v => .inr (.inr (.inr v))

/-! ### Invariant preservation (`vRealU_keep_*`) -/

private theorem vRealU_keep_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (i : Fin 2) (x : VOPRFInput)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {r : Option (VOPRFOutput F.Desc (List Bool))}
    {st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)}
    (hm : (r, st') ∈ (voprfRealFnHandler F outBits κ C (.inl (i, x)) g.st).support) :
    VRealUInv F C d k { g with st := st' } := by
  by_cases hi : i ∈ C
  · simp only [voprfRealFnHandler, hi, ↓reduceIte] at hm; supp_cases hm; exact hinv
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | allow | eval _ | poll =>
        simp only [voprfRealFnHandler, voprfHybridHandle, hi, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact { hinv with serverCorrupt_resp := fun h => absurd h hi }
      | serverEval inp =>
        rw [voprfRealFnHandler_inl_serverEval F outBits κ hi inp g.st.1 g.st.2, hinv.desc_eq,
          hinv.key_eq hi] at hm
        supp_cases hm with ⟨⟨v₁, ro₁⟩, hro₁, ⟨v₂, ro₂⟩, hro₂, _, hst⟩
        rw [← hst]
        have hinv₁ := vRealU_keep_ro_hashGroup F outBits κ C d d k inp g hinv hro₁
        obtain ⟨t, rfl, ht0⟩ := stepVROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp hro₁
        exact vRealU_keep_ro_hashOut F outBits κ C d k inp _ false _ hinv₁ hro₂ fun _ =>
          Or.inl ⟨hi, t, ht0, by
            dsimp only [extractVGroupElem]
            rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]⟩
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        simp only [voprfRealFnHandler, voprfHybridHandle, hi, h0, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm; exact hinv
      | eval inp =>
        cases hp : g.st.1.clientPending with
        | some _ =>
          simp only [voprfRealFnHandler, voprfHybridHandle, hi, h0, hp, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.pure_map] at hm
          supp_cases hm; exact hinv
        | none =>
          have hfn := voprfRealFnHandler_inl_eval_none F outBits κ hi inp hp g.st.2
          rw [hinv.desc_eq] at hfn; rw [hfn] at hm
          supp_cases hm with ⟨⟨v₁, ro₁⟩, hro₁, r₀, -, -, rfl⟩
          have hinv₁ := vRealU_keep_ro_hashGroup F outBits κ C d d k inp g hinv hro₁
          obtain ⟨t, rfl, ht0⟩ := stepVROFn_hashGroup_mem F outBits κ d g.st.2 hinv.h1_inv inp hro₁
          refine { hinv₁ with
            desc_eq := rfl
            clientCorrupt_pending := fun h => absurd h hi
            pending_inv := fun sess hps => by
              cases hps
              exact ⟨r₀, rfl, t, ht0, by
                dsimp only [extractVGroupElem]
                simp only [blindWord_ofUnit_encode, Units.smul_def, smul_smul, Units.val_mul]⟩
            honest_resp := fun h01 resp hr => by
              obtain ⟨_, _, _, hp', -⟩ := hinv₁.honest_resp h01 resp hr; simp [hp] at hp' }

private theorem vRealU_keep_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (resp : VOPRFServerResp) (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {r : RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)}
    {st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)}
    (hm : (r, st') ∈
      (voprfRealFnHandler F outBits κ C (.inr (.inr (.inl (.deliverToClient resp))))
        g.st).support) :
    VRealUInv F C d k { g with st := st' } := by
  classical
  cases hpk : g.st.1.pubKey with
  | none =>
    simp only [voprfRealFnHandler, voprfHybridHandle, hpk, ProbOracleComp.runWith_pure,
      PMF.pure_map] at hm
    supp_cases hm; exact hinv
  | some pk =>
    cases hp : g.st.1.clientPending with
    | none =>
      simp only [voprfRealFnHandler, voprfHybridHandle, hpk, hp, ProbOracleComp.runWith_pure,
        PMF.pure_map] at hm
      supp_cases hm; exact hinv
    | some sess =>
      by_cases hallow : allowVDeliverToClient F C d g.st.1.serverResp resp = true
      · obtain ⟨h1, hresp_of, hfb⟩ := allowVDeliverToClient_parts hallow
        rw [voprfRealFnHandler_net_deliverClient F outBits κ C resp hpk hp
            (hinv.desc_eq ▸ hallow) g.st.2, hinv.desc_eq] at hm
        obtain ⟨r₀, hr₀, t, ht0, -⟩ := hinv.pending_inv sess hp
        supp_cases hm with ⟨⟨vc, ro₁⟩, hch, hm'⟩
        have hinv₁ := vRealU_keep_ro_hashChal F outBits κ C d d k _ g hinv hch
        rcases hm' with ⟨_, ⟨vy, ro₂⟩, hro, _, rfl⟩ | ⟨_, _, rfl⟩
        · have ht₁ : vRealH1Of F d ro₁ sess.input = some t :=
            congrFun (stepVROFn_hashChal_h1 F outBits κ d _ g.st.2 hch) sess.input ▸ ht0
          have hinv₂ := vRealU_keep_ro_hashOut F outBits κ C d k sess.input
            (unblindWord F d sess.blind resp.evalElem) false _ hinv₁ hro fun _ => by
              by_cases h0 : (0 : Fin 2) ∈ C
              · exact Or.inr ⟨h0, h1, isElem_unblindWord F d sess.blind hfb, by simp [ht₁]⟩
              · exact Or.inl ⟨h0, t, ht₁,
                  hr₀ ▸ vDeliverClient_honest_unblind F C d k g hinv hp hr₀ ht0 h0 h1
                    (hresp_of h0)⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hinv₂
          exact { hinv₂ with
            desc_eq := rfl
            serverCorrupt_resp := fun h0 => by
              simp only [h0, ↓reduceIte]; exact hinv₂.serverCorrupt_resp h0
            clientCorrupt_pending := fun h => absurd h h1
            pending_inv := fun _ h => (nomatch h)
            honest_resp := fun h01 _ h => by simp [h01.1] at h }
        · exact hinv₁
      · simp only [voprfRealFnHandler, voprfHybridHandle, hpk, hp, hinv.desc_eq, hallow,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm; exact hinv

private theorem vRealU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (netQ : VOPRFNetQ)
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    {r : RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)}
    {st' : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)}
    (hm : (r, st') ∈ (voprfRealFnHandler F outBits κ C (.inr (.inr (.inl netQ))) g.st).support) :
    VRealUInv F C d k { g with st := st' } := by
  cases netQ with
  | deliverToClient resp => exact vRealU_keep_net_deliverClient F outBits κ C d k resp g hinv hm
  | readParams | readBlinded | readResponse =>
    simp only [voprfRealFnHandler, voprfHybridHandle, ProbOracleComp.runWith_pure,
      PMF.pure_map] at hm
    supp_cases hm
    exact hinv
  | publishPK =>
    have hpkEq : F.encode g.st.1.desc
          ((g.st.1.key : ZMod (F.order g.st.1.desc)) • F.generator g.st.1.desc) =
        F.encode d ((g.st.1.key : ZMod (F.order d)) • F.generator d) :=
      congrArg (fun d' => F.encode d' ((g.st.1.key : ZMod (F.order d')) • F.generator d'))
        hinv.desc_eq
    by_cases hcond : (0 : Fin 2) ∉ C ∧ g.st.1.pubKey.isNone = true
    · obtain ⟨h0, hnone⟩ := hcond
      simp only [voprfRealFnHandler, voprfHybridHandle, hpkEq, h0, hnone, not_false_eq_true,
        and_self, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm
      exact { hinv with
        pubKey_honest := fun h0' pk' h => by
          cases h
          rw [hinv.key_eq h0', ZMod.natCast_zmod_val]
        pubKey_corrupt := fun h0' => absurd h0' h0 }
    · simp only [voprfRealFnHandler, voprfHybridHandle] at hm
      rw [ite_eq_right hcond] at hm
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm
      exact hinv
  | registerPK pk =>
    have hzero : F.encode g.st.1.desc 0 = F.encode d 0 :=
      congrArg (fun d' => F.encode d' 0) hinv.desc_eq
    by_cases hcond : (0 : Fin 2) ∈ C ∧ g.st.1.pubKey.isNone ∧ F.isElem (d, pk) = true ∧
        pk ≠ F.encode d 0
    · obtain ⟨h0, hnone, helem, hne⟩ := hcond
      simp only [voprfRealFnHandler, voprfHybridHandle, hinv.desc_eq, hzero, h0, hnone, helem, hne,
        ne_eq, not_false_eq_true, and_self, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map] at hm
      supp_cases hm
      exact { hinv with
        desc_eq := rfl
        pubKey_honest := fun h => absurd h0 h
        pubKey_corrupt := fun _ pk' h => by
          cases h
          exact helem }
    · simp only [voprfRealFnHandler, voprfHybridHandle, hinv.desc_eq, hzero] at hm
      rw [ite_eq_right hcond] at hm
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map] at hm
      supp_cases hm
      exact hinv
  | deliverToServer a =>
    cases hpk : g.st.1.pubKey with
    | none =>
      simp only [voprfRealFnHandler, voprfHybridHandle, hpk, ProbOracleComp.runWith_pure,
        PMF.pure_map] at hm
      supp_cases hm
      exact hinv
    | some pk =>
      by_cases hallow : allowVDeliverToServer F C d g.st.1.used g.st.1.allowed g.st.1.serverResp
          (g.st.1.clientPending.map (·.blindedMsg)) a = true
      · have hallow' := hallow
        simp only [allowVDeliverToServer, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hallow'
        rcases hallow' with ⟨h0, -, hauth, -⟩
        rw [voprfRealFnHandler_net_deliverServer F outBits κ C a hpk
            (hinv.desc_eq ▸ hallow) g.st.2, hinv.desc_eq] at hm
        supp_cases hm with ⟨r₀, ⟨v, ro'⟩, hch, _, rfl⟩
        have hinv₁ := vRealU_keep_ro_hashChal F outBits κ C d d k _ g hinv hch
        refine { hinv₁ with
          desc_eq := rfl
          serverCorrupt_resp := fun h => absurd h h0
          honest_resp := fun h01 resp hr => by
            cases hr
            simp only [h01.2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hauth
            cases hp : g.st.1.clientPending with
            | none => simp [hp] at hauth
            | some sess =>
              rw [hp, Option.map_some, Option.some.injEq] at hauth
              obtain ⟨r, hr', t, ht0, hmsg⟩ := hinv₁.pending_inv sess hp
              exact ⟨sess, r, t, rfl, hr', ht0, by
                rw [← hauth.2, hmsg, hinv.key_eq h0, F.smul_encode, ZMod.natCast_zmod_val,
                  Units.smul_def, smul_smul, Units.val_mul]⟩ }
      · simp only [voprfRealFnHandler, voprfHybridHandle, hpk, hinv.desc_eq, hallow,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact hinv

private theorem vRealU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (g : VRealGhost F) (hinv : VRealUInv F C d k g)
    (y : VOPRFExecSpec F q × VRealGhost F)
    (hy : y ∈ (vRealGhostHandler F outBits κ C d q g).support) :
    VRealUInv F C d k y.2 := by
  supp_cases hy [vRealGhostHandler] with ⟨⟨r, st'⟩, hm, rfl⟩
  have hroKeep : ∀ (roQ : VOPRFROQuery F) {v : VOPRFROValue}
      {ro' : VOPRFROQuery F → Option VOPRFROValue},
      (v, ro') ∈ (stepVROFn F outBits κ roQ g.st.2).support →
      VRealUInv F C d k (vRealGhostUpdate F C d roQ v (g.st.1, ro') g) := fun roQ {v ro'} hro => by
    cases roQ with
    | hashGroup d' x => exact vRealU_keep_ro_hashGroup F outBits κ C d d' k x g hinv hro
    | hashChal d' tr => exact vRealU_keep_ro_hashChal F outBits κ C d d' k tr g hinv hro
    | hashOut x u =>
      simpa only [↓reduceIte] using
        vRealU_keep_ro_hashOut F outBits κ C d k x u true g hinv hro fun h => by cases h
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact vRealU_keep_inl F outBits κ C d k i x g hinv hm
  · supp_cases hm [voprfRealFnHandler]; exact hinv
  · exact vRealU_keep_net F outBits κ C d k netQ g hinv hm
  · by_cases hi : i ∈ C
    · simp only [voprfRealFnHandler, hi, ↓reduceIte] at hm
      supp_cases hm with ⟨⟨v, ro'⟩, hro, hr, hst⟩
      rw [← hr, ← hst]
      simp only [vRealGhostNext, hi, ↓reduceIte]
      exact hroKeep roQ hro
    · simp only [voprfRealFnHandler, hi, ↓reduceIte] at hm; supp_cases hm; exact hinv
  · simp only [voprfRealFnHandler] at hm
    supp_cases hm with ⟨⟨v, ro'⟩, hro, hr, hst⟩
    rw [← hr, ← hst]
    simp only [vRealGhostNext]
    exact hroKeep roQ hro

/-! ### Real-side unified coupling, both-corrupt equality, and universal until-bad bound -/

private theorem vRealU_init_kernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : (ZMod (F.order d))ˣ) :
    vRealUKernel F C d k { st := (voprfInitProtoState F C d k, fun _ => none) } =
      PMF.pure (voprfInitUnifiedState F d) := by
  have hro0 : vRealH1Of F d (fun _ => none) = fun _ => none := rfl
  simp only [vRealUKernel, preH1, RandomOracle.answerList, hro0, PMF.pure_map]
  congr 1
  by_cases h0 : (0 : Fin 2) ∈ C <;>
    · simp only [vRealToUnified, voprfInitProtoState, voprfInitUnifiedState, h0, ↓reduceIte]
      refine VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      · funext q; cases q <;> simp
      · funext ⟨tag, _⟩; cases tag <;> simp

/-- **Universal flagged real execution:** for every `C`, `d`, and `k`, `voprfRealFnHandler` has
the exact same output law as `withBadFlag (voprfUnifiedStep F outBits κ C d k true)`. -/
theorem eval_voprfRealFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) {α : Type}
    (P : ProbOracleComp (VOPRFExecSpec F) α) :
    (ProbOracleComp.runWith (voprfRealFnHandler F outBits κ C) P
        (voprfInitProtoState F C d k, fun _ => none)).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k true))
        P (voprfInitUnifiedState F d, false)).map Prod.fst := by
  let p₀ := voprfInitProtoState F C d k
  let g₀ : VRealGhost F := { st := (p₀, fun _ => none) }
  let u₀ := voprfInitUnifiedState F d
  have hmain := ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel
    (voprfRealFnHandler F outBits κ C) (vRealGhostHandler F outBits κ C d)
    (voprfUnifiedNoUsed F outBits κ C d k) (fun g : VRealGhost F => g.st)
    (vRealUKernel F C d k) (VRealUInv F C d k) (p₀, fun _ => none) g₀ u₀ rfl
    { desc_eq := by by_cases h0 : (0 : Fin 2) ∈ C <;> simp [g₀, p₀, voprfInitProtoState, h0]
      key_eq := fun h0 => by simp [g₀, p₀, voprfInitProtoState, h0]
      pubKey_honest := fun h0 _ h => by simp [g₀, p₀, voprfInitProtoState, h0] at h
      pubKey_corrupt := fun h0 _ h => by simp [g₀, p₀, voprfInitProtoState, h0] at h
      serverCorrupt_resp := fun h0 => by simp [g₀, p₀, voprfInitProtoState, h0]
      clientCorrupt_pending := fun _ => by
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp [g₀, p₀, voprfInitProtoState, h0]
      h1_inv := fun _ _ h => (nomatch h)
      hChal_inv := fun _ _ h => (nomatch h)
      directH2_inv := fun _ _ _ h => (nomatch h)
      h2_inv := fun _ _ _ h => (nomatch h)
      pending_inv := fun _ h => by
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp [g₀, p₀, voprfInitProtoState, h0] at h
      honest_resp := fun h01 _ h => by simp [g₀, p₀, voprfInitProtoState, h01.1] at h }
    (fun q g => by
      simp only [vRealGhostHandler, PMF.map_comp]
      have hid : (fun p : VOPRFExecSpec F q × (VOPRFProtoState F ×
          (VOPRFROQuery F → Option VOPRFROValue)) =>
          (p.1, (vRealGhostNext F C d q p.1 p.2 g).st)) = id := by
        funext ⟨r, st'⟩; exact Prod.ext rfl (vRealGhostNext_st F C d q r st' g)
      exact (congrArg (PMF.map · _) hid).trans (PMF.map_id _))
    (fun q g hg r g' hy => vRealU_keep F outBits κ C d k q g hg (r, g') hy)
    (fun q g hg => vRealU_step F outBits κ C d k q g hg)
    (vRealU_init_kernel F C d k)
    P
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (voprfUnifiedStep F outBits κ C d k true) (voprfUnifiedUnflagged F outBits κ C d k true)
    (fun _ _ => rfl) P u₀ false)
  rw [PMF.map_comp] at hflag
  rw [hmain, ← voprfUnifiedUnflagged_true_drop_used, ← hflag]; rfl

/-- **Exact simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`):** real and ideal UC
executions of `voprfReal` and `(fvoprf, voprfSim)` have the exact same output distribution with
zero error and no hardness assumptions. -/
theorem eval_exec_voprf_of_bothCorrupt (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (voprfReal F gen outBits) A C Z κ z).eval =
      (exec (fvoprf gen outBits).toProtocol
        (compSim (voprfSim F outBits) A) C Z κ z).eval := by
  rw [eval_exec_voprfReal_eq_realFn, eval_exec_voprfIdeal_eq_idealFn]
  congr 1; funext d; congr 1; funext k
  rw [eval_voprfRealFn_eq_unified, eval_voprfIdealFn_eq_unified]
  have hst : voprfUnifiedStep F outBits κ C d k true =
      voprfUnifiedStep F outBits κ C d k false := by
    funext q s; exact voprfUnifiedStep_eq_of_bothCorrupt F outBits κ h0 h1 d k q s
  rw [hst]

/-- **Universal bad-event advantage bound:** for every static corruption set `C`, the
distinguishing advantage between `voprfReal` and `(fvoprf, voprfSim)` is bounded by the probability
that `FlagBad` fires in `withBadFlag (voprfUnifiedStep F outBits κ C d k false)`. -/
theorem advantage_voprf_le_bad (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol A
      (compSim (voprfSim F outBits) A) C Z κ z ≤
      Game.succProbability ((gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
          (ProbOracleComp.runWith
              (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
              (absorbAdversary C A Z κ z) (voprfInitUnifiedState F d, false)).map
            fun (_, (_, bad)) => bad) := by
  rw [advantage, eval_exec_voprfReal_eq_realFn, eval_exec_voprfIdeal_eq_idealFn]
  set P := absorbAdversary C A Z κ z
  have hbad : ∀ {α σ : Type} (μ : PMF (α × (σ × Bool))),
      μ.toOuterMeasure {x | OracleComp.FlagBad x.2} =
        (μ.map fun (_, (_, bad)) => bad) true := fun μ => by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun _ => by simp [OracleComp.FlagBad])
  refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun d => ?_
  refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun k => ?_
  rw [eval_voprfRealFn_eq_unified, eval_voprfIdealFn_eq_unified]
  have hiub := voprfUnified_identicalUntilBad F outBits κ C d k
  have h1 := hiub.bind_apply_le P (voprfInitUnifiedState F d, false) (PMF.pure ∘ Prod.fst) true
  have h2 := hiub.symm.bind_apply_le P (voprfInitUnifiedState F d, false)
    (PMF.pure ∘ Prod.fst) true
  rw [hiub.bad_eq P (voprfInitUnifiedState F d, false)] at h1
  simpa only [PMF.bind_pure_comp, hbad] using And.intro h1 h2

end Cslib.Crypto.Protocols.UC.VOPRF

end
