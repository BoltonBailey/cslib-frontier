/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Defs
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT and Reply-Bounded Certificates for the UC PKE Simulator

This module certifies uniform strict polynomial time for `pkeSim E`—the canonical black-box
simulator for `fpke`, the `cslib-frontier` single-session, pull-port variant of plain
$\mathcal{F}_{\mathrm{pke}}$ (see `CslibFrontier.Crypto.Protocols.UC.Functionality.PKE` for the
observable differences from Canetti–Herzog, Appendix B.2, Figure 14: first-write-wins ciphertext
collisions, recording only honest-owner encryptions matching the current registered key, and
per-request backdoor delivery where `pkeSim E` answers unrecorded decryption misses with its saved
secret key)—together with global reply-boundedness for `pkeSim E` only and a strict-PPT lift to
`compSim (pkeSim E) A` for every strict-PPT adversary `A`.

Each activation of `pkeSim E` leaves its typed state `Option (List Bool × List Bool)` unchanged or
replaces it with a newly sampled key pair from `E.keyGen κ`. Hence arbitrary (possibly unreachable)
states preserve `max(old_len, keyGen_cap(κ))`, while all *reachable* states starting from initial
`none` satisfy a `κ`-only polynomial length cap independent of the activation count. Combining
`pkeSimCertificate` with `pkeSim_isReplyBounded` via
`PPTCertificate.isPPT_comp_of_replyBounded_boundedState` yields `(compSim (pkeSim E) A).IsPPT`
with no extra state-growth assumption on `A`. Note that `pkeSim_isReplyBounded` holds for any
`WordPKEScheme` (without `E.IsPPT`) and bounds exported replies of `pkeSim E` only—it does not
bound arbitrary traffic on `fpke`, and `compSim_pkeSim_isPPT` proves strict PPT (not a global reply
bound) for `compSim (pkeSim E) A`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pkeSimCertificate`: explicit `PPTCertificate` for `pkeSim E` from
  `WordInterface.net pkeIdealNetPort` to `WordInterface.net pkeRealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.pkeSim_isReplyBounded`: `pkeSim E` is globally reply-bounded across
  `pkeIdealNetPort` and `pkeRealNetPort` (for `pkeSim E` only, without `E.IsPPT`).
* `Cslib.Crypto.Protocols.UC.pkeSim_isPPT`: `pkeSim E` is strict PPT whenever `E.IsPPT`.
* `Cslib.Crypto.Protocols.UC.compSim_pkeSim_isPPT`: `compSim (pkeSim E) A` is strict PPT for
  every strict-PPT adversary `A` whenever `E.IsPPT`.
* `Cslib.Crypto.Protocols.UC.fpke_isPPT`: `fpke validMsg dummy` is strict PPT whenever `validMsg`
  and `dummy` are computable in polynomial time.
* `Cslib.Crypto.Protocols.UC.pkeProtocol_isPPT`: `pkeProtocol E` is strict PPT whenever `E.IsPPT`
  and `E.validMsg` is computable in polynomial time.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74), for the UC
  framework and delayed-output conventions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14), for the plain
  $\mathcal{F}_{\mathrm{pke}}$ comparison.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Private encoding and support helpers -/

private abbrev pkeSimStateCodec : WordCodec (Option (List Bool × List Bool)) :=
  ⟨encSilentOption (encProd encBits encBits),
    (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode,
    (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode_enc⟩

private theorem polyBounded_of_le {α : Type*} {size u : α → ℕ} {g : ℕ → ℕ}
    (hg : Cslib.PolynomiallyBounded g) (hle : ∀ x, u x ≤ g (size x)) :
    PolyBounded size u :=
  (PolyBounded.of_polynomiallyBounded_comp hg PolyBounded.self).mono hle

/-- The cap `c * (κ + 1) ^ d + 1` on encoded key pairs is polynomially bounded in every size that
dominates the length of the encoded parameter. -/
private theorem polyBounded_keyGenCap {α : Type*} {size : α → ℕ} (param : α → PPTParam 2)
    (hsize : ∀ x, (encPPTParam 2 (param x)).length ≤ size x) (c d : ℕ) :
    PolyBounded size (fun x => c * ((param x).secParam + 1) ^ d + 1) := by
  refine polyBounded_of_le (g := fun n => c * (n + 1) ^ d + 1) (by fun_prop) fun x => ?_
  have hsec : (param x).secParam ≤ (encPPTParam 2 (param x)).length := by
    enc_len [encPPTParam_apply, encPPTParamFields]
  have := hsec.trans (hsize x)
  gcongr

private theorem pkeSim_lowerWith_mem (E : WordPKEScheme) (p : PPTParam 2)
    (q : RoutedNetQ 2 PKEInput PKENetQ) (s : Option (List Bool × List Bool))
    (y : RoutedNetR PKEOutput Unit × Option (List Bool × List Bool))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort)
      p.replyBound (((pkeSim E p.secParam p.corrupted).handle q).run s))) :
    ((∃ w o?, pkeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) = .inl o? ∧
        y.1 = .inl o?) ∨ y.1 = .inl none ∨ y.1 = .inr ()) ∧
    (y.2 = s ∨ ∃ keys ∈ (E.keyGen p.secParam).eval.support, y.2 = some keys) := by
  rcases q with ⟨i, x⟩ | (_ | _)
  · supp_cases hy [pkeSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net]
      with ⟨r, ⟨_, ⟨w, -, rfl⟩, rfl⟩, hrest⟩
    cases hdec : pkeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with
    | inl o? =>
      supp_cases hrest [hdec, ProbOracleComp.simulate_pure]
      exact ⟨Or.inl ⟨w, o?, hdec, rfl⟩, Or.inl rfl⟩
    | inr _ =>
      supp_cases hrest [hdec, ProbOracleComp.simulate_pure]
      exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  · supp_cases hy [pkeSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
      with ⟨r, -, hrest⟩
    rcases r with _ | ((_ | (_ | c | _)) | _ | _) <;>
      try
        supp_cases hrest [ProbOracleComp.simulate_pure]
        exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
    · supp_cases hrest [queryNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_pure, ProbOracleComp.support_sample] with ⟨keys, hkeys, -, -, rfl⟩
      exact ⟨Or.inr (Or.inr rfl), Or.inr ⟨keys, hkeys, rfl⟩⟩
    · supp_cases hrest [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
      exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
    · supp_cases hrest [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
      exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
  · supp_cases hy [pkeSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
      with ⟨r, -, hrest⟩
    rcases r with _ | (_ | (_ | ⟨pk', m'⟩) | _) <;>
      try
        supp_cases hrest [ProbOracleComp.simulate_pure]
        exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
    supp_cases hrest [queryNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.simulate_pure]
    exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩

private theorem pkeSim_boundedState {E : WordPKEScheme} {cK dK : ℕ}
    (hK : ∀ κ keys, keys ∈ (E.keyGen κ).eval.support →
      (encProd encBits encBits keys).length ≤ cK * ((encUnary κ).length + 1) ^ dK)
    (p : PPTParam 2) (q : RoutedNetQ 2 PKEInput PKENetQ)
    (s : Option (List Bool × List Bool))
    (y : RoutedNetR PKEOutput Unit × Option (List Bool × List Bool))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort)
      p.replyBound (((pkeSim E p.secParam p.corrupted).handle q).run s))) :
    (pkeSimStateCodec.enc y.2).length ≤
      max (cK * (p.secParam + 1) ^ dK + 1) (pkeSimStateCodec.enc s).length := by
  rcases (pkeSim_lowerWith_mem E p q s y hy).2 with hEq | ⟨keys, hkeys, hEq⟩
  · rw [hEq]
    exact le_max_right _ _
  · rw [hEq]
    have hklen : (encProd encBits encBits keys).length ≤ cK * (p.secParam + 1) ^ dK := by
      simpa [encUnary_apply, List.length_replicate] using hK p.secParam keys hkeys
    exact le_trans (by enc_len at hklen ⊢) (le_max_left _ _)

/-! ### Reply-boundedness of `pkeSim` -/

/-- The canonical simulator `pkeSim E` is globally reply-bounded from `pkeIdealNetPort` to
`pkeRealNetPort`. -/
theorem pkeSim_isReplyBounded (E : WordPKEScheme) :
    Machine.IsReplyBounded (pkeSim E)
      (WordInterface.net pkeIdealNetPort) (WordInterface.net pkeRealNetPort) := by
  obtain ⟨cR, dR, hR⟩ :=
    pkePartyPort.replyDecoder.computableInPolyTime.encoding_comp.polyBounded_length.exists_le
  let bound (p : PPTParam 2) : ℕ := cR * (p.replyBound + 1) ^ dR + 4
  have hbound : PolyBounded (fun p => (encPPTParam 2 p).length) bound := by
    have hrb : ∀ p : PPTParam 2, p.replyBound ≤ (encPPTParam 2 p).length := fun p => by
      enc_len [encPPTParam_apply, encPPTParamFields]
    refine polyBounded_of_le (g := fun n => cR * (n + 1) ^ dR + 4) (by fun_prop) fun p => ?_
    have := hrb p
    dsimp only [bound]
    gcongr
  refine ⟨bound, hbound, fun p q s r hr => ?_⟩
  rcases (pkeSim_lowerWith_mem E p q s r hr).1 with ⟨w, o?, hdec, hEq⟩ | hEq | hEq
  · have hlen : (pkePartyPort.reply o?).length ≤ cR * (p.replyBound + 1) ^ dR := by
      have htake : (List.take p.replyBound w).length ≤ p.replyBound := List.length_take_le _ _
      cases hw : List.take p.replyBound w with
      | nil =>
        simp only [hw, pkeIdealNetPort, WordPort.sum, Decoder.sum] at hdec
        cases hdec
        exact (hR []).trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by enc_len) dR))
      | cons b rest =>
        simp only [hw, pkeIdealNetPort, WordPort.sum, Decoder.sum] at hdec
        cases b with
        | true => cases hdec
        | false =>
          cases hdec
          have : (false :: rest).length ≤ p.replyBound := hw ▸ htake
          exact (hR rest).trans
            (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by enc_len at this ⊢) dR))
    rw [hEq]
    enc_len [WordInterface.net, pkeRealNetPort, WordPort.sum, bound]
  · rw [hEq]
    enc_len [WordInterface.net, pkeRealNetPort, WordPort.sum, pkePartyPort, WordPort.party, bound]
  · rw [hEq]
    enc_len [WordInterface.net, pkeRealNetPort, WordPort.sum, pkeNetPort, encUnit_apply, bound]

/-! ### Strict-PPT activation certificate for `pkeSim` -/

private abbrev pkeSimDecS : Decoder (encSilentOption (encProd encBits encBits)) :=
  Decoder.option (Decoder.pair Decoder.bits Decoder.bits)

private noncomputable abbrev encPKESimCtx :
    (PPTParam 2 × Option (List Bool × List Bool)) ↪ List Bool :=
  encProd (encPPTParam 2) (encSilentOption (encProd encBits encBits))

private abbrev encPKEOut :
    (RoutedNetR PKEOutput Unit × Option (List Bool × List Bool)) ↪ List Bool :=
  encProd pkeRealNetPort.reply (encSilentOption (encProd encBits encBits))

private abbrev pkeStep (E : WordPKEScheme) (x : PPTParam 2 × Option (List Bool × List Bool))
    (q : RoutedNetQ 2 PKEInput PKENetQ) :
    FunctionOracleComp Unit (RoutedNetR PKEOutput Unit × Option (List Bool × List Bool)) :=
  ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) x.1.replyBound
    (((pkeSim E x.1.secParam x.1.corrupted).handle q).run x.2)

private theorem pkeSim_inl_isOraclePPTOn (E : WordPKEScheme) :
    IsOraclePPTOn (encProd encPKESimCtx pkePartyPort.query) encPKEOut
      fun x => pkeStep E x.1 (.inl x.2) :=
  (WordPort.lowerWith_forwardParty pkePartyPort pkeBackPort pkeNetPort
    (ea := encPKESimCtx) (lim := fun x => x.1.replyBound) (state := Prod.snd)
    (by realize_ppt) (ComputableInPolyTime.snd _ _)).of_eq fun _ => by
      simp only [pkeStep, pkeSim, StateT.run, pkeIdealNetPort]
      exact congrArg (ProbOracleComp.lowerWith _ _)
        (congrArg (Bind.bind _) (funext fun r => by cases r <;> rfl))

private theorem computable_pkeBackREquiv :
    ComputableInPolyTime pkeBackREquiv pkeBackPort.reply
      (encSum (encSilentOption encPKEBackPending0)
        (encSum (encSilentOption (encProd encBits encBits)) encUnit)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem pkeSim_deliver_step (qRead : PKEBackQ)
    (cont : (PPTParam 2 × Option (List Bool × List Bool)) →
      RoutedNetR PKEOutput PKEBackR →
      ProbOracleComp (netSpec (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR))
        (RoutedNetR PKEOutput Unit × Option (List Bool × List Bool)))
    (hParty : ∀ x o, cont x (.inl o) = pure (.inr (), x.2))
    (hP0 : IsOraclePPTOn (encProd encPKESimCtx (encSilentOption encPKEBackPending0)) encPKEOut
      fun p => ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) p.1.1.replyBound
        (cont p.1 (.inr (.pending0 p.2))))
    (hP1 : IsOraclePPTOn
      (encProd encPKESimCtx (encSilentOption (encProd encBits encBits))) encPKEOut
      fun p => ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) p.1.1.replyBound
        (cont p.1 (.inr (.pending1 p.2))))
    (hAck : ∀ x, cont x (.inr .ack) = pure (.inr (), x.2)) :
    IsOraclePPTOn encPKESimCtx encPKEOut fun x =>
      ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) x.1.replyBound
        (queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inr qRead) >>= cont x) := by
  refine pkeIdealNetPort.lowerWith_bind
    (WordPort.isOraclePPTOn_netCall pkeIdealNetPort
      (q := fun _ => .inr qRead)
      (limit := fun z : PPTParam 2 × Option (List Bool × List Bool) => z.1.replyBound)
      (ComputableInPolyTime.const _) (by realize_ppt)) ?_
  rw [show pkeIdealNetPort.reply = encSum pkePartyPort.reply pkeBackPort.reply from rfl]
  refine IsOraclePPTOn.of_sum_snd ?_ ?_
  · refine (pkeIdealNetPort.lowerWith_pure
      (lim := fun p : (PPTParam 2 × Option (List Bool × List Bool)) × Option PKEOutput =>
        p.1.1.replyBound)
      (f := fun p : (PPTParam 2 × Option (List Bool × List Bool)) × Option PKEOutput =>
        ((.inr () : RoutedNetR PKEOutput Unit), p.1.2))
      (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)).of_eq fun p => by
      dsimp only; rw [hParty]
  · refine IsOraclePPTOn.transport_snd pkeBackREquiv computable_pkeBackREquiv ?_
    refine IsOraclePPTOn.of_sum_snd hP0 (IsOraclePPTOn.of_sum_snd hP1 ?_)
    refine (pkeIdealNetPort.lowerWith_pure
      (lim := fun p : (PPTParam 2 × Option (List Bool × List Bool)) × Unit => p.1.1.replyBound)
      (f := fun p : (PPTParam 2 × Option (List Bool × List Bool)) × Unit =>
        ((.inr () : RoutedNetR PKEOutput Unit), p.1.2))
      (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)).of_eq fun p => by
      dsimp only [pkeBackREquiv, Equiv.coe_fn_symm_mk]
      rw [hAck]

private theorem pkeSim_deliver0_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn encPKESimCtx encPKEOut
      fun x => pkeStep E x (.inr .deliver0) := by
  have hk := hE.keyGen
  have hd := hE.decrypt
  dsimp only [pkeStep, pkeSim, StateT.run]
  refine pkeSim_deliver_step .readPending0 _ (fun _ _ => rfl) ?_ ?_ (fun _ => rfl)
  · refine IsOraclePPTOn.of_option_snd ?_ ?_
    · exact pkeIdealNetPort.lowerWith_pure
        (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)
    · refine IsOraclePPTOn.transport_snd pkeBackPending0Equiv
        (eb' := encSum encUnit (encSum encBits encUnit))
        (ComputableInPolyTime.of_eq fun _ => rfl) ?_
      refine IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_ ?_)
      · dsimp only [pkeBackPending0Equiv, Equiv.coe_fn_symm_mk]
        exact pkeIdealNetPort.lowerWith_bind (pkeIdealNetPort.lowerWith_sample (by realize_ppt))
          (pkeIdealNetPort.lowerWith_queryPure (by realize_ppt)
            (by unfold pkeIdealNetPort WordPort.sum pkeBackPort WordPort.ofDecoder; realize_ppt)
            (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt))
      · dsimp only [pkeBackPending0Equiv, Equiv.coe_fn_symm_mk]
        exact pkeIdealNetPort.lowerWith_queryPure (by realize_ppt)
          (by unfold pkeIdealNetPort WordPort.sum pkeBackPort WordPort.ofDecoder; realize_ppt)
          (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)
      · dsimp only [pkeBackPending0Equiv, Equiv.coe_fn_symm_mk]
        exact pkeIdealNetPort.lowerWith_queryPure (by realize_ppt)
          (by unfold pkeIdealNetPort WordPort.sum pkeBackPort WordPort.ofDecoder; realize_ppt)
          (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)
  · exact pkeIdealNetPort.lowerWith_pure
      (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)

private theorem pkeSim_deliver1_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn encPKESimCtx encPKEOut
      fun x => pkeStep E x (.inr .deliver1) := by
  have he := hE.encrypt
  dsimp only [pkeStep, pkeSim, StateT.run]
  refine pkeSim_deliver_step .readPending1 _ (fun _ _ => rfl) ?_ ?_ (fun _ => rfl)
  · exact pkeIdealNetPort.lowerWith_pure
      (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)
  · refine IsOraclePPTOn.of_option_snd ?_ ?_
    · exact pkeIdealNetPort.lowerWith_pure
        (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)
    · exact pkeIdealNetPort.lowerWith_bind (pkeIdealNetPort.lowerWith_sample (by realize_ppt))
        (pkeIdealNetPort.lowerWith_queryPure (by realize_ppt)
          (by unfold pkeIdealNetPort WordPort.sum pkeBackPort WordPort.ofDecoder; realize_ppt)
          (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt))

/-- The word activation of `pkeSim E` under `pkeSimStateCodec` is strict oracle polynomial time:
it decodes the parameter, the request word and the state word of the call and runs the lowered
simulator handler. -/
private theorem pkeSim_wordHandle_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (pkeSim E) (WordInterface.net pkeIdealNetPort)
        (WordInterface.net pkeRealNetPort) (fun _ _ => pkeSimStateCodec) x.1 x.2.1 x.2.2) := by
  have hNet : IsOraclePPTOn (encProd encPKESimCtx pkeNetPort.query) encPKEOut
      fun z => pkeStep E z.1 (.inr z.2) :=
    (IsOraclePPTOn.cond
      ((ComputableInPolyTime.of_eq (fun _ => rfl) :
        ComputableInPolyTime pkeNetQEquiv pkeNetPort.query encBool).comp
        (ComputableInPolyTime.snd encPKESimCtx pkeNetPort.query))
      ((pkeSim_deliver1_isOraclePPTOn hE).preprocess (ComputableInPolyTime.fst _ _))
      ((pkeSim_deliver0_isOraclePPTOn hE).preprocess (ComputableInPolyTime.fst _ _))).of_eq
      fun ⟨_, q⟩ => by dsimp only [Function.comp_apply]; cases q <;> rfl
  have hQ : IsOraclePPTOn (encProd encPKESimCtx pkeRealNetPort.query) encPKEOut
      fun z => pkeStep E z.1 z.2 :=
    IsOraclePPTOn.of_sum_snd (pkeSim_inl_isOraclePPTOn E) hNet
  have hdec := pkeSimDecS.computableInPolyTime
  have hq := pkeRealNetPort.queryDecoder.computableInPolyTime
  have harg : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        ((x.1, pkeSimDecS.decode x.2.2), pkeRealNetPort.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encPKESimCtx pkeRealNetPort.query) := by
    realize_ppt
  exact ((hQ.preprocess harg).map
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).congr fun _ _ _ _ => rfl

/-! ### The strict-PPT certificate -/

/-- Explicit strict-PPT certificate for `pkeSim E` from `WordInterface.net pkeIdealNetPort` to
`WordInterface.net pkeRealNetPort`. -/
noncomputable def pkeSimCertificate {E : WordPKEScheme} (hE : E.IsPPT) :
    PPTCertificate (pkeSim E) (WordInterface.net pkeIdealNetPort)
      (WordInterface.net pkeRealNetPort) where
  codec := fun _ _ => pkeSimStateCodec
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    (pkeSimStateCodec.enc none)).isPPTOn
  handle := pkeSim_wordHandle_isOraclePPTOn hE
  normalize := (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime
    |>.encoding_comp.comp (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  growth p _ := hE.keyGen.length_le.choose *
    (p.secParam + 1) ^ hE.keyGen.length_le.choose_spec.choose + 1
  growth_poly := polyBounded_keyGenCap Prod.fst (fun ⟨p, w⟩ => by enc_len) _ _
  preserve := by
    intro p req s r hr
    supp_cases hr [wordHandle] with ⟨y, hy, rfl⟩
    have hdec : (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode
        (encSilentOption (encProd encBits encBits) s) = s :=
      (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode_enc s
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort)
      p.replyBound (((pkeSim E p.secParam p.corrupted).handle
        (pkeRealNetPort.queryDecoder.decode req.2)).run
          ((Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode
            (encSilentOption (encProd encBits encBits) s)))) at hy
    rw [hdec] at hy
    have hbd := pkeSim_boundedState hE.keyGen.length_le.choose_spec.choose_spec p
      (pkeRealNetPort.queryDecoder.decode req.2) s y hy
    change (pkeSimStateCodec.enc y.2).length ≤ _
    omega

/-- The canonical simulator `pkeSim E` is strict PPT whenever `E.IsPPT`. -/
theorem pkeSim_isPPT {E : WordPKEScheme} (hE : E.IsPPT) :
    (pkeSim E).IsPPT pkeIdealNetPort pkeRealNetPort :=
  ⟨pkeSimCertificate hE⟩

/-- Composing any strict-PPT adversary `A` with `pkeSim E` produces a strict-PPT ideal-world
simulator `compSim (pkeSim E) A` without requiring any extra state-growth assumption on `A`. -/
theorem compSim_pkeSim_isPPT {Q R : Type} {control : WordPort Q R}
    {E : WordPKEScheme} (hE : E.IsPPT)
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R}
    (hA : A.IsPPT pkeRealNetPort control) :
    (compSim (pkeSim E) A).IsPPT pkeIdealNetPort control := by
  obtain ⟨a⟩ := hA
  obtain ⟨cK, dK, hK⟩ := hE.keyGen.length_le
  let B (p : PPTParam 2) : ℕ := cK * (p.secParam + 1) ^ dK + 1
  have hB : PolyBounded (fun p => (encPPTParam 2 p).length) B :=
    polyBounded_keyGenCap id (fun _ => le_rfl) cK dK
  refine a.isPPT_comp_of_replyBounded_boundedState (pkeSimCertificate hE) (pkeSim_isReplyBounded E)
    B hB fun p q s y hy => ?_
  exact pkeSim_boundedState hK p q s y hy

/-! ### Strict-PPT certificates for `fpke` and `pkeProtocol` -/

private dec_structure encPKEState decPKEState : PKEState where
  secParam : Decoder.unary,
  decryptorCorrupt : Decoder.bool,
  pk : (Decoder.option Decoder.bits),
  pending0 : (Decoder.option (enc := UCPKEInternal.encPKEPending0)
    ((Decoder.sum Decoder.unit Decoder.bits).mapEquiv UCPKEInternal.pkePending0Equiv)),
  ready0 : (Decoder.option (enc := UCPKEInternal.encPKEReady0)
    ((Decoder.sum Decoder.bits (Decoder.sum Decoder.bits (Decoder.option Decoder.bits))).mapEquiv
      UCPKEInternal.pkeReady0Equiv)),
  pending1 : (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)),
  ready1 : (Decoder.option pkeInputPort.replyDecoder),
  table : (Decoder.list (Decoder.pair Decoder.bits Decoder.bits))

private def pkeStateCodec : WordCodec PKEState := .ofDecoder decPKEState

private theorem length_pkeParty_decrypt (req c : List Bool)
    (h : (pkePartyPort.queryDecoder.decode req).2 = .decrypt c) : c.length ≤ req.length := by
  dsimp only [pkePartyPort, WordPort.party, pkeInputPort, decPKEInput, Decoder.mapEquiv,
    Decoder.map, Decoder.pair, Decoder.sum, Decoder.bits, Decoder.unit] at h
  rw [Equiv.symm_apply_eq] at h
  split_ifs at h <;>
    simp only [pkeInputEquiv, Equiv.coe_fn_mk, encPKEInput_toSum, reduceCtorEq, Sum.inr.injEq,
      Sum.inl.injEq, id_eq] at h
  subst h
  have := length_dropDelimited_le req
  simp only [List.length_tail]
  omega

private theorem length_pkeParty_encrypt (req pk' m : List Bool)
    (h : (pkePartyPort.queryDecoder.decode req).2 = .encrypt pk' m) :
    (encProd encBits encBits (pk', m)).length ≤ req.length + 1 := by
  dsimp only [pkePartyPort, WordPort.party, pkeInputPort, decPKEInput, Decoder.mapEquiv,
    Decoder.map, Decoder.pair, Decoder.sum, Decoder.bits, Decoder.unit] at h
  rw [Equiv.symm_apply_eq] at h
  split_ifs at h <;>
    simp only [pkeInputEquiv, Equiv.coe_fn_mk, encPKEInput_toSum, reduceCtorEq, Sum.inr.injEq,
      Sum.inl.injEq, Prod.mk.injEq, id_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hd := length_dropDelimited_le req
  have hsum := length_undelimit_add_dropDelimited_le (dropDelimited req).tail.tail
  enc_len [List.length_tail] at hd hsum ⊢

private theorem length_pkeBack_deliverKeyGen (req pk : List Bool)
    (h : pkeBackPort.queryDecoder.decode req = .deliverKeyGen pk) : pk.length ≤ req.length := by
  dsimp only [pkeBackPort, decPKEBackQ, Decoder.mapEquiv, Decoder.map, Decoder.sum,
    Decoder.bits, Decoder.unit] at h
  rw [Equiv.symm_apply_eq] at h
  split_ifs at h <;>
    simp only [pkeBackQEquiv, Equiv.coe_fn_mk, encPKEBackQ_toSum, reduceCtorEq, Sum.inr.injEq,
      Sum.inl.injEq, id_eq] at h
  subst h; simp only [List.length_tail]; omega

private theorem length_pkeBack_deliverEncrypt (req c : List Bool)
    (h : pkeBackPort.queryDecoder.decode req = .deliverEncrypt c) : c.length ≤ req.length := by
  dsimp only [pkeBackPort, decPKEBackQ, Decoder.mapEquiv, Decoder.map, Decoder.sum,
    Decoder.bits, Decoder.unit] at h
  rw [Equiv.symm_apply_eq] at h
  split_ifs at h <;>
    simp only [pkeBackQEquiv, Equiv.coe_fn_mk, encPKEBackQ_toSum, reduceCtorEq, Sum.inr.injEq,
      Sum.inl.injEq, id_eq] at h
  subst h; simp only [List.length_tail]; omega

private theorem length_pkeBack_deliverDecrypt (req : List Bool) (m? : Option (List Bool))
    (h : pkeBackPort.queryDecoder.decode req = .deliverDecrypt m?) :
    (encSilentOption encBits m?).length ≤ req.length := by
  dsimp only [pkeBackPort, decPKEBackQ, Decoder.mapEquiv, Decoder.map, Decoder.sum,
    Decoder.bits, Decoder.unit, Decoder.option] at h
  rw [Equiv.symm_apply_eq] at h
  split_ifs at h with h1 h2 h3 h4 h5 <;>
    simp only [pkeBackQEquiv, Equiv.coe_fn_mk, encPKEBackQ_toSum, reduceCtorEq, Sum.inr.injEq,
      id_eq] at h
  · subst h; simp [encSilentOption, encOption]
  · subst h
    have hpos : 1 ≤ req.tail.tail.tail.tail.length := by
      cases hl : req.tail.tail.tail.tail <;> simp_all
    change (true :: req.tail.tail.tail.tail.tail).length ≤ req.length
    simp only [List.length_cons, List.length_tail] at hpos ⊢
    omega

private theorem pkePortEquivs_poly :
    ComputableInPolyTime pkeInputEquiv pkeInputPort.query
      (encSum encUnit (encSum (encProd encBits encBits) (encSum encBits encUnit))) ∧
    ComputableInPolyTime pkeOutputEquiv.symm
      (encSum encBits (encSum encBits (encSilentOption encBits))) pkeInputPort.reply ∧
    ComputableInPolyTime pkeBackQEquiv pkeBackPort.query
      (encSum encUnit (encSum encUnit
        (encSum encBits (encSum encBits (encSilentOption encBits))))) ∧
    ComputableInPolyTime pkeBackREquiv.symm (encSum (encSilentOption encPKEBackPending0)
      (encSum (encSilentOption (encProd encBits encBits)) encUnit)) pkeBackPort.reply ∧
    ComputableInPolyTime pkeBackPending0Equiv.symm
      (encSum encUnit (encSum encBits encUnit)) encPKEBackPending0 ∧
    ComputableInPolyTime pkePartyPort.queryDecoder.decode encBits pkePartyPort.query ∧
    ComputableInPolyTime pkeBackPort.queryDecoder.decode encBits pkeBackPort.query :=
  ⟨.of_eq fun _ => rfl, .of_eq fun x => by rcases x with _ | _ | _ <;> rfl,
    .of_eq fun _ => rfl, .of_eq fun x => by rcases x with _ | _ | _ <;> rfl,
    .of_eq fun x => by rcases x with _ | _ | _ <;> rfl,
    pkePartyPort.queryDecoder.computableInPolyTime,
    pkeBackPort.queryDecoder.computableInPolyTime⟩

private theorem pkeStateEquivs_poly :
    ComputableInPolyTime UCPKEInternal.pkePending0Equiv UCPKEInternal.encPKEPending0
      (encSum encUnit encBits) ∧
    ComputableInPolyTime UCPKEInternal.pkePending0Equiv.symm (encSum encUnit encBits)
      UCPKEInternal.encPKEPending0 ∧
    ComputableInPolyTime UCPKEInternal.pkeReady0Equiv UCPKEInternal.encPKEReady0
      (encSum encBits (encSum encBits (encSilentOption encBits))) ∧
    ComputableInPolyTime UCPKEInternal.pkeReady0Equiv.symm
      (encSum encBits (encSum encBits (encSilentOption encBits))) UCPKEInternal.encPKEReady0 ∧
    ComputableInPolyTime (fun p : List Bool × List (List Bool × List Bool) => p.2.lookup p.1)
      (encProd encBits (encList (encProd encBits encBits))) (encSilentOption encBits) ∧
    ComputableInPolyTime decPKEState.decode encBits encPKEState :=
  ⟨.of_eq fun _ => rfl, .of_eq fun x => by rcases x with ⟨⟩ | _ <;> rfl,
    .of_eq fun _ => rfl, .of_eq fun x => by rcases x with _ | _ | _ <;> rfl,
    ComputableInPolyTime.listLookup encBits encBits, decPKEState.computableInPolyTime⟩

private def fpkeInputStep (validMsg : ℕ → List Bool → Bool)
    (p : List Bool × List Bool) : Option PKEOutput × PKEState :=
  let q := pkePartyPort.queryDecoder.decode p.1
  let s := decPKEState.decode p.2
  if q.1 = 0 then
    match pkeInputEquiv q.2 with
    | .inl () => (none, if s.pk.isNone && s.pending0.isNone then
        { s with pending0 := some (UCPKEInternal.pkePending0Equiv.symm (.inl ())) } else s)
    | .inr (.inl _) => (none, s)
    | .inr (.inr (.inl c)) => (none, if s.pk.isSome && s.pending0.isNone then
        { s with pending0 := some (UCPKEInternal.pkePending0Equiv.symm (.inr c)) } else s)
    | .inr (.inr (.inr ())) =>
      (s.ready0.map fun r => match UCPKEInternal.pkeReady0Equiv r with
        | .inl pk => pkeOutputEquiv.symm (.inl pk)
        | .inr (.inl c) => pkeOutputEquiv.symm (.inr (.inr (s.table.lookup c)))
        | .inr (.inr m?) => pkeOutputEquiv.symm (.inr (.inr m?)), s)
  else
    match pkeInputEquiv q.2 with
    | .inr (.inl pm) => (none, if s.pending1.isNone && validMsg s.secParam pm.2 then
        { s with pending1 := some pm } else s)
    | .inr (.inr (.inr ())) => (s.ready1, s)
    | _ => (none, s)

private theorem fpke_onInput_isPPT (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool)
    (hvalid : ComputableInPolyTime (fun p => validMsg p.1 p.2) (encProd encUnary encBits) encBool) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep pkePartyPort pkeStateCodec
        (Function.uncurry (fpke validMsg dummy).onInput)) := by
  have ⟨_, _, _, _, _, _, _⟩ := pkePortEquivs_poly
  have ⟨_, _, _, _, _, _⟩ := pkeStateEquivs_poly
  have hstep : ComputableInPolyTime (fpkeInputStep validMsg)
      (encProd encBits encBits) (encProd pkePartyPort.reply encPKEState) := by
    realize_ppt [fpkeInputStep, pkePartyPort, WordPort.party]
  refine (hstep.fst'.encoding_comp.prod hstep.snd'.encoding_comp).isPPTOn.congr fun ⟨qw, sw⟩ => ?_
  simp only [IdealFunctionality.wordStep, fpke, Function.uncurry, StateT.run, map_pure]
  refine congrArg (fun x => ProbComp.eval (pure x)) ?_
  dsimp only [Function.comp_def, fpkeInputStep, PKEState.input, pkeStateCodec]
  by_cases h0 : (pkePartyPort.queryDecoder.decode qw).1 = 0 <;>
    cases (pkePartyPort.queryDecoder.decode qw).2 <;>
    simp only [h0, ↓reduceIte, pkeInputEquiv, Equiv.coe_fn_mk, encPKEInput_toSum] <;>
    try (split_ifs <;> rfl)
  rcases (decPKEState.decode sw).ready0 with _ | (_ | _ | _) <;> rfl

private def fpkeBackdoorStep (dummy : ℕ → List Bool → List Bool)
    (p : List Bool × List Bool) : PKEBackR × PKEState :=
  let s := decPKEState.decode p.2
  match pkeBackQEquiv (pkeBackPort.queryDecoder.decode p.1) with
  | .inl () => (pkeBackREquiv.symm (.inl (s.pending0.map fun p0 =>
      match UCPKEInternal.pkePending0Equiv p0 with
      | .inl () => pkeBackPending0Equiv.symm (.inl ())
      | .inr c => if !s.decryptorCorrupt && (s.table.lookup c).isSome then
          pkeBackPending0Equiv.symm (.inr (.inr ()))
        else pkeBackPending0Equiv.symm (.inr (.inl c)))), s)
  | .inr (.inl ()) => (pkeBackREquiv.symm (.inr (.inl (s.pending1.map fun pm =>
      if !s.decryptorCorrupt && (s.pk == some pm.1) then (pm.1, dummy s.secParam pm.2)
      else pm))), s)
  | .inr (.inr (.inl pk)) => (pkeBackREquiv.symm (.inr (.inr ())),
      if s.pk.isNone && (s.pending0 == some .keyGen) then
        { s with pk := some pk, pending0 := none
                 ready0 := some (UCPKEInternal.pkeReady0Equiv.symm (.inl pk)) } else s)
  | .inr (.inr (.inr (.inl c))) => (pkeBackREquiv.symm (.inr (.inr ())),
      match s.pending1 with
      | none => s
      | some pm => { s with
          pending1 := none, ready1 := some (pkeOutputEquiv.symm (.inr (.inl c)))
          table := if !s.decryptorCorrupt && (s.pk == some pm.1) then
            if (s.table.lookup c).isSome then s.table else (c, pm.2) :: s.table
            else s.table })
  | .inr (.inr (.inr (.inr m?))) => (pkeBackREquiv.symm (.inr (.inr ())),
      match s.pending0 with
      | none => s
      | some p0 => match UCPKEInternal.pkePending0Equiv p0 with
        | .inl () => s
        | .inr c => { s with
            pending0 := none
            ready0 := some (if !s.decryptorCorrupt && (s.table.lookup c).isSome then
              UCPKEInternal.pkeReady0Equiv.symm (.inr (.inl c))
            else UCPKEInternal.pkeReady0Equiv.symm (.inr (.inr m?))) })

private theorem pkeEquiv_symm_eq :
    (∀ x, pkeBackREquiv.symm (.inl x) = .pending0 x) ∧
    (∀ x, pkeBackREquiv.symm (.inr (.inl x)) = .pending1 x) ∧
    (pkeBackREquiv.symm (.inr (.inr ())) = .ack) ∧
    (pkeBackPending0Equiv.symm (.inl ()) = .keyGen) ∧
    (∀ c, pkeBackPending0Equiv.symm (.inr (.inl c)) = .decrypt c) ∧
    (pkeBackPending0Equiv.symm (.inr (.inr ())) = .decryptRecorded) ∧
    (∀ pk, pkeOutputEquiv.symm (.inl pk) = .publicKey pk) ∧
    (∀ c, pkeOutputEquiv.symm (.inr (.inl c)) = .ciphertext c) ∧
    (∀ m?, pkeOutputEquiv.symm (.inr (.inr m?)) = .plaintext m?) ∧
    (∀ pk, UCPKEInternal.pkeReady0Equiv.symm (.inl pk) = .publicKey pk) ∧
    (∀ c, UCPKEInternal.pkeReady0Equiv.symm (.inr (.inl c)) = .decryptTable c) ∧
    (∀ m?, UCPKEInternal.pkeReady0Equiv.symm (.inr (.inr m?)) = .plaintext m?) :=
  ⟨fun _ => pkeBackREquiv.symm_apply_eq.mpr rfl, fun _ => pkeBackREquiv.symm_apply_eq.mpr rfl,
    pkeBackREquiv.symm_apply_eq.mpr rfl, pkeBackPending0Equiv.symm_apply_eq.mpr rfl,
    fun _ => pkeBackPending0Equiv.symm_apply_eq.mpr rfl,
    pkeBackPending0Equiv.symm_apply_eq.mpr rfl, fun _ => pkeOutputEquiv.symm_apply_eq.mpr rfl,
    fun _ => pkeOutputEquiv.symm_apply_eq.mpr rfl, fun _ => pkeOutputEquiv.symm_apply_eq.mpr rfl,
    fun _ => UCPKEInternal.pkeReady0Equiv.symm_apply_eq.mpr rfl,
    fun _ => UCPKEInternal.pkeReady0Equiv.symm_apply_eq.mpr rfl,
    fun _ => UCPKEInternal.pkeReady0Equiv.symm_apply_eq.mpr rfl⟩

private theorem fpke_onBackdoor_poly (dummy : ℕ → List Bool → List Bool)
    (hdummy : ComputableInPolyTime (fun p => dummy p.1 p.2) (encProd encUnary encBits) encBits) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r := PKEState.backdoor dummy (pkeBackPort.queryDecoder.decode p.1)
          (pkeStateCodec.decode p.2)
        (pkeBackPort.reply r.1, pkeStateCodec.enc r.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
  have ⟨_, _, _, _, _, _, _⟩ := pkePortEquivs_poly
  have ⟨_, _, _, _, _, _⟩ := pkeStateEquivs_poly
  have ⟨h1, h2, h3, h4, h5, h6, _, h8, _, hr1, hr2, hr3⟩ := pkeEquiv_symm_eq
  have hs : ComputableInPolyTime (fpkeBackdoorStep dummy) (encProd encBits encBits)
      (encProd pkeBackPort.reply encPKEState) := by realize_ppt [fpkeBackdoorStep]
  refine (hs.fst'.encoding_comp.prod hs.snd'.encoding_comp).of_enc_eq fun ⟨qw, sw⟩ => congrArg _ ?_
  dsimp only [fpkeBackdoorStep, PKEState.backdoor, pkeStateCodec, insertTableIfAbsent]
  cases pkeBackPort.queryDecoder.decode qw <;> simp only [pkeBackQEquiv, Equiv.coe_fn_mk,
    encPKEBackQ_toSum, h1, h2, h3, h8, hr1, hr2, hr3] <;> (try (split_ifs <;> rfl)) <;>
    (try (rcases (decPKEState.decode sw).pending1 with _ | ⟨_, _⟩ <;> dsimp only [Option.map] <;>
      (try split_ifs) <;> rfl))
  all_goals rcases (decPKEState.decode sw).pending0 with _ | (_ | _) <;>
    simp only [Option.map, UCPKEInternal.pkePending0Equiv, Equiv.coe_fn_mk, h4, h5, h6]
  split_ifs <;> rfl

private theorem length_pkeOutput_ciphertext (c : List Bool) :
    (pkeInputPort.reply (.ciphertext c)).length = c.length + 2 := by
  change (true :: false :: c).length = c.length + 2
  simp only [List.length_cons]

private theorem encPKEPend0_len :
    (UCPKEInternal.encPKEPending0 .keyGen).length = 1 ∧
    ∀ c, (UCPKEInternal.encPKEPending0 (.decrypt c)).length = c.length + 1 :=
  ⟨rfl, fun c => by change (true :: c).length = c.length + 1; simp only [List.length_cons]⟩

private theorem encPKERdy0_len :
    (∀ pk, (UCPKEInternal.encPKEReady0 (.publicKey pk)).length = pk.length + 1) ∧
    (∀ c, (UCPKEInternal.encPKEReady0 (.decryptTable c)).length = c.length + 2) ∧
    (∀ m?, (UCPKEInternal.encPKEReady0 (.plaintext m?)).length =
      (encSilentOption encBits m?).length + 2) :=
  ⟨fun pk => by change (false :: pk).length = pk.length + 1; simp only [List.length_cons],
    fun c => by change (true :: false :: c).length = c.length + 2; simp only [List.length_cons],
    fun m? => by
      change (true :: true :: encSilentOption encBits m?).length = _
      simp only [List.length_cons]⟩

private theorem fpke_preserve_onInput (validMsg : ℕ → List Bool → Bool)
    (req : List Bool) (s : PKEState) :
    (encPKEState (PKEState.input validMsg (pkePartyPort.queryDecoder.decode req).1
      (pkePartyPort.queryDecoder.decode req).2 s).2).length ≤
      (encPKEState s).length + (6 * req.length + 30) := by
  rcases hq : pkePartyPort.queryDecoder.decode req with ⟨i, x⟩
  by_cases h0 : i = 0 <;> cases x <;> simp only [PKEState.input, h0, ↓reduceIte] <;>
    try exact Nat.le_add_right _ _
  · split_ifs with hc <;> [skip; exact Nat.le_add_right _ _]
    enc_len [encPKEState_apply, encPKEPend0_len.1, (by simp_all : s.pending0 = none)]
  · split_ifs with hc <;> [skip; exact Nat.le_add_right _ _]
    have hcLen := length_pkeParty_decrypt req _ (by rw [hq])
    enc_len [encPKEState_apply, encPKEPend0_len.2, (by simp_all : s.pending0 = none)]
  · rcases s.ready0 with _ | (_ | _ | _) <;> exact Nat.le_add_right _ _
  · split_ifs with hc <;> [skip; exact Nat.le_add_right _ _]
    have hpm := length_pkeParty_encrypt req _ _ (by rw [hq])
    enc_len [encPKEState_apply, (by simp_all : s.pending1 = none)] at hpm ⊢

private theorem fpke_preserve_onBackdoor (dummy : ℕ → List Bool → List Bool)
    (req : List Bool) (s : PKEState) :
    (encPKEState (PKEState.backdoor dummy (pkeBackPort.queryDecoder.decode req) s).2).length ≤
      (encPKEState s).length + (6 * req.length + 30) := by
  generalize hq : pkeBackPort.queryDecoder.decode req = bq
  dsimp only [PKEState.backdoor]
  cases bq with
  | readPending0 =>
    rcases s.pending0 with _ | (_ | _) <;>
      first | (dsimp only; split_ifs <;> exact Nat.le_add_right _ _) | exact Nat.le_add_right _ _
  | readPending1 =>
    rcases s.pending1 with _ | ⟨_, _⟩ <;>
      first | (dsimp only; split_ifs <;> exact Nat.le_add_right _ _) | exact Nat.le_add_right _ _
  | deliverKeyGen pk =>
    dsimp only
    split_ifs with hc <;> [skip; exact Nat.le_add_right _ _]
    have hlen := length_pkeBack_deliverKeyGen req pk hq
    enc_len [encPKEState_apply, encPKERdy0_len.1,
      Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).1]
  | deliverEncrypt c =>
    dsimp only
    rcases hp1 : s.pending1 with _ | ⟨pk', m⟩ <;> [exact Nat.le_add_right _ _; skip]
    have hc := length_pkeBack_deliverEncrypt req c hq
    have htbl := length_encFirstWriteTable_insertTableIfAbsent_le s.table c m
    dsimp only
    split_ifs <;> enc_len [encPKEState_apply, hp1, encFirstWriteTable,
      length_pkeOutput_ciphertext] at htbl ⊢
  | deliverDecrypt m? =>
    dsimp only
    rcases hp0 : s.pending0 with _ | (_ | c) <;>
      [exact Nat.le_add_right _ _; exact Nat.le_add_right _ _; skip]
    have hm := length_pkeBack_deliverDecrypt req m? hq
    dsimp only
    split_ifs <;> enc_len [encPKEState_apply, encPKERdy0_len.2.1, encPKERdy0_len.2.2,
      encPKEPend0_len.2, hp0] at hm ⊢

/-- The ideal public-key encryption functionality `fpke validMsg dummy` is uniform strict PPT
whenever `validMsg` and `dummy` are computable in polynomial time. -/
theorem fpke_isPPT (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (hvalid : ComputableInPolyTime (fun p => validMsg p.1 p.2) (encProd encUnary encBits) encBool)
    (hdummy : ComputableInPolyTime (fun p => dummy p.1 p.2) (encProd encUnary encBits) encBits) :
    (fpke validMsg dummy).IsPPT pkePartyPort pkeBackPort := by
  have hdec0 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∈ C))
      (encFinite (Finset (Fin 2))) encBool := .of_finite _
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) =>
        encPKEState { secParam := p.1, decryptorCorrupt := decide ((0 : Fin 2) ∈ p.2) })
      (encProd encUnary (encFinite (Finset (Fin 2)))) encBits := by
    realize_ppt
  refine ⟨{
    stateCodec := pkeStateCodec
    init := hinit.isPPTOn.congr fun _ => by simp only [fpke, pkeStateCodec, map_pure]; rfl
    onInput := fpke_onInput_isPPT validMsg dummy hvalid
    onBackdoor := (fpke_onBackdoor_poly dummy hdummy).isPPTOn.congr fun ⟨_, _⟩ => by
      simp only [IdealFunctionality.wordStep, fpke, StateT.run, map_pure]; rfl
    normalize := decPKEState.computableInPolyTime.encoding_comp
    growth := fun req => 6 * req.length + 30
    growth_poly := PolyBounded.of_forall_le 36 1 fun req => by simp [pow_one]; omega
    preserve_onInput := fun req s result hres => by
      supp_cases hres [fpke, StateT.run]
      exact fpke_preserve_onInput validMsg req s
    preserve_onBackdoor := fun req s result hres => by
      supp_cases hres [fpke, StateT.run]
      exact fpke_preserve_onBackdoor dummy req s }⟩

private port_equiv realPend0Equiv : RealPending0 ≃ (List Bool × List Bool) ⊕ List Bool where
  | .keyGen ks <=> .inl ks
  | .decrypt c <=> .inr c

private port_equiv realRdy0Equiv : RealReady0 ≃ Unit ⊕ List Bool where
  | .keyReady <=> .inl ()
  | .decrypt c <=> .inr c

private abbrev encRealPend0 : RealPending0 ↪ List Bool :=
  realPend0Equiv.toEmbedding.trans (encSum (encProd encBits encBits) encBits)

private abbrev encRealRdy0 : RealReady0 ↪ List Bool :=
  realRdy0Equiv.toEmbedding.trans (encSum encUnit encBits)

private def decRealPend0 : Decoder encRealPend0 :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).mapEquiv realPend0Equiv

private def decRealRdy0 : Decoder encRealRdy0 :=
  (Decoder.sum Decoder.unit Decoder.bits).mapEquiv realRdy0Equiv

private dec_structure encRealPKEState decRealPKEState : RealPKEState where
  keys : (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)),
  pending0 : (Decoder.option decRealPend0),
  ready0 : (Decoder.option decRealRdy0),
  pending1 : (Decoder.option Decoder.bits),
  ready1 : (Decoder.option pkeInputPort.replyDecoder)

private def realPKEStateCodec : WordCodec RealPKEState := .ofDecoder decRealPKEState

private abbrev PKEProtoChan := (WordInterface.protocol pkePartyPort pkeNetPort).Channel

private def pkeProtocolPartyStep (E : WordPKEScheme)
    (x : PPTParam 2 × (PKEProtoChan × List Bool) × List Bool) :
    ProbComp (Option PKEOutput × RealPKEState) :=
  let q := pkePartyPort.queryDecoder.decode x.2.1.2
  let s := decRealPKEState.decode x.2.2
  if q.1 = 0 then
    match pkeInputEquiv q.2 with
    | .inl () => if s.keys.isNone && s.pending0.isNone then
        (fun ks => (none, { s with pending0 := some (realPend0Equiv.symm (.inl ks)) })) <$>
          E.keyGen x.1.secParam else pure (none, s)
    | .inr (.inl _) => pure (none, s)
    | .inr (.inr (.inl c)) => pure (none, if s.keys.isSome && s.pending0.isNone then
        { s with pending0 := some (realPend0Equiv.symm (.inr c)) } else s)
    | .inr (.inr (.inr ())) => pure (match s.ready0 with
        | none => none
        | some r => match realRdy0Equiv r with
          | .inl () => s.keys.map fun ks => pkeOutputEquiv.symm (.inl ks.1)
          | .inr c => s.keys.map fun ks =>
              pkeOutputEquiv.symm (.inr (.inr (E.decrypt x.1.secParam ks.2 c))), s)
  else
    match pkeInputEquiv q.2 with
    | .inr (.inl pm) => if s.pending1.isNone && E.validMsg x.1.secParam pm.2 then
        (fun c => (none, { s with pending1 := some c })) <$>
          E.encrypt x.1.secParam pm.1 pm.2 else pure (none, s)
    | .inr (.inr (.inr ())) => pure (s.ready1, s)
    | _ => pure (none, s)

private theorem realStateEquivs_poly :
    ComputableInPolyTime realPend0Equiv encRealPend0 (encSum (encProd encBits encBits) encBits) ∧
    ComputableInPolyTime realPend0Equiv.symm
      (encSum (encProd encBits encBits) encBits) encRealPend0 ∧
    ComputableInPolyTime realRdy0Equiv encRealRdy0 (encSum encUnit encBits) ∧
    ComputableInPolyTime realRdy0Equiv.symm (encSum encUnit encBits) encRealRdy0 ∧
    ComputableInPolyTime decRealPKEState.decode encBits encRealPKEState :=
  ⟨.of_eq fun _ => rfl, .of_eq fun x => by rcases x with _ | _ <;> rfl,
    .of_eq fun _ => rfl, .of_eq fun x => by rcases x with ⟨⟩ | _ <;> rfl,
    decRealPKEState.computableInPolyTime⟩

private theorem pkeProtocol_party_isPPT {E : WordPKEScheme} (hE : E.IsPPT)
    (hvalid : ComputableInPolyTime (fun p => E.validMsg p.1 p.2)
      (encProd encUnary encBits) encBool) :
    IsPPTOn (encHandlerCall (encPPTParam 2) (encFinite PKEProtoChan) encBits)
      (encProd encBits encBits)
      (fun x =>
        let q := pkePartyPort.queryDecoder.decode x.2.1.2
        let s := realPKEStateCodec.decode x.2.2
        (fun r => (pkePartyPort.reply r.1, realPKEStateCodec.enc r.2)) <$>
          Machine.closeProgram (((pkeProtocol E x.1.secParam x.1.corrupted).handle
            (.inl q)).run s)) := by
  have ⟨_, _, _, _, _, _, _⟩ := pkePortEquivs_poly
  have ⟨_, _, _, _, _⟩ := realStateEquivs_poly
  have ⟨_, _, _, _, _, _, h7, _, h9, _, _, _⟩ := pkeEquiv_symm_eq
  have ⟨_, _, _⟩ := hE
  have hstep : IsPPTOn (encHandlerCall (encPPTParam 2) (encFinite PKEProtoChan) encBits)
      (encProd pkePartyPort.reply encRealPKEState) (pkeProtocolPartyStep E) := by
    realize_ppt [pkeProtocolPartyStep, encHandlerCall, pkePartyPort, WordPort.party]
  refine (hstep.map ((ComputableInPolyTime.fst _ _).encoding_comp.prod
    (ComputableInPolyTime.snd _ _).encoding_comp)).congr fun x => ?_
  dsimp only [pkeProtocolPartyStep, pkeProtocol, realPKEStateCodec, StateT.run]
  by_cases h0 : (pkePartyPort.queryDecoder.decode x.2.1.2).1 = 0 <;>
    cases (pkePartyPort.queryDecoder.decode x.2.1.2).2 <;>
    simp only [h0, ↓reduceIte, pkeInputEquiv, Equiv.coe_fn_mk, encPKEInput_toSum] <;>
    (try split_ifs) <;>
    simp only [Machine.closeProgram_pure, Machine.closeProgram_bind, Machine.closeProgram_sample,
      ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_bind, PMF.map, Function.comp_def,
      realPend0Equiv, Equiv.coe_fn_symm_mk]
  rcases (decRealPKEState.decode x.2.2).ready0 with _ | (_ | _) <;>
    cases (decRealPKEState.decode x.2.2).keys <;>
    simp only [Machine.closeProgram_pure, ProbComp.eval_pure, realRdy0Equiv, Equiv.coe_fn_mk,
      h7, h9, Option.map]

private def pkeProtocolNetStep (q : PKENetQ) (s : RealPKEState) : RealPKEState :=
  match q with
  | .deliver0 => match s.pending0 with
    | some (.keyGen ks) => { s with keys := some ks, pending0 := none, ready0 := some .keyReady }
    | some (.decrypt c) => { s with pending0 := none, ready0 := some (.decrypt c) }
    | none => s
  | .deliver1 => match s.pending1 with
    | some c => { s with pending1 := none, ready1 := some (.ciphertext c) }
    | none => s

private def pkeProtocolNetStepEnc
    (x : PPTParam 2 × (PKEProtoChan × List Bool) × List Bool) : RealPKEState :=
  let s := decRealPKEState.decode x.2.2
  if pkeNetQEquiv (pkeNetPort.queryDecoder.decode x.2.1.2) then
    match s.pending1 with
    | none => s
    | some c => { s with pending1 := none, ready1 := some (pkeOutputEquiv.symm (.inr (.inl c))) }
  else
    match s.pending0 with
    | none => s
    | some p0 => match realPend0Equiv p0 with
      | .inl ks => { s with keys := some ks, pending0 := none
                            ready0 := some (realRdy0Equiv.symm (.inl ())) }
      | .inr c => { s with pending0 := none, ready0 := some (realRdy0Equiv.symm (.inr c)) }

private theorem pkeProtocol_net_poly :
    ComputableInPolyTime
      (fun x : PPTParam 2 × (PKEProtoChan × List Bool) × List Bool =>
        (pkeNetPort.reply (),
          realPKEStateCodec.enc (pkeProtocolNetStep (pkeNetPort.queryDecoder.decode x.2.1.2)
            (decRealPKEState.decode x.2.2))))
      (encHandlerCall (encPPTParam 2) (encFinite PKEProtoChan) encBits)
      (encProd encBits encBits) := by
  have ⟨_, _, _, _, _, _, _⟩ := pkePortEquivs_poly
  have ⟨_, _, _, _, _⟩ := realStateEquivs_poly
  have _ : ComputableInPolyTime pkeNetQEquiv pkeNetPort.query encBool := .of_eq fun _ => rfl
  have _ := pkeNetPort.queryDecoder.computableInPolyTime
  have hstep : ComputableInPolyTime pkeProtocolNetStepEnc
      (encHandlerCall (encPPTParam 2) (encFinite PKEProtoChan) encBits) encRealPKEState := by
    realize_ppt [pkeProtocolNetStepEnc, encHandlerCall]
  refine ((ComputableInPolyTime.const (pkeNetPort.reply ())).prod hstep.encoding_comp).of_enc_eq
    fun x => congrArg (encProd encBits encBits) ?_
  dsimp only [Function.comp_def, realPKEStateCodec, pkeProtocolNetStep, pkeProtocolNetStepEnc]
  cases pkeNetPort.queryDecoder.decode x.2.1.2 with
  | deliver0 => rcases (decRealPKEState.decode x.2.2).pending0 with _ | (_ | _) <;> rfl
  | deliver1 => rcases (decRealPKEState.decode x.2.2).pending1 with _ | _ <;> rfl

private theorem encRealPend0_len :
    (∀ ks, (encRealPend0 (.keyGen ks)).length = (encProd encBits encBits ks).length + 1) ∧
    (∀ c, (encRealPend0 (.decrypt c)).length = c.length + 1) :=
  ⟨fun ks => by
      change (false :: encProd encBits encBits ks).length = _
      simp only [List.length_cons],
    fun c => by change (true :: c).length = _; simp only [List.length_cons]⟩

private theorem encRealRdy0_len :
    (encRealRdy0 .keyReady).length = 1 ∧ ∀ c, (encRealRdy0 (.decrypt c)).length = c.length + 1 :=
  ⟨rfl, fun c => by change (true :: c).length = _; simp only [List.length_cons]⟩

private theorem pkeProtocol_preserve_party {E : WordPKEScheme} {cK dK cE dE : ℕ}
    (hK : ∀ κ ks, ks ∈ (E.keyGen κ).eval.support →
      (encProd encBits encBits ks).length ≤ cK * ((encUnary κ).length + 1) ^ dK)
    (hEnc : ∀ p c, c ∈ (E.encrypt p.1 p.2.1 p.2.2).eval.support →
      c.length ≤ cE * ((encKeyedInput encBits p).length + 1) ^ dE)
    (p : PPTParam 2) (w : List Bool) (s : RealPKEState) (y : Option PKEOutput × RealPKEState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((pkeProtocol E p.secParam p.corrupted).handle
        (.inl (pkePartyPort.queryDecoder.decode w))).run s))) :
    (encRealPKEState y.2).length ≤ (encRealPKEState s).length +
      (2 * cK * (p.secParam + 1) ^ dK +
        2 * cE * (2 * p.secParam + w.length + 5) ^ dE + 2 * w.length + 30) := by
  generalize hq : pkePartyPort.queryDecoder.decode w = q at hy
  rcases q with ⟨i, x⟩
  dsimp only [pkeProtocol, StateT.run] at hy
  by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] at hy
  · cases x with
    | keyGen =>
      dsimp only at hy
      split_ifs at hy with hc
      · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
          ProbOracleComp.support_sample] with ⟨ks, hks, rfl⟩
        have hkl : (encProd encBits encBits ks).length ≤ cK * (p.secParam + 1) ^ dK := by
          simpa [encUnary_apply, List.length_replicate] using hK p.secParam ks hks
        enc_len [encRealPKEState_apply, encRealPend0_len.1, mul_assoc 2 cK,
          Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).2] at hkl ⊢
      · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] with rfl
        exact Nat.le_add_right _ _
    | decrypt c =>
      dsimp only at hy
      split_ifs at hy with hc <;>
        supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] with rfl
      · have hcL := length_pkeParty_decrypt w c (by rw [hq])
        enc_len [encRealPKEState_apply, encRealPend0_len.2,
          Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).2]
      · exact Nat.le_add_right _ _
    | poll =>
      dsimp only at hy
      rcases hr0 : s.ready0 with _ | (_ | _) <;> rcases hk : s.keys with _ | ⟨pk, sk⟩ <;>
        supp_cases hy [hr0, hk, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] with rfl
      all_goals exact Nat.le_add_right _ _
    | encrypt _ _ =>
      supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] with rfl
      exact Nat.le_add_right _ _
  · cases x with
    | encrypt pk' m =>
      dsimp only at hy
      split_ifs at hy with hc
      · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
          ProbOracleComp.support_sample] with ⟨c, hcS, rfl⟩
        have hpm := length_pkeParty_encrypt w pk' m (by rw [hq])
        have hkin : (encKeyedInput encBits (p.secParam, pk', m)).length + 1 ≤
            2 * p.secParam + w.length + 5 := by enc_len [encKeyedInput] at hpm ⊢
        have hcL' : c.length ≤ cE * (2 * p.secParam + w.length + 5) ^ dE :=
          (hEnc (p.secParam, pk', m) c hcS).trans
            (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hkin dE))
        enc_len [encRealPKEState_apply, mul_assoc 2 cE,
          Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc).1] at hcL' ⊢
      · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] with rfl
        exact Nat.le_add_right _ _
    | poll | keyGen | decrypt _ =>
      supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] with rfl
      exact Nat.le_add_right _ _

private theorem pkeProtocol_preserve_net {E : WordPKEScheme}
    (p : PPTParam 2) (w : List Bool) (s : RealPKEState) (y : Unit × RealPKEState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((pkeProtocol E p.secParam p.corrupted).handle
        (.inr (pkeNetPort.queryDecoder.decode w))).run s))) :
    (encRealPKEState y.2).length ≤ (encRealPKEState s).length + 30 := by
  generalize pkeNetPort.queryDecoder.decode w = nq at hy
  cases nq with
  | deliver0 =>
    rcases hp0 : s.pending0 with _ | (ks | c) <;> supp_cases hy [pkeProtocol, StateT.run, hp0,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] with rfl
    · exact Nat.le_add_right _ _
    · enc_len [encRealPKEState_apply, encRealPend0_len.1, encRealRdy0_len.1, hp0]
    · enc_len [encRealPKEState_apply, encRealPend0_len.2, encRealRdy0_len.2, hp0]
  | deliver1 =>
    rcases hp1 : s.pending1 with _ | c <;> supp_cases hy [pkeProtocol, StateT.run, hp1,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] with rfl
    · exact Nat.le_add_right _ _
    · enc_len [encRealPKEState_apply, length_pkeOutput_ciphertext, hp1]

private theorem pkeProtocol_preserve {E : WordPKEScheme} {cK dK cE dE : ℕ}
    (hK : ∀ κ ks, ks ∈ (E.keyGen κ).eval.support →
      (encProd encBits encBits ks).length ≤ cK * ((encUnary κ).length + 1) ^ dK)
    (hEnc : ∀ p c, c ∈ (E.encrypt p.1 p.2.1 p.2.2).eval.support →
      c.length ≤ cE * ((encKeyedInput encBits p).length + 1) ^ dE)
    (p : PPTParam 2) (req : PKEProtoChan × List Bool) (s : RealPKEState)
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (pkeProtocol E) WordInterface.empty
      (WordInterface.protocol pkePartyPort pkeNetPort) (fun _ _ => realPKEStateCodec) p req
      (realPKEStateCodec.enc s))) :
    res.2.length ≤ (realPKEStateCodec.enc s).length +
      (2 * cK * (p.secParam + 1) ^ dK +
        2 * cE * (2 * p.secParam + req.2.length + 5) ^ dE + 2 * req.2.length + 30) := by
  supp_cases hres [wordHandle, realPKEStateCodec] with ⟨y, hy, rfl⟩
  rw [decRealPKEState.decode_enc] at hy
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact pkeProtocol_preserve_party hK hEnc p w s y hy
  · exact (pkeProtocol_preserve_net p w s y hy).trans (by dsimp only [realPKEStateCodec]; omega)

private noncomputable def pkeProtocolBranch (E : WordPKEScheme) :
    PKEProtoChan → PPTParam 2 × (PKEProtoChan × List Bool) × List Bool →
      FunctionOracleComp WordInterface.empty.Channel (List Bool × List Bool)
  | .inl (), x => ProbOracleComp.sample <|
      (fun r => (pkePartyPort.reply r.1, realPKEStateCodec.enc r.2)) <$>
        Machine.closeProgram
          (((pkeProtocol E x.1.secParam x.1.corrupted).handle
            (.inl (pkePartyPort.queryDecoder.decode x.2.1.2))).run
              (realPKEStateCodec.decode x.2.2))
  | .inr (), x => pure (pkeNetPort.reply (), realPKEStateCodec.enc <|
      pkeProtocolNetStep (pkeNetPort.queryDecoder.decode x.2.1.2)
        (decRealPKEState.decode x.2.2))

private theorem pkeProtocol_handle_congr (E : WordPKEScheme) {State : Type}
    (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (st : State)
    (x : PPTParam 2 × (PKEProtoChan × List Bool) × List Bool) :
    ProbOracleComp.runWith o (pkeProtocolBranch E x.2.1.1 x) st =
      ProbOracleComp.runWith o (wordHandle (pkeProtocol E) WordInterface.empty
        (WordInterface.protocol pkePartyPort pkeNetPort) (fun _ _ => realPKEStateCodec)
        x.1 x.2.1 x.2.2) st := by
  rcases x with ⟨p, ⟨u | u, w⟩, sw⟩ <;> cases u
  · dsimp only [pkeProtocolBranch, wordHandle, WordInterface.protocol, WordInterface.sum,
      WordInterface.net]
    rw [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, runWith_lowerWith_empty,
      Machine.closeEval, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
    rfl
  · dsimp only [pkeProtocolBranch, wordHandle, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, pkeProtocol, realPKEStateCodec, pkeProtocolNetStep, StateT.run]
    cases pkeNetPort.queryDecoder.decode w <;>
      [rcases (decRealPKEState.decode sw).pending0 with _ | (_ | _);
       rcases (decRealPKEState.decode sw).pending1 with _ | _] <;>
      (simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq]; rfl)

/-- The canonical UC public-key encryption protocol `pkeProtocol E` is uniform strict PPT whenever
`E.IsPPT` and `E.validMsg` is computable in polynomial time. -/
theorem pkeProtocol_isPPT {E : WordPKEScheme} (hE : E.IsPPT)
    (hvalid : ComputableInPolyTime (fun p => E.validMsg p.1 p.2)
      (encProd encUnary encBits) encBool) :
    (pkeProtocol E).IsPPT pkePartyPort pkeNetPort := by
  obtain ⟨cK, dK, hK⟩ := hE.keyGen.length_le
  obtain ⟨cE, dE, hEnc⟩ := hE.encrypt.length_le
  refine ⟨{
    codec := fun _ _ => realPKEStateCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (realPKEStateCodec.enc ⟨none, none, none, none, none⟩)).isPPTOn
    handle := (IsOraclePPTOn.finite_cases (tag := fun x => x.2.1.1) (branch := pkeProtocolBranch E)
      (by unfold encHandlerCall; fun_prop) fun
      | .inl () => (pkeProtocol_party_isPPT hE hvalid).isOraclePPTOn
      | .inr () => pkeProtocol_net_poly.isPPTOn.isOraclePPTOn).congr fun x _ o st =>
        pkeProtocol_handle_congr E o st x
    normalize := decRealPKEState.computableInPolyTime.encoding_comp.comp (.snd (encPPTParam 2) _)
    growth p w := 2 * cK * (p.secParam + 1) ^ dK +
      2 * cE * (2 * p.secParam + w.length + 5) ^ dE + 2 * w.length + 30
    growth_poly := by
      have _ : PolyBounded (fun p : PPTParam 2 × List Bool =>
          (encProd (encPPTParam 2) encBits p).length) (fun p => p.1.secParam) :=
        PolyBounded.self.mono fun ⟨_, _⟩ => by enc_len [encPPTParam_apply, encPPTParamFields]
      have _ : PolyBounded (fun p : PPTParam 2 × List Bool =>
          (encProd (encPPTParam 2) encBits p).length) (fun p => p.2.length) :=
        PolyBounded.self.mono fun ⟨_, _⟩ => by enc_len
      growth_poly
    preserve := pkeProtocol_preserve hK hEnc }⟩

end Cslib.Crypto.Protocols.UC
