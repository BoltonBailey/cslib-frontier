/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.SimStep
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork

/-!
# Strict-PPT Certificates for `fAuthGMW`-Hybrid Malicious GMW, `fsfe`, and Simulator

Certifies uniform strict-PPT word execution (`IdealFunctionality.IsPPT`, `HybridProtocol.IsPPT`,
`Protocol.IsPPT`, `Adversary.IsPPT`, and `Machine.IsReplyBounded`) for:
* the ideal SFE functionality `fsfe (MPC.circuitFunctionality n wIn wOut C)` over
  `sfePartyPort n wIn wOut` and `sfeBackPort n`;
* the bounded-capacity authenticated wire functionality `fAuthGMWBounded n M` over
  `authGMWPartyPort n` and `authGMWBackPort n`;
* the hybrid protocol `maliciousGMWAuthHybrid n wIn wOut C` and the bounded composed protocol
  `maliciousGMWAuthBoundedProtocol n wIn wOut C`;
* the straight-line simulator `maliciousGMWAuthSim n wIn wOut C` and its unrestricted
  `compSim` composition `compSim (maliciousGMWAuthSim n wIn wOut C) A` for every uniform
  strict-PPT real adversary `A`.

## Model boundary

Every certificate targets this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) for
*fixed* `(n, wIn, wOut, C)` and fixed `M`. Strict-PPT uniformity holds in `(κ, replyBound, Cset,
req, state)` at fixed `(n, wIn, wOut, C, M)` — not uniformly or `poly(n, wIn, wOut, |C|, M)` across
growing circuit families (remaining open under `#1212` / `#5285`), as the `encFinite`/`of_finite`
witnesses and `noncomputable` unary-rank `Decoder.finite` state codecs scale with `Nat.card _`.
Because `fAuthGMW` carries unbounded `ℕ`-indexed tables (`AuthGMWState`), honest-protocol
`Protocol.IsPPT` is certified for the capacity-matched finite-state equivalent
`maliciousGMWAuthBoundedProtocol` (whose `UC.exec` distribution equals `maliciousGMWAuthProtocol`
identically, proved in `MaliciousGMW.Realize`). Realizing `fAuthGMW` in the OT-hybrid model also
remains open under `#1212`. No equivalence with interactive Turing machine UC ([Canetti2020]) is
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwAuthComposeNetPort`: unrouted network word port for
  `maliciousGMWAuthProtocol`
  (`WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWIdealNetPort n)`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBoundedProtocol`: `compose (maliciousGMWAuthHybrid
  n wIn wOut C) (fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.fsfe_circuitFunctionality_isPPT`: strict-PPT certificate for
  `fsfe (MPC.circuitFunctionality n wIn wOut C)` at fixed `(n, wIn, wOut, C)`.
* `Cslib.Crypto.Protocols.UC.fAuthGMWBounded_isPPT`: strict-PPT certificate for
  `fAuthGMWBounded n M` at fixed `(n, M)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBoundedProtocol_isPPT`: strict-PPT certificates for
  the hybrid and composed GMW protocols at fixed `(n, wIn, wOut, C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWAuthSim`: strict-PPT simulator certificate
  and unrestricted `compSim` closure at fixed `(n, wIn, wOut, C)`.
* `Cslib.Crypto.Protocols.UC.fsfe_circuitFunctionality_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBoundedProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_isReplyBounded`: `Machine.IsReplyBounded`
  (existential `PolyBounded` reply-length bound in `(encPPTParam n p).length`, witnessed by a
  constant at fixed `(n, wOut)`) for the ideal protocol, hybrid, bounded composed protocol, and
  simulator.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Turing.MultiTapeTM Cslib.Probability

/-- Unrouted network word port of `maliciousGMWAuthProtocol` (hybrid `Unit` channel plus routed
`fAuthGMW` network port). -/
abbrev gmwAuthComposeNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWIdealNetPort n)

/-! ### Finiteness of the `fsfe` state -/

private theorem finite_sfeState (n wIn : ℕ) : Finite (SFEState n (BitString wIn)) :=
  Finite.of_equiv _ (port_equiv%
    (SFEState n (BitString wIn) ≃ (Fin n → Option (BitString wIn)) × (Fin n → Bool) × Bool)
    | ⟨ins, del, ab⟩ <=> (ins, del, ab)).symm

private noncomputable def mkFiniteIdealCert {n : ℕ} {In Out BackQ BackR : Type}
    {F : IdealFunctionality n In Out BackQ BackR} [Finite F.State] [Nonempty F.State]
    {party : WordPort (Fin n × In) (Option Out)} {back : WordPort BackQ BackR}
    (s₀ : F.State) (hinit : ∀ κ C, F.init κ C = pure s₀)
    (hIn : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep party (WordCodec.ofDecoder (Decoder.finite F.State))
        fun q => F.onInput q.1 q.2))
    (hBk : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep back (WordCodec.ofDecoder (Decoder.finite F.State))
        F.onBackdoor)) :
    F.PPTCertificate party back :=
  let dec := Decoder.finite F.State
  { stateCodec := WordCodec.ofDecoder dec
    init := (ComputableInPolyTime.const ((WordCodec.ofDecoder dec).enc s₀)).isPPTOn.congr fun p =>
      by simp [hinit p.1 p.2]
    onInput := hIn
    onBackdoor := hBk
    normalize := dec.computableInPolyTime.encoding_comp
    growth := fun _ => Nat.card F.State
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ _ _ =>
      (length_encFinite_lt (α := F.State) _).le.trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ _ _ =>
      (length_encFinite_lt (α := F.State) _).le.trans (Nat.le_add_left _ _) }

/-! ### Strict-PPT certificates for `fsfe (MPC.circuitFunctionality n wIn wOut C)` -/

private noncomputable def fsfeCircuitPPTCertificate (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).PPTCertificate
      (sfePartyPort n wIn wOut) (sfeBackPort n) :=
  have : Finite (SFEState n (BitString wIn)) := finite_sfeState n wIn
  have : Nonempty (SFEState n (BitString wIn)) := ⟨{}⟩
  have : Finite (fsfe (MPC.circuitFunctionality n wIn wOut C)).State := finite_sfeState n wIn
  have : Nonempty (fsfe (MPC.circuitFunctionality n wIn wOut C)).State := ⟨{}⟩
  have : Finite (SFEInput (BitString wIn)) := finite_sfeInput wIn
  have : Finite (SFEBackdoor n) := finite_sfeBackdoor n
  mkFiniteIdealCert {} (fun _ _ => rfl)
    (wordStep_pure_of_narrow_isPPT (sfePartyPort n wIn wOut) id id
      (fun q s => SFEState.input (MPC.circuitFunctionality n wIn wOut C) q.1 q.2 s)
      (sfePartyPort n wIn wOut).queryDecoder.computableInPolyTime fun _ _ => rfl)
    (wordStep_pure_of_narrow_isPPT (sfeBackPort n) id id SFEState.backdoor
      (sfeBackPort n).queryDecoder.computableInPolyTime fun _ _ => rfl)

/-- `fsfe (MPC.circuitFunctionality n wIn wOut C)` is uniform strict PPT over
`sfePartyPort n wIn wOut` and `sfeBackPort n` at fixed `(n, wIn, wOut, C)` (`[NeZero n]`), in the
static-corruption, pull-based word model (`#1212` / `#5285`; not uniform or `poly(|C|)` across
growing circuit families, and does not certify `poly(|C|)` circuit evaluation, as it uses
`ComputableInPolyTime.of_finite` / `noncomputable` unary-rank `Decoder.finite` witnesses scaling
with `Nat.card _`; not ITM UC [Canetti2020]). -/
theorem fsfe_circuitFunctionality_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).IsPPT
      (sfePartyPort n wIn wOut) (sfeBackPort n) :=
  ⟨fsfeCircuitPPTCertificate n wIn wOut C⟩

/-- `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`, witnessed by a constant at fixed `(n, wOut)`) for
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` on
`WordInterface.protocol (sfePartyPort n wIn wOut) (sfeBackPort n)`. -/
theorem fsfe_circuitFunctionality_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      WordInterface.empty
      (WordInterface.protocol (sfePartyPort n wIn wOut) (sfeBackPort n)) :=
  ⟨fun _ => max (wOut + 2) (4 * n + 8), PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => (length_sfePartyPort_reply_le n wIn wOut y.1).trans (le_max_left _ _)
    | .inr _ => (length_sfeBackPort_reply_le n y.1).trans (le_max_right _ _)⟩

/-! ### Strict-PPT certificates for `fAuthGMWBounded` -/

private noncomputable def fAuthGMWBoundedPPTCertificate (n M : ℕ) [NeZero n] :
    (fAuthGMWBounded n M).PPTCertificate (authGMWPartyPort n) (authGMWBackPort n) :=
  have : Finite (fAuthGMWBounded n M).State := finite_boundedAuthState n M
  have : Nonempty (fAuthGMWBounded n M).State := ⟨{}⟩
  mkFiniteIdealCert {} (fun _ _ => rfl)
    (fAuthGMWBounded_onInput_isPPT n M) (fAuthGMWBounded_onBackdoor_isPPT n M)

/-- `fAuthGMWBounded n M` is uniform strict PPT over `authGMWPartyPort n` and
`authGMWBackPort n` at fixed `(n, M)` (`[NeZero n]`), in the static-corruption, pull-based word
model (`#1212` / `#5285`; not uniform across growing circuit/capacity families, using
`ComputableInPolyTime.of_finite` / `noncomputable` unary-rank `Decoder.finite` witnesses scaling
with `Nat.card (BoundedAuthState n M)`; not ITM UC [Canetti2020]). -/
theorem fAuthGMWBounded_isPPT (n M : ℕ) [NeZero n] :
    (fAuthGMWBounded n M).IsPPT (authGMWPartyPort n) (authGMWBackPort n) :=
  ⟨fAuthGMWBoundedPPTCertificate n M⟩

private theorem fAuthGMWBounded_routed_isReplyBounded (n M : ℕ) [NeZero n] :
    Machine.IsReplyBounded
      (fun κ Cset => corruptRouter Cset ((fAuthGMWBounded n M).toProtocol κ Cset))
      WordInterface.empty
      (WordInterface.protocol (authGMWPartyPort n) (authGMWIdealNetPort n)) :=
  ⟨fun _ => 3 * n + 12, PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => (length_authGMWPartyPort_reply_le n y.1).trans (by
        dsimp only
        omega)
    | .inr _ => length_authGMWIdealNetPort_reply_le n y.1⟩

/-! ### Strict-PPT certificates for `maliciousGMWAuthHybrid` and `maliciousGMWAuthBoundedProtocol`
-/

private noncomputable def maliciousGMWAuthHybridCert (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    PPTCertificate (maliciousGMWAuthHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfePartyPort n wIn wOut)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) where
  codec _ _ := WordCodec.ofDecoder (Decoder.finite (Fin n → Bool))
  init := (ComputableInPolyTime.const
    ((WordCodec.ofDecoder (Decoder.finite (Fin n → Bool))).enc (fun _ => false))).isPPTOn
  handle := maliciousGMWAuthHybrid_handle_isOraclePPT n wIn wOut C
  normalize := WordCodec.computable_normalize_ofDecoder (Decoder.finite (Fin n → Bool))
  growth _ _ := Nat.card (Fin n → Bool)
  growth_poly := PolyBounded.const _
  preserve _ _ _ _ h := by
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact (length_encFinite_lt (α := Fin n → Bool) _).le.trans (Nat.le_add_left _ _)

/-- `maliciousGMWAuthHybrid n wIn wOut C` is uniform strict PPT over `sfePartyPort n wIn wOut`,
`WordPort.ofDecoder Decoder.unit Decoder.unit`, and `authGMWPartyPort n` at fixed
`(n, wIn, wOut, C)` (`[NeZero n]`), in the static-corruption, pull-based word model (`#1212` /
`#5285`; not uniform across growing circuit families, using `ComputableInPolyTime.of_finite` /
`noncomputable` unary-rank `Decoder.finite (Fin n → Bool)` witnesses scaling with `2 ^ n`; not ITM
UC [Canetti2020]). -/
theorem maliciousGMWAuthHybrid_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthHybrid n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWPartyPort n) :=
  ⟨maliciousGMWAuthHybridCert n wIn wOut C⟩

/-- `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`, witnessed by a constant at fixed `wOut`) for
`maliciousGMWAuthHybrid n wIn wOut C`. -/
theorem maliciousGMWAuthHybrid_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfePartyPort n wIn wOut)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) :=
  ⟨fun _ => wOut + 2, PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => length_sfePartyPort_reply_le n wIn wOut y.1
    | .inr () => by simp [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        WordPort.ofDecoder]⟩

/-- Bounded-capacity version of `maliciousGMWAuthProtocol n wIn wOut C` composing
`maliciousGMWAuthHybrid n wIn wOut C` with the bounded functionality
`(fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol`, having identical `UC.exec` law and a
direct finite-state `Protocol.IsPPT` certificate. -/
@[expose] def maliciousGMWAuthBoundedProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol

/-- `maliciousGMWAuthBoundedProtocol n wIn wOut C` is uniform strict PPT over
`sfePartyPort n wIn wOut` and `gmwAuthComposeNetPort n` at fixed `(n, wIn, wOut, C)`
(`[NeZero n]`), in the static-corruption, pull-based word model (`#1212` / `#5285`; not uniform
across growing circuit families, using `ComputableInPolyTime.of_finite` / `noncomputable`
unary-rank `Decoder.finite` witnesses scaling with `Nat.card _`; not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthBoundedProtocol_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthBoundedProtocol n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (gmwAuthComposeNetPort n) := by
  have : Finite (BoundedAuthState n (gmwCapVal n wIn wOut C)) :=
    finite_boundedAuthState n (gmwCapVal n wIn wOut C)
  have : Nonempty (BoundedAuthState n (gmwCapVal n wIn wOut C)) := ⟨{}⟩
  let certSub := (fAuthGMWBoundedPPTCertificate n (gmwCapVal n wIn wOut C)).toProtocol.routeCorrupt
    (WordPort.computable_partyIndex (authGMWInputPort n))
  refine ((maliciousGMWAuthHybridCert n wIn wOut C).hybridWrap
      (nq := authGMWIdealNetPort n)).isPPT_comp_of_replyBounded_boundedState certSub
    (fAuthGMWBounded_routed_isReplyBounded n (gmwCapVal n wIn wOut C))
    (fun _ => Nat.card (BoundedAuthState n (gmwCapVal n wIn wOut C)))
    (PolyBounded.const _) fun p q s y _ => ?_
  dsimp only [certSub, PPTCertificate.routeCorrupt, IdealFunctionality.PPTCertificate.toProtocol,
    fAuthGMWBoundedPPTCertificate, mkFiniteIdealCert]
  exact (length_encFinite_lt (α := BoundedAuthState n (gmwCapVal n wIn wOut C)) _).le.trans
    (le_max_left _ _)

/-- `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`, witnessed by a constant at fixed `(n, wOut)`) for
`maliciousGMWAuthBoundedProtocol n wIn wOut C`. -/
theorem maliciousGMWAuthBoundedProtocol_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthBoundedProtocol n wIn wOut C)
      WordInterface.empty
      (WordInterface.protocol (sfePartyPort n wIn wOut) (gmwAuthComposeNetPort n)) :=
  ⟨fun _ => max (wOut + 2) (3 * n + 13), PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => (length_sfePartyPort_reply_le n wIn wOut y.1).trans (le_max_left _ _)
    | .inr _ => le_trans (match y.1 with
        | .inl () => by simp [WordInterface.protocol, WordInterface.sum, WordInterface.net,
            gmwAuthComposeNetPort, WordPort.sum]
        | .inr rSub => Nat.succ_le_succ (length_authGMWIdealNetPort_reply_le n rSub))
      (le_max_right _ _)⟩

/-! ### Strict-PPT certificates for `maliciousGMWAuthSim` and arbitrary `compSim` -/

private noncomputable def maliciousGMWAuthSimCert (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    PPTCertificate (maliciousGMWAuthSim n wIn wOut C)
      (WordInterface.net (gmwAuthIdealNetPort n wIn wOut))
      (WordInterface.net (gmwAuthRealNetPort n wIn wOut)) :=
  let M := gmwCapVal n wIn wOut C
  have : Finite (BoundedAuthState n M) := finite_boundedAuthState n M
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  { codec _ _ := WordCodec.ofDecoder (Decoder.finite (BoundedAuthState n M))
    init := (ComputableInPolyTime.const
      ((WordCodec.ofDecoder (Decoder.finite (BoundedAuthState n M))).enc {})).isPPTOn
    handle := maliciousGMWAuthSim_handle_isOraclePPT n wIn wOut C
    normalize := WordCodec.computable_normalize_ofDecoder (Decoder.finite (BoundedAuthState n M))
    growth _ _ := Nat.card (BoundedAuthState n M)
    growth_poly := PolyBounded.const _
    preserve _ _ _ _ h := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      exact (length_encFinite_lt (α := BoundedAuthState n M) _).le.trans (Nat.le_add_left _ _) }

/-- `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`, witnessed by a constant at fixed `(n, wOut)`) for
`maliciousGMWAuthSim n wIn wOut C` at fixed `(n, wIn, wOut, C)` (`#1212`; static-corruption,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthSim_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthSim n wIn wOut C)
      (WordInterface.net (gmwAuthIdealNetPort n wIn wOut))
      (WordInterface.net (gmwAuthRealNetPort n wIn wOut)) :=
  ⟨fun _ => max wOut (3 * n) + 14, PolyBounded.const _, fun _ _ _ y _ =>
    length_gmwAuthRealNetPort_reply_le n wIn wOut y.1⟩

/-- `maliciousGMWAuthSim n wIn wOut C` is uniform strict PPT over `gmwAuthIdealNetPort n wIn wOut`
and `gmwAuthRealNetPort n wIn wOut` at fixed `(n, wIn, wOut, C)` (`[NeZero n]`), in the
static-corruption, pull-based word model (`#1212` / `#5285`; not uniform across growing circuit
families, using `ComputableInPolyTime.of_finite` / `noncomputable` unary-rank `Decoder.finite`
witnesses scaling with `Nat.card _`; not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthSim_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthSim n wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (gmwAuthRealNetPort n wIn wOut) :=
  ⟨maliciousGMWAuthSimCert n wIn wOut C⟩

/-- Composing `maliciousGMWAuthSim n wIn wOut C` with any uniform strict-PPT real adversary `A`
at fixed `(n, wIn, wOut, C)` (`[NeZero n]`) yields a uniform strict-PPT ideal adversary
`compSim (maliciousGMWAuthSim n wIn wOut C) A` with no admissibility condition on `A` (`#1212` /
`#5285`; static-corruption, pull-based word model, not uniform across growing circuit families as
`maliciousGMWAuthSim` uses `of_finite` / `noncomputable` unary-rank `Decoder.finite` witnesses
scaling with `Nat.card _`; not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_maliciousGMWAuthSim (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) Q R}
    (hA : A.IsPPT (gmwAuthRealNetPort n wIn wOut) ctl) :
    (compSim (maliciousGMWAuthSim n wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) ctl := by
  let M := gmwCapVal n wIn wOut C
  have : Finite (BoundedAuthState n M) := finite_boundedAuthState n M
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  obtain ⟨certA⟩ := hA
  refine certA.isPPT_comp_of_replyBounded_boundedState (maliciousGMWAuthSimCert n wIn wOut C)
    (maliciousGMWAuthSim_isReplyBounded n wIn wOut C)
    (fun _ => Nat.card (BoundedAuthState n M)) (PolyBounded.const _) fun p q s y _ => ?_
  dsimp only [maliciousGMWAuthSimCert]
  exact (length_encFinite_lt (α := BoundedAuthState n M) _).le.trans (le_max_left _ _)

end Cslib.Crypto.Protocols.UC

end
