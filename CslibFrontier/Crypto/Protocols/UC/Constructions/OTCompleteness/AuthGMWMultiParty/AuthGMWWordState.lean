/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.HybridEquiv
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Bounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.NetPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.SubPPT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-State Counterparts and Uniform Strict-PPT Certificates for `n`-Party Authenticated GMW

Umbrella module supplying association-list word-state counterparts, exact UC execution
equivalences, certified binary word ports, and uniform strict-PPT certificates for both the
`n`-party ideal functionality `fAuthGMW n cap` and the `n`-party hybrid/composed protocol
`authGMWProtocol n cap` over `(fMultiHComWord n, pairwise fHComMulWord)` (#1212).

Publicly re-exported modules:
* `UC.Functionality.AuthGMW.WordState`: `fAuthGMWWord`, `eval_exec_fAuthGMWWord_eq`, and
  `fAuthGMWWord_isPPT` (reusing `authGMWPartyPort n` and `authGMWBackPort n`).
* `AuthGMWWordState.Ports`: `encAuthGMWSyncKind`, `encAuthGMWSyncKey`, `encAuthGMWNetQ`,
  `encAuthGMWNetR`, `authGMWNetPort`, `authGMWPairPartyPort`, `authGMWSubPartyPort`,
  `authGMWSubBackPort`, `authGMWSubNetPort`, `authGMWCompNetPort` (via `WordPort.hetMultiNet`),
  `authGMWRealNetPort`, and `length_authGMWNetPort_reply_le`.
* `AuthGMWWordState.Hybrid`: grouped word states (`AuthGMWWordState.{WireState,SacState,OpenState,
  PartyState,PubState,HybridState}`), `authGMWSubFamilyWord`, `authGMWHybridWord`, and
  `authGMWWordProtocol`.
* `AuthGMWWordState.HybridEquiv`: `AuthGMWWordState.map_netHandleWord`,
  `eval_exec_composeHetFamily_authGMWHybridWord_eq`, `eval_exec_authGMWSubFamilyWord_eq`, and
  `eval_exec_authGMWWordProtocol_eq`.

Internal oracle-PPT, subroutine-certificate, and growth/cost-bound submodules (`NetPPT`, `SubPPT`,
`Bounds`, together with `StateCodec` via their public imports) are imported privately.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWSubFamilyWord_isPPT`: uniform strict-PPT certificate
  (`Protocol.IsPPT`) for every subroutine session `j : Fin (pairCount n + 1)` of
  `authGMWSubFamilyWord n cap`.
* `Cslib.Crypto.Protocols.UC.authGMWHybridWord_isPPT`: uniform strict-PPT certificate
  (`HetMultiHybridProtocol.IsPPT`) for `authGMWHybridWord n cap` over
  `(authGMWPartyPort n, authGMWNetPort n, authGMWSubPartyPort n)`.
* `Cslib.Crypto.Protocols.UC.authGMWWordProtocol_isPPT`: uniform strict-PPT certificate
  (`Protocol.IsPPT`) for `authGMWWordProtocol n cap` over
  `(authGMWPartyPort n, authGMWCompNetPort n)`.

## Scope and guarantees

1. **Fixed party count `n ≥ 1`:** all strict-PPT certificates hold for every fixed `n : ℕ` with
   `[NeZero n]` (including `n = 1`, where `pairCount 1 = 0`, and `n = 2`, where `pairCount 2 = 1`)
   and every `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to binary `encNat`. The
   party count `n` is a constant, not a function of `κ`. At `n = 0`, `Fin 0 × AuthGMWInput 0` and
   `MultiHComBackdoor 0` are empty so no total word port exists, while all `eval_exec_*`
   equivalences still hold.
2. **Steady budget-local composition:** `authGMWHybridWord`'s additive encoded-state growth depends
   only on the decoded request length and `n` (never on `PPTParam.replyBound` or the current state),
   and its per-activation request cost is bounded solely by `n`, `κ`, and `cap κ` (via
   `PartyState.wireCmdAt`'s `inBounds` filter, even on off-image decoded states). Thus
   `authGMWWordProtocol_isPPT` composes via `PPTCertificate.hetMultiHybridWrap` and
   `StepPolyBounded.isPPT_comp` against the polynomially step-bounded certificate for
   `hetSessionRouter` built from `fMultiHComWord_isPPT` and
   `fHComMulWord_exists_linear_step_cert`.
3. **Model boundary:** only the word-state ideal functionality, protocol, and subroutine family are
   certified here; no word-state simulator or `Computational.EmulatesOn` theorem is proved in this
   module. `authGMWWordProtocol` preserves the intermediate idealizations documented in
   `AuthGMWProtocol.lean` (monolithic synchronous `finalizeWire`, `C.Nonempty`-gated `abort`, direct
   `C`-branching, implicit relay of `owner`'s `mpGMWPairLinIn` check, and shared `pub` sync and
   `openReady` transcript) in this library's static-corruption, pull-based word-port UC model. No
   equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability AuthGMWWordState

/-! ### Strict-PPT certificate for `authGMWHybridWord` -/

private noncomputable def authGMWHybridWordCert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (authGMWHybridWord n cap) (subIface n)
      (WordInterface.protocol (authGMWPartyPort n) (authGMWNetPort n)) :=
  .ofDecoder (hybridStateDecoder n) (authGMWPartyPort n) (authGMWNetPort n) {}
    (fun κ C => (authGMWHybridWord n cap κ C).handle)
    (fun κ q st =>
      let r := (st.party q.1).stepInput (cap κ) q.1 q.2
      (r.1, st.updParty q.1 r.2)) (hybridGrowthSlope n) (hybridGrowthConst n)
    (fun _ _ _ _ => rfl) (by have hstep := computable_partyStepInput n; realize_ppt)
    (oppt_netHandleWord n hcap) (fun κ q st => length_partyStep_hybrid_le (cap κ) q st)
    (fun p q st y hy =>
      length_netHandleWord_le p.secParam (cap p.secParam) p.replyBound p.corrupted q st y hy)

/-! ### Composed request-cost budget and public theorems -/

private noncomputable def compNetBudget (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (p : PPTParam n) (w : List Bool) : ℕ :=
  netCostBound n p.secParam (cap p.secParam) +
    ((authGMWCompNetPort n).query ((authGMWCompNetPort n).queryDecoder.decode w)).length + 1

private theorem computable_compNetBudget (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (fun x : PPTParam n × List Bool => compNetBudget n cap x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
  have hκ : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt
  have hmLen := ComputableInPolyTime.length_bits.comp
    ((computable_authGMWMultiCap n hcap).encoding_comp.comp hκ)
  have hpLen := ComputableInPolyTime.length_bits.comp
    ((computable_authGMWPairCap hcap).encoding_comp.comp hκ)
  have hqLen := ComputableInPolyTime.length_bits.comp
    ((authGMWCompNetPort n).queryDecoder.computableInPolyTime.encoding_comp.comp
      (.snd (encPPTParam n) encBits))
  dsimp only [Function.comp_def, authGMWMultiCap, authGMWPairCap] at hmLen hpLen hqLen
  realize_ppt [compNetBudget, netCostBound, singleQueryCostBound, slotLenBound]

/-- Every subroutine session `j : Fin (pairCount n + 1)` of `authGMWSubFamilyWord n cap` is uniform
strict PPT (`Protocol.IsPPT`) over `(authGMWSubPartyPort n j, authGMWSubBackPort n j)` for every
fixed `n ≥ 1` whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWSubFamilyWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (j : Fin (pairCount n + 1)) :
    (authGMWSubFamilyWord n cap j).IsPPT (authGMWSubPartyPort n j) (authGMWSubBackPort n j) :=
  let ⟨_, _, certs, _⟩ := subFamilyWord_exists_poly_cert n hcap
  ⟨certs j⟩

/-- `authGMWHybridWord n cap` is uniform strict PPT (`HetMultiHybridProtocol.IsPPT`) over
`(authGMWPartyPort n, authGMWNetPort n, authGMWSubPartyPort n)` for every fixed `n ≥ 1` whenever
`cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWHybridWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWHybridWord n cap).IsPPT
      (authGMWPartyPort n) (authGMWNetPort n) (authGMWSubPartyPort n) :=
  ⟨authGMWHybridWordCert n hcap⟩

/-- In the composed word-port UC model over `(authGMWPartyPort n, authGMWCompNetPort n)`,
`authGMWWordProtocol n cap` is uniform strict PPT (`Protocol.IsPPT`) for every fixed `n ≥ 1`
(including `n = 1` and `n = 2`) whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem authGMWWordProtocol_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWWordProtocol n cap).IsPPT (authGMWPartyPort n) (authGMWCompNetPort n) := by
  obtain ⟨_, _, _, hd⟩ := hetSessionRouterWord_exists_poly_cert n hcap
  let a := (authGMWHybridWordCert n hcap).hetMultiHybridWrap (authGMWSubNetPort n)
  have hsteady (p : PPTParam n) (b : ℕ) (w : List Bool) :
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w := by
    simp only [a, PPTCertificate.hetMultiHybridWrap_growth]
    exact Nat.le_refl _
  refine hd.isPPT_comp a hsteady (compNetBudget n cap) (computable_compNetBudget n hcap)
    fun p req s => isCostBounded_pkgMultiHybridWrap_handle (authGMWPartyPort n)
      (authGMWSubPartyPort n) (authGMWSubNetPort n) _ (authGMWCompNetPort n)
      (authGMWHybridWord n cap p.secParam p.corrupted) _ req s
      (fun _ => ?_) (fun nq _ _ => ?_) (fun j sq _ hq => ?_)
  · exact (by dsimp only [authGMWHybridWord, StateT.run]; split_ifs <;> exact .pure _ 0 :
      OracleComp.IsCostBounded _ _ 0).mono (Nat.zero_le _)
  · exact (isCostBounded_netHandleWord p.secParam (cap p.secParam) p.corrupted nq s).mono
      (by dsimp only [compNetBudget]; omega)
  · have hle : ((authGMWSubNetPort n j).query sq).length ≤
        ((authGMWCompNetPort n).query (.sub j sq)).length := by
      change _ ≤ (true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
        (j, (authGMWSubNetPort n j).query sq)).length
      enc_len
    dsimp only [compNetBudget]; rw [hq]; omega

end Cslib.Crypto.Protocols.UC

end
