/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.NetPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds

/-!
# Strict-PPT Certificates for Pairwise `fHCom2Word` Subroutines and `sessionRouter`

Subroutine-side strict-PPT certificates for `AuthGMWMultiParty.MultiHComProtocolWord` (#1212),
instantiating the pair-embedding, corruption-routing and parallel-family lemmas for
`StepPolyBounded` from `UC.PPT.StepBounds`.

All declarations live in `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord` in this library's
fixed-`n`, static-corruption, pull-based word-port UC model; no equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.sessionIface`: `SSP.depSessionInterface` for the
  `pairCount n` statically routed pairwise `fHCom2Word` sessions.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.pairSubsWord_exists_poly_cert`: step-bounded
  certificates for the embedded pairwise sessions `multiHComPairSubsWord n cap e`.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.sessionRouterWord_exists_poly_cert`: step-bounded
  certificate for `sessionRouter` over `multiHComPairSubsWord n cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

open Turing.MultiTapeTM Cslib.Probability

/-- Finite-channel word interface exported by `sessionRouter` over the `pairCount n` statically
routed pairwise `fHCom2Word` sessions. -/
abbrev sessionIface (n : ℕ) [NeZero n] :=
  SSP.depSessionInterface fun _ : Fin (pairCount n) =>
    WordInterface.exec (hcomIn.party (n := n)) (multiHComSubNetPort n)

/-- The embedded pairwise `fHCom2Word` sessions have certificates with a common polynomial per-step
bound. -/
theorem pairSubsWord_exists_poly_cert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ (c d : ℕ) (certs : (e : Fin (pairCount n)) →
      PPTCertificate (multiHComPairSubsWord n cap e) WordInterface.empty
        (WordInterface.protocol (hcomIn.party (n := n)) hcom2BackPort)),
      ∀ e, StepPolyBounded (certs e) c d := by
  obtain ⟨_, _, cert, h⟩ := StepPolyBounded.exists_ideal (cR := 8)
    (fHCom2Word_isPPT (computable_multiHComPairCap n hcap))
    (fun i x s y hy => by
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      have hx : (encHComInput x).length ≤ (hcomPartyPort.query (i, x)).length := by
        change _ ≤ (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length
        rw [length_encProd]
        exact Nat.le_add_left _ _
      exact (length_encHCom2WordState_reply_stepInput_le i x s).trans (by omega))
    (fun bq s y hy => by
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      refine (length_encHCom2WordState_reply_stepBackdoor_le bq s).trans ?_
      change _ ≤ 8 * ((encHCom2Backdoor bq).length + 1)
      omega)
  exact ⟨_, _, fun e => cert.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e),
    fun e => h.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩

/-- The parallel `sessionRouter` over `multiHComPairSubsWord n cap` has a certificate with a
polynomial per-step bound (valid for all `n ≥ 1`, including `n = 1` where `pairCount 1 = 0`). -/
theorem sessionRouterWord_exists_poly_cert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ (c d : ℕ) (cert : PPTCertificate
      (fun κ C => sessionRouter C fun e => multiHComPairSubsWord n cap e κ C)
      WordInterface.empty (sessionIface n)), StepPolyBounded cert c d :=
  let ⟨_, _, _, h⟩ := pairSubsWord_exists_poly_cert n hcap
  ⟨_, _, _, .parFinDep fun e => (h e).routeCorrupt⟩

end Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

end
