/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.StateCodec
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds

/-!
# Strict-PPT Certificates for `authGMWSubFamilyWord` and Its `hetSessionRouter`

Subroutine-side strict-PPT certificates for `AuthGMWMultiParty.AuthGMWWordState` (#1212),
instantiating the pair-embedding, corruption-routing and parallel-family lemmas for
`StepPolyBounded` from `UC.PPT.StepBounds` at `(fMultiHComWord, pairwise fHComMulWord)`.

All declarations live in `Cslib.Crypto.Protocols.UC.AuthGMWWordState` in this library's fixed-`n`,
static-corruption, pull-based word-port UC model; no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.subFamilyWord_exists_poly_cert`: step-bounded
  certificates for every subroutine session of `authGMWSubFamilyWord n cap`.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.hetSessionRouterWord_exists_poly_cert`: step-bounded
  certificate for `hetSessionRouter` over `authGMWSubFamilyWord n cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWWordState

open Turing.MultiTapeTM Cslib.Probability

/-- The subroutine sessions of `authGMWSubFamilyWord n cap` have certificates with a common
polynomial per-step bound. -/
theorem subFamilyWord_exists_poly_cert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ (c d : ℕ) (certs : (j : Fin (pairCount n + 1)) →
      PPTCertificate (authGMWSubFamilyWord n cap j) WordInterface.empty
        (WordInterface.protocol (authGMWSubPartyPort n j) (authGMWSubBackPort n j))),
      ∀ j, StepPolyBounded (certs j) c d := by
  obtain ⟨c₀, d₀, cert₀, h₀⟩ := StepPolyBounded.exists_ideal (cR := 6)
    (fMultiHComWord_isPPT n (computable_authGMWMultiCap n hcap))
    (fun i x s y hy => by
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      have hfst : (s.stepInput i x).1 = ((s.toMultiHComState n).stepInput i x).1 :=
        congrArg Prod.fst (s.stepInput_toMultiHComState i x)
      have hr := length_reply_multiHComPartyPort_le i x (s.toMultiHComState n)
      change ((multiHComPartyPort n).reply (s.stepInput i x).1).length ≤
        6 * (((multiHComPartyPort n).query (i, x)).length + 1)
      rw [hfst]; omega)
    (fun bq s y hy => by
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      have hfst : (s.stepBackdoor bq).1 = ((s.toMultiHComState n).stepBackdoor bq).1 :=
        congrArg Prod.fst (s.stepBackdoor_toMultiHComState bq)
      have hr := length_reply_multiHComBackPort_le bq (s.toMultiHComState n)
      rw [hfst]; omega)
  obtain ⟨cert₁, h₁⟩ := fHComMulWord_exists_linear_step_cert (computable_authGMWPairCap hcap)
  have hlin (a b : ℕ) : a + (64 * b + 256) ≤ a + 256 * (b + 1) ^ 1 := by rw [pow_one]; omega
  have h₁' : StepPolyBounded cert₁ 256 1 := fun p q s y hy =>
    (h₁ p q s y hy).imp (·.trans (hlin _ _)) (·.trans (hlin _ _))
  exact ⟨c₀ + 256 * 3 ^ 1, d₀ + 1,
    Fin.cases cert₀ fun e => cert₁.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e),
    Fin.cases (h₀.mono (Nat.le_add_right _ _) (Nat.le_succ _)) fun e =>
      (h₁'.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)).mono
        (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩

/-- The parallel `hetSessionRouter` over `authGMWSubFamilyWord n cap` has a certificate with a
polynomial per-step bound (valid for all `n ≥ 1`, including `n = 1` where `pairCount 1 = 0`). -/
theorem hetSessionRouterWord_exists_poly_cert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ (c d : ℕ) (cert : PPTCertificate
      (fun κ C => hetSessionRouter C fun j => authGMWSubFamilyWord n cap j κ C)
      WordInterface.empty (SSP.depSessionInterface fun j : Fin (pairCount n + 1) =>
        WordInterface.exec (authGMWSubPartyPort n j) (authGMWSubNetPort n j))),
      StepPolyBounded cert c d := by
  obtain ⟨c, d, certs, h⟩ := subFamilyWord_exists_poly_cert n hcap
  have hroute : ∀ j, ∃ cert : PPTCertificate
      (fun κ C => corruptRouter C (authGMWSubFamilyWord n cap j κ C)) WordInterface.empty
      (WordInterface.exec (authGMWSubPartyPort n j) (authGMWSubNetPort n j)),
      StepPolyBounded cert (c + 1) (d + 1) :=
    Fin.cases ⟨_, (h 0).routeCorrupt (inPort := multiHComIn n)⟩ fun e =>
      ⟨_, (h e.succ).routeCorrupt (inPort := hcomMulIn)⟩
  choose routed hrouted using hroute
  exact ⟨_, _, parFinDepCert routed, .parFinDep hrouted⟩

end Cslib.Crypto.Protocols.UC.AuthGMWWordState

end
