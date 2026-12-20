/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerComparison

/-!
# The signature protocol realizes the signature functionality

Let `S` be a signature scheme over bit strings that is existentially unforgeable under
chosen-message attack (`Cslib.Crypto.WordSignatureScheme.EUFCMA`). Then the signature protocol
`sigProtocol S` emulates the signature functionality `fsig.toProtocol` from `sigSource S ctl` to
`sigTarget Q R`, in the computational sense of `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`,
with the simulator `sigSim S` composed with the adversary. Every tester admitted by
`sigSource S ctl` carries a polynomial-time adversary reply cap (`Computational.AdversaryCap`) and
`Computational.ProtocolCap` for the absorbed environment `absorbAdversary C A Z`. Unforgeability is
the only assumption on `S`.

This is the direction from unforgeability to realization of the equivalence between the signature
functionality and unforgeability under chosen-message attack ([Canetti2004], August 15, 2004
revision, Sections 2.2 and 2.3, Theorem 2), stated for the execution model of this library:
two parties, static corruption, strict polynomial time on words, and the additional tester
predicate above. Section 2.3, Theorem 2 of [Canetti2004] uses the paper's interactive Turing
machine model and does not impose that tester predicate; the library's converse for the same
profiles has already landed in #9445, while the original-model equivalence remains open
(#5293, #8377).

## Main results

* `Cslib.Crypto.Protocols.UC.sig_witness`: for every eligible adversary `A`, the adversary
  `compSim (sigSim S) A` is a witness of the emulation.
* `Cslib.Crypto.Protocols.UC.sig_emulatesOn`: `sigProtocol S` emulates `fsig.toProtocol` from
  the profile `sigSource S ctl` to the profile `sigTarget Q R`.
* `Cslib.Crypto.Protocols.UC.sig_dummy_witness`: for the dummy adversary, the simulator `sigSim S`
  itself is a witness.
* `Cslib.Crypto.Protocols.UC.sig_close` (shared step invoked by `sig_witness` and
  `sig_dummy_witness`): when the absorbed environment `absorbAdversary C A Z` is strict polynomial
  time and satisfies `Computational.ProtocolCap`, the real and ideal executions are computationally
  close.

## The proof

When the signer is corrupted, the two executions have the same output distribution
(`eval_exec_sigProtocol_of_mem`). Otherwise the distinguishing advantage of an environment is at
most the success probability of the forger `ucForger` (`advantage_sigProtocol_le_eufCma`). That
forger wins exactly as often as its signing-oracle-cut wrapper `ucCutForger`
(`eval_eufCmaGame_ucCutForger`), which is strict polynomial time (`isOraclePPT_ucCutForger`), so
the advantage is negligible by unforgeability.

## Where `ProtocolCap` enters

A test accepted by `sigSource` carries `Computational.ProtocolCap`: a polynomial-time computable
cap on the encoded replies that the corruption-routed signature protocol gives to the environment
that runs the adversary internally. The cap is used twice. It is the cut and the cap of
`sigCutForger`, which makes that forger strict polynomial time whatever the length of the
signatures of `S`. And it is the hypothesis under which the two forgers win equally often. The
condition is on `S` and the environment together and is part of the profile; the theorems assume
nothing about `S` beyond unforgeability.

## Scope

As documented in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean`, a corrupted
signer (`0 ∈ C`) is controlled only through its inputs (with the key pair sealed inside
`sigResource S`): it neither learns the secret key nor chooses the public key.

The library's converse for the same `sigSource` and `sigTarget` profiles (from emulation to
unforgeability) has already landed in #9445
(`CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Converse`).
The equivalence in the interactive Turing machine model of [Canetti2004], without the additional
`sigSource` tester predicate, remains open (#5293, #8377).

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision (Cryptology ePrint Archive, Report 2003/239), Sections 2.2 and 2.3,
  Theorem 2: a signature scheme realizes the signature functionality if and only if it is
  existentially unforgeable under chosen-message attack.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Library theorem (not the cited result, which is stated in another model): the executions of
the signature protocol with an adversary `A` and of `fsig` with the simulator composed with `A`
are close when the constructed composite `absorbAdversary C A Z` is strict polynomial time (`hZ`)
and has capped protocol replies (`Computational.ProtocolCap`). The endpoints discharge `hZ` for
eligible adversaries (`sig_witness` via `IsPPT.link_of_reachable`, and `sig_dummy_witness` via
`absorbAdversary_dummy`). With a corrupted signer the two executions have the same output
distribution; otherwise the advantage is at most the success probability of `ucForger`, which
equals that of its strict oracle polynomial-time wrapper `ucCutForger` at the cap. -/
theorem sig_close (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hZ : (absorbAdversary C A Z).IsPPT sigPartyPort sigRealNetPort)
    (hfit : Computational.ProtocolCap sigPartyPort sigTickPort (sigProtocol S) A C Z) :
    Computational.Close (exec (sigProtocol S) A C Z)
      (exec fsig.toProtocol (compSim (sigSim S) A) C Z) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact Computational.Close.of_eval_eq (eval_exec_sigProtocol_of_mem S A h0 Z)
  · obtain ⟨cap, hcap, fit⟩ := hfit
    intro draw hdraw
    refine negligible_of_le
      (hS.negligible _ (isOraclePPT_ucCutForger S C hZ hdraw hcap hcap)) fun κ => ?_
    exact (advantage_sigProtocol_le_eufCma S A h0 Z draw κ).trans
      (le_of_eq (congrArg Game.succProbability
        (eval_eufCmaGame_ucCutForger S C _ draw cap fit κ)))

/-- Library construction (not the cited theorem, which is stated in another model): for a
signature scheme `S` that is existentially unforgeable under chosen-message attack and an
adversary `A` that is eligible for the profile `sigSource S ctl`, the simulator `sigSim S`
composed with `A` is a witness that `sigProtocol S` emulates `fsig.toProtocol`. It is eligible
for `sigTarget Q R`, every accepted test of `A` is an accepted test of it, and on every accepted
test the two executions are computationally close. Unforgeability is the only assumption on `S`.

This is the direction from unforgeability to realization of [Canetti2004] (August 15, 2004
revision, Section 2.3, Theorem 2) in the execution model of this library; the paper's ITM model
does not use the additional `sigSource` tester predicate (an adversary reply cap and
`Computational.ProtocolCap` for the absorbed environment). -/
theorem sig_witness (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type} (ctl : WordPort Q R)
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (hA : (sigSource S ctl).Eligible ctl A) :
    Computational.Witness sigPartyPort ctl (sigSource S ctl) (sigTarget Q R)
      (sigProtocol S) fsig.toProtocol A (compSim (sigSim S) A) where
  eligible := ⟨compSim_sigSim_isPPT S hA.1, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h :=
    sig_close S hS A C Z (h.1.absorbAdversary_of_reachable hA.1 C h.2.1) h.2.2

/-- Library construction (not the cited theorem, which is stated in another model): for a
signature scheme `S` that is existentially unforgeable under chosen-message attack, the signature
protocol `sigProtocol S` emulates the signature functionality `fsig.toProtocol`, from the profile
`sigSource S ctl` to the profile `sigTarget Q R`, at every control port `ctl`. Every tester
admitted by `sigSource S ctl` carries a polynomial-time adversary reply cap and
`Computational.ProtocolCap` for `sigProtocol S`. Every eligible adversary has a simulator, namely
`sigSim S` composed with it (`sig_witness`), with unforgeability as the only assumption on `S`.

Corresponds to the sufficiency direction of [Canetti2004] (August 15, 2004 revision, Section 2.3,
Theorem 2), which uses the paper's ITM model without this additional tester predicate. The
library's converse for the same profiles landed in #9445; the original-model equivalence remains
open (#5293, #8377). -/
theorem sig_emulatesOn (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (ctl : WordPort Q R) :
    Computational.EmulatesOn sigPartyPort ctl (sigSource S ctl) (sigTarget Q R)
      (sigProtocol S) fsig.toProtocol :=
  fun A hA => ⟨_, sig_witness S hS ctl A hA⟩

/-- Library construction (not the cited theorem, which is stated in another model): for a
signature scheme `S` that is existentially unforgeable under chosen-message attack, the simulator
`sigSim S` itself is a witness that `sigProtocol S` emulates `fsig.toProtocol` against the dummy
adversary, at the control port `sigRealNetPort`. The environment of an accepted test is strict
polynomial time and its protocol replies are capped (`Computational.ProtocolCap`). Unforgeability
is the only assumption on `S`. -/
theorem sig_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Computational.Witness sigPartyPort sigRealNetPort (sigSource S sigRealNetPort)
      (sigTarget _ _) (sigProtocol S) fsig.toProtocol (dummyAdversary 2 _ _) (sigSim S) where
  eligible := ⟨⟨sigSimCertificate S⟩, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h := by
    obtain ⟨hZ, -, hfit⟩ := h
    have hexec : exec fsig.toProtocol (compSim (sigSim S) (dummyAdversary 2 _ _)) C Z =
        exec fsig.toProtocol (sigSim S) C Z := by
      funext κ z
      rw [exec_compSim, absorbAdversary_dummy]
    have hclose := sig_close S hS (dummyAdversary 2 _ _) C Z
      (by simpa only [absorbAdversary_dummy] using hZ) hfit
    rwa [hexec] at hclose

end Cslib.Crypto.Protocols.UC
