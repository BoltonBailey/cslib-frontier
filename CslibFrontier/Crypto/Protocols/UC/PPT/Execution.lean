/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# Strict-PPT closure of adversary absorption and UC execution

This module proves that absorbing a reply-bounded strict-PPT adversary or hybrid protocol into a
strict-PPT environment preserves `Environment.IsPPT`, and that closed machine runs (`Machine.run`)
and full UC executions (`exec`) are uniform closed `IsPPT` programs in `(1^κ, z)`. All results in
this module are original library infrastructure (no cited result).

Because `exec_eq_exec_dummy` and `exec_dummyAdversary` reduce `exec π A C Z` to a closed run of
`corruptRouter C (π κ C)` against `absorbAdversary C A Z`, `isPPT_exec` requires no `Machine.comp`
certificate, call budget, or request-length bound.

Efficient corruption routing in `isPPT_exec`, `Environment.IsPPT.absorbHybrid`, and
`Environment.IsPPT.absorbHybrid_of_reachable` additionally requires the polynomial-time party-index
extraction hypothesis `ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
(encFinite (Fin n))`: on an arbitrary `party` port, an efficient decode-then-reencode round-trip
does not by itself imply efficient projection of the `Fin n` party index. See
`CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers` for this modelling note, and
`WordPort.computable_partyIndex` in `CslibFrontier.Crypto.Protocols.UC.WordInterface` for the
standard-port discharge when `party = WordPort.party input`.

## Main results

* `Cslib.Crypto.Protocols.UC.Environment.IsPPT.absorbAdversary` and
  `Cslib.Crypto.Protocols.UC.Environment.IsPPT.absorbAdversary_of_reachable`: absorbing a strict-PPT
  adversary (globally reply-bounded or under a reachable `Computational.ReplyCap`) into a strict-PPT
  environment preserves `Environment.IsPPT`.
* `Cslib.Crypto.Protocols.UC.Environment.IsPPT.absorbHybrid`: absorbing a reply-bounded
  strict-PPT hybrid protocol into a strict-PPT environment (`absorbHybrid`) preserves
  `Environment.IsPPT`.
* `Cslib.Crypto.Protocols.UC.Environment.IsPPT.absorbHybrid_of_reachable`: the wrapped parent's
  replies may instead satisfy an efficiently computable bound along this caller's executions.
* `Cslib.Crypto.Protocols.UC.Machine.isPPT_run_of_reachable`,
  `Cslib.Crypto.Protocols.UC.Machine.isPPT_run`,
  `Cslib.Crypto.Protocols.UC.Environment.IsPPT.isPPT_run` and
  `Cslib.Crypto.Protocols.UC.Environment.IsPPT.isPPT_run_of_reachable`: running a strict-PPT
  caller (over an arbitrary `WordInterface` or a UC `Environment`) against a closed strict-PPT
  machine family (under either a global reply bound or a reachable `Computational.ReplyCapOn` /
  `Computational.ReplyCap`) is `IsPPT encBool`.
* `Cslib.Crypto.Protocols.UC.isPPT_exec` and `Cslib.Crypto.Protocols.UC.isPPT_exec_of_reachable`:
  UC execution of a strict-PPT protocol, adversary, and environment (under either global reply
  bounds or reachable `Computational.ReplyCap`s on both interaction boundaries) is `IsPPT encBool`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Absorbing a strict-PPT adversary into a strict-PPT environment preserves `Environment.IsPPT`
under a caller-specific reachable reply cap. -/
theorem Environment.IsPPT.absorbAdversary_of_reachable
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {Z : Environment n In Out AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR}
    {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    (hZ : Z.IsPPT party adv) (hA : A.IsPPT net adv) (C : Finset (Fin n))
    (hcap : Computational.ReplyCap (fun κ set => liftAdversary (A κ set))
      (WordInterface.exec party net) party adv C Z) :
    (absorbAdversary C A Z).IsPPT party net :=
  let ⟨cap, hcapPoly, hreach⟩ := hcap
  hZ.link_of_reachable (hA.liftAdversary (party := party)) C cap hcapPoly hreach

/-- Running a reply-bounded strict-PPT adversary inside a strict-PPT environment (`absorbAdversary`)
preserves strict PPT (not Proposition 7 of [Canetti2020]). -/
theorem Environment.IsPPT.absorbAdversary
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {Z : Environment n In Out AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR}
    {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    (hZ : Z.IsPPT party adv) (hA : A.IsPPT net adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net adv))
    (C : Finset (Fin n)) :
    (absorbAdversary C A Z).IsPPT party net :=
  hZ.absorbAdversary_of_reachable hA C
    (Computational.ReplyCap.of_global Z C (hAR.liftRight (iL := WordInterface.net party)))

/-- Running a strict oracle-PPT caller over an arbitrary `WordInterface E` against a closed
strict-PPT machine family under a caller-specific reachable reply cap is PPT in `(1^κ, z)`. -/
theorem Machine.isPPT_run_of_reachable
    {n : ℕ} {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {Z : ℕ → List Bool → ProbOracleComp E Bool}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E}
    (hZ : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e : EnvParam => ProbOracleComp.lowerWith iE e.replyBound (Z e.secParam e.aux)))
    (hM : Machine.IsPPTFamily M WordInterface.empty iE)
    (C : Finset (Fin n))
    (hcap : Computational.ReplyCapOn M WordInterface.empty iE C Z) :
    Cslib.Probability.IsPPT encBool (fun κ z => (M κ C).run (Z κ z)) := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (⟨x.1, 0, x.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by
    have h0 : ComputableInPolyTime (fun _ : ℕ × List Bool => (0 : ℕ))
        (encProd encUnary encBits) encUnary := ComputableInPolyTime.const 0
    fun_prop
  refine (((Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ hM C cap hcapPoly
      hreach).isPPTOn_runEmptyOracle.preprocess hprep).congr fun x => ?_).isPPT
  refine congrArg ProbComp.eval ?_
  rw [ProbOracleComp.lowerWith, ProbOracleComp.run_simulate]
  exact congrArg (fun O => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin O)
    ((M x.1 C).link (Z x.1 x.2))) (funext fun q => q.elim)

/-- Running a strict oracle-PPT caller over an arbitrary `WordInterface E` against a closed,
reply-bounded strict-PPT machine family is PPT in `(1^κ, z)`. -/
theorem Machine.isPPT_run
    {n : ℕ} {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {Z : ℕ → List Bool → ProbOracleComp E Bool}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E}
    (hZ : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e : EnvParam => ProbOracleComp.lowerWith iE e.replyBound (Z e.secParam e.aux)))
    (hM : Machine.IsPPTFamily M WordInterface.empty iE)
    (hMR : Machine.IsReplyBounded M WordInterface.empty iE)
    (C : Finset (Fin n)) :
    Cslib.Probability.IsPPT encBool (fun κ z => (M κ C).run (Z κ z)) :=
  Machine.isPPT_run_of_reachable hZ hM C (Computational.ReplyCapOn.of_global Z C hMR)

/-- Running a strict-PPT environment against a closed strict-PPT machine family under a
caller-specific reachable reply cap is PPT in `(1^κ, z)`. -/
theorem Environment.IsPPT.isPPT_run_of_reachable
    {n : ℕ} {In Out AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty (execSpec n In Out AdvQ AdvR)}
    (hZ : Z.IsPPT party adv)
    (hM : Machine.IsPPTFamily M WordInterface.empty (WordInterface.exec party adv))
    (C : Finset (Fin n))
    (hcap : Computational.ReplyCap M WordInterface.empty party adv C Z) :
    Cslib.Probability.IsPPT encBool (fun κ z => (M κ C).run (Z κ z)) :=
  Machine.isPPT_run_of_reachable hZ hM C hcap

/-- Running a strict-PPT environment against a closed, reply-bounded strict-PPT machine family is
PPT in `(1^κ, z)`. -/
theorem Environment.IsPPT.isPPT_run
    {n : ℕ} {In Out AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty (execSpec n In Out AdvQ AdvR)}
    (hZ : Z.IsPPT party adv)
    (hM : Machine.IsPPTFamily M WordInterface.empty (WordInterface.exec party adv))
    (hMR : Machine.IsReplyBounded M WordInterface.empty (WordInterface.exec party adv))
    (C : Finset (Fin n)) :
    Cslib.Probability.IsPPT encBool (fun κ z => (M κ C).run (Z κ z)) :=
  Machine.isPPT_run hZ hM hMR C

/-- The untruncated UC execution of a strict-PPT protocol, adversary, and environment is strict PPT
in `(1^κ, z)` whenever both the adversary–environment link and the
routed-protocol–absorbed-environment link carry reachable `Computational.ReplyCap`s. -/
theorem isPPT_exec_of_reachable
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : π.IsPPT party net)
    (hA : A.IsPPT (WordPort.sum party net) adv)
    (hZ : Z.IsPPT party adv) (C : Finset (Fin n))
    (capA : Computational.ReplyCap (fun κ set => liftAdversary (A κ set))
      (WordInterface.exec party (WordPort.sum party net)) party adv C Z)
    (capπ : Computational.ReplyCap (fun κ set => corruptRouter set (π κ set))
      WordInterface.empty party (WordPort.sum party net) C (absorbAdversary C A Z)) :
    IsPPT encBool (fun κ z => exec π A C Z κ z) :=
  ((hZ.absorbAdversary_of_reachable hA C capA).isPPT_run_of_reachable
    (hπ.corruptRouter hparty) C capπ).congr
    fun κ z => by rw [exec_eq_exec_dummy, exec_dummyAdversary]

/-- The UC execution of a strict-PPT protocol, adversary and environment, whose protocol and
adversary replies are polynomially bounded in the activation parameter, is PPT in `(1^κ, z)` (not
Proposition 7 of [Canetti2020]). Efficient corruption routing requires `hparty` (polynomial-time
party-index extraction from encoded party requests, not implied by decode-then-reencode alone); see
`CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers` for the modelling note and
`WordPort.computable_partyIndex` in `CslibFrontier.Crypto.Protocols.UC.WordInterface` for the
standard-port discharge. -/
theorem isPPT_exec
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : π.IsPPT party net)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol party net))
    (hA : A.IsPPT (WordPort.sum party net) adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net (WordPort.sum party net))
      (WordInterface.net adv))
    (hZ : Z.IsPPT party adv) (C : Finset (Fin n)) :
    IsPPT encBool (fun κ z => exec π A C Z κ z) :=
  isPPT_exec_of_reachable hparty hπ hA hZ C
    (Computational.ReplyCap.of_global Z C (hAR.liftRight (iL := WordInterface.net party)))
    (Computational.ReplyCap.of_global (absorbAdversary C A Z) C hπR.routeCorrupt)

/-- The subroutine's environment `absorbHybrid C ρ Z` is strict PPT for a reply-bounded strict-PPT
hybrid protocol and a strict-PPT environment of `ρ^σ`. Efficient corruption routing requires
`hparty` (polynomial-time party-index extraction from encoded party requests, not implied by
decode-then-reencode alone); see `CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers` for the modelling
note and `WordPort.computable_partyIndex` in `CslibFrontier.Crypto.Protocols.UC.WordInterface` for
the standard-port discharge. -/
theorem Environment.IsPPT.absorbHybrid
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq))))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net subParty) (WordInterface.protocol party net))
    (C : Finset (Fin n)) :
    (absorbHybrid C ρ Z).IsPPT subParty (WordPort.sum subParty nq) :=
  hZ.link ((hρ.hybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt hparty)
    (hρR.hybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt C

/-- The subroutine's environment is strict PPT when the outer caller has a polynomial-time
computable cap on the wrapped parent's replies along all supported executions, for every stateful
imported function oracle. As in `absorbHybrid`, efficient corruption routing requires `hparty`
(polynomial-time party-index extraction from encoded party requests, discharged for
`WordPort.party input` by `WordPort.computable_partyIndex` in
`CslibFrontier.Crypto.Protocols.UC.WordInterface`). -/
theorem Environment.IsPPT.absorbHybrid_of_reachable
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq))))
    (hρ : ρ.IsPPT party net subParty)
    (C : Finset (Fin n)) (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hreach : ∀ (e : EnvParam) (State : Type)
      (oracle : (WordInterface.exec subParty (WordPort.sum subParty nq)).Channel ×
        List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (ρ e.secParam C).State), s0 ∈ (ρ e.secParam C).init.eval.support →
      RepliesFitOn (routeCorrupt C (hybridWrap (ρ e.secParam C)))
        (WordInterface.exec subParty (WordPort.sum subParty nq))
        (WordInterface.exec party
          (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq))))
        e.replyBound (cap e) oracle (Z e.secParam e.aux) s0 sO) :
    (UC.absorbHybrid C ρ Z).IsPPT subParty (WordPort.sum subParty nq) :=
  hZ.link_of_reachable ((hρ.hybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt hparty)
    C cap hcap hreach

end Cslib.Crypto.Protocols.UC
