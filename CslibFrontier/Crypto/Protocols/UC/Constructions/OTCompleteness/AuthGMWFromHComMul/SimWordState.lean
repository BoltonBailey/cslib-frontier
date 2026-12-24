/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Equiv
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.Ideal
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-State Simulator for 2-Party authGMW over `fHComMul`

Assembles the word-state straight-line simulator `authGMW2SimWord cap`
(`AuthGMWFromHComMul.SimWordState.Core`, #1212) for `authGMW2Protocol cap` against
`fAuthGMW 2 cap`: its exact execution equivalence with the abstract simulator `authGMW2Sim cap`
(`SimWordState.Equiv`), its oracle-PPT handler (`SimWordState.PolyTime`), and its additive
growth bounds (`SimWordState.Growth`) into a uniform strict-PPT certificate, so that downstream
UC composition obtains strict PPT for the simulator and for every composed ideal-world adversary
without re-proving it.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2SimWord_isPPT`: `authGMW2SimWord cap` is uniform strict
  PPT over `authGMWIdealNetPort 2` and `agmwRealNetPort` whenever `cap` is polynomial-time
  computable from unary `κ` to binary `encNat`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_authGMW2SimWord`: composing it with any
  `SteadyAdversaryAdmissible` real-world adversary over `agmwRealNetPort` is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.eval_exec_fAuthGMW2Word_authGMW2SimWord_eq`: running
  `authGMW2SimWord cap` against the word-state functionality `fAuthGMW2Word cap` is
  execution-equivalent to running `authGMW2Sim cap` against `fAuthGMW 2 cap`.

## Scope and guarantees

All statements live in this library's two-party, static-corruption, pull-based UC model. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2

private noncomputable def authGMW2SimWordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (authGMW2SimWord cap)
      (WordInterface.net (authGMWIdealNetPort 2)) (WordInterface.net agmwRealNetPort) :=
  have hc0 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∈ C))
      (encFinite (Finset (Fin 2))) encBool := .of_finite _
  have hc1 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((1 : Fin 2) ∈ C))
      (encFinite (Finset (Fin 2))) encBool := .of_finite _
  have hinit : ComputableInPolyTime
      (fun p : PPTParam 2 => AGMWSimWordState.init (cap p.secParam) p.corrupted)
      encP encAGMWSimWordState := by
    unfold encP
    realize_ppt [AGMWSimWordState.init, HComMulWordState.init, HComAndWordState.init,
      HCom2WordState.init, HComWordState.init]
  let g (_ : PPTParam 2) (w : List Bool) : ℕ :=
    2 ^ 16 * ((agmwRealNetPort.query (agmwRealNetPort.queryDecoder.decode w)).length + 1)
  have hg_poly : PolyBounded (fun pair : PPTParam 2 × List Bool =>
      (encProd encP encBits pair).length) (fun pair => g pair.1 pair.2) := by
    have hq := agmwRealNetPort.queryDecoder.computableInPolyTime
    dsimp only [g]
    growth_poly [encP, hq]
  { codec _ _ := WordCodec.ofDecoder agmwSimWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [authGMW2SimWord]
      simp only [map_pure]
      rfl
    handle := isOraclePPTOn_authGMW2SimWord_wordHandle hcap
    normalize := WordCodec.computable_normalize_ofDecoder agmwSimWordStateDecoder
    growth := g
    growth_poly := hg_poly
    preserve p req s _ hr := by
      simp only [wordHandle] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      change AGMWSimWordState at s
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (authGMWIdealNetPort 2)) p.replyBound
        (((authGMW2SimWord cap p.secParam p.corrupted).handle
          (agmwRealNetPort.queryDecoder.decode req.2)).run
          (agmwSimWordStateDecoder.decode (encAGMWSimWordState s)))) at hy
      rw [agmwSimWordStateDecoder.decode_enc] at hy
      exact (authGMW2SimWord_growth cap p.secParam p.corrupted p.replyBound _ s y hy).2 }

/-- Uniform strict-PPT certificate for `authGMW2SimWord cap` over `authGMWIdealNetPort 2` and
`agmwRealNetPort`, for any capacity function `cap` computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem authGMW2SimWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMW2SimWord cap).IsPPT (authGMWIdealNetPort 2) agmwRealNetPort :=
  ⟨authGMW2SimWordCertificate hcap⟩

/-- Composing `authGMW2SimWord cap` with any `SteadyAdversaryAdmissible` real-world adversary `A`
over `agmwRealNetPort` yields a uniform strict-PPT ideal-world adversary
`compSim (authGMW2SimWord cap) A` over `authGMWIdealNetPort 2` and `control`. -/
theorem isPPT_compSim_authGMW2SimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : SteadyAdversaryAdmissible agmwRealNetPort control A) :
    (compSim (authGMW2SimWord cap) A).IsPPT (authGMWIdealNetPort 2) control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  have hK : ComputableInPolyTime (fun _ : PPTParam 2 => 2 ^ 16) (encPPTParam 2) encUnary := by
    realize_ppt
  exact a.isPPT_comp_of_steady (authGMW2SimWordCertificate hcap) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) (fun _ => 2 ^ 16) hK fun p q s y hy =>
      authGMW2SimWord_growth cap p.secParam p.corrupted p.replyBound q s y hy

/-- Running the word-state simulator `authGMW2SimWord cap` against the word-state functionality
`fAuthGMW2Word cap` is execution-equivalent to running `authGMW2Sim cap` against
`fAuthGMW 2 cap`, for every static corruption set, environment, security parameter, and auxiliary
input. -/
theorem eval_exec_fAuthGMW2Word_authGMW2SimWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR) (κ : ℕ)
    (z : List Bool) :
    (exec (fAuthGMW2Word cap).toProtocol (authGMW2SimWord cap) C Z κ z).eval =
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z κ z).eval :=
  (eval_exec_fAuthGMW2Word_eq cap (authGMW2SimWord cap) C Z κ z).trans
    (eval_exec_authGMW2SimWord_eq cap C Z κ z)

-- Non-vacuity: the identity capacity meets the hypothesis of `authGMW2SimWord_isPPT` and
-- `isPPT_compSim_authGMW2SimWord` (instantiated at the dummy adversary), and simulator word states
-- round-trip through their total decoder.
private example (s : AGMWSimWordState) :
    (authGMW2SimWord fun κ => κ).IsPPT (authGMWIdealNetPort 2) agmwRealNetPort ∧
      (compSim (authGMW2SimWord fun κ => κ) (dummyAdversary 2 AGMWRealQ AGMWRealR)).IsPPT
        (authGMWIdealNetPort 2) agmwRealNetPort ∧
      agmwSimWordStateDecoder.decode (encAGMWSimWordState s) = s :=
  ⟨authGMW2SimWord_isPPT ComputableInPolyTime.unary_to_binary,
    isPPT_compSim_authGMW2SimWord ComputableInPolyTime.unary_to_binary
      (steadyAdversaryAdmissible_dummy 2 agmwRealNetPort),
    agmwSimWordStateDecoder.decode_enc s⟩

end Cslib.Crypto.Protocols.UC

end
