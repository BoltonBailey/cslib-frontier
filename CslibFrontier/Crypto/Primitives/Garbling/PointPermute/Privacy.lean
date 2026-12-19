/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Reduction
public import CslibFrontier.Crypto.Primitives.Garbling.Asymptotic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.Negligible

/-!
# Point-and-permute garbling is simulation private

The point-and-permute scheme `PointPermute.scheme family`, with masks from the label function of
a pseudorandom function `family`, is `prv.sim` secure with topology side information (`phiTopo`):
`PseudorandomFunction.prvSim_pointPermute`. The simulator is `PointPermute.simWord`, which does not
depend on the adversary, so the proof gives more than the definition asks
(`PseudorandomFunction.negligible_prvSimAdvantage_simWord`): one PPT simulator whose advantage
against every uniform strict PPT adversary is negligible.

The proof bounds the adversary's chosen circuits by a polynomial `P k` in the parameter, read from
the length bound of its choice stage. At every parameter with `8 P k ≤ 2 ^ k`, which holds from
some parameter on, the advantage is exactly `dyadicSize (P k)` times the label advantage of the
certified reduction `prvSimReduction` (`prvSimAdvantage_simWord_eq`), which is negligible by
`PseudorandomFunction.indistinguishable_label`.

This is this library's theorem about its variant of `Garble1` of [BellareHoangRogaway2012]; see
`CslibFrontier.Crypto.Primitives.Garbling.PointPermute` for the differences of the scheme. That
paper proves `prv.ind` over `Φ_topo` for `Garble1` under a secure dual-key cipher (Theorem 10,
§5.3, p. 21), with a dual-key cipher from a PRF in §5.5 (Theorem 11, p. 27); the statement and
proof here are a direct simulation proof, not a formalization of those theorems.

## Main results

* `Cslib.Crypto.PseudorandomFunction.negligible_prvSimAdvantage_simWord`: the advantage of every
  uniform strict PPT adversary against the simulator `simWord` is negligible.
* `Cslib.Crypto.PseudorandomFunction.prvSim_pointPermute`: point-and-permute garbling is `prv.sim`
  secure over `phiTopo`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto

open Garbling Garbling.PointPermute Turing.MultiTapeTM Probability

variable {family : List Bool → List Bool → List Bool}

/-- **One simulator serves every adversary.** For a pseudorandom function `family` and every
uniform strict PPT `prv.sim` adversary `B`, the `prv.sim` advantage of `B` against the simulator
`simWord family` for point-and-permute garbling with topology side information is negligible. -/
theorem PseudorandomFunction.negligible_prvSimAdvantage_simWord
    (h : PseudorandomFunction family) {σ : Type} {encσ : σ ↪ List Bool}
    {B : ℕ → PrvSimAdversary ValidCircuit σ}
    (hB : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit)
      (encSilentOption encPrvView)
      encBool encσ B) :
    Negligible fun k =>
      Experiment.advantage
        (prvSimExperiment (PointPermute.scheme family) phiTopo k (simWord family k) (B k) false)
        (prvSimExperiment (PointPermute.scheme family) phiTopo k (simWord family k) (B k) true) :=
  Scheme.negligible_prvSimAdvantage_of_poly_length_bound hB 8 fun P hPpoly hlen =>
    ⟨fun k => (dyadicSize (P k) : NNReal) *
        PRF.advantage (PRF.label (PRF.atLevel family (k + 1)))
          ((labelCodec k).adapt (prvSimReduction family B P k [])),
      by
        have := hPpoly.polynomiallyBounded
        have := h.indistinguishable_label _ (isOraclePPT_prvSimReduction h.polyTime hB hPpoly)
        negligible,
      fun k hk => (prvSimAdvantage_simWord_eq family B P k
        (fun query state hmem _ =>
          (n_add_q_le_length_encValidCircuit query.fn).trans (hlen k query state hmem)) hk).le⟩

/-- **Point-and-permute garbling is `prv.sim` secure with topology side information**, for every
pseudorandom function `family`: for every uniform strict PPT adversary there is a PPT simulator,
on `(1^k, y, Φ_topo(f))` with topologies encoded by `encValidTopo`, whose advantage is negligible.
The simulator `simWord family` is the same for every adversary
(`PseudorandomFunction.negligible_prvSimAdvantage_simWord`). The model is the standard model with
uniform adversaries and a single `Garble` query, as in `Scheme.PrvSimSecure`. -/
theorem PseudorandomFunction.prvSim_pointPermute (h : PseudorandomFunction family) :
    (PointPermute.scheme family).PrvSimSecure phiTopo encValidCircuit encValidTopo :=
  fun _ _ _ hB => ⟨simWord family, isPPTOn_simWord h.polyTime,
    h.negligible_prvSimAdvantage_simWord hB⟩

end Cslib.Crypto
