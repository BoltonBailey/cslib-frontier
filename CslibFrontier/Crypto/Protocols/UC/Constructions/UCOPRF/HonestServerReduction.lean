/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.GapCDHPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.OneMoreGapDHPPT

/-!
# Sampled Distinguishing-Advantage Step for `2HashDH` OPRF (All Static Corruptions)

Intermediate step toward `#8377` and `#11047`: proves only the `Close`-like sampled
distinguishing-advantage half between `oprfReal` and `(foprf, compSim (oprfSim F outBits) A)` for
the call-bounded exact-sampling simulator `oprfSim` under a directly assumed
`(absorbAdversary C A Z).IsPPT`. Strict-PPT certificates for the simulator (`oprfSim.IsPPT`) and
protocols (`oprfReal.IsPPT`, `oprfHybrid.IsPPT`, `oprfRO.IsPPT`), as well as packaged
`Computational.Witness`, `Computational.EmulatesOn`, and `Computational.BoundedEmulation`
statements, are **not** proved here: `oprfSim` and `oprfReal` sample exact `ProbComp.uniform` over
`ZMod (F.order d)` and `(ZMod (F.order d))ˣ`, so exact-law fair-coin `IsPPT` requires replacing
exact uniform sampling with dyadic approximate sampling.

Combines the exact corrupted-server simulation (`0 ∈ C`, `RealUnified.lean`), the tight
`C = ∅` Gap-CDH reduction (`GapCDHReduction.lean`, `GapCDHPPT.lean`), and the tight
`C = {1}` One-More Gap-DH reduction (`OneMoreGapDHReduction.lean`,
`OneMoreGapDHPPT.lean`) across every static corruption set `C : Finset (Fin 2)` (`∅`, `{0}`,
`{1}`, `{0, 1}`).

## Security model and layers

Two distinct layers are proved honestly and kept separate:

1. **Concrete call-bounded programmable-RO distinguishing layer** (`advantage_oprf_all_corruptions`,
   `advantage_oprf_dummy_all_corruptions`): for any `q`-query-bounded absorbed execution
   `absorbAdversary C A Z κ z`, bounds real-vs-ideal distinguishing advantage at every `(C, κ, z)`
   by `0` (`0 ∈ C`), `GapCDH` advantage of `oprfGapCDHRed` + `(2 * q) / 2 ^ κ` (`C = ∅`, tight
   factor `1` via random self-reducibility of `H₁`), or `OneMoreGapDH` advantage of
   `oprfOMGapDHRed` + `q / 2 ^ κ` (`C = {1}`), alongside explicit query-budget theorems
   (`isQueryBounded_oprfGapCDHRed`, `isQueryBounded_oprfOMGapDHRed`,
   `isCostBounded_omDHEval_oprfOMGapDHRed`).
2. **Asymptotic uniform strict oracle-PPT sampled distinguishing-advantage step**
   (`negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH`): under the single uniform
   strict oracle-PPT assumption `DecodablePrimeOrderGroupFamily.OneMoreGapDH` (which implies
   `DecodablePrimeOrderGroupFamily.GapCDH` via `OneMoreGapDH.gapCDH`), proves negligible sampled
   distinguishing advantage across all four static corruption sets `C : Finset (Fin 2)` for every
   strict-PPT absorbed environment `(absorbAdversary C A Z).IsPPT` satisfying `OPRFElemBoundedAt`
   with a polynomial-time computable off-group element-length cap `elemCap`. Because simulator and
   protocol `IsPPT` are unproved (exact `ZMod q` / `(ZMod q)ˣ` sampling is non-dyadic), this is an
   intermediate step and does not establish `Computational.EmulatesOn` or `BoundedEmulation`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.fin2_corruption_cases`: exhaustion of all four static corruption
  sets `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_all_corruptions`: explicit concrete real-vs-ideal
  distinguishing advantage bound across every `C : Finset (Fin 2)` for any adversary `A` and
  black-box simulator `compSim (oprfSim F outBits) A`.
* `Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_dummy_all_corruptions`: concrete dummy-adversary
  specialization with core simulator `oprfSim F outBits`.
* `Cslib.Crypto.Protocols.UC.OPRF.negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH`
  : sampled distinguishing-advantage step (toward `#8377` / `#11047`) under
  `DecodablePrimeOrderGroupFamily.OneMoreGapDH` for call-bounded exact-sampling `oprfSim` under
  assumed `(absorbAdversary C A Z).IsPPT` (without `oprfSim.IsPPT`, `oprfReal.IsPPT`, or
  `Computational.EmulatesOn`).

All theorems here are original formalizations for this library's local pull-based programmable-RO
UC model (`UCOPRF`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Static corruption exhaustion -/

/-- Every static corruption set `C : Finset (Fin 2)` falls into one of three disjoint regimes:
`C = ∅` (both honest), `C = {1}` (corrupted client, honest server), or `(0 : Fin 2) ∈ C`
(corrupted server: `C = {0}` or `C = {0, 1}`). -/
theorem fin2_corruption_cases (C : Finset (Fin 2)) :
    C = ∅ ∨ C = {1} ∨ (0 : Fin 2) ∈ C := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact Or.inr (Or.inr h0)
  · by_cases h1 : (1 : Fin 2) ∈ C
    · refine Or.inr (Or.inl (Finset.ext fun i => ?_))
      fin_cases i <;> simp [h0, h1]
    · refine Or.inl (Finset.ext fun i => ?_)
      fin_cases i <;> simp [h0, h1]

/-! ### Concrete all-corruption UC advantage bounds -/

/-- Explicit concrete UC distinguishing advantage bound of `oprfReal` vs
`(foprf, compSim (oprfSim F outBits) A)` across every static corruption set `C : Finset (Fin 2)`
for any `q`-query-bounded absorbed execution in this library's call-bounded programmable-RO UC
model: exact `0` when `(0 : Fin 2) ∈ C`, tight `GapCDH` advantage of `oprfGapCDHRed` +
`(2 * q) / 2 ^ κ` when `C = ∅`, and tight `OneMoreGapDH` advantage of `oprfOMGapDHRed` +
`q / 2 ^ κ` when `C = {1}`. -/
theorem advantage_oprf_all_corruptions (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ}
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q) :
    advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol A
      (compSim (oprfSim F outBits) A) C Z κ z ≤
      if (0 : Fin 2) ∈ C then 0
      else if C = ∅ then
        Game.succProbability
          (F.gapCDHWordGame (fun n => (gen n).eval)
            (oprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
          (2 * q : ℝ≥0) / 2 ^ κ
      else
        F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
          (oprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
          (q : ℝ≥0) / 2 ^ κ := by
  rcases fin2_corruption_cases C with rfl | rfl | h0
  · have h0' : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
    simp only [h0', ↓reduceIte]
    exact advantage_oprf_empty_le_gapCDH F gen outBits A Z κ z hQ
  · have h0' : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have hne : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
    simp only [h0', hne, ↓reduceIte]
    exact advantage_oprf_corruptClient_le_oneMoreGapDH F gen outBits A Z κ z hQ
  · simp only [h0, ↓reduceIte, advantage,
      eval_exec_oprf_of_serverCorrupt F gen outBits A h0 Z κ z, Game.advantage_self, le_refl]

/-- Dummy-adversary concrete UC distinguishing advantage bound of `oprfReal` vs
`(foprf, oprfSim F outBits)` across every static corruption set `C : Finset (Fin 2)` for any
`q`-query-bounded environment `Z`. -/
theorem advantage_oprf_dummy_all_corruptions (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (Z κ z).IsQueryBounded q) :
    advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol
      (dummyAdversary 2 _ _) (oprfSim F outBits) C Z κ z ≤
      if (0 : Fin 2) ∈ C then 0
      else if C = ∅ then
        Game.succProbability
          (F.gapCDHWordGame (fun n => (gen n).eval)
            (oprfGapCDHRed F outBits (dummyAdversary 2 _ _) Z (fun _ => pure z)) κ) +
          (2 * q : ℝ≥0) / 2 ^ κ
      else
        F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
          (oprfOMGapDHRed F outBits (dummyAdversary 2 _ _) Z (fun _ => pure z)) κ +
          (q : ℝ≥0) / 2 ^ κ := by
  rw [← advantage_compSim_dummy]
  exact advantage_oprf_all_corruptions F gen outBits (dummyAdversary 2 _ _) C Z κ z
    (by simpa only [absorbAdversary_dummy] using hQ)

/-! ### Sampled distinguishing-advantage step (toward `#8377` / `#11047`) under `OneMoreGapDH` -/

/-- Sampled distinguishing-advantage step (toward `#8377` / `#11047`): proves only the
`Close`-like indistinguishability half between `oprfReal` and
`(foprf, compSim (oprfSim F outBits) A)` for the call-bounded exact-sampling simulator `oprfSim`
under `DecodablePrimeOrderGroupFamily.OneMoreGapDH` and a directly assumed
`(absorbAdversary C A Z).IsPPT` across every static corruption set `C : Finset (Fin 2)`. Does not
prove `oprfSim.IsPPT`, `oprfReal.IsPPT`, or `Computational.Witness` / `EmulatesOn` (which require
replacing exact `ProbComp.uniform` sampling over `ZMod (F.order d)` and `(ZMod (F.order d))ˣ` with
dyadic sampling). -/
theorem negligible_sampled_advantage_oprf_all_corruptions_of_oneMoreGapDH
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hOM : F.OneMoreGapDH (fun n => (gen n).eval))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hboundCap : ∀ κ d, F.elemLenBound d ≤ elemCap κ d)
    (hZ' : (absorbAdversary C A Z).IsPPT (oprfPartyPort F descDecoder)
      (oprfRealNetPort F descDecoder))
    (helem : ∀ κ (d : F.Desc) z, z ∈ (draw κ).eval.support →
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z)) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (oprfReal F gen outBits) A C Z) draw κ)
        (Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z) draw κ) := by
  rcases fin2_corruption_cases C with rfl | rfl | h0
  · exact negligible_sampled_advantage_oprf_empty_of_gapCDH F descDecoder gen outBits elemCap
      A Z draw hOM.gapCDH hgen hdraw houtBits helemCap hboundCap hZ' helem
  · exact negligible_sampled_advantage_oprf_corruptClient_of_oneMoreGapDH F descDecoder gen outBits
      elemCap A Z draw hOM hgen hdraw houtBits helemCap hboundCap hZ' helem
  · refine negligible_zero.congr fun κ => ?_
    have heq : Computational.sampled (exec (oprfReal F gen outBits) A C Z) draw κ =
        Computational.sampled
          (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z) draw κ := by
      simp only [Computational.sampled]
      refine congrArg ((draw κ).eval.bind) (funext fun z => ?_)
      exact eval_exec_oprf_of_serverCorrupt F gen outBits A h0 Z κ z
    rw [heq, Game.advantage_self]

end Cslib.Crypto.Protocols.UC.OPRF

end
