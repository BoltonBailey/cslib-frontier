/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.Masking.Basic
public import CslibFrontier.Crypto.Primitives.Masking.Composition
public import CslibFrontier.Crypto.Primitives.Masking.ISW
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Probing-Security Games, Transfers, and Separations for Masking

Packages the non-adaptive, glitch-free probing-security, non-interference, composition, and ISW
masking abstractions from `CslibFrontier/Crypto/Primitives/Masking/Basic.lean`,
`CslibFrontier/Crypto/Primitives/Masking/Composition.lean`, and
`CslibFrontier/Crypto/Primitives/Masking/ISW.lean` into resource-indexed
`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin` games,
nonzero-error structural transfers, and concrete sharpness separations (`#18294`):

* **Non-adaptive probing games (`UnaryProbeAdversary`, `BinaryProbeAdversary`):**
  `unaryProbeRealGame` / `unaryProbeIdealGame` and `binaryProbeRealGame` / `binaryProbeIdealGame`,
  characterizing `IsTProbingSecure` exactly via `WithinUnaryProbeBound` / `WithinBinaryProbeBound`.
* **Sharing-simulation games and nonzero-error transfers (`UnarySharingAdversary`,
  `BinarySharingAdversary`):** `unarySharingRealGame` / `unarySharingIdealGame` and
  `binarySharingRealGame` / `binarySharingIdealGame`, with error-preserving reductions
  `probeToSharingAdv`, `binProbeToSharingAdv`, and `diagSharingAdv`.
* **Uniform-secret guessing games (`UnaryProbeGuessAdversary`, `BinaryProbeGuessAdversary`):**
  `unaryProbeGuessGame` and `binaryProbeGuessGame`.
* **Sharpness separations and unrefreshed diagonal ISW break:** `(d + 1)`-share output and input
  breaks, `brokenMul` single-probe breaks, `idGadget` `t`-PINI vs `t`-SNI separation, and
  `(2 ^ d)⁻¹` / `2⁻¹ + (2 ^ (d + 1))⁻¹` breaks (plus direct `¬ IsTProbingSecure d`) on unrefreshed
  `(iswMul (ZMod 2) d).diag` and `(iswMul (ZMod 2) d).fanoutWithRefresh (idGadget (ZMod 2) d)`.

## Main definitions

* `Cslib.Crypto.Primitives.Masking.UnaryProbeAdversary`,
  `Cslib.Crypto.Primitives.Masking.BinaryProbeAdversary`,
  `Cslib.Crypto.Primitives.Masking.unaryProbeRealGame`,
  `Cslib.Crypto.Primitives.Masking.unaryProbeIdealGame`,
  `Cslib.Crypto.Primitives.Masking.binaryProbeRealGame`,
  `Cslib.Crypto.Primitives.Masking.binaryProbeIdealGame`,
  `Cslib.Crypto.Primitives.Masking.WithinUnaryProbeBound`,
  `Cslib.Crypto.Primitives.Masking.WithinBinaryProbeBound`: non-adaptive probing games and bounds.
* `Cslib.Crypto.Primitives.Masking.UnarySharingAdversary`,
  `Cslib.Crypto.Primitives.Masking.BinarySharingAdversary`,
  `Cslib.Crypto.Primitives.Masking.unarySharingRealGame`,
  `Cslib.Crypto.Primitives.Masking.unarySharingIdealGame`,
  `Cslib.Crypto.Primitives.Masking.binarySharingRealGame`,
  `Cslib.Crypto.Primitives.Masking.binarySharingIdealGame`,
  `Cslib.Crypto.Primitives.Masking.probeToSharingAdv`,
  `Cslib.Crypto.Primitives.Masking.binProbeToSharingAdv`,
  `Cslib.Crypto.Primitives.Masking.diagSharingAdv`: sharing-simulation games and reductions.
* `Cslib.Crypto.Primitives.Masking.UnaryProbeGuessAdversary`,
  `Cslib.Crypto.Primitives.Masking.BinaryProbeGuessAdversary`,
  `Cslib.Crypto.Primitives.Masking.unaryProbeGuessGame`,
  `Cslib.Crypto.Primitives.Masking.binaryProbeGuessGame`: uniform-secret guessing games.
* `Cslib.Crypto.Primitives.Masking.diagBadProbes`,
  `Cslib.Crypto.Primitives.Masking.diagBadTest`: `d`-probe witness on `(iswMul (ZMod 2) d).diag`.

## Main results

* Exact probing-game characterizations:
  `Cslib.Crypto.Primitives.Masking.UnaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin`
  (unary) and
  `Cslib.Crypto.Primitives.Masking.BinaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin`
  (binary).
* Nonzero-error transfers:
  `Cslib.Crypto.Primitives.Masking.unaryProbe_indistinguishableWithin_of_sharingSim`,
  `Cslib.Crypto.Primitives.Masking.binaryProbe_indistinguishableWithin_of_sharingSim`,
  `Cslib.Crypto.Primitives.Masking.diag_unarySharing_of_sharingSim`.
* Sharpness separations:
  `Cslib.Crypto.Primitives.Masking.not_indistinguishableWithin_unaryProbe_fullOut`,
  `Cslib.Crypto.Primitives.Masking.not_succWithin_unaryProbeGuess_fullOut`,
  `Cslib.Crypto.Primitives.Masking.not_indistinguishableWithin_binaryProbe_fullOut`,
  `Cslib.Crypto.Primitives.Masking.not_succWithin_binaryProbeGuess_fullOut`,
  `Cslib.Crypto.Primitives.Masking.not_indistinguishableWithin_unaryProbe_fullIn`,
  `Cslib.Crypto.Primitives.Masking.not_indistinguishableWithin_binaryProbe_fullIn`,
  `Cslib.Crypto.Primitives.Masking.not_indistinguishableWithin_brokenMul`,
  `Cslib.Crypto.Primitives.Masking.not_succWithin_brokenMulGuess`,
  `Cslib.Crypto.Primitives.Masking.not_indistinguishableWithin_idGadget_tSNI`,
  `Cslib.Crypto.Primitives.Masking.card_diagBadProbes_le`,
  `Cslib.Crypto.Primitives.Masking.advantage_iswMul_diag_zmod2_eq`,
  `Cslib.Crypto.Primitives.Masking.not_iswMul_diag_isTProbingSecure`,
  `Cslib.Crypto.Primitives.Masking.not_indistinguishableWithin_iswMul_diag_zmod2`,
  `Cslib.Crypto.Primitives.Masking.advantage_fanoutWithId_iswMul_zmod2_eq`,
  `Cslib.Crypto.Primitives.Masking.succProbability_iswMul_diag_guess_zmod2`,
  `Cslib.Crypto.Primitives.Masking.not_succWithin_iswMul_diag_guess_zmod2`.

## References

* Y. Ishai, A. Sahai, and D. Wagner, *Private Circuits: Securing Hardware against Probing
  Attacks*, CRYPTO 2003.
* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, and R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, ACM CCS 2016.
* G. Cassiers and F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets with Probe
  Isolating Non-Interference*, IACR TCHES 2020(2).
-/

public section

namespace Cslib.Crypto.Primitives.Masking

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete Non-Adaptive Probing Games (`Unary` and `Binary`) -/

/-- Non-adaptive unary probing adversary: fixes `(intProbes n, outProbes n)`, samples a secret,
and outputs a Boolean guess given `(s, view)`. -/
structure UnaryProbeAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Distribution over challenge secrets at security parameter `n`. -/
  chooseSecret : ∀ n, PMF (F n)
  /-- Randomized Boolean distinguisher given the challenge secret and probe view. -/
  distinguish : ∀ n, F n → ProbeView (F n) (intProbes n) (outProbes n) → Game

/-- Non-adaptive binary probing adversary: fixes `(intProbes n, outProbes n)`, samples a secret
pair, and outputs a Boolean guess given `((s₁, s₂), view)`. -/
structure BinaryProbeAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Distribution over challenge secret pairs at security parameter `n`. -/
  chooseSecrets : ∀ n, PMF (F n × F n)
  /-- Randomized Boolean distinguisher given the challenge secret pair and probe view. -/
  distinguish : ∀ n, F n × F n → ProbeView (F n) (intProbes n) (outProbes n) → Game

/-- Real concrete non-adaptive probing game for a unary gadget `G` on `encodeSecret`. -/
@[expose] noncomputable def unaryProbeRealGame {F Wire : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] {d : ℕ → ℕ}
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (adv : UnaryProbeAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSecret n).bind fun s =>
    ((encodeSecret (d n) s).bind ((G n).observe (adv.intProbes n) (adv.outProbes n))).bind
      (adv.distinguish n s)

/-- Ideal concrete probing game for a unary simulator `sim` depending only on `(O_int, O_out)`. -/
@[expose] noncomputable def unaryProbeIdealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (adv : UnaryProbeAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSecret n).bind fun s =>
    (sim n (adv.intProbes n) (adv.outProbes n)).bind (adv.distinguish n s)

/-- Real concrete non-adaptive probing game for a binary gadget `G` on `encodeSecret`. -/
@[expose] noncomputable def binaryProbeRealGame {F Wire : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] {d : ℕ → ℕ}
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (adv : BinaryProbeAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSecrets n).bind fun ss =>
    ((encodeSecret (d n) ss.1).bind fun a =>
      (encodeSecret (d n) ss.2).bind ((G n).observe (adv.intProbes n) (adv.outProbes n) a)).bind
      (adv.distinguish n ss)

/-- Ideal concrete probing game for a binary simulator `sim` depending only on `(O_int, O_out)`. -/
@[expose] noncomputable def binaryProbeIdealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (adv : BinaryProbeAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSecrets n).bind fun ss =>
    (sim n (adv.intProbes n) (adv.outProbes n)).bind (adv.distinguish n ss)

/-- Canonical admissibility predicate bounding total non-adaptive unary probes by `t n`. -/
@[expose] def WithinUnaryProbeBound {F Wire : ℕ → Type*} {d : ℕ → ℕ} (t : ℕ → ℕ)
    (n : ℕ) (_ : Unit) (adv : UnaryProbeAdversary F Wire d) : Prop :=
  (adv.intProbes n).card + (adv.outProbes n).card ≤ t n

/-- Canonical admissibility predicate bounding total non-adaptive binary probes by `t n`. -/
@[expose] def WithinBinaryProbeBound {F Wire : ℕ → Type*} {d : ℕ → ℕ} (t : ℕ → ℕ)
    (n : ℕ) (_ : Unit) (adv : BinaryProbeAdversary F Wire d) : Prop :=
  (adv.intProbes n).card + (adv.outProbes n).card ≤ t n

private def pointProbeCast {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {n₀ : ℕ} {O_int : Finset (Wire n₀)} {O_out : Finset (Fin (d n₀ + 1))} :
    ∀ {m : ℕ}, m = n₀ →
      ProbeView (F m) (if hm : m = n₀ then hm.symm ▸ O_int else ∅)
        (if hm : m = n₀ then hm.symm ▸ O_out else ∅) →
      ProbeView (F n₀) O_int O_out
  | _, rfl, v =>
    ⟨fun i => v.internal ⟨i.val, (dite_eq_left (rfl : n₀ = n₀)).symm ▸ i.property⟩,
     fun i => v.output ⟨i.val, (dite_eq_left (rfl : n₀ = n₀)).symm ▸ i.property⟩⟩

private noncomputable def unaryProbePointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)] (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₀ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    UnaryProbeAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  chooseSecret m := if hm : m = n₀ then hm.symm ▸ PMF.pure s₀ else PMF.pure 0
  distinguish m := if hm : m = n₀
    then fun _ v => PMF.pure (D (pointProbeCast hm v))
    else fun _ _ => PMF.pure false

private noncomputable def binaryProbePointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)] (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₀ s₂ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    BinaryProbeAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  chooseSecrets m := if hm : m = n₀ then hm.symm ▸ PMF.pure (s₀, s₂) else PMF.pure (0, 0)
  distinguish m := if hm : m = n₀
    then fun _ v => PMF.pure (D (pointProbeCast hm v))
    else fun _ _ => PMF.pure false

private theorem probe_point_cast_congr {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    {O' : Finset (Wire n₀)} {P' : Finset (Fin (d n₀ + 1))}
    (hO : O' = O_int) (hP : P' = O_out) (μ : ∀ O P, PMF (ProbeView (F n₀) O P))
    (g : ProbeView (F n₀) O_int O_out → Game) :
    (μ O' P').bind (fun v => g ⟨fun i => v.internal ⟨i.val, hO ▸ i.property⟩,
      fun i => v.output ⟨i.val, hP ▸ i.property⟩⟩) =
      (μ O_int O_out).bind g := by
  subst hO hP
  rfl

private theorem unaryProbeRealGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) (O_int : Finset (Wire n₀))
    (O_out : Finset (Fin (d n₀ + 1))) (s : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    unaryProbeRealGame G (unaryProbePointAdv n₀ O_int O_out s D) n₀ =
      ((encodeSecret (d n₀) s).bind ((G n₀).observe O_int O_out)).map D := by
  simp only [unaryProbeRealGame, unaryProbePointAdv, ↓reduceDIte, PMF.pure_bind,
    PMF.bind_bind, ← PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
    probe_point_cast_congr n₀ O_int O_out (by simp) (by simp)
      (fun O P => (G n₀).observe O P a) (PMF.pure ∘ D)

private theorem unaryProbeIdealGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)]
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    unaryProbeIdealGame sim (unaryProbePointAdv n₀ O_int O_out s D) n₀ =
      (sim n₀ O_int O_out).map D := by
  simp only [unaryProbeIdealGame, unaryProbePointAdv, ↓reduceDIte, PMF.pure_bind,
    ← PMF.bind_pure_comp]
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp) (sim n₀) (PMF.pure ∘ D)

private theorem binaryProbeRealGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) (O_int : Finset (Wire n₀))
    (O_out : Finset (Fin (d n₀ + 1))) (s₁ s₂ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    binaryProbeRealGame G (binaryProbePointAdv n₀ O_int O_out s₁ s₂ D) n₀ =
      ((encodeSecret (d n₀) s₁).bind fun a =>
        (encodeSecret (d n₀) s₂).bind ((G n₀).observe O_int O_out a)).map D := by
  simp only [binaryProbeRealGame, binaryProbePointAdv, ↓reduceDIte, PMF.pure_bind,
    PMF.bind_bind, ← PMF.bind_pure_comp]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp)
    (fun O P => (G n₀).observe O P a b) (PMF.pure ∘ D)

private theorem binaryProbeIdealGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Zero (F n)]
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      PMF (ProbeView (F n) O_int O_out))
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₁ s₂ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool) :
    binaryProbeIdealGame sim (binaryProbePointAdv n₀ O_int O_out s₁ s₂ D) n₀ =
      (sim n₀ O_int O_out).map D := by
  simp only [binaryProbeIdealGame, binaryProbePointAdv, ↓reduceDIte, PMF.pure_bind,
    ← PMF.bind_pure_comp]
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp) (sim n₀) (PMF.pure ∘ D)

private theorem pmf_eq_of_forall_advantage_map_le_zero {α : Type*} {μ ν : PMF α}
    (h : ∀ D : α → Bool, Game.advantage (μ.map D) (ν.map D) ≤ 0) : μ = ν := by
  classical
  ext v
  have hsucc : Game.succProbability (μ.map fun x => decide (x = v)) =
      Game.succProbability (ν.map fun x => decide (x = v)) := by
    simpa [Game.advantage, nnDist_eq_zero] using le_antisymm (h _) bot_le
  rw [← Cslib.Probability.PMF.map_decide_eq_apply_true μ v,
    ← Cslib.Probability.PMF.map_decide_eq_apply_true ν v]
  exact (ENNReal.toNNReal_eq_toNNReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).mp hsucc

/-- Exact characterization of `UnaryGadget.IsTProbingSecure` as `0`-error
`Game.IndistinguishableWithin` over `WithinUnaryProbeBound`. -/
theorem UnaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin
    {F Wire : ℕ → Type*} {d : ℕ → ℕ} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ) :
    (∀ n, (G n).IsTProbingSecure (t n)) ↔
      ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
          PMF (ProbeView (F n) O_int O_out),
        Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim)
          (WithinUnaryProbeBound t) (fun _ _ => 0) := by
  classical
  refine ⟨fun h => ⟨fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (h n O_int O_out hle) else PMF.pure ⟨fun _ => 0, fun _ => 0⟩,
    fun n _ adv hadv => ?_⟩, fun ⟨sim, hsim⟩ n O_int O_out hle => ⟨sim n O_int O_out, fun s =>
      pmf_eq_of_forall_advantage_map_le_zero fun D => by
        have hadv := hsim n () (unaryProbePointAdv n O_int O_out s D)
          (by simpa [WithinUnaryProbeBound, unaryProbePointAdv] using hle)
        rwa [unaryProbeRealGame_pointAdv, unaryProbeIdealGame_pointAdv] at hadv⟩⟩
  have heq : unaryProbeRealGame G adv n =
      unaryProbeIdealGame (fun m O_int O_out => if hle : O_int.card + O_out.card ≤ t m
        then Classical.choose (h m O_int O_out hle)
        else PMF.pure ⟨fun _ => 0, fun _ => 0⟩) adv n := by
    simp only [unaryProbeRealGame, unaryProbeIdealGame]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    simp only [WithinUnaryProbeBound] at hadv
    simp only [hadv, ↓reduceDIte, Classical.choose_spec (h n _ _ hadv) s]
  rw [heq, Game.advantage_self]

/-- Exact characterization of `BinaryGadget.IsTProbingSecure` as `0`-error
`Game.IndistinguishableWithin` over `WithinBinaryProbeBound`. -/
theorem BinaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin
    {F Wire : ℕ → Type*} {d : ℕ → ℕ} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (t : ℕ → ℕ) :
    (∀ n, (G n).IsTProbingSecure (t n)) ↔
      ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
          PMF (ProbeView (F n) O_int O_out),
        Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim)
          (WithinBinaryProbeBound t) (fun _ _ => 0) := by
  classical
  refine ⟨fun h => ⟨fun n O_int O_out => if hle : O_int.card + O_out.card ≤ t n
      then Classical.choose (h n O_int O_out hle) else PMF.pure ⟨fun _ => 0, fun _ => 0⟩,
    fun n _ adv hadv => ?_⟩, fun ⟨sim, hsim⟩ n O_int O_out hle => ⟨sim n O_int O_out, fun s₁ s₂ =>
      pmf_eq_of_forall_advantage_map_le_zero fun D => by
        have hadv := hsim n () (binaryProbePointAdv n O_int O_out s₁ s₂ D)
          (by simpa [WithinBinaryProbeBound, binaryProbePointAdv] using hle)
        rwa [binaryProbeRealGame_pointAdv, binaryProbeIdealGame_pointAdv] at hadv⟩⟩
  have heq : binaryProbeRealGame G adv n =
      binaryProbeIdealGame (fun m O_int O_out => if hle : O_int.card + O_out.card ≤ t m
        then Classical.choose (h m O_int O_out hle)
        else PMF.pure ⟨fun _ => 0, fun _ => 0⟩) adv n := by
    simp only [binaryProbeRealGame, binaryProbeIdealGame]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ss _ => ?_
    simp only [WithinBinaryProbeBound] at hadv
    simp only [hadv, ↓reduceDIte, Classical.choose_spec (h n _ _ hadv) ss.1 ss.2]
  rw [heq, Game.advantage_self]

/-! ### 2. Concrete Sharing-Simulation Games and Nonzero-Error Reductions -/

/-- Sharing-simulation adversary against a unary gadget family `G`. -/
structure UnarySharingAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Distribution over input sharings at security parameter `n`. -/
  chooseSharing : ∀ n, PMF (Sharing (F n) (d n))
  /-- Randomized Boolean distinguisher given the input sharing and probe view. -/
  distinguish : ∀ n, Sharing (F n) (d n) → ProbeView (F n) (intProbes n) (outProbes n) → Game

/-- Sharing-simulation adversary against a binary gadget family `G`. -/
structure BinarySharingAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Distribution over pairs of input sharings at security parameter `n`. -/
  chooseSharings : ∀ n, PMF (Sharing (F n) (d n) × Sharing (F n) (d n))
  /-- Randomized Boolean distinguisher given the input sharing pair and probe view. -/
  distinguish : ∀ n, Sharing (F n) (d n) × Sharing (F n) (d n) →
    ProbeView (F n) (intProbes n) (outProbes n) → Game

/-- Real concrete sharing-simulation experiment for a unary gadget family `G`. -/
@[expose] noncomputable def unarySharingRealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (adv : UnarySharingAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSharing n).bind fun a =>
    ((G n).observe (adv.intProbes n) (adv.outProbes n) a).bind (adv.distinguish n a)

/-- Ideal unary sharing-simulation experiment using index selector `selI` and simulator `sim`. -/
@[expose] noncomputable def unarySharingIdealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (selI : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out))
    (adv : UnarySharingAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSharing n).bind fun a =>
    (sim n (adv.intProbes n) (adv.outProbes n)
      ((selI n (adv.intProbes n) (adv.outProbes n)).restrict a)).bind (adv.distinguish n a)

/-- Real concrete sharing-simulation experiment for a binary gadget family `G`. -/
@[expose] noncomputable def binarySharingRealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (adv : BinarySharingAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSharings n).bind fun ab =>
    ((G n).observe (adv.intProbes n) (adv.outProbes n) ab.1 ab.2).bind (adv.distinguish n ab)

/-- Ideal binary sharing-simulation experiment using selectors `(selIa, selIb)` and `sim`. -/
@[expose] noncomputable def binarySharingIdealGame {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (selIa selIb : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selIa n O_int O_out) → F n) → ((i : selIb n O_int O_out) → F n) →
      PMF (ProbeView (F n) O_int O_out))
    (adv : BinarySharingAdversary F Wire d) (n : ℕ) : Game :=
  (adv.chooseSharings n).bind fun ab =>
    (sim n (adv.intProbes n) (adv.outProbes n)
      ((selIa n (adv.intProbes n) (adv.outProbes n)).restrict ab.1)
      ((selIb n (adv.intProbes n) (adv.outProbes n)).restrict ab.2)).bind (adv.distinguish n ab)

/-- Reduction embedding a `UnaryProbeAdversary` into `UnarySharingAdversary` via `encodeSecret`. -/
@[expose] noncomputable def probeToSharingAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (adv : UnaryProbeAdversary F Wire d) : UnarySharingAdversary F Wire d where
  intProbes := adv.intProbes
  outProbes := adv.outProbes
  chooseSharing n := (adv.chooseSecret n).bind (encodeSecret (d n))
  distinguish n a view := adv.distinguish n (decode a) view

/-- Reduction embedding a `BinaryProbeAdversary` into `BinarySharingAdversary`. -/
@[expose] noncomputable def binProbeToSharingAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (adv : BinaryProbeAdversary F Wire d) : BinarySharingAdversary F Wire d where
  intProbes := adv.intProbes
  outProbes := adv.outProbes
  chooseSharings n := (adv.chooseSecrets n).bind fun ss =>
    (encodeSecret (d n) ss.1).bind fun a => (encodeSecret (d n) ss.2).map (a, ·)
  distinguish n ab view := adv.distinguish n (decode ab.1, decode ab.2) view

/-- Reduction embedding a `UnarySharingAdversary` into `BinarySharingAdversary` by duplicating the
sampled input sharing across both inputs (`a ↦ (a, a)`). -/
@[expose] noncomputable def diagSharingAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    (adv : UnarySharingAdversary F Wire d) : BinarySharingAdversary F Wire d where
  intProbes := adv.intProbes
  outProbes := adv.outProbes
  chooseSharings n := (adv.chooseSharing n).map fun a => (a, a)
  distinguish n ab := adv.distinguish n ab.1

/-- **Concrete `t`-NI-to-probing reduction (unary)**: `ε`-sharing-simulation with `|selI| ≤ d n`
transfers to `t`-probing `Game.IndistinguishableWithin` with the same error `ε`. -/
theorem unaryProbe_indistinguishableWithin_of_sharingSim {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {SourceResource TargetResource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (selI : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out))
    {ShareWithin : ℕ → SourceResource → UnarySharingAdversary F Wire d → Prop}
    {ProbeWithin : ℕ → TargetResource → UnaryProbeAdversary F Wire d → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hShare : Game.IndistinguishableWithin (unarySharingRealGame G)
      (unarySharingIdealGame selI sim) ShareWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hSel : ∀ n r adv, ProbeWithin n r adv →
      (selI n (adv.intProbes n) (adv.outProbes n)).card ≤ d n)
    (hWithin : ∀ n r adv, ProbeWithin n r adv →
      ShareWithin n (mapRes n r) (probeToSharingAdv adv)) :
    Game.IndistinguishableWithin (unaryProbeRealGame G)
      (unaryProbeIdealGame fun n O_int O_out =>
        (PMF.uniformOfFintype ((i : selI n O_int O_out) → F n)).bind (sim n O_int O_out))
      ProbeWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using Game.IndistinguishableWithin.of_reduction hShare
    probeToSharingAdv mapRes (fun _ _ => 1) (fun _ _ => 0) hWithin
    fun n r adv hadv => by
      have hreal : unaryProbeRealGame G adv n =
          unarySharingRealGame G (probeToSharingAdv adv) n := by
        simp only [unaryProbeRealGame, unarySharingRealGame, probeToSharingAdv, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ =>
          Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        rw [decode_encodeSecret ha]
      have hideal : unaryProbeIdealGame (fun n O_int O_out =>
          (PMF.uniformOfFintype ((i : selI n O_int O_out) → F n)).bind (sim n O_int O_out)) adv n =
          unarySharingIdealGame selI sim (probeToSharingAdv adv) n := by
        simp only [unaryProbeIdealGame, unarySharingIdealGame, probeToSharingAdv, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
        rw [← encodeSecret_map_restrict (hSel n r adv hadv) s, PMF.bind_map]
        dsimp only [Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        rw [decode_encodeSecret ha]
      rw [hreal, hideal, one_mul, add_zero]

/-- **Concrete `t`-NI-to-probing reduction (binary)**: `ε`-sharing-simulation with both selector
sets `≤ d n` transfers to `t`-probing `Game.IndistinguishableWithin` with the same error `ε`. -/
theorem binaryProbe_indistinguishableWithin_of_sharingSim {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {SourceResource TargetResource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (selIa selIb : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selIa n O_int O_out) → F n) → ((i : selIb n O_int O_out) → F n) →
      PMF (ProbeView (F n) O_int O_out))
    {ShareWithin : ℕ → SourceResource → BinarySharingAdversary F Wire d → Prop}
    {ProbeWithin : ℕ → TargetResource → BinaryProbeAdversary F Wire d → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hShare : Game.IndistinguishableWithin (binarySharingRealGame G)
      (binarySharingIdealGame selIa selIb sim) ShareWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hSelA : ∀ n r adv, ProbeWithin n r adv →
      (selIa n (adv.intProbes n) (adv.outProbes n)).card ≤ d n)
    (hSelB : ∀ n r adv, ProbeWithin n r adv →
      (selIb n (adv.intProbes n) (adv.outProbes n)).card ≤ d n)
    (hWithin : ∀ n r adv, ProbeWithin n r adv →
      ShareWithin n (mapRes n r) (binProbeToSharingAdv adv)) :
    Game.IndistinguishableWithin (binaryProbeRealGame G)
      (binaryProbeIdealGame fun n O_int O_out =>
        (PMF.uniformOfFintype ((i : selIa n O_int O_out) → F n)).bind fun aI =>
          (PMF.uniformOfFintype ((i : selIb n O_int O_out) → F n)).bind (sim n O_int O_out aI))
      ProbeWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using Game.IndistinguishableWithin.of_reduction hShare
    binProbeToSharingAdv mapRes (fun _ _ => 1) (fun _ _ => 0) hWithin
    fun n r adv hadv => by
      have hreal : binaryProbeRealGame G adv n =
          binarySharingRealGame G (binProbeToSharingAdv adv) n := by
        simp only [binaryProbeRealGame, binarySharingRealGame, binProbeToSharingAdv, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ss _ =>
          Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        simp only [PMF.bind_map, Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
        rw [decode_encodeSecret ha, decode_encodeSecret hb]
      have hideal : binaryProbeIdealGame (fun n O_int O_out =>
          (PMF.uniformOfFintype ((i : selIa n O_int O_out) → F n)).bind fun aI =>
            (PMF.uniformOfFintype ((i : selIb n O_int O_out) → F n)).bind (sim n O_int O_out aI))
          adv n = binarySharingIdealGame selIa selIb sim (binProbeToSharingAdv adv) n := by
        simp only [binaryProbeIdealGame, binarySharingIdealGame, binProbeToSharingAdv,
          PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ss _ => ?_
        rw [← encodeSecret_map_restrict (hSelA n r adv hadv) ss.1, PMF.bind_map]
        dsimp only [Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
        rw [← encodeSecret_map_restrict (hSelB n r adv hadv) ss.2]
        simp only [PMF.bind_map, Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b hb => ?_
        rw [decode_encodeSecret ha, decode_encodeSecret hb]
      rw [hreal, hideal, one_mul, add_zero]

/-- Package `G.diag` under an `ε`-sharing-simulator for `G` with the exact same error `ε`. -/
theorem diag_unarySharing_of_sharingSim {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {SourceResource TargetResource : Type*} (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (selI : ∀ n, Finset (Wire n) → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
    (sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
      ((i : selI n O_int O_out) → F n) → ((i : selI n O_int O_out) → F n) →
      PMF (ProbeView (F n) O_int O_out))
    {BinWithin : ℕ → SourceResource → BinarySharingAdversary F Wire d → Prop}
    {UnWithin : ℕ → TargetResource → UnarySharingAdversary F Wire d → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hG : Game.IndistinguishableWithin (binarySharingRealGame G)
      (binarySharingIdealGame selI selI sim) BinWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hWithin : ∀ n r adv, UnWithin n r adv →
      BinWithin n (mapRes n r) (diagSharingAdv adv)) :
    Game.IndistinguishableWithin (unarySharingRealGame fun n => (G n).diag)
      (unarySharingIdealGame selI fun n O_int O_out aI => sim n O_int O_out aI aI)
      UnWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using Game.IndistinguishableWithin.of_reduction hG diagSharingAdv
    mapRes (fun _ _ => 1) (fun _ _ => 0) hWithin
    fun n _ adv _ => by
      simp only [unarySharingRealGame, binarySharingRealGame, unarySharingIdealGame,
        binarySharingIdealGame, diagSharingAdv, BinaryGadget.diag, UnaryGadget.observe,
        BinaryGadget.observe, PMF.bind_map, one_mul, add_zero]
      dsimp only [Function.comp_def]
      exact le_rfl

/-! ### 3. Uniform-Secret Prediction Games (`UnaryProbeGuessGame`, `BinaryProbeGuessGame`) -/

/-- Non-adaptive secret-guessing adversary against a unary gadget family `G`. -/
structure UnaryProbeGuessAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Randomized secret predictor receiving the probe observation. -/
  guess : ∀ n, ProbeView (F n) (intProbes n) (outProbes n) → ProbComp (F n)

/-- Non-adaptive secret-guessing adversary against a binary gadget with fixed `secondSecret n`. -/
structure BinaryProbeGuessAdversary (F Wire : ℕ → Type*) (d : ℕ → ℕ) where
  /-- Fixed set of probed internal wires at security parameter `n`. -/
  intProbes : ∀ n, Finset (Wire n)
  /-- Fixed set of probed output shares at security parameter `n`. -/
  outProbes : ∀ n, Finset (Fin (d n + 1))
  /-- Adversarially chosen second input secret at security parameter `n`. -/
  secondSecret : ∀ n, F n
  /-- Randomized predictor for the first secret receiving the probe observation. -/
  guess : ∀ n, ProbeView (F n) (intProbes n) (outProbes n) → ProbComp (F n)

private def unaryProbeGuessPointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ} [∀ n, Zero (F n)]
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (g : ProbeView (F n₀) O_int O_out → F n₀) : UnaryProbeGuessAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  guess m := if hm : m = n₀
    then fun v => pure (hm.symm ▸ g (pointProbeCast hm v))
    else fun _ => pure 0

private def binaryProbeGuessPointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ} [∀ n, Zero (F n)]
    (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1))) (s₂ : F n₀)
    (g : ProbeView (F n₀) O_int O_out → F n₀) : BinaryProbeGuessAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  secondSecret m := if hm : m = n₀ then hm.symm ▸ s₂ else 0
  guess m := if hm : m = n₀
    then fun v => pure (hm.symm ▸ g (pointProbeCast hm v))
    else fun _ => pure 0

/-- Uniform-secret guessing game for a unary gadget family `G`. -/
@[expose] noncomputable def unaryProbeGuessGame {F Wire : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {d : ℕ → ℕ}
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (adv : UnaryProbeGuessAdversary F Wire d)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (F n)).bind fun s =>
    ((encodeSecret (d n) s).bind ((G n).observe (adv.intProbes n) (adv.outProbes n))).bind
      fun view => (ProbComp.eval (adv.guess n view)).map fun g => decide (g = s)

/-- Uniform-first-secret guessing game for a binary gadget family `G` with `adv.secondSecret n`. -/
@[expose] noncomputable def binaryProbeGuessGame {F Wire : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {d : ℕ → ℕ}
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (adv : BinaryProbeGuessAdversary F Wire d)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (F n)).bind fun s₁ =>
    ((encodeSecret (d n) s₁).bind fun a =>
      (encodeSecret (d n) (adv.secondSecret n)).bind
        ((G n).observe (adv.intProbes n) (adv.outProbes n) a)).bind fun view =>
      (ProbComp.eval (adv.guess n view)).map fun g => decide (g = s₁)

/-! ### 4. Sharpness Separations -/

private theorem not_indistinguishableWithin_of_agreeing_ideal {Adv Resource : Type*}
    {real ideal : Adv → ℕ → Game} {Within : ℕ → Resource → Adv → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {r₀ : Resource} {adv₀ adv₁ : Adv} (hw₀ : Within n₀ r₀ adv₀)
    (hw₁ : Within n₀ r₀ adv₁) (hid : ideal adv₀ n₀ = ideal adv₁ n₀)
    (hε : ε n₀ r₀ + ε n₀ r₀ < Game.advantage (real adv₀ n₀) (real adv₁ n₀)) :
    ¬ Game.IndistinguishableWithin real ideal Within ε := fun hsim =>
  not_le_of_gt hε <| calc
    Game.advantage (real adv₀ n₀) (real adv₁ n₀)
      ≤ Game.advantage (real adv₀ n₀) (ideal adv₀ n₀) +
          Game.advantage (ideal adv₀ n₀) (real adv₁ n₀) := Game.advantage_triangle _ _ _
    _ = Game.advantage (real adv₀ n₀) (ideal adv₀ n₀) +
          Game.advantage (real adv₁ n₀) (ideal adv₁ n₀) := by
        rw [hid, Game.advantage_comm (ideal adv₁ n₀) (real adv₁ n₀)]
    _ ≤ ε n₀ r₀ + ε n₀ r₀ := add_le_add (hsim n₀ r₀ adv₀ hw₀) (hsim n₀ r₀ adv₁ hw₁)

private theorem not_indistinguishableWithin_unaryProbe_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₀ s₁ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool)
    (hw₀ : Within n₀ r₀ (unaryProbePointAdv n₀ O_int O_out s₀ D))
    (hw₁ : Within n₀ r₀ (unaryProbePointAdv n₀ O_int O_out s₁ D))
    (hε : ε n₀ r₀ + ε n₀ r₀ <
      Game.advantage (unaryProbeRealGame G (unaryProbePointAdv n₀ O_int O_out s₀ D) n₀)
        (unaryProbeRealGame G (unaryProbePointAdv n₀ O_int O_out s₁ D) n₀)) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within ε :=
  fun ⟨sim, hsim⟩ => not_indistinguishableWithin_of_agreeing_ideal hw₀ hw₁
    (by rw [unaryProbeIdealGame_pointAdv, unaryProbeIdealGame_pointAdv]) hε hsim

private theorem not_indistinguishableWithin_binaryProbe_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (s₀ s₁ s₂ : F n₀) (D : ProbeView (F n₀) O_int O_out → Bool)
    (hw₀ : Within n₀ r₀ (binaryProbePointAdv n₀ O_int O_out s₀ s₂ D))
    (hw₁ : Within n₀ r₀ (binaryProbePointAdv n₀ O_int O_out s₁ s₂ D))
    (hε : ε n₀ r₀ + ε n₀ r₀ <
      Game.advantage (binaryProbeRealGame G (binaryProbePointAdv n₀ O_int O_out s₀ s₂ D) n₀)
        (binaryProbeRealGame G (binaryProbePointAdv n₀ O_int O_out s₁ s₂ D) n₀)) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within ε :=
  fun ⟨sim, hsim⟩ => not_indistinguishableWithin_of_agreeing_ideal hw₀ hw₁
    (by rw [binaryProbeIdealGame_pointAdv, binaryProbeIdealGame_pointAdv]) hε hsim

private theorem unaryProbeRealGame_eq_pure_of_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) [DecidableEq (F n₀)]
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (recover : ProbeView (F n₀) O_int O_out → F n₀)
    (hrec : ∀ s : F n₀, ∀ v ∈ ((encodeSecret (d n₀) s).bind ((G n₀).observe O_int O_out)).support,
      recover v = s) (s target : F n₀) :
    unaryProbeRealGame G
      (unaryProbePointAdv n₀ O_int O_out s fun v => decide (recover v = target)) n₀ =
      PMF.pure (decide (s = target)) := by
  rw [unaryProbeRealGame_pointAdv, ← PMF.bind_pure_comp]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _
    (fun _ => PMF.pure (decide (s = target))) fun v hv => ?_).trans (PMF.bind_const _ _)
  simp [hrec s v hv]

private theorem probComp_eval_pure_map_decide {α : Type*} [DecidableEq α] (x s : α) :
    (Cslib.ProbComp.eval (pure x)).map (fun r => decide (r = s)) = PMF.pure (decide (x = s)) := by
  rw [Cslib.ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.pure_bind]; rfl

private theorem unaryProbeGuessGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (g : ProbeView (F n₀) O_int O_out → F n₀) :
    unaryProbeGuessGame G (unaryProbeGuessPointAdv n₀ O_int O_out g) n₀ =
      (PMF.uniformOfFintype (F n₀)).bind fun s =>
        ((encodeSecret (d n₀) s).bind ((G n₀).observe O_int O_out)).bind fun v =>
          PMF.pure (decide (g v = s)) := by
  simp only [unaryProbeGuessGame, unaryProbeGuessPointAdv, ↓reduceDIte]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  simp_rw [probComp_eval_pure_map_decide]
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp)
    (fun O P => (encodeSecret (d n₀) s).bind ((G n₀).observe O P))
    (fun v => PMF.pure (decide (g v = s)))

private theorem unaryProbeGuess_succ_of_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (recover : ProbeView (F n₀) O_int O_out → F n₀)
    (hrec : ∀ s : F n₀, ∀ v ∈ ((encodeSecret (d n₀) s).bind ((G n₀).observe O_int O_out)).support,
      recover v = s) :
    Game.succProbability
      (unaryProbeGuessGame G (unaryProbeGuessPointAdv n₀ O_int O_out recover) n₀) = 1 := by
  have hgame : unaryProbeGuessGame G (unaryProbeGuessPointAdv n₀ O_int O_out recover) n₀ =
      PMF.pure true := by
    rw [unaryProbeGuessGame_pointAdv]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun s _ => (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
        fun v hv => by simp [hrec s v hv]).trans (PMF.bind_const _ _)).trans
      (PMF.bind_const _ _)
  simp [Game.succProbability, hgame]

private theorem binaryProbeRealGame_eq_pure_of_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ) [DecidableEq (F n₀)]
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1))) (s₂ : F n₀)
    (recover : ProbeView (F n₀) O_int O_out → F n₀)
    (hrec : ∀ s₁ : F n₀, ∀ v ∈ ((encodeSecret (d n₀) s₁).bind fun a =>
        (encodeSecret (d n₀) s₂).bind ((G n₀).observe O_int O_out a)).support,
      recover v = s₁) (s₁ target : F n₀) :
    binaryProbeRealGame G
      (binaryProbePointAdv n₀ O_int O_out s₁ s₂ fun v => decide (recover v = target)) n₀ =
      PMF.pure (decide (s₁ = target)) := by
  rw [binaryProbeRealGame_pointAdv, ← PMF.bind_pure_comp]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _
    (fun _ => PMF.pure (decide (s₁ = target))) fun v hv => ?_).trans (PMF.bind_const _ _)
  simp [hrec s₁ v hv]

private theorem binaryProbeGuessGame_pointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1))) (s₂ : F n₀)
    (g : ProbeView (F n₀) O_int O_out → F n₀) :
    binaryProbeGuessGame G (binaryProbeGuessPointAdv n₀ O_int O_out s₂ g) n₀ =
      (PMF.uniformOfFintype (F n₀)).bind fun s₁ =>
        ((encodeSecret (d n₀) s₁).bind fun a =>
          (encodeSecret (d n₀) s₂).bind ((G n₀).observe O_int O_out a)).bind fun v =>
            PMF.pure (decide (g v = s₁)) := by
  simp only [binaryProbeGuessGame, binaryProbeGuessPointAdv, ↓reduceDIte]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s₁ _ => ?_
  simp_rw [probComp_eval_pure_map_decide]
  exact probe_point_cast_congr n₀ O_int O_out (by simp) (by simp)
    (fun O P => (encodeSecret (d n₀) s₁).bind fun a =>
      (encodeSecret (d n₀) s₂).bind ((G n₀).observe O P a))
    (fun v => PMF.pure (decide (g v = s₁)))

private theorem binaryProbeGuess_succ_of_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n)) (n₀ : ℕ)
    (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1))) (s₂ : F n₀)
    (recover : ProbeView (F n₀) O_int O_out → F n₀)
    (hrec : ∀ s₁ : F n₀, ∀ v ∈ ((encodeSecret (d n₀) s₁).bind fun a =>
        (encodeSecret (d n₀) s₂).bind ((G n₀).observe O_int O_out a)).support,
      recover v = s₁) :
    Game.succProbability
        (binaryProbeGuessGame G (binaryProbeGuessPointAdv n₀ O_int O_out s₂ recover) n₀) = 1 := by
  have hgame :
      binaryProbeGuessGame G (binaryProbeGuessPointAdv n₀ O_int O_out s₂ recover) n₀ =
        PMF.pure true := by
    rw [binaryProbeGuessGame_pointAdv]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun s₁ _ => (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
        fun v hv => by simp [hrec s₁ v hv]).trans (PMF.bind_const _ _)).trans
      (PMF.bind_const _ _)
  simp [Game.succProbability, hgame]

private theorem unaryProbe_fullOut_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a)
    (s : F n₀) (v : ProbeView (F n₀) ∅ Finset.univ)
    (hv : v ∈ ((encodeSecret (d n₀) s).bind ((G n₀).observe ∅ Finset.univ)).support) :
    (∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) = s := by
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
  simp only [UnaryGadget.observe, PMF.mem_support_map_iff] at hv'
  rcases hv' with ⟨tr, htr, rfl⟩
  simpa [GadgetTrace.observe, decode] using (hdec a tr htr).trans (decode_encodeSecret ha)

private theorem advantage_unaryProbe_fullOut_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (F n₀)]
    (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) :
    let D : ProbeView (F n₀) (d := d n₀) (Wire := Wire n₀) ∅ Finset.univ → Bool :=
      fun v => decide ((∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) = s₀)
    Game.advantage (unaryProbeRealGame G (unaryProbePointAdv n₀ ∅ Finset.univ s₀ D) n₀)
      (unaryProbeRealGame G (unaryProbePointAdv n₀ ∅ Finset.univ s₁ D) n₀) = 1 := by
  intro D
  have h0 := unaryProbeRealGame_eq_pure_of_recover G n₀ ∅ Finset.univ _
    (unaryProbe_fullOut_recover G n₀ hdec) s₀ s₀
  have h1 := unaryProbeRealGame_eq_pure_of_recover G n₀ ∅ Finset.univ _
    (unaryProbe_fullOut_recover G n₀ hdec) s₁ s₀
  simp [D, h0, h1, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- Sharpness at `d + 1` output probes (unary): refutes any simulator with `ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_unaryProbe_fullOut {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = Finset.univ → Within n₀ r₀ adv)
    (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_unaryProbe_pointAdv G Within ε ∅ Finset.univ s₀ s₁ _
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (by rw [advantage_unaryProbe_fullOut_eq_one G n₀ hdec hne]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

/-- No `ε n₀ r₀ < 1` `Game.SuccWithin` bound holds when `d n₀ + 1` output shares may be probed. -/
theorem not_succWithin_unaryProbeGuess_fullOut {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeGuessAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = Finset.univ → Within n₀ r₀ adv)
    (hdec : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, decode tr.output = decode a)
    (hε : ε n₀ r₀ < 1) : ¬ Game.SuccWithin (unaryProbeGuessGame G) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (unaryProbeGuessPointAdv n₀ ∅ Finset.univ _)
    (hWithin _ (by simp [unaryProbeGuessPointAdv]) (by simp [unaryProbeGuessPointAdv]))
    (by rw [unaryProbeGuess_succ_of_recover G n₀ ∅ Finset.univ _
          (unaryProbe_fullOut_recover G n₀ hdec)]
        exact hε)

private theorem binaryProbe_fullOut_sum {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) (op : F n₀ → F n₀ → F n₀)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    (s₁ s₂ : F n₀) (v : ProbeView (F n₀) ∅ Finset.univ)
    (hv : v ∈ ((encodeSecret (d n₀) s₁).bind fun a =>
      (encodeSecret (d n₀) s₂).bind ((G n₀).observe ∅ Finset.univ a)).support) :
    (∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) = op s₁ s₂ := by
  supp_cases hv with ⟨a, ha, b, hb, hv''⟩
  simp only [BinaryGadget.observe, PMF.mem_support_map_iff] at hv''
  rcases hv'' with ⟨tr, htr, rfl⟩
  simpa [GadgetTrace.observe, decode] using
    (hdec a b tr htr).trans (by rw [decode_encodeSecret ha, decode_encodeSecret hb])

private theorem advantage_binaryProbe_fullOut_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (F n₀)] (op : F n₀ → F n₀ → F n₀)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    {s₀ s₁ s₂ : F n₀} (hne : op s₀ s₂ ≠ op s₁ s₂) :
    let D : ProbeView (F n₀) (d := d n₀) (Wire := Wire n₀) ∅ Finset.univ → Bool :=
      fun v => decide ((∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩) = op s₀ s₂)
    Game.advantage (binaryProbeRealGame G (binaryProbePointAdv n₀ ∅ Finset.univ s₀ s₂ D) n₀)
      (binaryProbeRealGame G (binaryProbePointAdv n₀ ∅ Finset.univ s₁ s₂ D) n₀) = 1 := by
  intro D
  have hreal : ∀ t, binaryProbeRealGame G (binaryProbePointAdv n₀ ∅ Finset.univ t s₂ D) n₀ =
      PMF.pure (decide (op t s₂ = op s₀ s₂)) := fun t => by
    rw [binaryProbeRealGame_pointAdv, ← PMF.bind_pure_comp]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (decide (op t s₂ = op s₀ s₂))) fun v hv => ?_).trans
      (PMF.bind_const _ _)
    simp [D, binaryProbe_fullOut_sum G n₀ op hdec t s₂ v hv]
  simp [hreal s₀, hreal s₁, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- Sharpness at `d + 1` output probes (binary): refutes any simulator with `ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_binaryProbe_fullOut {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (op : F n₀ → F n₀ → F n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = Finset.univ → Within n₀ r₀ adv)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    {s₀ s₁ s₂ : F n₀} (hne : op s₀ s₂ ≠ op s₁ s₂) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_binaryProbe_pointAdv G Within ε ∅ Finset.univ s₀ s₁ s₂ _
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (by rw [advantage_binaryProbe_fullOut_eq_one G n₀ op hdec hne]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

/-- No `ε n₀ r₀ < 1` `Game.SuccWithin` bound holds for `binaryProbeGuessGame` at `d + 1` output
probes. -/
theorem not_succWithin_binaryProbeGuess_fullOut {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeGuessAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (op : F n₀ → F n₀ → F n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = Finset.univ → Within n₀ r₀ adv)
    (hdec : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, decode tr.output = op (decode a) (decode b))
    (s₂ : F n₀) (inv : F n₀ → F n₀) (hinv : ∀ s₁, inv (op s₁ s₂) = s₁) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (binaryProbeGuessGame G) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀
    (binaryProbeGuessPointAdv n₀ ∅ Finset.univ s₂
      fun v => inv (∑ i : Fin (d n₀ + 1), v.output ⟨i, Finset.mem_univ i⟩))
    (hWithin _ (by simp [binaryProbeGuessPointAdv]) (by simp [binaryProbeGuessPointAdv]))
    (by rw [binaryProbeGuess_succ_of_recover G n₀ ∅ Finset.univ s₂ _ fun s₁ v hv => by
          rw [binaryProbe_fullOut_sum G n₀ op hdec s₁ s₂ v hv, hinv]]
        exact hε)

private theorem unaryProbe_fullIn_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (Wire n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hin : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, ∀ i, tr.wires (inWire i) = a i)
    (s : F n₀) (v : ProbeView (F n₀) (Finset.univ.image inWire) ∅)
    (hv : v ∈ ((encodeSecret (d n₀) s).bind
      ((G n₀).observe (Finset.univ.image inWire) ∅)).support) :
    (∑ i : Fin (d n₀ + 1),
      v.internal ⟨inWire i, Finset.mem_image_of_mem inWire (Finset.mem_univ i)⟩) = s := by
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
  simp only [UnaryGadget.observe, PMF.mem_support_map_iff] at hv'
  rcases hv' with ⟨tr, htr, rfl⟩
  simpa [GadgetTrace.observe, hin a tr htr, decode] using decode_encodeSecret ha

private theorem advantage_unaryProbe_fullIn_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (Wire n₀)] [DecidableEq (F n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hin : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, ∀ i, tr.wires (inWire i) = a i)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) :
    let O_int := Finset.univ.image inWire
    let D : ProbeView (F n₀) (d := d n₀) (Wire := Wire n₀) O_int ∅ → Bool := fun v => decide
      ((∑ i : Fin (d n₀ + 1),
        v.internal ⟨inWire i, Finset.mem_image_of_mem inWire (Finset.mem_univ i)⟩) = s₀)
    Game.advantage (unaryProbeRealGame G (unaryProbePointAdv n₀ O_int ∅ s₀ D) n₀)
      (unaryProbeRealGame G (unaryProbePointAdv n₀ O_int ∅ s₁ D) n₀) = 1 := by
  intro O_int D
  have h0 := unaryProbeRealGame_eq_pure_of_recover G n₀ O_int ∅ _
    (unaryProbe_fullIn_recover G n₀ inWire hin) s₀ s₀
  have h1 := unaryProbeRealGame_eq_pure_of_recover G n₀ O_int ∅ _
    (unaryProbe_fullIn_recover G n₀ inWire hin) s₁ s₀
  simp [D, h0, h1, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- Sharpness at `d + 1` internal probes (`O_out = ∅`, unary): refutes any simulator with
`ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_unaryProbe_fullIn {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, UnaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → UnaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) [DecidableEq (Wire n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = Finset.univ.image inWire → adv.outProbes n₀ = ∅ →
      Within n₀ r₀ adv)
    (hin : ∀ a, ∀ tr ∈ ((G n₀).eval a).support, ∀ i, tr.wires (inWire i) = a i)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame G) (unaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_unaryProbe_pointAdv G Within ε (Finset.univ.image inWire) ∅
    s₀ s₁ _ (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (by rw [advantage_unaryProbe_fullIn_eq_one G n₀ inWire hin hne]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

private theorem binaryProbe_fullIn_recover {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (Wire n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hin : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, ∀ i, tr.wires (inWire i) = a i)
    (s₁ s₂ : F n₀) (v : ProbeView (F n₀) (Finset.univ.image inWire) ∅)
    (hv : v ∈ ((encodeSecret (d n₀) s₁).bind fun a =>
      (encodeSecret (d n₀) s₂).bind ((G n₀).observe (Finset.univ.image inWire) ∅ a)).support) :
    (∑ i : Fin (d n₀ + 1),
      v.internal ⟨inWire i, Finset.mem_image_of_mem inWire (Finset.mem_univ i)⟩) = s₁ := by
  supp_cases hv with ⟨a, ha, b, _, hv''⟩
  simp only [BinaryGadget.observe, PMF.mem_support_map_iff] at hv''
  rcases hv'' with ⟨tr, htr, rfl⟩
  simpa [GadgetTrace.observe, hin a b tr htr, decode] using decode_encodeSecret ha

private theorem advantage_binaryProbe_fullIn_eq_one {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)] (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (n₀ : ℕ) [DecidableEq (Wire n₀)] [DecidableEq (F n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hin : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, ∀ i, tr.wires (inWire i) = a i)
    {s₀ s₁ s₂ : F n₀} (hne : s₀ ≠ s₁) :
    let O_int := Finset.univ.image inWire
    let D : ProbeView (F n₀) (d := d n₀) (Wire := Wire n₀) O_int ∅ → Bool := fun v => decide
      ((∑ i : Fin (d n₀ + 1),
        v.internal ⟨inWire i, Finset.mem_image_of_mem inWire (Finset.mem_univ i)⟩) = s₀)
    Game.advantage (binaryProbeRealGame G (binaryProbePointAdv n₀ O_int ∅ s₀ s₂ D) n₀)
      (binaryProbeRealGame G (binaryProbePointAdv n₀ O_int ∅ s₁ s₂ D) n₀) = 1 := by
  intro O_int D
  have h0 := binaryProbeRealGame_eq_pure_of_recover G n₀ O_int ∅ s₂ _
    (binaryProbe_fullIn_recover G n₀ inWire hin · s₂) s₀ s₀
  have h1 := binaryProbeRealGame_eq_pure_of_recover G n₀ O_int ∅ s₂ _
    (binaryProbe_fullIn_recover G n₀ inWire hin · s₂) s₁ s₀
  simp [D, h0, h1, hne.symm, Game.advantage_pure_false, Game.succProbability]

/-- Sharpness at `d + 1` internal probes (`O_out = ∅`, binary): refutes any simulator with
`ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_binaryProbe_fullIn {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    {Resource : Type*} [∀ n, AddCommGroup (F n)] [∀ n, Fintype (F n)]
    (G : ∀ n, BinaryGadget (F n) (d n) (Wire n))
    (Within : ℕ → Resource → BinaryProbeAdversary F Wire d → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) [DecidableEq (Wire n₀)] (inWire : Fin (d n₀ + 1) → Wire n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = Finset.univ.image inWire → adv.outProbes n₀ = ∅ →
      Within n₀ r₀ adv)
    (hin : ∀ a b, ∀ tr ∈ ((G n₀).eval a b).support, ∀ i, tr.wires (inWire i) = a i)
    {s₀ s₁ : F n₀} (hne : s₀ ≠ s₁) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (Wire n)) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame G) (binaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_binaryProbe_pointAdv G Within ε (Finset.univ.image inWire) ∅
    s₀ s₁ 0 _ (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (by rw [advantage_binaryProbe_fullIn_eq_one G n₀ inWire hin hne]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

private theorem advantage_brokenMul_probe_eq_one (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {d : ℕ → ℕ}
    (n₀ : ℕ) [Nontrivial (F n₀)] :
    let O_int : Finset (BrokenMulWire (d n₀)) := {BrokenMulWire.unmaskedProd}
    let D : ProbeView (F n₀) (d := d n₀) (Wire := BrokenMulWire (d n₀)) O_int ∅ → Bool :=
      fun v => decide (v.internal ⟨BrokenMulWire.unmaskedProd, Finset.mem_singleton_self _⟩ = 1)
    Game.advantage
        (binaryProbeRealGame (fun n => brokenMul (F n) (d n))
          (binaryProbePointAdv n₀ O_int ∅ 1 1 D) n₀)
        (binaryProbeRealGame (fun n => brokenMul (F n) (d n))
          (binaryProbePointAdv n₀ O_int ∅ 0 1 D) n₀) = 1 := by
  intro O_int D
  rw [binaryProbeRealGame_pointAdv, binaryProbeRealGame_pointAdv]
  exact brokenMul_attack_advantage_one (F n₀) (d n₀)

/-- `brokenMul` fails concrete simulator indistinguishability at `1` internal probe (`ε < 2⁻¹`). -/
theorem not_indistinguishableWithin_brokenMul (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → BinaryProbeAdversary F (fun n => BrokenMulWire (d n)) d → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) [Nontrivial (F n₀)]
    (hWithin : ∀ adv, adv.intProbes n₀ = {BrokenMulWire.unmaskedProd} →
      adv.outProbes n₀ = ∅ → Within n₀ r₀ adv) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (BrokenMulWire (d n))) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (F n) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame fun n => brokenMul (F n) (d n))
        (binaryProbeIdealGame sim) Within ε := by
  classical
  refine not_indistinguishableWithin_binaryProbe_pointAdv (fun n => brokenMul (F n) (d n))
    Within ε {BrokenMulWire.unmaskedProd} ∅ 1 0 1 _
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (hWithin _ (by simp [binaryProbePointAdv]) (by simp [binaryProbePointAdv]))
    (by rw [advantage_brokenMul_probe_eq_one F n₀]
        exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num))

/-- `brokenMul` refutes `Game.SuccWithin` for any `ε n₀ r₀ < 1` at `1` internal probe. -/
theorem not_succWithin_brokenMulGuess (F : ℕ → Type*)
    [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → BinaryProbeGuessAdversary F (fun n => BrokenMulWire (d n)) d → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource)
    (hWithin : ∀ adv, adv.intProbes n₀ = {BrokenMulWire.unmaskedProd} →
      adv.outProbes n₀ = ∅ → Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (binaryProbeGuessGame fun n => brokenMul (F n) (d n)) Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀
    (binaryProbeGuessPointAdv n₀ {BrokenMulWire.unmaskedProd} ∅ 1
      fun v => v.internal ⟨BrokenMulWire.unmaskedProd, Finset.mem_singleton_self _⟩)
    (hWithin _ (by simp [binaryProbeGuessPointAdv]) (by simp [binaryProbeGuessPointAdv])) ?_
  rw [binaryProbeGuess_succ_of_recover (fun n => brokenMul (F n) (d n)) n₀
      {BrokenMulWire.unmaskedProd} ∅ 1 _ fun _ _ hv => by
        supp_cases hv with ⟨a, ha, b, hb, hv''⟩
        simp only [BinaryGadget.observe, PMF.mem_support_map_iff] at hv''
        rcases hv'' with ⟨tr, htr, rfl⟩
        simp only [brokenMul, PMF.mem_support_map_iff] at htr
        rcases htr with ⟨out, _, rfl⟩
        simp [GadgetTrace.observe, decode_encodeSecret ha, decode_encodeSecret hb]]
  exact hε

private noncomputable def unarySharingPointAdv {F Wire : ℕ → Type*} {d : ℕ → ℕ}
    [∀ n, Nonempty (F n)] (n₀ : ℕ) (O_int : Finset (Wire n₀)) (O_out : Finset (Fin (d n₀ + 1)))
    (a₀ : Sharing (F n₀) (d n₀)) (D : ProbeView (F n₀) O_int O_out → Bool) :
    UnarySharingAdversary F Wire d where
  intProbes m := if hm : m = n₀ then hm.symm ▸ O_int else ∅
  outProbes m := if hm : m = n₀ then hm.symm ▸ O_out else ∅
  chooseSharing m := if hm : m = n₀
    then hm.symm ▸ PMF.pure a₀ else PMF.pure fun _ => Classical.arbitrary (F m)
  distinguish m := if hm : m = n₀
    then fun _ v => PMF.pure (D (pointProbeCast hm v))
    else fun _ _ => PMF.pure false

/-- Separation between `t`-PINI and `t`-SNI (`idGadget`): although `idGadget` is `t`-PINI, no
simulator `(selI, sim)` satisfying the `t`-SNI budget `(selI n₀ ∅ {0}).card = 0` achieves concrete
`ε`-indistinguishability on `unarySharingRealGame` for `ε n₀ r₀ < 2⁻¹`. -/
theorem not_indistinguishableWithin_idGadget_tSNI (F : ℕ → Type*) [∀ n, Nonempty (F n)]
    {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UnarySharingAdversary F (fun _ => Empty) d → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource)
    (hWithin : ∀ adv, adv.intProbes n₀ = ∅ → adv.outProbes n₀ = {0} → Within n₀ r₀ adv)
    {a₀ a₁ : F n₀} (hne : a₀ ≠ a₁) (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ ∃ (selI : ∀ n, Finset Empty → Finset (Fin (d n + 1)) → Finset (Fin (d n + 1)))
        (sim : ∀ n (O_int : Finset Empty) (O_out : Finset (Fin (d n + 1))),
          ((i : selI n O_int O_out) → F n) → PMF (ProbeView (F n) O_int O_out)),
      (selI n₀ ∅ {0}).card = 0 ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun n => idGadget (F n) (d n))
        (unarySharingIdealGame selI sim) Within ε := by
  classical
  rintro ⟨selI, sim, hcard, hsim⟩
  let D : ProbeView (F n₀) (d := d n₀) (Wire := Empty) ∅ {0} → Bool :=
    fun v => decide (v.output ⟨0, Finset.mem_singleton_self 0⟩ = a₀)
  let mkAdv := fun c : F n₀ =>
    unarySharingPointAdv (F := F) (Wire := fun _ => Empty) (d := d) n₀ ∅ {0} (fun _ => c) D
  have hid : unarySharingIdealGame selI sim (mkAdv a₀) n₀ =
      unarySharingIdealGame selI sim (mkAdv a₁) n₀ := by
    simp only [unarySharingIdealGame, mkAdv, unarySharingPointAdv, ↓reduceDIte, PMF.pure_bind]
    rw [show (selI n₀ (if hm : n₀ = n₀ then ∅ else ∅)
        (if hm : n₀ = n₀ then {0} else ∅)).restrict (fun _ => a₀) =
      (selI n₀ (if hm : n₀ = n₀ then ∅ else ∅)
        (if hm : n₀ = n₀ then {0} else ∅)).restrict (fun _ => a₁) from funext fun i =>
      absurd (Finset.card_pos.mpr ⟨i.val, by simpa only [↓reduceDIte] using i.property⟩) (by omega)]
  have hreal0 : unarySharingRealGame (fun n => idGadget (F n) (d n)) (mkAdv a₀) n₀ =
      PMF.pure true := by
    simp [unarySharingRealGame, mkAdv, unarySharingPointAdv, idGadget, UnaryGadget.observe,
      GadgetTrace.observe, pointProbeCast, D, Finset.restrict]
  have hreal1 : unarySharingRealGame (fun n => idGadget (F n) (d n)) (mkAdv a₁) n₀ =
      PMF.pure false := by
    simp [unarySharingRealGame, mkAdv, unarySharingPointAdv, idGadget, UnaryGadget.observe,
      GadgetTrace.observe, pointProbeCast, D, Finset.restrict, hne.symm]
  exact not_indistinguishableWithin_of_agreeing_ideal
    (hWithin _ (by simp [mkAdv, unarySharingPointAdv]) (by simp [mkAdv, unarySharingPointAdv]))
    (hWithin _ (by simp [mkAdv, unarySharingPointAdv]) (by simp [mkAdv, unarySharingPointAdv]))
    hid (by rw [hreal0, hreal1, Game.advantage_pure_false, Game.succProbability]
            simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
            exact lt_of_lt_of_eq (add_lt_add hε hε) (by norm_num)) hsim

private theorem fin_last_ne_zero {k : ℕ} (hk : 1 ≤ k) : Fin.last k ≠ (0 : Fin (k + 1)) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_last, Fin.val_zero] at hv
  omega

/-- `k`-probe set on `MulWire k` breaking unrefreshed diagonal ISW fan-out over `ZMod 2`. -/
@[expose] def diagBadProbes (k : ℕ) : Finset (MulWire k) :=
  insert (MulWire.prod 0 (Fin.last k))
    (((Finset.univ.erase 0).erase (Fin.last k)).image MulWire.inA)

/-- `diagBadProbes k` uses at most `k` internal wires. -/
theorem card_diagBadProbes_le {k : ℕ} (hk : 1 ≤ k) : (diagBadProbes k).card ≤ k := by
  have hle : (((Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k)).image MulWire.inA).card ≤
      k - 1 := by
    calc (((Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k)).image MulWire.inA).card
        ≤ ((Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k)).card := Finset.card_image_le
      _ = (Finset.univ.erase (0 : Fin (k + 1))).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fin_last_ne_zero hk, Finset.mem_univ _⟩)
      _ = k - 1 := by simp
  exact (Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right hle 1).trans_eq (Nat.sub_add_cancel hk))

/-- Deterministic Boolean test on `diagBadProbes k`: returns `true` iff `a 0 * a (Fin.last k) = 1`
and all other shares `a i` (`i ≠ 0, Fin.last k`) vanish. -/
@[expose] def diagBadTest {k : ℕ} (v : @ProbeView (ZMod 2) k (MulWire k) (diagBadProbes k) ∅) :
    Bool :=
  decide (v.internal ⟨MulWire.prod 0 (Fin.last k), Finset.mem_insert_self _ _⟩ = 1 ∧
    ∀ i : Fin (k + 1), ∀ hi : i ≠ 0 ∧ i ≠ Fin.last k,
      v.internal ⟨MulWire.inA i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi.2, Finset.mem_erase.mpr
          ⟨hi.1, Finset.mem_univ _⟩⟩))⟩ = 0)

private theorem diagBadTest_observe_iswMul {k : ℕ} (a : Sharing (ZMod 2) k)
    (tr : GadgetTrace (ZMod 2) k (MulWire k))
    (htr : tr ∈ ((iswMul (ZMod 2) k).diag.eval a).support) :
    diagBadTest (GadgetTrace.observe (diagBadProbes k) ∅ tr) =
      decide (a 0 * a (Fin.last k) = 1 ∧ ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → a i = 0) := by
  simp only [BinaryGadget.diag, iswMul, PMF.mem_support_map_iff] at htr
  rcases htr with ⟨r, _, rfl⟩
  simp [diagBadTest, GadgetTrace.observe, iswMulTrace]

private theorem diagBadTest_eq_false_on_one {k : ℕ} (hk : 1 ≤ k) (a : Sharing (ZMod 2) k)
    (hdec : decode a = 1) :
    decide (a 0 * a (Fin.last k) = 1 ∧ ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → a i = 0) =
      false := by
  refine decide_eq_false ?_
  rintro ⟨hmul, hzero⟩
  obtain ⟨ha0, haLast⟩ : a 0 = 1 ∧ a (Fin.last k) = 1 :=
    (show ∀ x y : ZMod 2, x * y = 1 → x = 1 ∧ y = 1 from by decide) _ _ hmul
  have hsum : ∑ i : Fin (k + 1), a i = a 0 + a (Fin.last k) := by
    rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ (0 : Fin (k + 1))),
      ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (k + 1))) a
        (Finset.mem_erase.mpr ⟨fin_last_ne_zero hk, Finset.mem_univ _⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin (k + 1))).erase (Fin.last k), a i = 0 :=
      Finset.sum_eq_zero fun i hi =>
        hzero i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
    rw [hrest, add_zero]
  have hcontra : (0 : ZMod 2) = 1 := by
    calc (0 : ZMod 2) = 1 + 1 := by decide
      _ = a 0 + a (Fin.last k) := by rw [ha0, haLast]
      _ = decode a := hsum.symm
      _ = 1 := hdec
  exact absurd hcontra (by decide)

private theorem diagBadTest_iff_restrict_on_zero {k : ℕ} (hk : 1 ≤ k) (a : Sharing (ZMod 2) k)
    (hdec : decode a = 0) :
    let S : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
    have h0 : (0 : Fin (k + 1)) ∈ S :=
      Finset.mem_erase.mpr ⟨(fin_last_ne_zero hk).symm, Finset.mem_univ _⟩
    (a 0 * a (Fin.last k) = 1 ∧ ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → a i = 0) ↔
      Pi.single ⟨0, h0⟩ 1 = S.restrict a := by
  intro S h0
  constructor
  · rintro ⟨hmul, hzero⟩
    have ha0 : a 0 = 1 :=
      (show ∀ x y : ZMod 2, x * y = 1 → x = 1 from by decide) _ _ hmul
    funext i
    by_cases hi : i = ⟨0, h0⟩
    · subst hi; simp [S, Finset.restrict, ha0]
    · have hi0 : i.val ≠ 0 := fun h => hi (Subtype.ext h)
      have hiL : i.val ≠ Fin.last k := (Finset.mem_erase.mp i.property).1
      simp [Pi.single_eq_of_ne hi, Finset.restrict, (hzero i.val hi0 hiL).symm]
  · intro heq
    have ha0 : a 0 = 1 := by simpa [Finset.restrict] using (congrFun heq ⟨0, h0⟩).symm
    have hzero : ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → a i = 0 := fun i hi0 hiL => by
      have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hiL, Finset.mem_univ _⟩
      have hi_ne : (⟨i, hiS⟩ : ↥S) ≠ ⟨0, h0⟩ := fun h => hi0 (congrArg Subtype.val h)
      simpa [Pi.single_eq_of_ne hi_ne, Finset.restrict] using (congrFun heq ⟨i, hiS⟩).symm
    have hsumS : ∑ i ∈ S, a i = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (k + 1))
        (fun i hi hi0 => hzero i hi0 (Finset.mem_erase.mp hi).1) (fun h => absurd h0 h), ha0]
    have htot : a (Fin.last k) + ∑ i ∈ S, a i = 0 := by
      simpa [S, decode] using
        (Finset.add_sum_erase Finset.univ a (Finset.mem_univ (Fin.last k))).trans hdec
    have haLast : a (Fin.last k) = 1 := by
      rw [hsumS] at htot
      exact (eq_neg_of_add_eq_zero_left htot).trans (by decide)
    exact ⟨by rw [ha0, haLast]; decide, hzero⟩

private theorem iswMul_diag_zmod2_dist_on_zero {k : ℕ} (hk : 1 ≤ k) :
    (((encodeSecret k (0 : ZMod 2)).bind
      ((iswMul (ZMod 2) k).diag.observe (diagBadProbes k) ∅)).map diagBadTest) true =
      ((2 : ℕ) ^ k : ℝ≥0∞)⁻¹ := by
  let S : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
  have hScard : S.card ≤ k := by simp [S]
  have h0 : (0 : Fin (k + 1)) ∈ S :=
    Finset.mem_erase.mpr ⟨(fin_last_ne_zero hk).symm, Finset.mem_univ _⟩
  let targetS : ↥S → ZMod 2 := Pi.single ⟨0, h0⟩ 1
  have hmap : (((encodeSecret k (0 : ZMod 2)).bind
      ((iswMul (ZMod 2) k).diag.observe (diagBadProbes k) ∅)).map diagBadTest) =
      ((encodeSecret k (0 : ZMod 2)).map S.restrict).bind
        fun aS => PMF.pure (decide (targetS = aS)) := by
    rw [← PMF.bind_pure_comp, PMF.bind_bind, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    rw [UnaryGadget.observe, PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (decide (targetS = S.restrict a))) fun tr htr => ?_).trans
      (PMF.bind_const _ _)
    simp only [Function.comp_apply, diagBadTest_observe_iswMul _ tr htr]
    exact congrArg PMF.pure (decide_eq_decide.mpr
      (diagBadTest_iff_restrict_on_zero hk a (decode_encodeSecret ha)))
  rw [hmap, encodeSecret_map_restrict hScard 0]
  have hcardS : Fintype.card (↥S → ZMod 2) = 2 ^ k := by
    have : S.card = k := by simp [S]
    simp [Fintype.card_pi, ZMod.card, this]
  simp [hcardS]

private theorem iswMul_diag_zmod2_dist_on_one {k : ℕ} (hk : 1 ≤ k) :
    (((encodeSecret k (1 : ZMod 2)).bind
      ((iswMul (ZMod 2) k).diag.observe (diagBadProbes k) ∅)).map diagBadTest) =
      PMF.pure false := by
  rw [← PMF.bind_pure_comp]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
    fun v hv => ?_).trans (PMF.bind_const _ _)
  rcases (PMF.mem_support_bind_iff _ _ _).mp hv with ⟨a, ha, hv'⟩
  simp only [UnaryGadget.observe, PMF.mem_support_map_iff] at hv'
  rcases hv' with ⟨tr, htr, rfl⟩
  rw [Function.comp_apply, diagBadTest_observe_iswMul a tr htr,
    diagBadTest_eq_false_on_one hk a (decode_encodeSecret ha)]

/-- Exact `(2 ^ d)⁻¹` probing break on `(iswMul (ZMod 2) d).diag` using `≤ d` internal probes. -/
theorem advantage_iswMul_diag_zmod2_eq {d : ℕ} (hd : 1 ≤ d) :
    Game.advantage
      (((encodeSecret d (0 : ZMod 2)).bind
        ((iswMul (ZMod 2) d).diag.observe (diagBadProbes d) ∅)).map diagBadTest)
      (((encodeSecret d (1 : ZMod 2)).bind
        ((iswMul (ZMod 2) d).diag.observe (diagBadProbes d) ∅)).map diagBadTest) =
      ((2 : ℝ≥0) ^ d)⁻¹ := by
  rw [iswMul_diag_zmod2_dist_on_one hd, Game.advantage_pure_false, Game.succProbability,
    iswMul_diag_zmod2_dist_on_zero hd]
  ennreal_to_nnreal
  norm_cast

/-- Direct library-predicate refutation: unrefreshed diagonal fan-out `(iswMul (ZMod 2) d).diag`
is not `d`-probing secure for any `1 ≤ d` (contrasting `iswSquare_isTProbingSecure`). -/
theorem not_iswMul_diag_isTProbingSecure {d : ℕ} (hd : 1 ≤ d) :
    ¬ (iswMul (ZMod 2) d).diag.IsTProbingSecure d := by
  intro hsec
  have hzero := hsec.advantage_eq_zero (O_int := diagBadProbes d) (O_out := ∅)
    (by simpa using card_diagBadProbes_le hd) diagBadTest 0 1
  rw [advantage_iswMul_diag_zmod2_eq hd] at hzero
  exact absurd hzero (inv_ne_zero (pow_ne_zero d (by norm_num)))

/-- No simulator achieves `ε n₀ r₀ < (2 ^ (d n₀ + 1))⁻¹` against `(iswMul (ZMod 2) d).diag`. -/
theorem not_indistinguishableWithin_iswMul_diag_zmod2 {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UnaryProbeAdversary (fun _ => ZMod 2) (fun n => MulWire (d n)) d →
      Prop) (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) (hd : 1 ≤ d n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = diagBadProbes (d n₀) → adv.outProbes n₀ = ∅ →
      Within n₀ r₀ adv) (hε : ε n₀ r₀ < ((2 : ℝ≥0) ^ (d n₀ + 1))⁻¹) :
    ¬ ∃ sim : ∀ n (O_int : Finset (MulWire (d n))) (O_out : Finset (Fin (d n + 1))),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun n => (iswMul (ZMod 2) (d n)).diag)
        (unaryProbeIdealGame sim) Within ε := by
  refine not_indistinguishableWithin_unaryProbe_pointAdv
    (fun n => (iswMul (ZMod 2) (d n)).diag) Within ε (diagBadProbes (d n₀)) ∅ 0 1 diagBadTest
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv]))
    (hWithin _ (by simp [unaryProbePointAdv]) (by simp [unaryProbePointAdv])) ?_
  rw [unaryProbeRealGame_pointAdv, unaryProbeRealGame_pointAdv, advantage_iswMul_diag_zmod2_eq hd]
  exact lt_of_lt_of_eq (add_lt_add hε hε) (by rw [pow_succ', ← two_mul, mul_inv, two_mul]; ring)

/-- Using `idGadget` as refresh in `fanoutWithRefresh` inherits the `(2 ^ d)⁻¹` probing break. -/
theorem advantage_fanoutWithId_iswMul_zmod2_eq {d : ℕ} (hd : 1 ≤ d) :
    let O_int : Finset (SeqWire Empty (MulWire d) d) :=
      open scoped Classical in (diagBadProbes d).image SeqWire.second
    let D : ProbeView (ZMod 2) (d := d) (Wire := SeqWire Empty (MulWire d) d)
        O_int ∅ → Bool := fun v =>
      diagBadTest ⟨fun i => v.internal ⟨SeqWire.second i.val,
        open scoped Classical in Finset.mem_image_of_mem _ i.property⟩,
        fun j => (Finset.notMem_empty j.val).elim j.property⟩
    Game.advantage
      (((encodeSecret d (0 : ZMod 2)).bind
        (((iswMul (ZMod 2) d).fanoutWithRefresh (idGadget (ZMod 2) d)).observe O_int ∅)).map D)
      (((encodeSecret d (1 : ZMod 2)).bind
        (((iswMul (ZMod 2) d).fanoutWithRefresh (idGadget (ZMod 2) d)).observe O_int ∅)).map D) =
      ((2 : ℝ≥0) ^ d)⁻¹ := by
  classical
  intro O_int D
  have hobs : ∀ s : ZMod 2,
      ((encodeSecret d s).bind
        (((iswMul (ZMod 2) d).fanoutWithRefresh (idGadget (ZMod 2) d)).observe O_int ∅)).map D =
      ((encodeSecret d s).bind
        ((iswMul (ZMod 2) d).diag.observe (diagBadProbes d) ∅)).map diagBadTest := by
    intro s
    simp only [BinaryGadget.fanoutWithRefresh, BinaryGadget.diag, idGadget,
      UnaryGadget.observe, GadgetTrace.observe, ← PMF.bind_pure_comp, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, D]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun tr _ =>
        congrArg PMF.pure (congrArg diagBadTest (congrArg (ProbeView.mk _)
          (funext fun j => (Finset.notMem_empty j.val).elim j.property)))
  rw [hobs 0, hobs 1]
  exact advantage_iswMul_diag_zmod2_eq hd

/-- Exact uniform-secret guessing probability `1 / 2 + (2 ^ (d n₀ + 1))⁻¹` (`3 / 4` at `d = 1`)
on unrefreshed `(iswMul (ZMod 2) d).diag` using `≤ d n₀` internal probes. Contrast `iswSquare`,
whose `t`-probing security caps every `≤ d n₀`-probe guessing adversary at `1 / 2`. -/
theorem succProbability_iswMul_diag_guess_zmod2 {d : ℕ → ℕ} (n₀ : ℕ) (hd : 1 ≤ d n₀) :
    ∃ adv : UnaryProbeGuessAdversary (fun _ => ZMod 2) (fun n => MulWire (d n)) d,
      adv.intProbes n₀ = diagBadProbes (d n₀) ∧ adv.outProbes n₀ = ∅ ∧
      Game.succProbability
        (unaryProbeGuessGame (fun n => (iswMul (ZMod 2) (d n)).diag) adv n₀) =
        (2 : ℝ≥0)⁻¹ + ((2 : ℝ≥0) ^ (d n₀ + 1))⁻¹ := by
  refine ⟨unaryProbeGuessPointAdv n₀ (diagBadProbes (d n₀)) ∅
      fun v => if diagBadTest v then 0 else 1,
    by simp [unaryProbeGuessPointAdv], by simp [unaryProbeGuessPointAdv], ?_⟩
  have heq0 : (fun v : ProbeView (ZMod 2) (d := d n₀) (Wire := MulWire (d n₀))
      (diagBadProbes (d n₀)) ∅ => decide ((if diagBadTest v then (0 : ZMod 2) else 1) = 0)) =
      diagBadTest := funext fun v => by cases diagBadTest v <;> decide
  have heq1 : (fun v : ProbeView (ZMod 2) (d := d n₀) (Wire := MulWire (d n₀))
      (diagBadProbes (d n₀)) ∅ => decide ((if diagBadTest v then (0 : ZMod 2) else 1) = 1)) =
      not ∘ diagBadTest := funext fun v => by
    simp only [Function.comp_def]
    cases diagBadTest v <;> decide
  have h0 : (((encodeSecret (d n₀) (0 : ZMod 2)).bind
      ((iswMul (ZMod 2) (d n₀)).diag.observe (diagBadProbes (d n₀)) ∅)).bind fun v =>
        PMF.pure (decide ((if diagBadTest v then (0 : ZMod 2) else 1) = 0))) true =
      ((2 : ℕ) ^ d n₀ : ℝ≥0∞)⁻¹ := by
    change (PMF.map _ _) true = _
    rw [heq0]
    exact iswMul_diag_zmod2_dist_on_zero hd
  have h1 : (((encodeSecret (d n₀) (1 : ZMod 2)).bind
      ((iswMul (ZMod 2) (d n₀)).diag.observe (diagBadProbes (d n₀)) ∅)).bind fun v =>
        PMF.pure (decide ((if diagBadTest v then (0 : ZMod 2) else 1) = 1))) true = 1 := by
    change (PMF.map _ _) true = 1
    rw [heq1, ← PMF.map_comp, iswMul_diag_zmod2_dist_on_one hd, ← PMF.bind_pure_comp, PMF.pure_bind]
    simp
  have hu : ∀ x : ZMod 2, (PMF.uniformOfFintype (ZMod 2)) x = (2 : ℝ≥0∞)⁻¹ := fun x => by
    simp [ZMod.card]
  have hval : (unaryProbeGuessGame (fun n => (iswMul (ZMod 2) (d n)).diag)
      (unaryProbeGuessPointAdv n₀ (diagBadProbes (d n₀)) ∅
        fun v => if diagBadTest v then 0 else 1) n₀) true =
      (2 : ℝ≥0∞)⁻¹ * ((2 : ℕ) ^ d n₀ : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * 1 := by
    rw [unaryProbeGuessGame_pointAdv, PMF.bind_apply, tsum_fintype,
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_pair (by decide),
      hu 0, hu 1, h0, h1]
  rw [Game.succProbability, hval, mul_one]
  ennreal_to_nnreal
  simp [pow_succ', mul_comm, add_comm]

/-- No `ε n₀ r₀ < 2⁻¹ + (2 ^ (d n₀ + 1))⁻¹` guessing bound holds on unrefreshed
`(iswMul (ZMod 2) d).diag` when `Within` admits `diagBadProbes (d n₀)` (`≤ d n₀` probes). -/
theorem not_succWithin_iswMul_diag_guess_zmod2 {d : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UnaryProbeGuessAdversary (fun _ => ZMod 2) (fun n => MulWire (d n)) d →
      Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) (hd : 1 ≤ d n₀)
    (hWithin : ∀ adv, adv.intProbes n₀ = diagBadProbes (d n₀) → adv.outProbes n₀ = ∅ →
      Within n₀ r₀ adv)
    (hε : ε n₀ r₀ < (2 : ℝ≥0)⁻¹ + ((2 : ℝ≥0) ^ (d n₀ + 1))⁻¹) :
    ¬ Game.SuccWithin (unaryProbeGuessGame fun n => (iswMul (ZMod 2) (d n)).diag) Within ε := by
  obtain ⟨adv, hint, hout, hprob⟩ := succProbability_iswMul_diag_guess_zmod2 n₀ hd
  exact Game.SuccWithin.not_of_lt n₀ r₀ adv (hWithin adv hint hout) (hprob ▸ hε)

/-! ### 5. Non-Vacuity Witnesses and Boundary Checks -/

-- Positive and negative `unaryProbeRealGame` instances (`iswSquare` vs `idGadget`, `diag`)
private example :
    ∃ sim : ℕ → ∀ (O_int : Finset (SeqWire (RefreshWire 1) (MulWire 1) 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => iswSquare (ZMod 2) 1)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 1) (fun _ _ => 0) :=
  (UnaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin
    (fun _ => iswSquare (ZMod 2) 1) (fun _ => 1)).mp fun _ =>
      iswSquare_isTProbingSecure (ZMod 2) 1

private example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset Empty) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => idGadget (ZMod 2) 1)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_unaryProbe_fullOut (fun _ => idGadget (ZMod 2) 1)
    (WithinUnaryProbeBound fun _ => 2) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 ()
    (fun adv h1 h2 => by simp [WithinUnaryProbeBound, h1, h2])
    (fun a tr htr => by simp only [idGadget, PMF.mem_support_pure_iff] at htr; subst htr; rfl)
    (s₀ := 0) (s₁ := 1) (by decide) (by norm_num)

-- Positive and negative `binaryProbeRealGame` instances (`iswMul` vs `brokenMul`)
private example :
    ∃ sim : ℕ → ∀ (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame fun _ => iswMul (ZMod 2) 1)
        (binaryProbeIdealGame sim) (WithinBinaryProbeBound fun _ => 1) (fun _ _ => 0) :=
  (BinaryGadget.isTProbingSecure_iff_exists_indistinguishableWithin
    (fun _ => iswMul (ZMod 2) 1) (fun _ => 1)).mp fun _ =>
      (iswMul_isTSNI (ZMod 2) 1).toIsTNI.probingSecure_of_uniformSharing le_rfl

private example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset (BrokenMulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (binaryProbeRealGame fun _ => brokenMul (ZMod 2) 1)
        (binaryProbeIdealGame sim) (WithinBinaryProbeBound fun _ => 1) (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_brokenMul (fun _ => ZMod 2)
    (WithinBinaryProbeBound fun _ => 1) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 ()
    (fun adv h1 h2 => by simp [WithinBinaryProbeBound, h1, h2]) (by norm_num)

-- Positive and negative `unarySharingRealGame` instances (`maskedAdd.diag` vs `idGadget`)
private example :
    ∃ (S : ℕ → Finset (AddWire 1) → Finset (Fin 2) → Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (AddWire 1)) (O_out : Finset (Fin 2)),
        ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 → (S n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun _ => (maskedAdd (ZMod 2) 1).diag)
        (unarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out) sim)
        (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
        (fun _ _ => 0) := by
  classical
  let h := fun O_int O_out => maskedAdd_isTPINI (ZMod 2) 1 1 O_int O_out
  let S : ℕ → Finset (AddWire 1) → Finset (Fin 2) → Finset (Fin 2) := fun _ O_int O_out =>
    if hle : O_int.card + O_out.card ≤ 1 then Classical.choose (h O_int O_out hle) else ∅
  let simBin : ∀ n (O_int : Finset (AddWire 1)) (O_out : Finset (Fin 2)),
      ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) →
      ((i : ↥(S n O_int O_out ∪ O_out)) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out) :=
    fun n O_int O_out aS bS =>
      if hle : O_int.card + O_out.card ≤ 1 then
        Classical.choose (Classical.choose_spec (h O_int O_out hle))
          (fun i => aS ⟨i.val, by simp only [S, hle, ↓reduceDIte]; exact i.property⟩)
          (fun i => bS ⟨i.val, by simp only [S, hle, ↓reduceDIte]; exact i.property⟩)
      else PMF.pure ⟨fun _ => 0, fun _ => 0⟩
  have hBin : Game.IndistinguishableWithin (binarySharingRealGame fun _ => maskedAdd (ZMod 2) 1)
      (binarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out)
        (fun n O_int O_out => S n O_int O_out ∪ O_out) simBin)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
      (fun _ _ => 0) := fun n _ adv hadv => by
    have heq : binarySharingRealGame (fun _ => maskedAdd (ZMod 2) 1) adv n =
        binarySharingIdealGame (fun n O_int O_out => S n O_int O_out ∪ O_out)
          (fun n O_int O_out => S n O_int O_out ∪ O_out) simBin adv n := by
      simp only [binarySharingRealGame, binarySharingIdealGame]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ab _ => ?_
      have hspec := (Classical.choose_spec (Classical.choose_spec
        (h (adv.intProbes n) (adv.outProbes n) hadv))).2 ab.1 ab.2
      simp only [simBin, hadv, ↓reduceDIte]
      rw [hspec]
      exact congrArg (PMF.bind · (adv.distinguish n ab))
        (congrArg₂ _ (funext fun _ => rfl) (funext fun _ => rfl))
    rw [heq, Game.advantage_self]
  refine ⟨S, fun n O_int O_out aI => simBin n O_int O_out aI aI, fun _ O_int O_out hle => ?_,
    diag_unarySharing_of_sharingSim (fun _ => maskedAdd (ZMod 2) 1)
      (fun n O_int O_out => S n O_int O_out ∪ O_out) simBin hBin (fun _ r => r)
      fun _ _ _ hadv => hadv⟩
  simpa only [S, hle, ↓reduceDIte] using
    (Classical.choose_spec (Classical.choose_spec (h O_int O_out hle))).1

private example :
    ¬ ∃ (selI : ℕ → Finset Empty → Finset (Fin 2) → Finset (Fin 2))
        (sim : ∀ n (O_int : Finset Empty) (O_out : Finset (Fin 2)),
          ((i : selI n O_int O_out) → ZMod 2) → PMF (ProbeView (ZMod 2) O_int O_out)),
      (selI 0 ∅ {0}).card = 0 ∧
      Game.IndistinguishableWithin (unarySharingRealGame fun _ => idGadget (ZMod 2) 1)
        (unarySharingIdealGame selI sim)
        (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
        (fun _ _ => (3 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_idGadget_tSNI (fun _ => ZMod 2)
    (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
    (fun _ _ => (3 : ℝ≥0)⁻¹) 0 () (fun adv h1 h2 => by simp [h1, h2])
    (a₀ := 0) (a₁ := 1) (by decide) (by norm_num)

-- Positive and negative `binarySharingRealGame` instances (`iswMul` vs `brokenMul`)
private example :
    ∃ (selIa selIb : ℕ → Finset (MulWire 1) → Finset (Fin 2) → Finset (Fin 2))
      (sim : ∀ n (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
        ((i : selIa n O_int O_out) → ZMod 2) → ((i : selIb n O_int O_out) → ZMod 2) →
        PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 →
        (selIa n O_int O_out).card ≤ O_int.card ∧ (selIb n O_int O_out).card ≤ O_int.card) ∧
      Game.IndistinguishableWithin (binarySharingRealGame fun _ => iswMul (ZMod 2) 1)
        (binarySharingIdealGame selIa selIb sim)
        (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
        (fun _ _ => 0) := by
  classical
  let h := fun O_int O_out => iswMul_isTSNI (ZMod 2) 1 O_int O_out
  let selIa : ℕ → Finset (MulWire 1) → Finset (Fin 2) → Finset (Fin 2) := fun _ O_int O_out =>
    if hle : O_int.card + O_out.card ≤ 1 then Classical.choose (h O_int O_out hle) else ∅
  let selIb : ℕ → Finset (MulWire 1) → Finset (Fin 2) → Finset (Fin 2) := fun _ O_int O_out =>
    if hle : O_int.card + O_out.card ≤ 1 then
      Classical.choose (Classical.choose_spec (h O_int O_out hle)) else ∅
  let sim : ∀ n (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
      ((i : selIa n O_int O_out) → ZMod 2) → ((i : selIb n O_int O_out) → ZMod 2) →
      PMF (ProbeView (ZMod 2) O_int O_out) := fun _ O_int O_out aI bI =>
    if hle : O_int.card + O_out.card ≤ 1 then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (h O_int O_out hle)))
        (fun i => aI ⟨i.val, by simp only [selIa, hle, ↓reduceDIte]; exact i.property⟩)
        (fun i => bI ⟨i.val, by simp only [selIb, hle, ↓reduceDIte]; exact i.property⟩)
    else PMF.pure ⟨fun _ => 0, fun _ => 0⟩
  refine ⟨selIa, selIb, sim, fun _ O_int O_out hle => ?_, fun n _ adv hadv => ?_⟩
  · have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (h O_int O_out hle)))
    simpa only [selIa, selIb, hle, ↓reduceDIte] using ⟨hsp.1, hsp.2.1⟩
  · have heq : binarySharingRealGame (fun _ => iswMul (ZMod 2) 1) adv n =
        binarySharingIdealGame selIa selIb sim adv n := by
      simp only [binarySharingRealGame, binarySharingIdealGame]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ab _ => ?_
      have hsp := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (h (adv.intProbes n) (adv.outProbes n) hadv)))).2.2 ab.1 ab.2
      simp only [sim, hadv, ↓reduceDIte]
      rw [hsp]
      exact congrArg (PMF.bind · (adv.distinguish n ab))
        (congrArg₂ _ (funext fun _ => rfl) (funext fun _ => rfl))
    rw [heq, Game.advantage_self]

private example :
    ¬ ∃ (selIa selIb : ℕ → Finset (BrokenMulWire 1) → Finset (Fin 2) → Finset (Fin 2))
        (sim : ∀ n (O_int : Finset (BrokenMulWire 1)) (O_out : Finset (Fin 2)),
          ((i : selIa n O_int O_out) → ZMod 2) → ((i : selIb n O_int O_out) → ZMod 2) →
          PMF (ProbeView (ZMod 2) O_int O_out)),
      (∀ n O_int O_out, O_int.card + O_out.card ≤ 1 →
        (selIa n O_int O_out).card ≤ 1 ∧ (selIb n O_int O_out).card ≤ 1) ∧
      Game.IndistinguishableWithin (binarySharingRealGame fun _ => brokenMul (ZMod 2) 1)
        (binarySharingIdealGame selIa selIb sim)
        (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
        (fun _ _ => (3 : ℝ≥0)⁻¹) := by
  rintro ⟨selIa, selIb, sim, hcard, hshare⟩
  exact not_indistinguishableWithin_brokenMul (fun _ => ZMod 2)
    (WithinBinaryProbeBound fun _ => 1) (fun _ _ => (3 : ℝ≥0)⁻¹) 0 ()
    (fun adv h1 h2 => by simp [WithinBinaryProbeBound, h1, h2]) (by norm_num)
    ⟨_, binaryProbe_indistinguishableWithin_of_sharingSim (fun _ => brokenMul (ZMod 2) 1)
      selIa selIb sim hshare (fun _ r => r) (fun n _ adv hadv => (hcard n _ _ hadv).1)
      (fun n _ adv hadv => (hcard n _ _ hadv).2) (fun _ _ _ hadv => hadv)⟩

-- Positive and negative `unaryProbeGuessGame` & `binaryProbeGuessGame` instances
private example :
    Game.SuccWithin (unaryProbeGuessGame fun _ => iswSquare (ZMod 2) 1)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
      (fun _ (_ : Unit) => (2 : ℝ≥0)⁻¹) := by
  intro n _ adv hadv
  obtain ⟨sim, hsim⟩ := iswSquare_isTProbingSecure (ZMod 2) 1 (adv.intProbes n) (adv.outProbes n)
    hadv
  rw [show unaryProbeGuessGame (fun _ => iswSquare (ZMod 2) 1) adv n = sim.bind fun view =>
      (PMF.uniformOfFintype (ZMod 2)).bind fun s =>
        (ProbComp.eval (adv.guess n view)).map fun g => decide (g = s) from by
    rw [unaryProbeGuessGame]
    simp_rw [hsim]
    exact PMF.bind_comm (PMF.uniformOfFintype _) _ _]
  rw [Game.succProbability_bind_uniformOfFintype_decide_eq]
  simp [ZMod.card]

private example :
    Game.SuccWithin (binaryProbeGuessGame fun _ => iswMul (ZMod 2) 1)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
      (fun _ (_ : Unit) => (2 : ℝ≥0)⁻¹) := by
  intro n _ adv hadv
  have hsec := (iswMul_isTSNI (ZMod 2) 1).toIsTNI.probingSecure_of_uniformSharing le_rfl
  obtain ⟨sim, hsim⟩ := hsec (adv.intProbes n) (adv.outProbes n) hadv
  rw [show binaryProbeGuessGame (fun _ => iswMul (ZMod 2) 1) adv n = sim.bind fun view =>
      (PMF.uniformOfFintype (ZMod 2)).bind fun s₁ =>
        (ProbComp.eval (adv.guess n view)).map fun g => decide (g = s₁) from by
    rw [binaryProbeGuessGame]
    simp_rw [fun s₁ => hsim s₁ (adv.secondSecret n)]
    exact PMF.bind_comm (PMF.uniformOfFintype _) _ _]
  rw [Game.succProbability_bind_uniformOfFintype_decide_eq]
  simp [ZMod.card]

private example :
    ¬ Game.SuccWithin (binaryProbeGuessGame fun _ => brokenMul (ZMod 2) 1)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
      (fun _ (_ : Unit) => (9 : ℝ≥0)⁻¹ * 8) :=
  not_succWithin_brokenMulGuess (fun _ => ZMod 2)
    (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
    (fun _ (_ : Unit) => (9 : ℝ≥0)⁻¹ * 8) 0 () (fun adv h1 h2 => by simp [h1, h2]) (by norm_num)

-- `d = 0` boundary and `d = 1, 2` unrefreshed diagonal breaks (`iswMul.diag`, `fanoutWithId`)
private example : (iswMul (ZMod 2) 0).diag.IsTProbingSecure 0 := by
  intro O_int O_out hle
  have hO : O_int = ∅ ∧ O_out = ∅ := by
    constructor <;> exact Finset.card_eq_zero.mp (by omega)
  rcases hO with ⟨rfl, rfl⟩
  let pt : ProbeView (ZMod 2) (d := 0) (Wire := MulWire 0) ∅ ∅ :=
    ⟨fun w => (Finset.notMem_empty w.val).elim w.property,
     fun i => (Finset.notMem_empty i.val).elim i.property⟩
  refine ⟨PMF.pure pt, fun s => ?_⟩
  have hobs : ∀ a, (iswMul (ZMod 2) 0).diag.observe ∅ ∅ a = PMF.pure pt := fun a => by
    simp only [BinaryGadget.diag, UnaryGadget.observe, iswMul, PMF.map_comp]
    exact (congrArg (PMF.map · (PMF.uniformOfFintype _)) (funext fun r => ProbeView.ext
      (funext fun w => (Finset.notMem_empty w.val).elim w.property)
      (funext fun i => (Finset.notMem_empty i.val).elim i.property))).trans (PMF.map_const _ _)
  rw [show (iswMul (ZMod 2) 0).diag.observe ∅ ∅ = fun _ => PMF.pure pt from funext hobs,
    PMF.bind_const]

private example : ¬ (iswMul (ZMod 2) 1).diag.IsTProbingSecure 1 :=
  not_iswMul_diag_isTProbingSecure le_rfl

private example : ¬ (iswMul (ZMod 2) 2).diag.IsTProbingSecure 2 :=
  not_iswMul_diag_isTProbingSecure (by decide)

private example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset (MulWire 1)) (O_out : Finset (Fin 2)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => (iswMul (ZMod 2) 1).diag)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 1) (fun _ _ => (5 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_iswMul_diag_zmod2 (d := fun _ => 1)
    (WithinUnaryProbeBound fun _ => 1) (fun _ _ => (5 : ℝ≥0)⁻¹) 0 () le_rfl
    (fun _ h1 h2 => by simpa [WithinUnaryProbeBound, h1, h2] using card_diagBadProbes_le le_rfl)
    (by norm_num)

private example :
    ¬ Game.SuccWithin (unaryProbeGuessGame fun _ => (iswMul (ZMod 2) 1).diag)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
      (fun _ (_ : Unit) => (8 : ℝ≥0)⁻¹ * 5) :=
  not_succWithin_iswMul_diag_guess_zmod2 (d := fun _ => 1)
    (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 1)
    (fun _ (_ : Unit) => (8 : ℝ≥0)⁻¹ * 5) 0 () le_rfl
    (fun _ h1 h2 => by simpa [h1, h2] using card_diagBadProbes_le le_rfl) (by norm_num)

private example :
    ¬ ∃ sim : ℕ → ∀ (O_int : Finset (MulWire 2)) (O_out : Finset (Fin 3)),
        PMF (ProbeView (ZMod 2) O_int O_out),
      Game.IndistinguishableWithin (unaryProbeRealGame fun _ => (iswMul (ZMod 2) 2).diag)
        (unaryProbeIdealGame sim) (WithinUnaryProbeBound fun _ => 2) (fun _ _ => (9 : ℝ≥0)⁻¹) :=
  not_indistinguishableWithin_iswMul_diag_zmod2 (d := fun _ => 2)
    (WithinUnaryProbeBound fun _ => 2) (fun _ _ => (9 : ℝ≥0)⁻¹) 0 () (by decide)
    (fun _ h1 h2 => by
      simpa [WithinUnaryProbeBound, h1, h2] using card_diagBadProbes_le (k := 2) (by decide))
    (by norm_num)

private example :
    ¬ Game.SuccWithin (unaryProbeGuessGame fun _ => (iswMul (ZMod 2) 2).diag)
      (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
      (fun _ (_ : Unit) => (16 : ℝ≥0)⁻¹ * 9) :=
  not_succWithin_iswMul_diag_guess_zmod2 (d := fun _ => 2)
    (fun n (_ : Unit) adv => (adv.intProbes n).card + (adv.outProbes n).card ≤ 2)
    (fun _ (_ : Unit) => (16 : ℝ≥0)⁻¹ * 9) 0 () (by decide)
    (fun _ h1 h2 => by simpa [h1, h2] using card_diagBadProbes_le (k := 2) (by decide))
    (by norm_num)

private example :
    let O_int : Finset (SeqWire Empty (MulWire 2) 2) :=
      open scoped Classical in (diagBadProbes 2).image SeqWire.second
    let D : ProbeView (ZMod 2) (d := 2) (Wire := SeqWire Empty (MulWire 2) 2) O_int ∅ → Bool :=
      fun v => diagBadTest ⟨fun i => v.internal ⟨SeqWire.second i.val,
        open scoped Classical in Finset.mem_image_of_mem _ i.property⟩,
        fun j => (Finset.notMem_empty j.val).elim j.property⟩
    Game.advantage
      (((encodeSecret 2 (0 : ZMod 2)).bind
        (((iswMul (ZMod 2) 2).fanoutWithRefresh (idGadget (ZMod 2) 2)).observe O_int ∅)).map D)
      (((encodeSecret 2 (1 : ZMod 2)).bind
        (((iswMul (ZMod 2) 2).fanoutWithRefresh (idGadget (ZMod 2) 2)).observe O_int ∅)).map D) =
      (4 : ℝ≥0)⁻¹ := by
  have h := advantage_fanoutWithId_iswMul_zmod2_eq (d := 2) (by decide)
  convert h using 2
  norm_num

end Masking

end Primitives

end Crypto

end Cslib
