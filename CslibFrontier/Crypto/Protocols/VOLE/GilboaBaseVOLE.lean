/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Basic
public import CslibFrontier.Crypto.Protocols.MPC.OTMultiplication.Basis
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Data.ZMod.Basic -- shake: keep

/-!
# Interactive Gilboa and Reverse-Gilboa Base-VOLE Protocol Core

Defines two complementary interactive Base-VOLE protocols producing a length-`t`
`Cslib.Crypto.Protocols.VOLE.VOLECorrelation F t`
(`∀ j, corr.w j = corr.u j * corr.delta + corr.v j`) from
`Cslib.Crypto.Protocols.OT.BaseOTScheme`, matching the party roles of
`CslibFrontier/Crypto/Protocols/VOLE/Basic.lean`: the **VOLE Sender** holds `(u, v)`
(`corr.senderView`) and the **VOLE Receiver** holds `(Δ, w)` (`corr.receiverView`). This module
establishes the protocol definitions, named views/outputs, general-`ot.failProb` correctness, and
the all-false choice-vector lower bound; it is consumed by semi-honest Forward and Reverse Gilboa
Base-VOLE security formalizations under #13167, and shared uniform bit-ring encoding infrastructure
lives in `CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformBase.lean`.

1. **Forward Gilboa Base-VOLE (VOLE Sender acts as OT-Sender, `d`-OT reuse; `[Gilboa1999]`,
   extended across `t` coordinates with a generator `G : PRG.Generator Seed (Fin t → F)`
   over a characteristic-2 commutative ring `F`):**
   * The VOLE Sender (OT-Sender) holds `u : Fin t → F`, samples `d` seed pairs
     `k : Fin d → Bool → Seed`, sets `v j = ∑ i, G (k i false) j`, and sends correction words
     `cw i j = G (k i false) j + G (k i true) j + pow2 i * u j`. Because `gilboaCorrectionWords`
     adds rather than subtracts `G (k i true) j`, correctness of this additive form relies on
     `CharP F 2` (whereas Reverse Gilboa below works over any finite commutative ring).
   * The VOLE Receiver (OT-Receiver) uses bit-decomposed `δ : Fin d → Bool`
     (`Δ = toDelta pow2 δ`) as OT choice bits and computes
     `w j = ∑ i, (G (chosen i) j + if δ i then cw i j else 0)`.
   * Correctness fails with probability at most `ot.failProb` (`gilboaBaseVole_correct_prob`, exact
     when `ot.failProb = 0` via `gilboaBaseVole_correct`).
   * All-false choice-vector lower bound (`gilboaBaseVole_allFalse_lower_bound`): when
     `δ = fun _ => false`, the explicit test `gilboaAllFalseDist` achieves advantage at least
     `1 - |Seed| ^ d / |F| ^ t` against every simulator, separating the all-false choice vector
     from active-bit simulation for length-increasing generators (`|Seed| ^ d ≪ |F| ^ t`).
     (Because a non-canonical basis `pow2` may admit an active-bit representation of scalar `0`,
     this obstruction is stated specifically for `δ = fun _ => false`.)

2. **Reverse-Gilboa Base-VOLE (VOLE Receiver acts as OT-Sender; arbitrary finite commutative ring
   `F`, no PRG and no `CharP F 2` restriction):**
   * Reuses `Cslib.Crypto.Protocols.MPC.otMul2BasisPairs` and `MPC.otMul2Basis_correct` from
     `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication/Basis.lean`.
   * Runs `t` parallel `d`-bit Base-OT instances with the VOLE Receiver as OT-Sender sampling fresh
     uniform masks `r : Fin t → Fin d → F`, setting `w j = ∑ i, r j i`, and feeding
     `MPC.otMul2BasisPairs pow2 delta (r j)` into block `j`; the VOLE Sender acts as OT-Receiver
     holding choice bits `γ : Fin t → Fin d → Bool` (`u j = toDelta pow2 (γ j)`) and sets
     `v j = -(∑ i, otChosen j i)`.
   * Correctness fails with probability at most `t * ot.failProb`
     (`revGilboaBaseVole_correct_prob`, exact when `ot.failProb = 0` via
     `revGilboaBaseVole_correct`).

## Scope and relation to existing modules

* **Downstream consumers and tracking:** Provides the interactive Base-VOLE protocol and
  correctness layer for semi-honest Forward and Reverse Gilboa Base-VOLE security formalizations
  and downstream punctured-PRF / Silent-VOLE and subfield-VOLE protocols tracked under #13167 and
  #5293.
* `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication/Basis.lean` and
  `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication.lean`
  formalize scalar Gilboa multiplication over `ZMod q` with binary basis `2^i` and
  `PerfectSemiHonestPrivate` in ideal `batchOTWorld`. This module reuses the arbitrary-basis
  ring-algebra core for arbitrary field bases (including characteristic-2 extension fields where
  `2^i = 0` for `i ≥ 1`), adds multi-coordinate PRG-reused Gilboa and Reverse-Gilboa producing
  `VOLECorrelation F t`, and works over schedule-free fallible `BaseOTScheme`.
* Complements the non-interactive PCG expansion in
  `CslibFrontier/Crypto/Protocols/VOLE/PCG/SubfieldVOLE.lean`. Original formalization grounded in
  [Gilboa1999] and [BoyleCGIKS2019]; it does not state a numbered result of either paper.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.toDelta`: additive bit-basis reconstruction.
* `Cslib.Crypto.Protocols.VOLE.GilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.GilboaReceiverView`, `Cslib.Crypto.Protocols.VOLE.GilboaExecOut`,
  `Cslib.Crypto.Protocols.VOLE.gilboaCorrectionWords`,
  `Cslib.Crypto.Protocols.VOLE.gilboaComputeV`, `Cslib.Crypto.Protocols.VOLE.gilboaComputeW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVoleExec`,
  `Cslib.Crypto.Protocols.VOLE.gilboaAllFalseDist`: forward Gilboa Base-VOLE execution,
  deterministic share/correction-word helpers, and all-false distinguisher.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaExecOut`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaComputeW`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaComputeV`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVoleExec`: Reverse-Gilboa execution and deterministic
  share helpers.

## Main results

* `Cslib.Crypto.Protocols.VOLE.gilboaComputeW_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_correct`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_allFalse_lower_bound`: algebraic share identity,
  correctness, and all-false choice-vector lower bound for forward Gilboa Base-VOLE.
* `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.revGilboaBaseVole_correct`: correctness of Reverse-Gilboa Base-VOLE
  over arbitrary finite commutative rings.

## References

* [N. Gilboa, *Two Party RSA Key Generation*][Gilboa1999], CRYPTO 1999.
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. Bit-Basis Decomposition -/

section BitDecomposition

/-- Reconstruct a ring element from bits `δ : Fin d → Bool` and basis `pow2 : Fin d → F`. -/
@[expose] def toDelta {F : Type*} [AddCommMonoid F] {d : ℕ} (pow2 : Fin d → F)
    (δ : Fin d → Bool) : F :=
  ∑ i : Fin d, if δ i then pow2 i else 0

end BitDecomposition

/-! ## 2. Forward Gilboa Base-VOLE (VOLE Sender as OT-Sender, `d`-OT Reuse) -/

section GilboaDefinitions

/-- VOLE Sender (OT-Sender) view in `d`-OT-reused Gilboa Base-VOLE, holding `(u, v)`. -/
@[ext] structure GilboaSenderView (d t : ℕ) (F Seed TrS : Type) where
  /-- Sender input vector `u : Fin t → F`. -/
  u : Fin t → F
  /-- OT-Sender seed pairs `(k i false, k i true)`. -/
  otPairs : Fin d → Bool → Seed
  /-- Base-OT OT-Sender transcript. -/
  trOT : TrS
  /-- Sender VOLE mask share `v : Fin t → F` (the `v` vector of `VOLECorrelation`). -/
  v : Fin t → F
  deriving DecidableEq

/-- VOLE Receiver (OT-Receiver) view in `d`-OT-reused Gilboa Base-VOLE, holding `(Δ, w)`. -/
@[ext] structure GilboaReceiverView (d t : ℕ) (F Seed TrR : Type) where
  /-- Bits `δ : Fin d → Bool` encoding `Δ = toDelta pow2 δ`. -/
  deltaBits : Fin d → Bool
  /-- Chosen OT seeds `k i (δ i)`. -/
  otChosen : Fin d → Seed
  /-- Base-OT OT-Receiver transcript. -/
  trOT : TrR
  /-- Correction words `cw i j = G (k i false) j + G (k i true) j + pow2 i * u j`. -/
  cw : Fin d → Fin t → F
  /-- Receiver VOLE tag share `w : Fin t → F` (the `w` vector of `VOLECorrelation`). -/
  w : Fin t → F
  deriving DecidableEq

/-- Joint execution output of `d`-OT-reused Gilboa Base-VOLE, packaging the resulting
`VOLECorrelation F t` (`senderView = (u, v)`, `receiverView = (Δ, w)`) alongside both views. -/
@[ext] structure GilboaExecOut (d t : ℕ) (F Seed TrS TrR : Type) where
  /-- Produced VOLE correlation (`u`, `v`, `delta = Δ`, `w`). -/
  corr : VOLECorrelation F t
  /-- VOLE Sender view (holding `(u, v)`). -/
  senderView : GilboaSenderView d t F Seed TrS
  /-- VOLE Receiver view (holding `(Δ, w)`). -/
  receiverView : GilboaReceiverView d t F Seed TrR
  deriving DecidableEq

/-- Deterministic Gilboa correction words reused across all `t` coordinates. -/
@[expose] def gilboaCorrectionWords {F Seed : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (k : Fin d → Bool → Seed)
    (u : Fin t → F) : Fin d → Fin t → F :=
  fun i j => G (k i false) j + G (k i true) j + pow2 i * u j

/-- Deterministic Gilboa VOLE-Sender share `v j = ∑ i, G (k i false) j`. -/
@[expose] def gilboaComputeV {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (k : Fin d → Bool → Seed) : Fin t → F :=
  fun j => ∑ i : Fin d, G (k i false) j

/-- Deterministic Gilboa VOLE-Receiver share `w`. -/
@[expose] def gilboaComputeW {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (chosen : Fin d → Seed)
    (cw : Fin d → Fin t → F) : Fin t → F :=
  fun j => ∑ i : Fin d, (G (chosen i) j + if δ i then cw i j else 0)

/-- Full `d`-OT-reused Gilboa Base-VOLE execution given `(pow2, G, ot, δ, u)`. -/
@[expose] noncomputable def gilboaBaseVoleExec {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F) : ProbComp (GilboaExecOut d t F Seed TrS TrR) := do
  let k ← ProbComp.uniform (Fin d → Bool → Seed)
  let otRes ← ot.exec k δ
  let cw := gilboaCorrectionWords pow2 G k u
  let v := gilboaComputeV G k
  let w := gilboaComputeW G δ otRes.chosen cw
  return ⟨⟨u, v, toDelta pow2 δ, w⟩, ⟨u, k, otRes.senderTranscript, v⟩,
    ⟨δ, otRes.chosen, otRes.receiverTranscript, cw, w⟩⟩

/-- Deterministic all-false choice-vector distinguisher testing whether
`corr.w = fun j => ∑ i, G (otChosen i) j`. -/
@[expose] def gilboaAllFalseDist {F Seed TrR : Type} [AddCommMonoid F] [DecidableEq F]
    {d t : ℕ} (G : PRG.Generator Seed (Fin t → F)) :
    VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool :=
  fun (corr, rView) => pure (decide (corr.w = fun j => ∑ i : Fin d, G (rView.otChosen i) j))

end GilboaDefinitions

section GilboaProofs

/-- Algebraic correctness identity for Forward Gilboa Base-VOLE over a characteristic-2 ring:
evaluating `gilboaComputeW` on the honestly chosen OT seeds and `gilboaCorrectionWords` yields
`u j * toDelta pow2 δ + gilboaComputeV G k j`. -/
theorem gilboaComputeW_eq {F Seed : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool)
    (k : Fin d → Bool → Seed) (u : Fin t → F) :
    gilboaComputeW G δ (fun i => k i (δ i)) (gilboaCorrectionWords pow2 G k u) =
      fun j => u j * toDelta pow2 δ + gilboaComputeV G k j := by
  funext j
  simp only [gilboaComputeW, gilboaComputeV, gilboaCorrectionWords, toDelta, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases δ i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero]
  linear_combination CharTwo.add_self_eq_zero (G (k i true) j)

/-- **Gilboa Base-VOLE Correctness (general `ot.failProb`):** the correlation invariant
`out.corr.Valid` (`∀ j, w j = u j * Δ + v j`) fails with probability at most `ot.failProb`. -/
theorem gilboaBaseVole_correct_prob {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F) :
    (ProbComp.eval (gilboaBaseVoleExec pow2 G ot δ u)).toOuterMeasure {out | ¬out.corr.Valid} ≤
      (ot.failProb : ℝ≥0∞) := by
  simp only [gilboaBaseVoleExec, pmf_norm, ProbComp.eval_uniform]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun k => ?_
  change ((ProbComp.eval (ot.exec k δ)).map _).toOuterMeasure _ ≤ _
  simpa only [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply, Set.preimage,
    Set.mem_ofPred_eq, VOLECorrelation.Valid, gilboaComputeW_eq, implies_true,
    not_true_eq_false, ↓reduceIte, zero_add] using
    ot.correct k δ {chosen | ¬ (VOLECorrelation.mk u (gilboaComputeV G k) (toDelta pow2 δ)
      (gilboaComputeW G δ chosen (gilboaCorrectionWords pow2 G k u))).Valid}

/-- **Gilboa Base-VOLE Support Correctness (`ot.failProb = 0`):** every supported execution
produces a valid `VOLECorrelation F t`. -/
theorem gilboaBaseVole_correct {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (h0 : ot.failProb = 0) (δ : Fin d → Bool) (u : Fin t → F)
    {out : GilboaExecOut d t F Seed TrS TrR}
    (hout : out ∈ (ProbComp.eval (gilboaBaseVoleExec pow2 G ot δ u)).support) :
    out.corr.Valid := by
  have hle := gilboaBaseVole_correct_prob pow2 G ot δ u
  rw [h0, ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at hle
  exact not_not.mp (Set.disjoint_left.mp hle hout)

/-- **All-False Choice-Vector Lower Bound for Forward Gilboa Base-VOLE:** when `δ = fun _ => false`,
for every simulator `simR`, the explicit distinguisher `gilboaAllFalseDist` achieves advantage at
least `1 - |Seed| ^ d / |F| ^ t`, obstructing simulation against uniform `w` whenever
`|Seed| ^ d ≪ |F| ^ t`. -/
theorem gilboaBaseVole_allFalse_lower_bound {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] [DecidableEq F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (u : Fin t → F)
    (simR : (Fin d → Bool) → (Fin t → F) → ProbComp (GilboaReceiverView d t F Seed TrR)) :
    1 - ((Fintype.card Seed : ℝ≥0) ^ d / (Fintype.card F : ℝ≥0) ^ t) ≤
      Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow2 G ot (fun _ => false) u
          gilboaAllFalseDist G (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin t → F)
          let viewR ← simR (fun _ => false) w
          gilboaAllFalseDist G (⟨u, w, 0, w⟩, viewR)) := by
  refine Game.tsub_le_advantage_of_le (le_of_eq ?_) ?_
  · have hw (chosen : Fin d → Seed) (cw : Fin d → Fin t → F) :
        gilboaComputeW G (fun _ => false) chosen cw = fun j => ∑ i, G (chosen i) j :=
      funext fun _ => by simp [gilboaComputeW]
    simp only [gilboaBaseVoleExec, gilboaAllFalseDist, hw, decide_true, pmf_norm, PMF.bind_const,
      Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  · simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [← Game.advantage_pure_false,
      ← PMF.bind_const (PMF.uniformOfFintype (Fin t → F)) (PMF.pure false)]
    refine (Game.advantage_bind_uniformOfFintype_of_notMem_le
      (Finset.univ.image fun (kAct : Fin d → Seed) j => ∑ i, G (kAct i) j) _ _ fun w hw => ?_).trans
      ?_
    · have hne (rView : GilboaReceiverView d t F Seed TrR) :
          w ≠ fun j => ∑ i, G (rView.otChosen i) j := fun h =>
        hw (Finset.mem_image.mpr ⟨rView.otChosen, Finset.mem_univ _, h.symm⟩)
      simp only [gilboaAllFalseDist, ProbComp.eval_pure, decide_eq_false (hne _), PMF.bind_const]
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      gcongr
      exact_mod_cast Finset.card_image_le.trans_eq (by simp)

end GilboaProofs

/-! ## 3. Reverse-Gilboa Base-VOLE (VOLE Receiver as OT-Sender, Arbitrary Finite `CommRing F`) -/

section ReverseGilboaDefinitions

/-- VOLE Receiver (OT-Sender) view in Reverse-Gilboa Base-VOLE, holding `(Δ, w)`. -/
@[ext] structure RevGilboaReceiverView (d t : ℕ) (F TrS : Type) where
  /-- Receiver's global scalar MAC key `Δ`. -/
  delta : F
  /-- Uniform per-bit masks `r j i` satisfying `w j = ∑ i, r j i`. -/
  masks : Fin t → Fin d → F
  /-- Base-OT OT-Sender transcripts across all `t` blocks. -/
  trOT : Fin t → TrS
  /-- Receiver VOLE tag share `w : Fin t → F` (the `w` vector of `VOLECorrelation`). -/
  w : Fin t → F
  deriving DecidableEq

/-- VOLE Sender (OT-Receiver) view in Reverse-Gilboa Base-VOLE, holding `(u, v)`. -/
@[ext] structure RevGilboaSenderView (d t : ℕ) (F TrR : Type) where
  /-- Sender's bit-decomposed input vectors `γ : Fin t → Fin d → Bool` (`u j = toDelta pow2 (γ j)`).
  -/
  uBits : Fin t → Fin d → Bool
  /-- Chosen OT messages delivered to VOLE Sender (`Fin t → Fin d → F`). -/
  otChosen : Fin t → Fin d → F
  /-- Base-OT OT-Receiver transcripts across all `t` blocks. -/
  trOT : Fin t → TrR
  /-- Sender VOLE mask share `v : Fin t → F` (`v j = -(∑ i, otChosen j i)`). -/
  v : Fin t → F
  deriving DecidableEq

/-- Joint execution output of Reverse-Gilboa Base-VOLE, packaging the resulting
`VOLECorrelation F t` (`senderView = (u, v)`, `receiverView = (Δ, w)`) alongside both views. -/
@[ext] structure RevGilboaExecOut (d t : ℕ) (F TrS TrR : Type) where
  /-- Produced VOLE correlation (`u`, `v`, `delta = Δ`, `w`). -/
  corr : VOLECorrelation F t
  /-- VOLE Sender view (holding `(u, v)`). -/
  senderView : RevGilboaSenderView d t F TrR
  /-- VOLE Receiver view (holding `(Δ, w)`). -/
  receiverView : RevGilboaReceiverView d t F TrS
  deriving DecidableEq

/-- Deterministic VOLE-Receiver share `w j = ∑ i, r j i`. -/
@[expose] def revGilboaComputeW {F : Type} [AddCommMonoid F] {d t : ℕ}
    (r : Fin t → Fin d → F) : Fin t → F :=
  fun j => ∑ i : Fin d, r j i

/-- Deterministic VOLE-Sender share `v j = -(∑ i, chosen j i)`. -/
@[expose] def revGilboaComputeV {F : Type} [AddCommGroup F] {d t : ℕ}
    (chosen : Fin t → Fin d → F) : Fin t → F :=
  fun j => -(∑ i : Fin d, chosen j i)

/-- Full Reverse-Gilboa Base-VOLE execution over any finite commutative ring `F`, with the VOLE
Receiver acting as OT-Sender and feeding `MPC.otMul2BasisPairs pow2 delta (r j)` into each of the
`t` Base-OT blocks. -/
@[expose] noncomputable def revGilboaBaseVoleExec {F TrS TrR : Type} [CommRing F]
    [Fintype F] {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR)
    (delta : F) (γ : Fin t → Fin d → Bool) : ProbComp (RevGilboaExecOut d t F TrS TrR) := do
  let r ← ProbComp.uniform (Fin t → Fin d → F)
  let otRes ← OracleComp.pi fun j => ot.exec (otMul2BasisPairs pow2 delta (r j)) (γ j)
  let w := revGilboaComputeW r
  let chosen : Fin t → Fin d → F := fun j => (otRes j).chosen
  let v := revGilboaComputeV chosen
  let u : Fin t → F := fun j => toDelta pow2 (γ j)
  return ⟨⟨u, v, delta, w⟩, ⟨γ, chosen, fun j => (otRes j).receiverTranscript, v⟩,
    ⟨delta, r, fun j => (otRes j).senderTranscript, w⟩⟩

end ReverseGilboaDefinitions

section ReverseGilboaProofs

/-- **Reverse-Gilboa Correctness (general `ot.failProb`):** over any finite commutative ring `F`,
`out.corr.Valid` fails with probability at most `t * ot.failProb`, via `MPC.otMul2Basis_correct`. -/
theorem revGilboaBaseVole_correct_prob {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR) (delta : F)
    (γ : Fin t → Fin d → Bool) :
    (ProbComp.eval (revGilboaBaseVoleExec pow2 ot delta γ)).toOuterMeasure {out | ¬out.corr.Valid} ≤
      ((t : ℝ≥0) * ot.failProb : ℝ≥0) := by
  simp only [revGilboaBaseVoleExec, pmf_norm, ProbComp.eval_uniform]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun r => ?_
  have hPi := CloseTo.piFin fun j => ot.correct (otMul2BasisPairs pow2 delta (r j)) (γ j)
  simp only [← ProbComp.eval_map, ← ProbComp.eval_pure, ← ProbComp.eval_pi_eq_piFin,
    ProbComp.eval_pi_map, ProbComp.eval_pi_pure] at hPi
  change ((ProbComp.eval _).map _).toOuterMeasure _ ≤ _
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply, Set.preimage, Set.mem_ofPred_eq,
    VOLECorrelation.Valid, revGilboaComputeW, revGilboaComputeV, toDelta,
    show ∀ j, ∑ i, r j i = (∑ i, if γ j i then pow2 i else 0) * delta +
        -(∑ i, otMul2BasisPairs pow2 delta (r j) i (γ j i)) from
      fun j => by linear_combination otMul2Basis_correct pow2 delta (γ j) (r j),
    implies_true, not_true_eq_false, ↓reduceIte, zero_add] using
    hPi {chosen | ¬ (VOLECorrelation.mk (fun j => toDelta pow2 (γ j))
      (revGilboaComputeV chosen) delta (revGilboaComputeW r)).Valid}

/-- **Reverse-Gilboa Support Correctness (`ot.failProb = 0`):** every supported execution produces
a valid `VOLECorrelation F t`. -/
theorem revGilboaBaseVole_correct {F TrS TrR : Type} [CommRing F] [Fintype F]
    {d t : ℕ} (pow2 : Fin d → F) (ot : BaseOTScheme d F TrS TrR) (h0 : ot.failProb = 0)
    (delta : F) (γ : Fin t → Fin d → Bool) {out : RevGilboaExecOut d t F TrS TrR}
    (hout : out ∈ (ProbComp.eval (revGilboaBaseVoleExec pow2 ot delta γ)).support) :
    out.corr.Valid := by
  have hle := revGilboaBaseVole_correct_prob pow2 ot delta γ
  rw [h0, mul_zero, ENNReal.coe_zero, nonpos_iff_eq_zero,
    PMF.toOuterMeasure_apply_eq_zero_iff] at hle
  exact not_not.mp (Set.disjoint_left.mp hle hout)

end ReverseGilboaProofs

/-! ## 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def witnessFailOT {d : ℕ} {R : Type} [AddMonoidWithOne R] :
    BaseOTScheme d R Unit Unit where
  exec m γ := do
    let b ← ProbComp.uniform (ZMod 4)
    return ⟨(), fun i => if b = 0 ∧ i.val = 0 then m i (γ i) + 1 else m i (γ i), ()⟩
  failProb := 1 / 4
  correct m γ := by
    rw [closeTo_pure_iff, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    simp only [ProbComp.eval_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod 4)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
      split_ifs <;> norm_num
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete Forward-Gilboa witness over `ZMod 2` exercising a genuinely failing `BaseOTScheme`
(`0 < badProb ≤ 1 / 4`), exact correctness, and the all-false lower bound `≥ 1 / 2`. -/
private example :
    let pow1 : Fin 1 → ZMod 2 := fun _ => 1
    let GExp : PRG.Generator (ZMod 2) (Fin 2 → ZMod 2) := ⟨fun s _ => s⟩
    let ot2 : BaseOTScheme 1 (ZMod 2) Unit Unit := idealBaseOTScheme 1 () ()
    let otFail1 : BaseOTScheme 1 (ZMod 2) Unit Unit := witnessFailOT
    let pow2d : Fin 2 → ZMod 2 := ![1, 0]
    let badProb := (ProbComp.eval
      (gilboaBaseVoleExec pow1 GExp otFail1 (fun _ => true) 1)).toOuterMeasure
      {out | ¬out.corr.Valid}
    (0 < badProb ∧ badProb ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
    toDelta pow2d (fun _ => true) = 1 ∧
    (∀ out ∈ (ProbComp.eval (gilboaBaseVoleExec pow1 GExp ot2 (fun _ => true) 1)).support,
        out.corr.Valid) ∧
    (∀ simR : (Fin 1 → Bool) → (Fin 2 → ZMod 2) →
        ProbComp (GilboaReceiverView 1 2 (ZMod 2) (ZMod 2) Unit), (1 / 2 : ℝ≥0) ≤ Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow1 GExp ot2 (fun _ => false) 1
          gilboaAllFalseDist GExp (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 2)
          let viewR ← simR (fun _ => false) w
          gilboaAllFalseDist GExp (⟨1, w, 0, w⟩, viewR))) := by
  intro pow1 GExp ot2 otFail1 pow2d badProb
  refine ⟨⟨?_, gilboaBaseVole_correct_prob pow1 GExp otFail1 (fun _ => true) 1⟩, by decide,
    fun out hout => gilboaBaseVole_correct pow1 GExp ot2 rfl _ 1 hout, fun simR => ?_⟩
  · rw [pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    push Not
    refine ⟨⟨⟨1, 0, toDelta pow1 (fun _ => true), 0⟩,
        ⟨1, 0, (), 0⟩, ⟨fun _ => true, fun _ => 1, (), 1, 0⟩⟩, ?_, ?_⟩
    · simp only [gilboaBaseVoleExec, otFail1, witnessFailOT, pow1, GExp, pmf_norm,
        ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        PMF.mem_support_uniformOfFintype]
      refine ⟨fun _ _ => 0, trivial, 0, trivial, ?_⟩
      ext <;> decide +revert
    · intro hv; have h0 := hv 0; revert h0; decide
  · have h := gilboaBaseVole_allFalse_lower_bound pow1 GExp ot2 1 simR
    have hcard : (1 : ℝ≥0) - ((Fintype.card (ZMod 2) : ℝ≥0) ^ 1 /
        (Fintype.card (ZMod 2) : ℝ≥0) ^ 2) = 1 / 2 := by
      rw [ZMod.card]; apply NNReal.coe_injective; rw [NNReal.coe_sub (by norm_num)]
      push_cast; norm_num
    exact hcard ▸ h

/-- Concrete Reverse-Gilboa witness over `ZMod 5` exercising a genuinely failing `BaseOTScheme`
(`0 < badProb ≤ 1 / 2` via `revGilboaBaseVole_correct_prob`) and exact support correctness at
`Δ = 0`. -/
private example :
    let ot5 : BaseOTScheme 2 (ZMod 5) Unit Unit := idealBaseOTScheme 2 () ()
    let otFail2 : BaseOTScheme 2 (ZMod 5) Unit Unit := witnessFailOT
    let pow5 : Fin 2 → ZMod 5 := ![1, 2]
    let γ5 : Fin 2 → Fin 2 → Bool := fun j i => decide (j.val = i.val)
    let badProb := (ProbComp.eval (revGilboaBaseVoleExec pow5 otFail2 3 γ5)).toOuterMeasure
      {out | ¬out.corr.Valid}
    (0 < badProb ∧ badProb ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ∧
    (∀ out ∈ (ProbComp.eval (revGilboaBaseVoleExec pow5 ot5 0 γ5)).support,
      out.corr.Valid) := by
  intro ot5 otFail2 pow5 γ5 badProb
  refine ⟨⟨?_, (revGilboaBaseVole_correct_prob pow5 otFail2 3 γ5).trans_eq (by
      congr 1; simp only [otFail2, witnessFailOT]; norm_num)⟩,
    fun out hout => revGilboaBaseVole_correct pow5 ot5 rfl 0 γ5 hout⟩
  rw [pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  push Not
  let chosen0 : Fin 2 → Fin 2 → ZMod 5 := fun j i =>
    if i.val = 0 then otMul2BasisPairs pow5 3 0 i (γ5 j i) + 1
    else otMul2BasisPairs pow5 3 0 i (γ5 j i)
  refine ⟨⟨⟨fun j => toDelta pow5 (γ5 j), revGilboaComputeV chosen0, 3, 0⟩,
      ⟨γ5, chosen0, fun _ => (), revGilboaComputeV chosen0⟩, ⟨3, 0, fun _ => (), 0⟩⟩, ?_, ?_⟩
  · simp only [revGilboaBaseVoleExec, pmf_norm, ProbComp.eval_uniform,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
    refine ⟨0, trivial, fun j => ⟨(), chosen0 j, ()⟩, ?_, ?_⟩
    · rw [ProbComp.mem_support_pi_iff]
      intro j
      simp only [otFail2, witnessFailOT, pmf_norm, ProbComp.eval_uniform,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype]
      exact ⟨0, trivial, by simp [chosen0]⟩
    · ext <;> simp [revGilboaComputeW]
  · intro hv; have h0 := hv 0; revert h0; decide

end Witnesses

end Cslib.Crypto.Protocols.VOLE
