/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Conditional Concrete Composition Transfers for Plain-Model Yao

This module packages the hybrid-to-plain-model composition bounds of
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainComposition.lean` into conditional concrete
`Game.IndistinguishableWithin` transfer steps over `Cslib.Crypto.Garbling.prvSimGame`,
`Cslib.Crypto.Protocols.MPC.composeOuterIdealGame`, and
`Cslib.Crypto.Protocols.MPC.composeOuterRealGame`. Callers can apply
`Game.IndistinguishableWithin.indistinguishable` with an eventually admissible resource schedule
and negligible mapped error to recover an asymptotic bound.

## Scope and admission assumptions

Every theorem in this module is a **conditional resource-admission transfer step**, not a
standalone plain-model security endpoint (`#6045` stays open for an explicit plain-model resource
class and proved admission of the constructed reductions):

* The circuit parameters `c : ℕ → Yao.Params G`, inputs `x : ∀ n, (i : Fin 2) → Input (c n) i`,
  transfer oracle models `spec₂ : ℕ → MultiOracleSpec`, transfer schedules `sc₂`, and transfer coin
  types `Coins₂` are all indexed by the outer security parameter `n`. Setting `spec₂ _ :=
  noOracleSpec` recovers plain-model OT protocols, and every bound assumes a caller-supplied OT
  security hypothesis `hot` quantified at the matching security parameter `n` (`0 < n`) and
  on-support coins
  `r_coins ∈ (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).support`.
* Every theorem assumes caller-supplied admission premises (`hwithinOT` for the constructed
  transfer distinguishers `oneSidedTransferDistinguisher` / `transferDistinguisher` restricted to
  on-support garbler coins `r_coins`, and `hwithinG` for `evaluatorDistinguisherToPrvSim`); no cost
  or efficiency certificate is constructed here.

## Main results

In `Cslib.Crypto.Protocols.MPC.Yao`:

* `Yao.composedOneSidedProtocol_garbler_indistinguishableWithin_of_transfer`,
  `Yao.composedProtocol_garbler_indistinguishableWithin_of_transfer`: conditional
  corrupted-garbler (`{0}`) concrete transfer steps assuming `hot` and `hwithinOT`.
* `Yao.composedProtocol_evaluator_indistinguishableWithin_of_transfer`: conditional
  corrupted-evaluator (`{1}`) concrete `ε_G + ε_OT` transfer step assuming `hgarble`, `hot`,
  `hwithinG`, and `hwithinOT`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability
open scoped ENNReal NNReal

section Composition

variable {Fn Λ : Type} {G : Scheme Fn}
variable {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
  {Coins₂ : (n : ℕ) → Fin 2 → Type}

private theorem transfer_tsum_le {α : Type} (μ : PMF α) (k : ℕ → ℕ)
    (OT : ∀ n, Protocol 2 (spec₂ n) (sc₂ n) ((batchOTSpec (k n) (List Bool)).Query ())
      (Coins₂ n) ((batchOTSpec (k n) (List Bool)).Answer ()))
    (W₂ : ∀ n, MultiOracleWorld (spec₂ n)) (J : Finset (Fin 2))
    (S₂ : ∀ n, (_ : Unit) → (K : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) ((batchOTSpec (k n) (List Bool)).Query ()) (Coins₂ n)
        ((batchOTSpec (k n) (List Bool)).Answer ()) K)
    (q : α → ∀ n, (i : Fin 2) → (batchOTSpec (k n) (List Bool)).Query () i)
    (D : α → ∀ n,
      ((i : Composition.subCoalition (Function.Embedding.refl (Fin 2)) J) →
        PartyView ((batchOTSpec (k n) (List Bool)).Query ()) (Coins₂ n) (sc₂ n) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (List Bool)).Answer () i) → ProbComp Bool)
    (n : ℕ) {ε : ℝ≥0}
    (hstep : ∀ a ∈ μ.support, Game.advantage
      (composeOuterIdealGame (fun m => batchOTFunctionality (k m) (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) J)
        (fun m => S₂ m () _) (q a) (D a) n)
      (composeOuterRealGame OT W₂
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) J)
        (q a) (D a) n) ≤ ε) :
    ∑' a, μ a * (semiHonestAdvantage (OT n) (W₂ n) (batchOTFunctionality (k n) (List Bool))
      (Composition.subCoalition (Function.Embedding.refl (Fin 2)) J)
      (S₂ n () (Composition.subCoalition (Function.Embedding.refl (Fin 2)) J))
      (q a n) (D a n) : ℝ≥0∞) ≤ ε :=
  Probability.PMF.tsum_mul_le_of_support μ fun a ha => ENNReal.coe_le_coe.mpr (hstep a ha)

/-- **Conditional corrupted-garbler (`{0}`) concrete transfer step for `composedOneSidedProtocol`**:
transfers `OT`'s concrete `(WithinOT, ε_OT)` bound at matching parameter `n` (`0 < n`) and
on-support coins `r_coins`, assuming caller-supplied `WithinOT` admission (`hwithinOT`) for the
constructed `oneSidedTransferDistinguisher` (`#6045`). -/
theorem composedOneSidedProtocol_garbler_indistinguishableWithin_of_transfer
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : ℕ → Params G)
    (OT : ∀ n, Protocol 2 (spec₂ n) (sc₂ n)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ n, MultiOracleWorld (spec₂ n))
    (S₂ : ∀ n, (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n)
        ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    (x : ∀ n, (i : Fin 2) → Input (c n) i)
    {Resource ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinOT : ℕ → ResourceOT →
      (∀ n, ((s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) →
          PartyView ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n) (sc₂ n) s) ×
        ((s : Fin 2) → (batchOTSpec (c n).evaluatorLen (List Bool)).Answer () s) → ProbComp Bool) →
      Prop)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hot : ∀ n resOT r_coins D_OT, 0 < n →
      r_coins ∈ (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).support →
      WithinOT n resOT D_OT →
      Game.advantage
        (composeOuterIdealGame (fun k => batchOTFunctionality (c k).evaluatorLen (List Bool))
          (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (fun k => S₂ k () _) (fun k => transferQueries k (c k) (x k) r_coins) D_OT n)
        (composeOuterRealGame OT W₂
          (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (fun k => transferQueries k (c k) (x k) r_coins) D_OT n) ≤ ε_OT n resOT)
    (hwithinOT : ∀ n res r_coins D, 0 < n →
      r_coins ∈ (ProbComp.eval (OracleComp.pi (oneSidedProtocol G n (c n)).sampleCoins)).support →
      Within n res D →
      WithinOT n (mapResOT n res) (fun k =>
        oneSidedTransferDistinguisher k (c k) (S₂ k) {0} (x k) r_coins (D k))) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => oneSidedFunctionality G (c n)) (fun _ => {0})
        (fun n =>
          composeSim (oneSidedProtocol G n (c n)) (oneSidedGarblerSim G n (c n)) (S₂ n)) x)
      (composeOuterRealGame (fun n => composedOneSidedProtocol G n (c n) (OT n)) W₂
        (fun _ => {0}) x)
      (fun n res D => 0 < n ∧ Within n res D) (fun n res => ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  refine ENNReal.coe_le_coe.mp
    ((semiHonestAdvantage_composedOneSidedProtocol_garbler_le_transfer
      hproj hcorrect hn (c n) (OT n) (W₂ n) (S₂ n) (x n) (D n)).trans ?_)
  exact transfer_tsum_le _ (fun k => (c k).evaluatorLen) OT W₂ {0} S₂
    (fun r_coins k => transferQueries k (c k) (x k) r_coins)
    (fun r_coins k => oneSidedTransferDistinguisher k (c k) (S₂ k) {0} (x k) r_coins (D k)) n
    (fun r_coins hr =>
      hot n (mapResOT n res) r_coins _ hn hr (hwithinOT n res r_coins D hn hr hD))

/-- **Conditional corrupted-garbler (`{0}`) concrete transfer step for `composedProtocol`**:
transfers `OT`'s concrete `(WithinOT, ε_OT)` bound at matching parameter `n` (`0 < n`) and
on-support coins `r_coins` with `0` hybrid garbler loss, assuming caller-supplied `WithinOT`
admission (`hwithinOT`) for the constructed `transferDistinguisher` (`#6045`). -/
theorem composedProtocol_garbler_indistinguishableWithin_of_transfer
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : ℕ → Params G)
    (OT : ∀ n, Protocol 2 (spec₂ n) (sc₂ n)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ n, MultiOracleWorld (spec₂ n))
    (S₂ : ∀ n, (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n)
        ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    (x : ∀ n, (i : Fin 2) → Input (c n) i)
    {Resource ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinOT : ℕ → ResourceOT → _ → Prop)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hot : ∀ n resOT r_coins D_OT, 0 < n →
      r_coins ∈ (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).support →
      WithinOT n resOT D_OT →
      Game.advantage
        (composeOuterIdealGame (fun k => batchOTFunctionality (c k).evaluatorLen (List Bool))
          (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (fun k => S₂ k () _) (fun k => transferQueries k (c k) (x k) r_coins) D_OT n)
        (composeOuterRealGame OT W₂
          (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
          (fun k => transferQueries k (c k) (x k) r_coins) D_OT n) ≤ ε_OT n resOT)
    (hwithinOT : ∀ n res r_coins D, 0 < n →
      r_coins ∈ (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).support →
      Within n res D →
      WithinOT n (mapResOT n res) (fun k =>
        transferDistinguisher k (c k) (S₂ k) {0} (x k) r_coins (D k))) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => functionality G (c n)) (fun _ => {0})
        (fun n => composeSim (protocol G n (c n)) (garblerSim G n (c n)) (S₂ n)) x)
      (composeOuterRealGame (fun n => composedProtocol G n (c n) (OT n)) W₂ (fun _ => {0}) x)
      (fun n res D => 0 < n ∧ Within n res D) (fun n res => ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  refine ENNReal.coe_le_coe.mp
    ((semiHonestAdvantage_composedProtocol_garbler_le_transfer
      hproj hcorrect hn (c n) (OT n) (W₂ n) (S₂ n) (x n) (D n)).trans ?_)
  exact transfer_tsum_le _ (fun k => (c k).evaluatorLen) OT W₂ {0} S₂
    (fun r_coins k => transferQueries k (c k) (x k) r_coins)
    (fun r_coins k => transferDistinguisher k (c k) (S₂ k) {0} (x k) r_coins (D k)) n
    (fun r_coins hr =>
      hot n (mapResOT n res) r_coins _ hn hr (hwithinOT n res r_coins D hn hr hD))

/-- **Conditional corrupted-evaluator (`{1}`) concrete `ε_G + ε_OT` transfer step**: assumes
`prv.sim` concrete security `hgarble` for `G`, OT security `hot` at matching parameter `n` and
on-support coins `r_coins`, and caller-supplied admission premises `hwithinG` and `hwithinOT` for
the constructed `evaluatorDistinguisherToPrvSim` and `transferDistinguisher` (`#6045`). -/
theorem composedProtocol_evaluator_indistinguishableWithin_of_transfer
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : ℕ → Params G)
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (OT : ∀ n, Protocol 2 (spec₂ n) (sc₂ n)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n)
      ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ n, MultiOracleWorld (spec₂ n))
    (S₂ : ∀ n, (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n)
        ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ()) J)
    (x : ∀ n, (i : Fin 2) → Input (c n) i)
    {Resource ResourceG ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinG : ℕ → ResourceG → (ℕ → PrvSimAdversary Fn Unit) → Prop)
    (WithinOT : ℕ → ResourceOT → _ → Prop)
    (mapResG : ℕ → Resource → ResourceG)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_G : ℕ → ResourceG → ℝ≥0)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hgarble : Game.IndistinguishableWithin (prvSimGame G Φ S false) (prvSimGame G Φ S true)
      WithinG ε_G)
    (hot : ∀ n resOT r_coins D_OT, 0 < n →
      r_coins ∈ (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).support →
      WithinOT n resOT D_OT →
      Game.advantage
        (composeOuterIdealGame (fun k => batchOTFunctionality (c k).evaluatorLen (List Bool))
          (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (fun k => S₂ k () _) (fun k => transferQueries k (c k) (x k) r_coins) D_OT n)
        (composeOuterRealGame OT W₂
          (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (fun k => transferQueries k (c k) (x k) r_coins) D_OT n) ≤ ε_OT n resOT)
    (hwithinG : ∀ n res D, 0 < n → Within n res D → WithinG n (mapResG n res) (fun k =>
      evaluatorDistinguisherToPrvSim (c k) (x k)
        (composeDistinguisher (protocol G k (c k)) (S₂ k) {1} (x k) (D k))))
    (hwithinOT : ∀ n res r_coins D, 0 < n →
      r_coins ∈ (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins)).support →
      Within n res D →
      WithinOT n (mapResOT n res) (fun k =>
        transferDistinguisher k (c k) (S₂ k) {1} (x k) r_coins (D k))) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => functionality G (c n)) (fun _ => {1})
        (fun n => composeSim (protocol G n (c n)) (evaluatorSim G Φ S n (c n)) (S₂ n)) x)
      (composeOuterRealGame (fun n => composedProtocol G n (c n) (OT n)) W₂ (fun _ => {1}) x)
      (fun n res D => 0 < n ∧ Within n res D)
      (fun n res => ε_G n (mapResG n res) + ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  have hle := semiHonestAdvantage_composedProtocol_evaluator_le_transfer
    hproj hcorrect hn (c n) Φ S (OT n) (W₂ n) (S₂ n) (x n) (D n)
  have hg :
      (Experiment.advantage
          (prvSimExperiment G Φ n (S n) (evaluatorDistinguisherToPrvSim (c n) (x n)
            (composeDistinguisher (protocol G n (c n)) (S₂ n) {1} (x n) (D n))) false)
          (prvSimExperiment G Φ n (S n) (evaluatorDistinguisherToPrvSim (c n) (x n)
            (composeDistinguisher (protocol G n (c n)) (S₂ n) {1} (x n) (D n))) true) : ℝ≥0∞) ≤
      ε_G n (mapResG n res) :=
    ENNReal.coe_le_coe.mpr (hgarble n (mapResG n res)
      (fun k => evaluatorDistinguisherToPrvSim (c k) (x k)
        (composeDistinguisher (protocol G k (c k)) (S₂ k) {1} (x k) (D k)))
      (hwithinG n res D hn hD))
  have hot' := transfer_tsum_le (ProbComp.eval (OracleComp.pi (protocol G n (c n)).sampleCoins))
    (fun k => (c k).evaluatorLen) OT W₂ {1} S₂
    (fun r_coins k => transferQueries k (c k) (x k) r_coins)
    (fun r_coins k => transferDistinguisher k (c k) (S₂ k) {1} (x k) r_coins (D k)) n
    fun r_coins hr =>
      hot n (mapResOT n res) r_coins _ hn hr (hwithinOT n res r_coins D hn hr hD)
  exact ENNReal.coe_le_coe.mp (hle.trans (by
    simpa only [← ENNReal.coe_add] using add_le_add hg hot'))

end Composition

end Cslib.Crypto.Protocols.MPC.Yao
