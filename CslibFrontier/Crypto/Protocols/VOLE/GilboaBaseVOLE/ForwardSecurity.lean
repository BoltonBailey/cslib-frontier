/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.ZMod.Basic -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Concrete Semi-Honest Security of Forward Gilboa Base-VOLE

Establishes fixed-parameter concrete semi-honest simulation security for the characteristic-2
`d`-OT-reused Forward Gilboa Base-VOLE protocol (`gilboaBaseVoleExec`) defined in
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE.lean`, producing length-`t`
`Cslib.Crypto.Protocols.VOLE.VOLECorrelation F t` outputs from `BaseOTScheme` and a generator
`G : PRG.Generator Seed (Fin t → F)`. Uniform strict-PPT efficiency certificates and asymptotic
security headlines over growing bit-string carriers live in
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformForward.lean`.

Forward Gilboa's sender and receiver bounds are stated as separate declared-transcript /
declared-state comparison games (not a two-sided realization of independent uniform-`v`
`voleIdealDist`):

* **Corrupted VOLE Sender (`gilboaBaseVole_corruptSenderAdvantage_le`):** compares the real
  execution against `gilboaSenderSim`, which samples the sender's share `v` as a sum of `d`
  generator outputs (`gilboaComputeV G k`) and pairs it with `voleSample u viewS.v Δ`, bounded
  unconditionally by the uniform average of `ot.corruptSenderAdvantage` on
  `gilboaToOTSenderDist` (zero reuse loss).
* **Corrupted VOLE Receiver (`gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true`):**
  when `∃ i, δ i = true`, compares the real execution against independent uniform
  `w ←$ (Fin t → F)` passed to `gilboaReceiverSim` (which adjusts the first active correction
  word via `gilboaSimCW` so `gilboaComputeW` reproduces `w`, relying on `CharP F 2`) with
  `v j = w j + u j * Δ`, bounded by the uniform average of `ot.corruptReceiverAdvantage` on
  `gilboaToOTRecvDist` plus the sum of `d` single-slot PRG advantages on `gilboaToPRGDist`.
  (The active-bit hypothesis `∃ i, δ i = true` is tight: `gilboaBaseVole_allFalse_lower_bound` in
  `CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE.lean` rules out simulation against uniform
  `w` when `δ = fun _ => false` for length-increasing generators.)

Original formalization grounded in [Gilboa1999] and [BoyleCGIKS2019]; it does not state a numbered
result of either paper.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.gilboaSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.gilboaSimCW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaReceiverSim`: explicit corrupted VOLE-Sender and corrupted
  VOLE-Receiver simulators for Forward Gilboa Base-VOLE.
* `Cslib.Crypto.Protocols.VOLE.gilboaToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.gilboaHybOut`,
  `Cslib.Crypto.Protocols.VOLE.gilboaToPRGDist`: explicit OT-Sender, OT-Receiver, and single-slot
  PRG reductions for Forward Gilboa Base-VOLE.

## Main results

* `Cslib.Crypto.Protocols.VOLE.gilboaComputeW_gilboaSimCW`,
  `Cslib.Crypto.Protocols.VOLE.gilboaHyb_v_eq`: characteristic-2 algebraic recovery of the target
  share `w` by `gilboaSimCW` whenever `δ` has an active bit, and the hybrid sender-share identity.
* `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_eval_sender_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_eval_sender_sim_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptSenderAdvantage_le`: exact randomized-OT
  identities and concrete corrupted VOLE-Sender comparison bound.
* `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_eval_recv_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_eval_recv_otSim_eq`,
  `Cslib.Crypto.Protocols.VOLE.gilboaHyb_ideal_eq_sim`,
  `Cslib.Crypto.Protocols.VOLE.gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true`:
  randomized-OT / PRG-hybrid identities and concrete corrupted VOLE-Receiver reduction when `δ` has
  an active bit.

## References

* [N. Gilboa, *Two Party RSA Key Generation*][Gilboa1999], CRYPTO 1999.
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. Simulators and Concrete Reductions -/

section Definitions

/-- Explicit simulator for a corrupted VOLE Sender (OT-Sender): depends only on `u` and `simOTS`,
choosing the sender's share `v = gilboaComputeV G k`. -/
@[expose] noncomputable def gilboaSenderSim {F Seed TrS : Type} [AddCommMonoid F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (G : PRG.Generator Seed (Fin t → F))
    (simOTS : (Fin d → Bool → Seed) → ProbComp TrS) (u : Fin t → F) :
    ProbComp (GilboaSenderView d t F Seed TrS) := do
  let k ← ProbComp.uniform (Fin d → Bool → Seed)
  let trS ← simOTS k
  return ⟨u, k, trS, gilboaComputeV G k⟩

/-- Simulated correction words adjusting the first active coordinate `iStar` with `δ iStar = true`
so that over a characteristic-2 ring (`CharP F 2`), `gilboaComputeW` reproduces the target vector
`w` (returning `cwRand` unchanged when `δ` is all-false). -/
@[expose] def gilboaSimCW {F Seed : Type} [AddCommMonoid F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (kAct : Fin d → Seed) (w : Fin t → F)
    (cwRand : Fin d → Fin t → F) : Fin d → Fin t → F :=
  match (List.finRange d).find? δ with
  | some iStar =>
      fun i j => if i = iStar then w j + (∑ l : Fin d, G (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, (if δ l then cwRand l j else 0)
      else cwRand i j
  | none => cwRand

/-- When `δ` has an active bit, `gilboaComputeW` recovers the target share `w` from
`gilboaSimCW G δ kAct w cwRand` over any characteristic-2 commutative ring. -/
theorem gilboaComputeW_gilboaSimCW {F Seed : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (kAct : Fin d → Seed)
    (w : Fin t → F) (cwRand : Fin d → Fin t → F) (hδ : ∃ iStar : Fin d, δ iStar = true) :
    gilboaComputeW G δ kAct (gilboaSimCW G δ kAct w cwRand) = w := by
  have hSome : ((List.finRange d).find? δ).isSome :=
    List.find?_isSome.mpr (let ⟨i, hi⟩ := hδ; ⟨i, List.mem_finRange i, hi⟩)
  obtain ⟨iStar, hFind⟩ := Option.isSome_iff_exists.mp hSome
  have hStar : δ iStar = true := List.find?_some hFind
  funext j
  dsimp only [gilboaComputeW, gilboaSimCW]
  rw [hFind, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)]
  simp only [↓reduceIte, hStar]
  have hRest : (∑ l ∈ Finset.univ.erase iStar, (G (kAct l) j + if δ l then if l = iStar then
        w j + ∑ l₁, G (kAct l₁) j +
          ∑ l₁ ∈ Finset.univ.erase iStar, (if δ l₁ then cwRand l₁ j else 0)
        else cwRand l j else 0)) =
      (∑ l ∈ Finset.univ.erase iStar, G (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, (if δ l then cwRand l j else 0) :=
    (Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]).trans
      Finset.sum_add_distrib
  rw [hRest, ← Finset.add_sum_erase Finset.univ (fun l => G (kAct l) j) (Finset.mem_univ iStar)]
  linear_combination CharTwo.add_self_eq_zero (G (kAct iStar) j) +
    CharTwo.add_self_eq_zero (∑ l ∈ Finset.univ.erase iStar, G (kAct l) j) +
    CharTwo.add_self_eq_zero (∑ l ∈ Finset.univ.erase iStar, if δ l then cwRand l j else 0)

/-- Explicit simulator for a corrupted VOLE Receiver (OT-Receiver) taking only `(δ, w)`. -/
@[expose] noncomputable def gilboaReceiverSim {F Seed TrR : Type} [AddCommMonoid F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (G : PRG.Generator Seed (Fin t → F))
    (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (δ : Fin d → Bool) (w : Fin t → F) : ProbComp (GilboaReceiverView d t F Seed TrR) := do
  let kAct ← ProbComp.uniform (Fin d → Seed)
  let trR ← simOTR δ kAct
  let cwRand ← ProbComp.uniform (Fin d → Fin t → F)
  return ⟨δ, kAct, trR, gilboaSimCW G δ kAct w cwRand, w⟩

/-- Explicit OT-Sender distinguisher constructed from a Gilboa corrupted-Sender distinguisher `D`
at seed pairs `k`. -/
@[expose] def gilboaToOTSenderDist {F Seed TrS : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool)
    (k : Fin d → Bool → Seed) : TrS × (Fin d → Seed) → ProbComp Bool := fun p =>
  D (⟨u, k, p.1, gilboaComputeV G k⟩,
    ⟨u, gilboaComputeV G k, toDelta pow2 δ,
      gilboaComputeW G δ p.2 (gilboaCorrectionWords pow2 G k u)⟩)

/-- Explicit OT-Receiver distinguisher built from a Gilboa corrupted-Receiver distinguisher `D`
at seed pairs `k`. -/
@[expose] def gilboaToOTRecvDist {F Seed TrR : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (k : Fin d → Bool → Seed) : (Fin d → Seed) × TrR → ProbComp Bool := fun p =>
  let cw := gilboaCorrectionWords pow2 G k u
  let w := gilboaComputeW G δ p.1 cw
  D (⟨u, gilboaComputeV G k, toDelta pow2 δ, w⟩, ⟨δ, p.1, p.2, cw, w⟩)

/-- Hybrid joint output `(corr, receiverView)` constructed from chosen seeds `kAct`, simulated OT
transcript `trR`, and unchosen-branch vectors `oppVecs`. -/
@[expose] def gilboaHybOut {F Seed TrR : Type} [CommRing F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (kAct : Fin d → Seed) (trR : TrR) (oppVecs : Fin d → Fin t → F) :
    VOLECorrelation F t × GilboaReceiverView d t F Seed TrR :=
  let cw : Fin d → Fin t → F := fun i j => G (kAct i) j + oppVecs i j + pow2 i * u j
  let w := gilboaComputeW G δ kAct cw
  (⟨u, fun j => w j + u j * toDelta pow2 δ, toDelta pow2 δ, w⟩, ⟨δ, kAct, trR, cw, w⟩)

/-- Characteristic-2 algebraic identity equating the hybrid Gilboa sender share `v` (switching
active/opposite branches on `δ i`) with `gilboaComputeW + u * Δ`. -/
theorem gilboaHyb_v_eq {F Seed : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (kAct : Fin d → Seed) (opp : Fin d → Fin t → F) (j : Fin t) :
    (∑ i : Fin d, if δ i then opp i j else G (kAct i) j) =
      gilboaComputeW G δ kAct
        (fun i j => G (kAct i) j + opp i j + pow2 i * u j) j +
        u j * toDelta pow2 δ := by
  simp only [gilboaComputeW, toDelta, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases δ i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
  linear_combination -CharTwo.add_self_eq_zero (G (kAct i) j) -
    CharTwo.add_self_eq_zero (pow2 i * u j)

/-- Explicit `ProbComp`-level slot-`j` PRG distinguisher constructed from a Gilboa
corrupted-Receiver distinguisher `D` using `Game.piSlotDistinguisher`. -/
@[expose] noncomputable def gilboaToPRGDist {F Seed TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool)
    (j : Fin d) (v : Fin t → F) : ProbComp Bool := do
  let kAct ← ProbComp.uniform (Fin d → Seed)
  let trR ← simOTR δ kAct
  Game.piSlotDistinguisher
    (fun _ : Fin d => G <$> ProbComp.uniform Seed)
    (fun _ : Fin d => ProbComp.uniform (Fin t → F))
    (fun opp => D (gilboaHybOut pow2 G δ u kAct trR opp)) j v

end Definitions

/-! ## 2. Concrete Semi-Honest Security Reductions -/

section SecurityProofs

/-- Exact randomized-OT identity for the real Forward-Gilboa corrupted-Sender experiment. -/
theorem gilboaBaseVole_eval_sender_real_eq {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool) :
    ProbComp.eval (do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.senderView, out.corr)) =
      (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind fun k =>
        ProbComp.eval (ot.exec k δ >>= fun r =>
          gilboaToOTSenderDist pow2 G δ u D k (r.senderTranscript, r.chosen)) := by
  simp only [gilboaBaseVoleExec, gilboaToOTSenderDist, pmf_norm, ProbComp.eval_uniform]

/-- Exact randomized-OT identity for the simulated Forward-Gilboa corrupted-Sender experiment. -/
theorem gilboaBaseVole_eval_sender_sim_eq {F Seed TrS : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (simOTS : (Fin d → Bool → Seed) → ProbComp TrS)
    (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool) :
    ProbComp.eval (do
        let viewS ← gilboaSenderSim G simOTS u
        D (viewS, voleSample u viewS.v (toDelta pow2 δ))) =
      (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind fun k =>
        ProbComp.eval (simOTS k >>= fun trS =>
          gilboaToOTSenderDist pow2 G δ u D k (trS, fun i => k i (δ i))) := by
  simp only [gilboaSenderSim, gilboaToOTSenderDist, voleSample, pmf_norm, ProbComp.eval_uniform,
    gilboaComputeW_eq]

/-- **Semi-Honest Corrupted VOLE-Sender Comparison Bound (Zero Reuse Loss):** compares the real
execution against `gilboaSenderSim`, which chooses the sender's share `v` as a sum of `d`
generator outputs and pairs it with `voleSample u viewS.v Δ`, bounded unconditionally by the
uniform average of `ot.corruptSenderAdvantage` on `gilboaToOTSenderDist`. (This is a sender-view
comparison game with PRG-summed `v`, not a realization of independent uniform-`v`
`voleIdealDist`.) -/
theorem gilboaBaseVole_corruptSenderAdvantage_le {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (simOTS : (Fin d → Bool → Seed) → ProbComp TrS) (δ : Fin d → Bool) (u : Fin t → F)
    (D : GilboaSenderView d t F Seed TrS × VOLECorrelation F t → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.senderView, out.corr))
      (ProbComp.eval do
        let viewS ← gilboaSenderSim G simOTS u
        D (viewS, voleSample u viewS.v (toDelta pow2 δ))) ≤
      (∑ k : Fin d → Bool → Seed,
        ot.corruptSenderAdvantage simOTS k δ (gilboaToOTSenderDist pow2 G δ u D k)) /
        Fintype.card (Fin d → Bool → Seed) := by
  rw [gilboaBaseVole_eval_sender_real_eq, gilboaBaseVole_eval_sender_sim_eq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

private def otPairEquiv {d : ℕ} (δ : Fin d → Bool) (Seed : Type) :
    (Fin d → Bool → Seed) ≃ (Fin d → Seed) × (Fin d → Seed) where
  toFun k := (fun i => k i (δ i), fun i => k i (!δ i))
  invFun p i bit := if bit = δ i then p.1 i else p.2 i
  left_inv k := funext fun i => funext fun bit => by cases h : δ i <;> cases bit <;> simp [h]
  right_inv p := Prod.ext (funext fun _ => by simp) (funext fun i => by cases δ i <;> simp)

private theorem gilboaHybOut_eq_real {F Seed TrR : Type} [CommRing F] [CharP F 2] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (kAct kOpp : Fin d → Seed) (trR : TrR) :
    gilboaHybOut pow2 G δ u kAct trR (fun i => G (kOpp i)) =
      let k := (otPairEquiv δ Seed).symm (kAct, kOpp)
      let cw := gilboaCorrectionWords pow2 G k u
      let w := gilboaComputeW G δ kAct cw
      (⟨u, gilboaComputeV G k, toDelta pow2 δ, w⟩, ⟨δ, kAct, trR, cw, w⟩) := by
  dsimp only [gilboaHybOut]
  set k := (otPairEquiv δ Seed).symm (kAct, kOpp)
  have hact : (fun i => k i (δ i)) = kAct := congrArg Prod.fst ((otPairEquiv δ Seed).right_inv _)
  have hcw : (fun i j => G (kAct i) j + G (kOpp i) j + pow2 i * u j) =
      gilboaCorrectionWords pow2 G k u := funext fun i => funext fun j => by
    simp only [k, gilboaCorrectionWords, otPairEquiv, Equiv.coe_fn_symm_mk]
    cases δ i <;> simp; ring
  have hw := gilboaComputeW_eq pow2 G δ k u
  rw [hact] at hw
  rw [hcw, hw]
  congr 2
  exact funext fun j => by linear_combination CharTwo.add_self_eq_zero (u j * toDelta pow2 δ)

/-- Exact randomized-OT identity for the real Forward-Gilboa corrupted-Receiver experiment. -/
theorem gilboaBaseVole_eval_recv_real_eq {F Seed TrS TrR : Type} [CommRing F]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (δ : Fin d → Bool) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    ProbComp.eval (do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.corr, out.receiverView)) =
      (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind fun k =>
        ProbComp.eval (ot.exec k δ >>= fun r =>
          gilboaToOTRecvDist pow2 G δ u D k (r.chosen, r.receiverTranscript)) := by
  simp only [gilboaBaseVoleExec, gilboaToOTRecvDist, pmf_norm, ProbComp.eval_uniform]

/-- Exact randomized-OT identity equating the OT-simulated Forward-Gilboa corrupted-Receiver
experiment with the starting `gilboaHybOut` PRG hybrid. -/
theorem gilboaBaseVole_eval_recv_otSim_eq {F Seed TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ} (pow2 : Fin d → F)
    (G : PRG.Generator Seed (Fin t → F)) (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (δ : Fin d → Bool) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    (PMF.uniformOfFintype (Fin d → Bool → Seed)).bind (fun k =>
        ProbComp.eval (simOTR δ (fun i => k i (δ i)) >>= fun trR =>
          gilboaToOTRecvDist pow2 G δ u D k (fun i => k i (δ i), trR))) =
      ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOTR δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => G <$> ProbComp.uniform Seed
        D (gilboaHybOut pow2 G δ u kAct trR opp)) := by
  symm
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pi_map,
    ProbComp.eval_pi_uniform, PMF.bind_map, Function.comp_def]
  conv_lhs => enter [2, kA]; rw [PMF.bind_comm]
  relabel_uniform (otPairEquiv δ Seed).symm with p
  have hactA : (fun i => (otPairEquiv δ Seed).symm p i (δ i)) = p.1 :=
    congrArg Prod.fst ((otPairEquiv δ Seed).right_inv p)
  rw [hactA]
  exact congrArg _ (funext fun trR =>
    congrArg (fun x => ProbComp.eval (D x)) (gilboaHybOut_eq_real pow2 G δ u p.1 p.2 trR))

private theorem gilboa_ot_hop_le {F Seed TrS TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (ot : BaseOTScheme d Seed TrS TrR) (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOTR δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => G <$> ProbComp.uniform Seed
        D (gilboaHybOut pow2 G δ u kAct trR opp)) ≤
      (∑ k : Fin d → Bool → Seed,
        ot.corruptReceiverAdvantage simOTR k δ (gilboaToOTRecvDist pow2 G δ u D k)) /
        Fintype.card (Fin d → Bool → Seed) := by
  rw [gilboaBaseVole_eval_recv_real_eq, ← gilboaBaseVole_eval_recv_otSim_eq]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

/-- Algebraic bijection equating the final PRG hybrid (`opp` uniform in `Fin d → Fin t → F`)
with the ideal receiver simulator `gilboaReceiverSim` when `δ` has at least one active bit. -/
theorem gilboaHyb_ideal_eq_sim {F Seed TrR : Type} [CommRing F] [CharP F 2]
    [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (δ : Fin d → Bool) (u : Fin t → F)
    (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (hδ : ∃ iStar : Fin d, δ iStar = true)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOTR δ kAct
        let opp ← OracleComp.pi fun _ : Fin d => ProbComp.uniform (Fin t → F)
        D (gilboaHybOut pow2 G δ u kAct trR opp)) =
      ProbComp.eval (do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← gilboaReceiverSim G simOTR δ w
        let Δ := toDelta pow2 δ
        D (⟨u, fun j => w j + u j * Δ, Δ, w⟩, viewR)) := by
  obtain ⟨iStar, hFind⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (let ⟨i, hi⟩ := hδ; ⟨i, List.mem_finRange i, hi⟩))
  simp only [gilboaReceiverSim, ProbComp.eval_pi_uniform, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with kAct; pmf_swap with trR
  have hrel (f : (Fin d → Fin t → F) → PMF Bool) :
      (PMF.uniformOfFintype (Fin d → Fin t → F)).bind f =
        (PMF.uniformOfFintype (Fin d → Fin t → F)).bind fun cw =>
          f ((fun i j => G (kAct i) j + pow2 i * u j) + cw) := by
    relabel_uniform ((fun i j => G (kAct i) j + pow2 i * u j) + ·) with cw
  rw [hrel]
  have hcwSimp (cw : Fin d → Fin t → F) : (fun i j => G (kAct i) j +
      ((fun i j => G (kAct i) j + pow2 i * u j) + cw) i j + pow2 i * u j) = cw :=
    funext fun i => funext fun j => by
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (G (kAct i) j) +
        CharTwo.add_self_eq_zero (pow2 i * u j)
  simp only [gilboaHybOut, hcwSimp]
  let eSplit := Equiv.piSplitAt iStar (fun _ : Fin d => Fin t → F)
  rw [← PMF.uniformOfFintype_bind_bind_equiv eSplit.symm, PMF.bind_comm]
  symm
  rw [PMF.bind_comm, ← PMF.uniformOfFintype_bind_bind_equiv eSplit.symm, PMF.bind_comm]
  symm
  refine congrArg _ (funext fun cwRest => ?_)
  let shift : Fin t → F := fun j => (∑ l : Fin d, G (kAct l) j) +
    ∑ l ∈ Finset.univ.erase iStar, (if δ l then eSplit.symm (0, cwRest) l j else 0)
  conv_rhs => rw [PMF.bind_comm]
  relabel_uniform ← (shift + ·) with w
  have heq (r0 : Fin t → F) :
      gilboaSimCW G δ kAct w (eSplit.symm (r0, cwRest)) = eSplit.symm (shift + w, cwRest) := by
    funext i j
    simp only [gilboaSimCW, hFind, eSplit]
    by_cases hi : i = iStar
    · subst hi
      have hRest : ∀ l ∈ Finset.univ.erase i,
          (if δ l then (Equiv.piSplitAt i (fun _ : Fin d => Fin t → F)).symm (r0, cwRest) l j
            else 0) = if δ l then eSplit.symm (0, cwRest) l j else 0 := fun l hl => by
        simp only [eSplit, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp hl).1, ↓reduceDIte]
      simp only [↓reduceIte, shift]
      rw [Equiv.piSplitAt_symm_apply, Finset.sum_congr rfl hRest]
      simp only [↓reduceDIte, Pi.add_apply]; ring
    · simp only [hi, ↓reduceIte, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
  have hw' : gilboaComputeW G δ kAct (eSplit.symm (shift + w, cwRest)) = w := by
    rw [← heq 0, gilboaComputeW_gilboaSimCW G δ kAct _ _ hδ]
  simp only [heq, hw', PMF.bind_const]

/-- **Semi-Honest Corrupted VOLE-Receiver Concrete Reduction (`∃ i, δ i = true`):** compares the
real execution against an independent uniform `w ←$ (Fin t → F)` passed to `gilboaReceiverSim`
with `v j = w j + u j * Δ`, bounded for every distinguisher `D` by the uniform average of
`ot.corruptReceiverAdvantage` on `gilboaToOTRecvDist` plus the sum of `d` single-slot PRG
advantages on `gilboaToPRGDist`. -/
theorem gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true {F Seed TrS TrR : Type}
    [CommRing F] [CharP F 2] [Fintype Seed] [Nonempty Seed] [Fintype F] {d t : ℕ}
    (pow2 : Fin d → F) (G : PRG.Generator Seed (Fin t → F)) (ot : BaseOTScheme d Seed TrS TrR)
    (simOTR : (Fin d → Bool) → (Fin d → Seed) → ProbComp TrR)
    (δ : Fin d → Bool) (hδ : ∃ iStar : Fin d, δ iStar = true) (u : Fin t → F)
    (D : VOLECorrelation F t × GilboaReceiverView d t F Seed TrR → ProbComp Bool) :
    (Game.advantage
      (ProbComp.eval do
        let out ← gilboaBaseVoleExec pow2 G ot δ u
        D (out.corr, out.receiverView))
      (ProbComp.eval do
        let w ← ProbComp.uniform (Fin t → F)
        let viewR ← gilboaReceiverSim G simOTR δ w
        let Δ := toDelta pow2 δ
        D (⟨u, fun j => w j + u j * Δ, Δ, w⟩, viewR)) : ℝ) ≤
      (∑ k : Fin d → Bool → Seed,
        (ot.corruptReceiverAdvantage simOTR k δ (gilboaToOTRecvDist pow2 G δ u D k) : ℝ)) /
        Fintype.card (Fin d → Bool → Seed) +
      ∑ j : Fin d,
        G.advantage (fun v => ProbComp.eval (gilboaToPRGDist pow2 G δ u simOTR D j v)) := by
  let realF : Fin d → ProbComp (Fin t → F) := fun _ => G <$> ProbComp.uniform Seed
  let idealF : Fin d → ProbComp (Fin t → F) := fun _ => ProbComp.uniform (Fin t → F)
  let D' : (Fin d → Fin t → F) → ProbComp Bool := fun opp => do
    let kAct ← ProbComp.uniform (Fin d → Seed)
    let trR ← simOTR δ kAct
    D (gilboaHybOut pow2 G δ u kAct trR opp)
  have hSwap (f : Fin d → ProbComp (Fin t → F)) :
      ProbComp.eval (do
        let kAct ← ProbComp.uniform (Fin d → Seed)
        let trR ← simOTR δ kAct
        let opp ← OracleComp.pi f
        D (gilboaHybOut pow2 G δ u kAct trR opp)) =
      ProbComp.eval (OracleComp.pi f >>= D') := by
    simp only [D', pmf_norm]; pmf_swap with opp; pmf_swap with kAct; rfl
  have hPrg (j : Fin d) (v : Fin t → F) :
      ProbComp.eval (Game.piSlotDistinguisher realF idealF D' j v) =
        ProbComp.eval (gilboaToPRGDist pow2 G δ u simOTR D j v) := by
    simp only [realF, idealF, D', gilboaToPRGDist, Game.piSlotDistinguisher, pmf_norm]
    pmf_swap with opp kAct; rfl
  have h0 := hSwap realF ▸ gilboa_ot_hop_le pow2 G δ u ot simOTR D
  rw [← gilboaHyb_ideal_eq_sim pow2 G δ u simOTR hδ D, hSwap idealF]
  game_trans (ProbComp.eval (OracleComp.pi realF >>= D'))
  · exact (NNReal.coe_le_coe.mpr h0).trans_eq (by push_cast; rfl)
  · exact NNReal.coe_le_coe.mpr (Game.advantage_pi_le_sum realF idealF D')
  · simp only [NNReal.coe_sum]
    refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [PRG.Generator.advantage_eq_game]
    simp only [PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
      PRG.Generator.outputDist, realF, idealF, pmf_norm, ProbComp.eval_uniform, hPrg]

end SecurityProofs

/-! ## 3. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete Forward-Gilboa security witness over `ZMod 2` exercising both
`gilboaBaseVole_corruptSenderAdvantage_le` and
`gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true` (including `d = 2` with two active bits
and `Δ = 1 ≠ 0`). -/
private example :
    let pow1 : Fin 1 → ZMod 2 := fun _ => 1
    let pow2d : Fin 2 → ZMod 2 := ![1, 0]
    let GId : PRG.Generator (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) := ⟨id⟩
    let otId : BaseOTScheme 1 (Fin 2 → ZMod 2) Unit Unit := idealBaseOTScheme 1 () ()
    let otId2 : BaseOTScheme 2 (Fin 2 → ZMod 2) Unit Unit := idealBaseOTScheme 2 () ()
    toDelta pow2d (fun _ => true) = 1 ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow1 GId otId (fun _ => true) 1
          D (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← gilboaSenderSim GId (fun _ => pure ()) 1
          D (viewS, voleSample 1 viewS.v (toDelta pow1 (fun _ => true)))) = 0) ∧
    (∀ D : _ → ProbComp Bool, Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec pow2d GId otId2 (fun _ => true) 1
          D (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin 2 → ZMod 2)
          let viewR ← gilboaReceiverSim GId (fun _ _ => pure ()) (fun _ => true) w
          D (⟨1, fun j => w j + (1 : Fin 2 → ZMod 2) j * toDelta pow2d (fun _ => true),
            toDelta pow2d (fun _ => true), w⟩, viewR)) = 0) := by
  intro pow1 pow2d GId otId otId2
  have hGId : ∀ A, GId.advantage A = 0 := fun A => by
    rw [PRG.Generator.advantage_eq_game]
    simp [GId, PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
      PRG.Generator.outputDist, pmf_norm]
  have hotIdS : ∀ k γj D', otId.corruptSenderAdvantage (fun _ => pure ()) k γj D' = 0 :=
    fun _ _ _ => by simp [otId, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme]
  have hotId2R : ∀ k γj D', otId2.corruptReceiverAdvantage (fun _ _ => pure ()) k γj D' = 0 :=
    fun _ _ _ => by simp [otId2, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
  refine ⟨by decide, fun D => ?_, fun D => ?_⟩
  · have h := gilboaBaseVole_corruptSenderAdvantage_le pow1 GId otId (fun _ => pure ())
      (fun _ => true) 1 D
    exact le_antisymm (by simpa [hotIdS] using h) zero_le
  · have h := gilboaBaseVole_corruptReceiverAdvantage_le_of_exists_true pow2d GId otId2
      (fun _ _ => pure ()) (fun _ => true) ⟨0, rfl⟩ 1 D
    simp only [hotId2R, hGId, NNReal.coe_zero, Finset.sum_const_zero, zero_div, add_zero] at h
    exact le_antisymm (by exact_mod_cast h) zero_le

end Witness

end Cslib.Crypto.Protocols.VOLE
