/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CorrelationRobust.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.IKNP.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalitionConcrete
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security, finite-control reductions, and separations for IKNP OT extension

Original library infrastructure extending the base IKNP OT-extension protocol (`iknpProtocol`,
`CslibFrontier/Crypto/Protocols/MPC/IKNP.lean`) and protocol family (`iknpFamily`,
`CslibFrontier/Crypto/Protocols/MPC/IKNP/Family.lean`) with concrete finite-control bounds,
oracle-world perturbation transfers, asymptotic recovery, and parameter-regime separations:

1. **Instance privacy and `CloseTo` world stability (`iknpProtocol`):**
   * `iknp_sender_indistinguishableWithin` and
     `iknp_receiver_indistinguishableWithin_of_reduction`: `0`-error concrete sender privacy and
     conditional `0`-loss correlation-robustness reduction step helper in `batchOTWorld`.
   * `iknp_sender_indistinguishableWithin_of_closeToWorld`: replacing `batchOTWorld` by any
     base-OT oracle world `W'` within `CloseTo _ _ δ` adds at most `δ` to corrupted-sender
     advantage, proved via `semiHonestAdvantage_le_add_mul_of_oracleCloseTo`.
2. **Finite-control predicates and all-coalition concrete `iknpFamily` privacy:**
   * `WithinIKNPControl`: finite work-tape, control-state, and polynomial-preserving
     input-length step admissibility for `Environment (iknpFamily hash m)` (using
     `CorrelationRobust.WithinCRControl` and `CorrelationRobust.of_controlWithin` from
     `CslibFrontier/Crypto/Computational/CorrelationRobust/Concrete.lean`).
   * `iknpFamily_empty_semiHonestWithin`, `iknpFamily_sender_semiHonestWithin`,
     `iknpFullSim`, `iknpFamily_univ_semiHonestWithin`: `0`-error concrete
     `ProtocolFamily.SemiHonestWithin` security across `∅`, `{0}`, and `Finset.univ`.
3. **Adversary-independent finite-control reduction (`iknpReceiverToCR`):**
   * `iknpCRSteps`, `polynomiallyBounded_iknpCRSteps`, `iknpCRControlProfile`, and
     `exists_withinControlProfile_iknpReceiverToCR`: lifts arbitrary `WithinIKNPControl`
     environments `Z` into `CorrelationRobust.WithinCRControl` along fixed `(kGlue, sGlue, c, d)`
     with zero caller-supplied reduction-control premise.
   * `iknpFamily_receiver_indistinguishableWithin_of_controlWithin`,
     `iknpFamily_receiver_semiHonestWithin_of_controlWithin`,
     `iknpFamily_receiver_semiHonestWithin_of_closeToWorld_controlWithin`, and
     `iknpSemiHonestSecure_of_controlWithin`: concrete finite-control security (with reduction
     constants quantified ahead of `εCR` and `(W', δ)`), `CloseTo` world perturbation transfers
     (`+ δ n` via `ProtocolFamily.SemiHonestWithin.of_oracleCloseTo`), and asymptotic recovery of
     `ProtocolFamily.SemiHonestSecure`. Note that when `m` is superpolynomial (for example,
     `m k = 2 ^ k`), a poly-in-input-length distinguisher can brute-force `s : BitString k`,
     making `hCR ∧ hneg` unsatisfiable, and `WithinIKNPControl` does not enforce a polynomial
     query count `m k` by itself.
4. **Parameter-regime and base-OT separations:**
   * `iknpZeroKappaEnv` (`advantage_iknpZeroKappa_eq_half`,
     `not_iknpFamily_zeroKappa_semiHonestWithin`): at `κ = 0` and `m = fun _ => 1`, every hash
     fails `SemiHonestWithin` below `1 / 2` against arbitrary simulators.
   * `iknpPairParityEnv` (`advantage_iknpPairParity_eq_half`,
     `not_iknpFamily_headHash_twoQuery_semiHonestWithin`): `fun xs => xs.headD false` breaks
     `SemiHonestWithin` below `1 / 2` with `2` queries for every `n : ℕ` (including `n = 0` and
     all `n ≥ 1`, contrasting with `0`-error security at `m = fun _ => 1`, `n ≥ 1`).
   * `iknpZeroSeedWorld`, `iknpZeroSeedDist` (`semiHonestAdvantage_iknpZeroSeed_ge_half`):
     replacing `batchOTWorld` with a degenerate base-OT world that forces the base-OT receiver
     slot choice to `false` gives at least `1 / 2` receiver advantage against arbitrary simulators
     for every `H`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.WithinIKNPControl`: finite-control admissibility predicate for IKNP
  environments.
* `Cslib.Crypto.Protocols.MPC.iknpFullSim`: joint PPT simulator for the full coalition
  `Finset.univ`.
* `Cslib.Crypto.Protocols.MPC.iknpCRSteps`, `Cslib.Crypto.Protocols.MPC.iknpCRControlProfile`:
  explicit polynomial-preserving step and control-profile transformer for `iknpReceiverToCR`.
* `Cslib.Crypto.Protocols.MPC.iknpZeroKappaEnv`,
  `Cslib.Crypto.Protocols.MPC.iknpPairParityEnv`,
  `Cslib.Crypto.Protocols.MPC.iknpZeroSeedWorld`,
  `Cslib.Crypto.Protocols.MPC.iknpZeroSeedDist`: concrete boundary attacks.

## Main results

* `Cslib.Crypto.Protocols.MPC.iknp_sender_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.iknp_receiver_indistinguishableWithin_of_reduction`,
  `Cslib.Crypto.Protocols.MPC.iknp_sender_indistinguishableWithin_of_closeToWorld`.
* `Cslib.Crypto.Protocols.MPC.iknpFamily_empty_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_sender_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_univ_semiHonestWithin`.
* `Cslib.Crypto.Protocols.MPC.exists_withinControlProfile_iknpReceiverToCR`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_indistinguishableWithin_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_semiHonestWithin_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpFamily_receiver_semiHonestWithin_of_closeToWorld_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.iknpSemiHonestSecure_of_controlWithin`.
* `Cslib.Crypto.Protocols.MPC.not_iknpFamily_zeroKappa_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.not_iknpFamily_headHash_twoQuery_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_iknpZeroSeed_ge_half`.

## References

* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003], Sections 3.1 and 5 (protocol and correlation
  robustness background; the concrete finite-control bounds and boundary counterexamples here are
  original library infrastructure).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Cslib.Probability _root_.Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. `iknpProtocol` concrete bounds and `CloseTo` base-OT world stability -/

section Instance

/-- **Unconditional `0`-error sender privacy** of `iknpProtocol` in the `batchOTWorld` hybrid: for
any `n`-indexed parameters `(κ k, m k, L k)` and hash sequence `H k`, every distinguisher against
`{0}` (regardless of resources) has `0` distinguishing advantage in `composeOuterRealGame` vs.
`composeOuterIdealGame`. -/
theorem iknp_sender_indistinguishableWithin {Resource : Type*}
    (κ m : ℕ → ℕ) (L : ℕ → Type) [∀ k, AddCommGroup (L k)]
    (H : ∀ k, Fin (m k) → BitString (κ k) → L k)
    (x : ∀ k, (i : Fin 2) → (batchOTSpec (m k) (L k)).Query () i)
    (Within : ℕ → Resource →
      ((k : ℕ) →
        ((i : ({0} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (m k) (L k)).Query ()) (IKNPCoins (κ k) (m k))
            (iknpSchedule (κ k) (m k) (L k)) i) ×
        ((i : Fin 2) → (batchOTSpec (m k) (L k)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => batchOTFunctionality (m k) (L k)) (fun _ => {0})
        (fun k => iknpSenderSim (κ k) (m k) (L k)) x)
      (composeOuterRealGame (fun k => iknpProtocol (H k))
        (fun k => batchOTWorld (κ k) (BitString (m k))) (fun _ => {0}) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  (semiHonestAdvantage_iknp_sender (H n) (x n) (D n)).le

/-- Conditional reduction step helper for `iknpProtocol` against a corrupted receiver (`{1}`),
**not** a cited standalone security theorem (`#5293`, `#6045`): transfers a caller-supplied
`(WithinCR, εCR)` correlation-robustness bound onto `iknpProtocol` with `0` statistical loss
through `iknpReduction`, assuming `hMap` (`WithinOT` maps into `WithinCR` on the constructed
reduction). Computational instantiations of `WithinOT` / `WithinCR` must enforce encoded
description-size bounds (`#5285`). -/
theorem iknp_receiver_indistinguishableWithin_of_reduction {OTRes CRRes : Type*}
    (κ m : ℕ → ℕ) (L : ℕ → Type) [∀ k, AddCommGroup (L k)] [∀ k, Fintype (L k)]
    (H : ∀ k, Fin (m k) → BitString (κ k) → L k)
    (x : ∀ k, (i : Fin 2) → (batchOTSpec (m k) (L k)).Query () i)
    (WithinOT : ℕ → OTRes →
      ((k : ℕ) →
        ((i : ({1} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (m k) (L k)).Query ()) (IKNPCoins (κ k) (m k))
            (iknpSchedule (κ k) (m k) (L k)) i) ×
        ((i : Fin 2) → (batchOTSpec (m k) (L k)).Answer () i) → ProbComp Bool) → Prop)
    (WithinCR : ℕ → CRRes → (∀ k, CorrelationRobust.Adversary (m k) (BitString (κ k)) (L k)) → Prop)
    (mapRes : ℕ → OTRes → CRRes) (εCR : ℕ → CRRes → ℝ≥0)
    (hCR : Game.IndistinguishableWithin
      (fun A k => CorrelationRobust.realGame (H k) (A k))
      (fun A k => CorrelationRobust.idealGame (A k))
      WithinCR εCR)
    (hMap : ∀ k r D, WithinOT k r D →
      WithinCR k (mapRes k r) fun j => iknpReduction (H j) (x j) (D j)) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => batchOTFunctionality (m k) (L k)) (fun _ => {1})
        (fun k => iknpReceiverSim (H k)) x)
      (composeOuterRealGame (fun k => iknpProtocol (H k))
        (fun k => batchOTWorld (κ k) (BitString (m k))) (fun _ => {1}) x)
      WithinOT (fun k r => εCR k (mapRes k r)) := by
  intro k r D hD
  change semiHonestAdvantage (iknpProtocol (H k)) (batchOTWorld (κ k) (BitString (m k)))
    (batchOTFunctionality (m k) (L k)) {1} (iknpReceiverSim (H k)) (x k) (D k) ≤ εCR k (mapRes k r)
  rw [semiHonestAdvantage_iknp_receiver (H k) (x k) (D k)]
  exact hCR k (mapRes k r) (fun j => iknpReduction (H j) (x j) (D j)) (hMap k r D hD)

/-- Perturbing `batchOTWorld` by statistical distance `δ k` adds at most `δ k` to corrupted-sender
(`{0}`) distinguishing advantage for `iknpProtocol`. -/
theorem iknp_sender_indistinguishableWithin_of_closeToWorld {Resource : Type*}
    (κ m : ℕ → ℕ) (L : ℕ → Type) [∀ k, AddCommGroup (L k)]
    (H : ∀ k, Fin (m k) → BitString (κ k) → L k)
    (W' : ∀ k, MultiOracleWorld (batchOTSpec (κ k) (BitString (m k))))
    (x : ∀ k, (i : Fin 2) → (batchOTSpec (m k) (L k)).Query () i)
    (Within : ℕ → Resource →
      ((k : ℕ) →
        ((i : ({0} : Finset (Fin 2))) →
          PartyView ((batchOTSpec (m k) (L k)).Query ()) (IKNPCoins (κ k) (m k))
            (iknpSchedule (κ k) (m k) (L k)) i) ×
        ((i : Fin 2) → (batchOTSpec (m k) (L k)).Answer () i) → ProbComp Bool) → Prop)
    (δ : ℕ → ℝ≥0)
    (hW : ∀ k q, CloseTo (ProbComp.eval (batchOTWorld (κ k) (BitString (m k)) () q))
      (ProbComp.eval (W' k () q)) (δ k : ℝ≥0∞)) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun k => batchOTFunctionality (m k) (L k)) (fun _ => {0})
        (fun k => iknpSenderSim (κ k) (m k) (L k)) x)
      (composeOuterRealGame (fun k => iknpProtocol (H k)) W' (fun _ => {0}) x)
      Within (fun k _ => δ k) := by
  intro k _ D _
  change semiHonestAdvantage (iknpProtocol (H k)) (W' k) (batchOTFunctionality (m k) (L k)) {0}
    (iknpSenderSim (κ k) (m k) (L k)) (x k) (D k) ≤ δ k
  have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (iknpProtocol (H k))
    (batchOTWorld (κ k) (BitString (m k))) (W' k) (batchOTFunctionality (m k) (L k)) {0}
    (iknpSenderSim (κ k) (m k) (L k)) (x k) (D k) (fun _ => hW k)
  rw [semiHonestAdvantage_iknp_sender, zero_add] at hle
  exact hle.trans_eq (by change ((1 : ℕ) : ℝ≥0) * δ k = δ k; simp)

end Instance

/-! ### 2. Finite-control predicates and `iknpFamily` concrete security -/

section FamilyAndControl

/-- Finite-control admissibility for two-stage `iknpFamily hash m` environments under a shared
`ControlProfile` bounding both the choosing stage and guessing stage. -/
abbrev WithinIKNPControl (hash : List Bool → Bool) (m : ℕ → ℕ) (I : Finset (Fin 2))
    (n : ℕ) (B : ControlTime.ControlProfile)
    (Z : Environment (iknpFamily hash m) (fun _ => PMF.pure ()) I) : Prop :=
  let E := iknpEncoding hash m
  ControlTime.WithinControlProfile (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits)
    n B (fun (k, d) =>
      (fun c => ((fun i => E.input.rep k d i (c.inputs i)), c.state)) <$>
        Z.choose k d (by cases d; simp [PMF.support_pure])) ∧
  ControlTime.WithinControlProfile (encGuessInput E) encBool
    n B (fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs))

/-- Enlarging the `ControlProfile` preserves `WithinIKNPControl`. -/
theorem WithinIKNPControl.mono {hash : List Bool → Bool} {m : ℕ → ℕ} {I : Finset (Fin 2)}
    {n : ℕ} {B₁ B₂ : ControlTime.ControlProfile}
    (ht : B₁.tapes ≤ B₂.tapes) (hs : B₁.states ≤ B₂.states)
    (hp : ∀ len, B₁.profile len ≤ B₂.profile len)
    {Z : Environment (iknpFamily hash m) (fun _ => PMF.pure ()) I}
    (h : WithinIKNPControl hash m I n B₁ Z) :
    WithinIKNPControl hash m I n B₂ Z :=
  ⟨ComputesInControlTimeOn.mono h.1 ht hs fun _ => hp _,
   ComputesInControlTimeOn.mono h.2 ht hs fun _ => hp _⟩

/-- Every uniform strict-PPT environment for `iknpEncoding hash m` satisfies `WithinIKNPControl`
along some fixed polynomially bounded `ControlProfile`. -/
theorem exists_withinIKNPControl_of_isPPT {hash : List Bool → Bool} {m : ℕ → ℕ}
    {I : Finset (Fin 2)} {Z : Environment (iknpFamily hash m) (fun _ => PMF.pure ()) I}
    (hZ : Z.IsPPT (iknpEncoding hash m)) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinIKNPControl hash m I n B Z := by
  obtain ⟨k₁, s₁, c₁, d₁, -, -, h₁⟩ :=
    ControlTime.exists_computesInControlTimeOn_of_isPPTOn
      (isPPTOn_total_of_encSupportedDesc
        (fun _ d => by simp [Subsingleton.elim d (), PMF.support_pure]) hZ.choose)
  obtain ⟨k₂, s₂, c₂, d₂, -, -, h₂⟩ :=
    ControlTime.exists_computesInControlTimeOn_of_isPPTOn hZ.guess
  refine ⟨⟨max k₁ k₂, max s₁ s₂, ControlTime.gluePoly (max c₁ c₂) (max d₁ d₂)⟩,
    ControlTime.polynomiallyBounded_gluePoly _ _, fun _ => ⟨?_, ?_⟩⟩
  · exact h₁.mono (le_max_left _ _) (le_max_left _ _) fun _ =>
      ControlTime.gluePoly_mono (le_max_left _ _) (le_max_left _ _) le_rfl
  · exact h₂.mono (le_max_right _ _) (le_max_right _ _) fun _ =>
      ControlTime.gluePoly_mono (le_max_right _ _) (le_max_right _ _) le_rfl

/-- **Unconditional `0`-error empty-coalition (`∅`) concrete security** for `iknpFamily hash m`
under any resource predicate `Within`, induced from `{0}` via
`ProtocolFamily.semiHonestWithin_empty_of_forgetViews`. -/
theorem iknpFamily_empty_semiHonestWithin {Resource : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ)
    (Within : ℕ → Resource → Environment (iknpFamily hash m) (fun _ => PMF.pure ()) ∅ → Prop) :
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) ∅ (iknpEncoding hash m)
      Within (fun _ _ => 0) := by
  obtain ⟨_, _, hI⟩ := ProtocolFamily.SemiHonestWithin.of_perfect (isPPT_iknpSenderSim hash m)
    (fun _ _ _ => True) fun _ _ x => idealJoint_iknp_sender _ x
  exact ProtocolFamily.semiHonestWithin_empty_of_forgetViews (iknpEncoding hash m) (fun _ _ => ())
    (fun _ _ _ _ => trivial) hI

/-- **Unconditional `0`-error concrete sender security** for `iknpFamily hash m`: against a
corrupted sender (`{0}`), every environment has advantage `0` under any resource predicate
`Within`. -/
theorem iknpFamily_sender_semiHonestWithin {Resource : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ)
    (Within : ℕ → Resource → Environment (iknpFamily hash m) (fun _ => PMF.pure ()) {0} → Prop) :
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {0} (iknpEncoding hash m)
      Within (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect (isPPT_iknpSenderSim hash m) Within
    fun _ _ x => idealJoint_iknp_sender _ x

private def fullSimColumnBit (r : List Bool) (T : List (List Bool)) (s : List Bool) (i : ℕ)
    (j : ℕ) : Bool :=
  (T.getD j []).getD i false ^^ (s.getD i false && r.getD j false)

private theorem fullSimColumnBit_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {r s : γ → List Bool} {T : γ → List (List Bool)} {i j : γ → ℕ}
    (hr : ComputableInPolyTime r enc encBits) (hT : ComputableInPolyTime T enc (encList encBits))
    (hs : ComputableInPolyTime s enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => fullSimColumnBit (r c) (T c) (s c) (i c) (j c))
      enc encBool := by
  have _ : ComputableInPolyTime (fun p : (Bool × Bool) × Bool => p.1.1 ^^ (p.1.2 && p.2))
      (encProd (encProd encBool encBool) encBool) encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [fullSimColumnBit]

private def fullSimColumnsWord (r : List Bool) (T : List (List Bool)) (s : List Bool) :
    List (List Bool) :=
  (List.range s.length).map fun i => (List.range r.length).map fun j => fullSimColumnBit r T s i j

@[local fun_prop]
private theorem fullSimColumnsWord_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {r s : γ → List Bool} {T : γ → List (List Bool)}
    (hr : ComputableInPolyTime r enc encBits) (hT : ComputableInPolyTime T enc (encList encBits))
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun c => fullSimColumnsWord (r c) (T c) (s c))
      enc (encList encBits) := by
  dsimp only [fullSimColumnsWord]
  refine ComputableInPolyTime.listTabulate (n := fun c => (s c).length)
    (g := fun c i => (List.range (r c).length).map fun j => fullSimColumnBit (r c) (T c) (s c) i j)
    (by realize_ppt) ?_
  refine (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.listTabulate (encB := encBool)
      (n := fun (p : γ × ℕ) => (r p.1).length)
      (g := fun (p : γ × ℕ) j => fullSimColumnBit (r p.1) (T p.1) (s p.1) p.2 j)
      (by realize_ppt) ?_)
  exact fullSimColumnBit_polyTime (hr.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    (hT.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    (hs.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)

private def fullSimMasksWord (hash : List Bool → Bool) (b : Bool)
    (r x0 x1 : List Bool) (T : List (List Bool)) (s : List Bool) : List Bool :=
  bitsZipWith4 (redMask b) r (if b then x1 else x0)
    ((T.map fun row => (row.zip s).map fun p => p.1 ^^ p.2).map hash) (T.map hash)

@[local fun_prop]
private theorem fullSimMasksWord_polyTime (hash : List Bool → Bool) (b : Bool)
    (hh : ComputableInPolyTime hash encBits encBool) {γ : Type} {enc : γ ↪ List Bool}
    {r x0 x1 s : γ → List Bool} {T : γ → List (List Bool)}
    (hr : ComputableInPolyTime r enc encBits) (hx0 : ComputableInPolyTime x0 enc encBits)
    (hx1 : ComputableInPolyTime x1 enc encBits)
    (hT : ComputableInPolyTime T enc (encList encBits))
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun c => fullSimMasksWord hash b (r c) (x0 c) (x1 c) (T c) (s c))
      enc encBits := by
  have _ : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
      (encProd encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  have hshift : ComputableInPolyTime
      (fun p : γ × List Bool => (p.2.zip (s p.1)).map fun q => q.1 ^^ q.2)
      (encProd enc encBits) encBits := by
    realize_ppt
  have hshifted : ComputableInPolyTime
      (fun c => (T c).map fun row => (row.zip (s c)).map fun q => q.1 ^^ q.2)
      enc (encList encBits) := by
    realize_ppt
  have hm1 : ComputableInPolyTime
      (fun c => ((T c).map fun row => (row.zip (s c)).map fun q => q.1 ^^ q.2).map hash)
      enc encBits := by
    realize_ppt
  have hm2 : ComputableInPolyTime (fun c => (T c).map hash) enc encBits := by
    realize_ppt
  dsimp only [fullSimMasksWord]
  cases b <;> [exact bitsZipWith4_polyTime (redMask false) hr hx0 hm1 hm2;
    exact bitsZipWith4_polyTime (redMask true) hr hx1 hm1 hm2]

/-- Joint simulator family for the full coalition `Finset.univ` on `iknpFamily hash m`: draws
`(s, T)` from `sampleIKNPCoins` and outputs both party views cleanly. -/
noncomputable def iknpFullSim (hash : List Bool → Bool) (m : ℕ → ℕ) :
    SimulatorFamily (iknpFamily hash m) Finset.univ :=
  fun n _ xI _ => do
    let c ← sampleIKNPCoins n (m n)
    let x : (i : Fin 2) → (batchOTSpec (m n) Bool).Query () i :=
      fun i => xI ⟨i, Finset.mem_univ i⟩
    return fun i => Fin.cases
      (motive := fun i => PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
        (iknpSchedule n (m n) Bool) i)
      (iknpSenderView (x 0) c.1 fun col => iknpColumns (x 1) c.2 col (c.1 col))
      (fun j => Fin.cases
        (motive := fun j => PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
          (iknpSchedule n (m n) Bool) j.succ)
        (iknpReceiverView (x 1) c.2 fun k b =>
          x 0 k b ^^ if b = x 1 k then hash (List.ofFn (c.2 k))
            else hash (List.ofFn (c.2 k + c.1)))
        (fun k => k.elim0) j)
      i

private noncomputable def fullSimViewWord (hash : List Bool → Bool) (r x0 x1 : List Bool)
    (T : List (List Bool)) (s : List Bool) : List Bool :=
  let v0 : IKNPSenderViewWords := ⟨x0, x1, s, fullSimColumnsWord r T s⟩
  let v1 : IKNPReceiverViewWords :=
    ⟨r, T, fullSimMasksWord hash false r x0 x1 T s, fullSimMasksWord hash true r x0 x1 T s⟩
  encPi encBits fun i : (Finset.univ : Finset (Fin 2)) =>
    if i.val = 0 then encIKNPSenderViewWords v0 else encIKNPReceiverViewWords v1

private theorem fullSimMasksWord_ofFn (hash : List Bool → Bool) {n m₀ : ℕ}
    (flag : Bool) (r : BitString m₀) (x0 : Fin m₀ → Bool → Bool)
    (T : Fin m₀ → BitString n) (s : BitString n) :
    fullSimMasksWord hash flag (List.ofFn r) (List.ofFn fun j => x0 j false)
        (List.ofFn fun j => x0 j true) (List.ofFn fun j => List.ofFn (T j)) (List.ofFn s) =
      List.ofFn fun j =>
        x0 j flag ^^ if flag = r j then hash (List.ofFn (T j)) else hash (List.ofFn (T j + s)) := by
  dsimp only [fullSimMasksWord]
  have hshift : (List.ofFn fun j => List.ofFn (T j)).map
      (fun row => (row.zip (List.ofFn s)).map fun p => p.1 ^^ p.2) =
      List.ofFn fun j => List.ofFn (T j + s) := by
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    rw [BitString.ofFn_add]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp
  rw [hshift, List.map_ofFn, List.map_ofFn]
  cases flag <;> exact (bitsZipWith4_ofFn (redMask _) _ _ _ _).trans
    (congrArg List.ofFn (funext fun j => by cases r j <;> rfl))

private theorem iknpFullSim_viewWord_eq (hash : List Bool → Bool) (m : ℕ → ℕ) (n : ℕ)
    (x : (i : Fin 2) → (batchOTSpec (m n) Bool).Query () i)
    (s : BitString n) (T : Fin (m n) → BitString n) :
    fullSimViewWord hash (List.ofFn (x 1)) (List.ofFn fun j => x 0 j false)
        (List.ofFn fun j => x 0 j true) (List.ofFn fun j => List.ofFn (T j)) (List.ofFn s) =
      encDPi (fun i : (Finset.univ : Finset (Fin 2)) => (iknpEncoding hash m).view.enc i)
        (fun i => (iknpEncoding hash m).view.rep n () i
          (Fin.cases
            (motive := fun i => PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
              (iknpSchedule n (m n) Bool) i)
            (iknpSenderView (x 0) s fun col => iknpColumns (x 1) T col (s col))
            (fun j => Fin.cases
              (motive := fun j => PartyView ((batchOTSpec (m n) Bool).Query ()) (IKNPCoins n (m n))
                (iknpSchedule n (m n) Bool) j.succ)
              (iknpReceiverView (x 1) T fun k b =>
                x 0 k b ^^
                  if b = x 1 k then hash (List.ofFn (T k)) else hash (List.ofFn (T k + s)))
              (fun k => k.elim0) j)
            i.val)) := by
  have hlen1 : (List.ofFn (x 1)).length = m n := List.length_ofFn
  dsimp only [batchOTSpec] at x
  dsimp only [fullSimViewWord]
  rw [encDPi_apply]
  refine congrArg (encPi encBits) (funext fun ⟨iv, hiv⟩ => ?_)
  fin_cases iv
  · change _ = encIKNPSenderViewWords
        (iknpSenderViewWords (iknpSenderView (x 0) s fun col => iknpColumns (x 1) T col (s col)))
    refine congrArg encIKNPSenderViewWords ?_
    dsimp only [iknpSenderView, iknpSenderViewWords]
    simp only [IKNPSenderViewWords.mk.injEq, true_and]
    refine List.ext_getElem (by simp [fullSimColumnsWord]) fun i hi _ => ?_
    simp only [fullSimColumnsWord, List.length_map, List.length_range, List.length_ofFn] at hi
    simp only [fullSimColumnsWord, List.getElem_map, List.getElem_range, List.getElem_ofFn, hlen1]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fullSimColumnBit]
    have hi' : i < n := hi
    have hj' : j < m n := hj
    rw [List.getD_ofFn_of_lt (fun k => List.ofFn (T k)) hj', List.getD_ofFn_of_lt (x 1) hj',
      List.getD_ofFn_of_lt s hi', List.getD_ofFn_of_lt (T ⟨j, hj'⟩) hi']
    rfl
  · change _ = encIKNPReceiverViewWords (iknpReceiverViewWords
        (iknpReceiverView (x 1) T fun k b =>
          x 0 k b ^^ if b = x 1 k then hash (List.ofFn (T k)) else hash (List.ofFn (T k + s))))
    refine congrArg encIKNPReceiverViewWords ?_
    dsimp only [iknpReceiverView, iknpReceiverViewWords]
    exact congrArg₂ (IKNPReceiverViewWords.mk _ _)
      (fullSimMasksWord_ofFn hash false (x 1) (x 0) T s)
      (fullSimMasksWord_ofFn hash true (x 1) (x 0) T s)

/-- `iknpFullSim` is uniform strict PPT for `iknpEncoding hash m` whenever `hash` is polytime. -/
theorem isPPT_iknpFullSim (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    (iknpFullSim hash m).IsPPT (iknpEncoding hash m) := by
  let E := iknpEncoding hash m
  let sender : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
  let recv : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
  have hpair : ComputableInPolyTime (fun x : SimInput (iknpFamily hash m) Finset.univ =>
      E.input.rep x.secParam x.desc 0 (x.inputs sender))
      (encSimInput E) (encProd encBits encBits) :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') sender
  have _ : ComputableInPolyTime (fun x : SimInput (iknpFamily hash m) Finset.univ =>
      E.input.rep x.secParam x.desc 1 (x.inputs recv)) (encSimInput E) encBits :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') recv
  have _ : ComputableInPolyTime (fun x : SimInput (iknpFamily hash m) Finset.univ =>
      (E.input.rep x.secParam x.desc 0 (x.inputs sender)).1) (encSimInput E) encBits :=
    hpair.fst'
  have _ : ComputableInPolyTime (fun x : SimInput (iknpFamily hash m) Finset.univ =>
      (E.input.rep x.secParam x.desc 0 (x.inputs sender)).2) (encSimInput E) encBits :=
    hpair.snd'
  have _ : ComputableInPolyTime
      (fun q : ((SimInput (iknpFamily hash m) Finset.univ × List Bool) × List (List Bool)) =>
        fullSimViewWord hash (E.input.rep q.1.1.secParam q.1.1.desc 1 (q.1.1.inputs recv))
          (E.input.rep q.1.1.secParam q.1.1.desc 0 (q.1.1.inputs sender)).1
          (E.input.rep q.1.1.secParam q.1.1.desc 0 (q.1.1.inputs sender)).2
          q.2 q.1.2)
      (encProd (encProd (encSimInput E) encBits) (encList encBits)) encBits :=
    (ComputableInPolyTime.pi fun i : (Finset.univ : Finset (Fin 2)) =>
      if h0 : i.val = 0 then by simp only [h0, ↓reduceIte]; realize_ppt
      else by simp only [h0, ↓reduceIte]; realize_ppt).encoding_comp
  have hprog : IsPPTOn (encSimInput E) encBits (fun x => do
      let s ← BitString.sampleList x.secParam
      let T ← OracleComp.replicate (E.input.rep x.secParam x.desc 1 (x.inputs recv)).length
        (BitString.sampleList x.secParam)
      let p := E.input.rep x.secParam x.desc 0 (x.inputs sender)
      let r := E.input.rep x.secParam x.desc 1 (x.inputs recv)
      pure (fullSimViewWord hash r p.1 p.2 T s)) := by
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun ⟨n, d, xs, ys⟩ => ?_)
  have hlen : (E.input.rep n d 1 (xs recv)).length = m n := List.length_ofFn
  simp only [hlen, iknpFullSim, sampleIKNPCoins, ProbComp.eval_bind, ProbComp.eval_uniform,
    BitString.eval_sampleList, ProbComp.eval_replicate_sampleList, BitString.uniformList, pmf_norm]
  refine congrArg _ (funext fun s => congrArg _ (funext fun T => congrArg PMF.pure ?_))
  dsimp only [E, iknpEncoding, recv, sender]
  rw [List.map_ofFn]
  exact iknpFullSim_viewWord_eq hash m n (fun i => xs ⟨i, Finset.mem_univ i⟩) s T

/-- When both parties are corrupted (`Finset.univ`), `iknpFullSim` reproduces `iknpFamily`'s real
joint law identically. -/
theorem idealJoint_iknp_univ (hash : List Bool → Bool) (m : ℕ → ℕ) (n : ℕ) (d : Unit)
    (x : (i : Fin 2) → (batchOTSpec (m n) Bool).Query () i) :
    ProbComp.eval (idealJoint (batchOTFunctionality (m n) Bool) Finset.univ
        (iknpFullSim hash m n d) x) =
      ((iknpFamily hash m).protocol n d).realJoint (batchOTWorld n (BitString (m n)))
        Finset.univ x := by
  dsimp only [iknpFamily]
  rw [realJoint_iknp_univ]
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, iknpFullSim,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  dsimp only [Functor.map, PMF.map]
  refine congrArg (PMF.bind _) (funext fun c => congrArg PMF.pure
    (Prod.ext (funext fun ⟨iv, hiv⟩ => ?_) rfl))
  fin_cases iv <;> rfl

/-- **Unconditional `0`-error full-coalition (`Finset.univ`) concrete security** of
`iknpFamily hash m` against any environment resource predicate `Within` when `hash` is polytime. -/
theorem iknpFamily_univ_semiHonestWithin {Resource : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ) (hh : ComputableInPolyTime hash encBits encBool)
    (Within : ℕ → Resource →
      Environment (iknpFamily hash m) (fun _ => PMF.pure ()) Finset.univ → Prop) :
    (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
      (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) Finset.univ
      (iknpEncoding hash m) Within (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect (isPPT_iknpFullSim hash m hh) Within
    (idealJoint_iknp_univ hash m)

end FamilyAndControl

/-! ### 3. Adversary-independent finite-control lift for `iknpReceiverToCR` -/

section ControlLift

private noncomputable def iknpPrepGuess (hash : List Bool → Bool) (m : ℕ → ℕ)
    (z : CorrelationRobust.Input m × (((i : Fin 2) → IKNPInputWords i) × List Bool)) :
    GuessInput (iknpFamily hash m) {1} :=
  let x := z.1
  let k := x.level
  let X : Fin (m k) → Bool → Bool := fun j b =>
    (if b then BitString.ofList (m k) (z.2.1 0).2 else BitString.ofList (m k) (z.2.1 0).1) j
  let r : BitString (m k) := BitString.ofList (m k) (z.2.1 1)
  let Y : Fin (m k) → Bool → Bool :=
    fun j b => X j b ^^ if b = r j then hash (List.ofFn (x.inputs j)) else x.outputs j
  ⟨k, (), z.2.2, singletonView (iknpReceiverView r x.inputs Y),
    batchOTAnswer (Fin.cases (motive := fun i => (batchOTSpec (m k) Bool).Query () i) X
      (fun _ => r))⟩

private theorem iknpPrepGuess_polyTime (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    ComputableInPolyTime (iknpPrepGuess hash m)
      (encProd (CorrelationRobust.encInput m)
        (encProd (encDPi (iknpEncoding hash m).input.enc) encBits))
      (encGuessInput (iknpEncoding hash m)) := by
  let E := iknpEncoding hash m
  let Z := CorrelationRobust.Input m × (((i : Fin 2) → IKNPInputWords i) × List Bool)
  let encZ := encProd (CorrelationRobust.encInput m) (encProd (encDPi E.input.enc) encBits)
  let pad := fun (len : ℕ) (ws : List Bool) => (ws ++ List.replicate len false).take len
  let prepWords : Z → ℕ × Unit × List Bool × List Bool × List Bool := fun z =>
    let t := List.ofFn fun j => List.ofFn (z.1.inputs j)
    reductionGuessWords hash z.1.level t (List.ofFn z.1.outputs)
      (pad t.length (z.2.1 0).1, pad t.length (z.2.1 0).2) (pad t.length (z.2.1 1)) z.2.2
  have hpad : ∀ {len : Z → ℕ} {ws : Z → List Bool},
      ComputableInPolyTime len encZ encUnary → ComputableInPolyTime ws encZ encBits →
      ComputableInPolyTime (fun z => pad (len z) (ws z)) encZ encBits := fun hl hw => by
    realize_ppt [pad]
  have ht : ComputableInPolyTime (fun z : Z => List.ofFn fun j => List.ofFn (z.1.inputs j))
      encZ (encList encBits) :=
    (CorrelationRobust.encInput_inputs_polyTime m (.fst _ _)).of_enc_eq fun _ => rfl
  have h0 : ComputableInPolyTime (fun z : Z => z.2.1 0) encZ (encProd encBits encBits) :=
    (ComputableInPolyTime.dpi_apply (fun i => E.input.enc i) 0).comp
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have hwords : ComputableInPolyTime prepWords encZ (encGuessInputFields E) :=
    reductionGuessWords_polyTime hash m hh
      (CorrelationRobust.encInput_level_polyTime m (.fst _ _)) ht
      (CorrelationRobust.encInput_outputs_polyTime m (.fst _ _))
      ((hpad (by realize_ppt) h0.fst').prod (hpad (by realize_ppt) h0.snd'))
      (hpad (by realize_ppt) ((ComputableInPolyTime.dpi_apply (fun i => E.input.enc i) 1).comp
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _))))
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  refine hwords.of_enc_eq fun z => ?_
  have hp : ∀ ws, pad (List.ofFn fun j => List.ofFn (z.1.inputs j)).length ws =
      List.ofFn (BitString.ofList (m z.1.level) ws) := fun ws => by
    dsimp only [pad]
    rw [List.length_ofFn, BitString.ofFn_ofList_eq_take]
  have heq := encGuessInput_reductionGuessWords hash m z.1.inputs z.1.outputs
    (fun j b => (if b then BitString.ofList (m z.1.level) (z.2.1 0).2
      else BitString.ofList (m z.1.level) (z.2.1 0).1) j)
    (BitString.ofList (m z.1.level) (z.2.1 1)) z.2.2
  dsimp only at heq
  refine heq.trans (congrArg (encGuessInputFields E) ?_)
  dsimp only [prepWords]
  rw [hp (z.2.1 1), hp (z.2.1 0).1, hp (z.2.1 0).2]
  rfl

/-- Polynomial-preserving step schedule achieved by lifting a two-stage `WithinIKNPControl`
environment through `iknpReceiverToCR` with reduction constants `(c, d)`. -/
@[expose] def iknpCRSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  ControlTime.seqTime
    (fun len => ControlTime.gluePoly c d len + ControlTime.prepareSteps c d t len)
    (ControlTime.prepareSteps c d t)

/-- Polynomial closure of `iknpCRSteps`. -/
theorem polynomiallyBounded_iknpCRSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (iknpCRSteps c d t) :=
  ControlTime.polynomiallyBounded_seqTime
    ((ControlTime.polynomiallyBounded_gluePoly c d).add
      (ControlTime.polynomiallyBounded_prepareSteps ht))
    (ControlTime.polynomiallyBounded_prepareSteps ht)

/-- Finite-control profile lifted across `iknpReceiverToCR` with fixed additive tape/state
overheads `(kGlue, sGlue)` (and doubled environment `tapes`/`states`) and polynomial-preserving
step schedule `iknpCRSteps`. -/
@[expose] def iknpCRControlProfile (kGlue sGlue c d : ℕ)
    (B : ControlTime.ControlProfile) : ControlTime.ControlProfile where
  tapes := 2 * B.tapes + kGlue
  states := 2 * B.states + sGlue
  profile := iknpCRSteps c d B.profile

private theorem eval_iknpReceiverToCR_eq (hash : List Bool → Bool) (m : ℕ → ℕ)
    (Z : Environment (iknpFamily hash m) (fun _ => PMF.pure ()) {1})
    (x : CorrelationRobust.Input m) :
    (ProbComp.eval ((fun c =>
        ((fun i => (iknpEncoding hash m).input.rep x.level () i (c.inputs i)), c.state)) <$>
        Z.choose x.level () (by simp [PMF.support_pure]))).bind
      (fun y => ProbComp.eval
        (let g := iknpPrepGuess hash m (x, y)
         Z.guess g.secParam g.desc g.state (g.views, g.outputs))) =
      ProbComp.eval (iknpReceiverToCR hash m Z x.level (x.inputs, x.outputs)) := by
  simp only [iknpReceiverToCR, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun c => ?_)
  dsimp only [iknpFamily, iknpProtocol, batchOTSpec] at c
  dsimp only [iknpPrepGuess, iknpReduction, batchOTSpec]
  have hr0 : (iknpEncoding hash m).input.rep x.level () 0 (c.inputs 0) =
      (List.ofFn fun j => c.inputs 0 j false, List.ofFn fun j => c.inputs 0 j true) := rfl
  have hr1 : (iknpEncoding hash m).input.rep x.level () 1 (c.inputs 1) =
      List.ofFn (c.inputs 1) := rfl
  have hb1 : BitString.ofList (m x.level) (List.ofFn (c.inputs 1)) = c.inputs 1 :=
    BitString.ofList_ofFn (c.inputs 1)
  have hb00 : BitString.ofList (m x.level) (List.ofFn fun j => c.inputs 0 j false) =
      fun j => c.inputs 0 j false := BitString.ofList_ofFn _
  have hb01 : BitString.ofList (m x.level) (List.ofFn fun j => c.inputs 0 j true) =
      fun j => c.inputs 0 j true := BitString.ofList_ofFn _
  simp only [hr0, hr1, hb1, hb00, hb01]
  refine congrArg (fun g => ProbComp.eval (Z.guess x.level () c.state g))
    (Prod.ext (congrArg singletonView ?_) ?_)
  · refine PartyView.ext rfl rfl
      (Prod.ext rfl (Prod.ext (Round.received_message_ext fun _ => ?_) rfl))
    funext j b
    cases b <;> rfl
  · refine funext (Fin.cases rfl (fun k => ?_))
    obtain rfl := Fin.fin_one_eq_zero k
    funext j
    change (if c.inputs 1 j = true then fun j => c.inputs 0 j true
        else fun j => c.inputs 0 j false) j =
      c.inputs 0 j (c.inputs 1 j)
    cases c.inputs 1 j <;> rfl

/-- **Adversary-independent finite-control lift for `iknpReceiverToCR`:** whenever `hash` is
computable in polynomial time, fixed constants `(kGlue, sGlue, c, d)` (independent of `Z`, `B`, and
`n`) map every `WithinIKNPControl hash m {1} n B Z` environment to
`CorrelationRobust.WithinCRControl m n (iknpCRControlProfile kGlue sGlue c d B)
  (iknpReceiverToCR hash m Z)`. -/
theorem exists_withinControlProfile_iknpReceiverToCR (hash : List Bool → Bool) (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlTime.ControlProfile)
        (Z : Environment (iknpFamily hash m) (fun _ => PMF.pure ()) {1}),
        WithinIKNPControl hash m {1} n B Z →
        CorrelationRobust.WithinCRControl m n (iknpCRControlProfile kGlue sGlue c d B)
          (iknpReceiverToCR hash m Z) := by
  let E := iknpEncoding hash m
  have hprep1 : ComputableInPolyTime (fun x : CorrelationRobust.Input m => (x.level, ()))
      (CorrelationRobust.encInput m) (encProd encUnary E.desc) :=
    (CorrelationRobust.encInput_level_polyTime m .id').prod (.const ())
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, -, hstage1⟩ := ControlTime.exists_prepare_controlTime hprep1
  obtain ⟨k₂, s₂, c₂, d₂, -, hd₂, hkeep⟩ :=
    ControlTime.exists_keep_controlTime (@ComputableInPolyTime.id' _ (CorrelationRobust.encInput m))
  obtain ⟨k₃, s₃, c₃, d₃, -, -, hstage2⟩ :=
    ControlTime.exists_prepare_controlTime (iknpPrepGuess_polyTime hash m hh)
  let c := c₁ + c₂ + c₃; let d := d₁ + d₂ + d₃
  refine ⟨k₁ + k₂ + k₃ + 6,
    s₁ + s₂ + s₃ + ControlTime.compOverheadStates + ControlTime.compOverheadStates +
      ControlTime.compOverheadStates,
    c, d, by omega, by omega, fun n B Z hZ => ?_⟩
  have h1 := (hkeep (hstage1 hZ.1)).mono le_rfl le_rfl fun _ =>
    Nat.add_le_add (ControlTime.gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl)
      (ControlTime.prepareSteps_le (c₂ := c) (d₂ := d) (by omega) (by omega) (fun _ => le_rfl) _)
  have h2 := (hstage2 hZ.2).mono le_rfl le_rfl fun _ =>
    ControlTime.prepareSteps_le (c₂ := c) (d₂ := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hcomb := h1.bind_seqTime
    (t₁ := fun k => ControlTime.gluePoly c d k + ControlTime.prepareSteps c d B.profile k)
    (ControlTime.prepareSteps_mono c d B.profile) h2
  refine (hcomb.mono (by dsimp only [iknpCRControlProfile]; omega)
    (by dsimp only [iknpCRControlProfile]; omega) fun _ => le_rfl).congr fun x => ?_
  dsimp only [E, iknpEncoding]
  rw [ProbComp.eval_bind]; nth_rw 1 [ProbComp.eval_map]; rw [PMF.bind_map]
  exact eval_iknpReceiverToCR_eq hash m Z x

/-- **Finite-control concrete receiver privacy for `iknpFamily hash m`** without caller-supplied
reduction premises: fixed reduction constants `(kGlue, sGlue, c, d)` transfer any concrete
`CorrelationRobust.WithinCRControl` bound `εCR` to `WithinIKNPControl hash m {1}` environments at
`iknpCRControlProfile`. -/
theorem iknpFamily_receiver_indistinguishableWithin_of_controlWithin
    {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (D : CorrelationRobust.Distinguisher m) k =>
            CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
          (fun D k => CorrelationRobust.idealGame (D k))
          (CorrelationRobust.WithinCRControl m) εCR →
        Game.IndistinguishableWithin
          ((iknpFamily hash m).realGame (fun n _ => batchOTWorld n (BitString (m n)))
            (fun _ => PMF.pure ()) {1})
          ((iknpFamily hash m).idealGame (fun n _ => batchOTFunctionality (m n) Bool)
            (fun _ => PMF.pure ()) {1}
            fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)))
          (WithinIKNPControl hash m {1})
          (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kG, sG, c, d, hc, hd, hlift⟩ :=
    exists_withinControlProfile_iknpReceiverToCR hash m hh
  refine ⟨kG, sG, c, d, hc, hd, fun {εCR} hCR k B Z hZ => ?_⟩
  rw [realGame_iknp_receiver_eq, idealGame_iknp_receiver_eq]
  exact hCR k _ (iknpReceiverToCR hash m Z) (hlift k B Z hZ)

/-- **Finite-control `ProtocolFamily.SemiHonestWithin` receiver security for `iknpFamily`:**
pairs `isPPT_iknpReceiverSim` with `iknpFamily_receiver_indistinguishableWithin_of_controlWithin`.
-/
theorem iknpFamily_receiver_semiHonestWithin_of_controlWithin
    {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (D : CorrelationRobust.Distinguisher m) k =>
            CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
          (fun D k => CorrelationRobust.idealGame (D k))
          (CorrelationRobust.WithinCRControl m) εCR →
        (iknpFamily hash m).SemiHonestWithin (fun n _ => batchOTWorld n (BitString (m n)))
          (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
          (iknpEncoding hash m) (WithinIKNPControl hash m {1})
          (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kG, sG, c, d, hc, hd, hind⟩ :=
    iknpFamily_receiver_indistinguishableWithin_of_controlWithin m hh
  exact ⟨kG, sG, c, d, hc, hd, fun {εCR} hCR =>
    ⟨fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k)),
      isPPT_iknpReceiverSim hash m hh, hind hCR⟩⟩

/-- **Finite-control corrupted-receiver security under an imperfect base-OT world `W'`:** for
fixed reduction constants `(kGlue, sGlue, c, d)`, when `W' n ()` is within `CloseTo _ _ (δ n)` of
`batchOTWorld n (BitString (m n))`, concrete `SemiHonestWithin` security transfers with additive
error `εCR n (...) + δ n` via `ProtocolFamily.SemiHonestWithin.of_oracleCloseTo`. -/
theorem iknpFamily_receiver_semiHonestWithin_of_closeToWorld_controlWithin
    {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (W' : WorldFamily (iknpFamily hash m)) (δ : ℕ → ℝ≥0),
        (∀ n q, CloseTo (ProbComp.eval (batchOTWorld n (BitString (m n)) () q))
          (ProbComp.eval (W' n () () q)) (δ n : ℝ≥0∞)) →
        ∀ {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0},
          Game.IndistinguishableWithin
            (fun (D : CorrelationRobust.Distinguisher m) k =>
              CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
            (fun D k => CorrelationRobust.idealGame (D k))
            (CorrelationRobust.WithinCRControl m) εCR →
          (iknpFamily hash m).SemiHonestWithin W'
            (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
            (iknpEncoding hash m) (WithinIKNPControl hash m {1})
            (fun k B => εCR k (iknpCRControlProfile kGlue sGlue c d B) + δ k) := by
  obtain ⟨kG, sG, c, d, hc, hd, hsw⟩ :=
    iknpFamily_receiver_semiHonestWithin_of_controlWithin m hh
  refine ⟨kG, sG, c, d, hc, hd, fun W' δ hW {εCR} hCR => ?_⟩
  simpa [iknpFamily, iknpProtocol, iknpSchedule, one_mul] using
    ProtocolFamily.SemiHonestWithin.of_oracleCloseTo (fun _ => 1)
      (fun _ _ => le_rfl) (hsw hCR) (fun n _ _ q => hW n q)

/-- **Asymptotic recovery (`ProtocolFamily.SemiHonestSecure`):** concrete
`CorrelationRobust.WithinCRControl` security whose error `εCR` is negligible along every
polynomially bounded `ControlProfile` recovers `SemiHonestSecure` against both `{0}` and `{1}`
for `iknpFamily hash m`. -/
theorem iknpSemiHonestSecure_of_controlWithin {hash : List Bool → Bool} (m : ℕ → ℕ)
    (hh : ComputableInPolyTime hash encBits encBool)
    {εCR : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k))
      (CorrelationRobust.WithinCRControl m) εCR)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun k => εCR k B) :
    (iknpFamily hash m).SemiHonestSecure (fun n _ => batchOTWorld n (BitString (m n)))
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {0}
        (iknpEncoding hash m) ∧
      (iknpFamily hash m).SemiHonestSecure (fun n _ => batchOTWorld n (BitString (m n)))
        (fun n _ => batchOTFunctionality (m n) Bool) (fun _ => PMF.pure ()) {1}
        (iknpEncoding hash m) := by
  refine ⟨ProtocolFamily.SemiHonestSecure.of_perfect (isPPT_iknpSenderSim hash m)
    fun _ _ x => idealJoint_iknp_sender _ x, ?_⟩
  obtain ⟨kG, sG, c, d, _, _, hsw⟩ :=
    iknpFamily_receiver_semiHonestWithin_of_controlWithin m hh
  refine (hsw hCR).semiHonestSecure_of_schedule
    (fun r : ℕ → ControlTime.ControlProfile =>
      ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧ r = fun _ => B)
    (fun Z hZ => by
      obtain ⟨B, hBpoly, hBZ⟩ := exists_withinIKNPControl_of_isPPT hZ
      exact ⟨fun _ => B, ⟨B, hBpoly, rfl⟩, Filter.Eventually.of_forall hBZ⟩)
    (by rintro _ ⟨B, hB, rfl⟩
        exact hneg (iknpCRControlProfile kG sG c d B) (polynomiallyBounded_iknpCRSteps hB))

end ControlLift

/-! ### 4. Parameter-regime and base-OT separations -/

section Separations

private theorem isPPT_iknpGuess_of_viewWords {hash : List Bool → Bool} {m : ℕ → ℕ}
    {Z : Environment (iknpFamily hash m) (fun _ => PMF.pure ()) {1}}
    (f : ℕ → List Bool → IKNPReceiverViewWords → Bool)
    (hf : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × IKNPReceiverViewWords => f p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encIKNPReceiverViewWords) encBool)
    (heq : ∀ y : GuessInput (iknpFamily hash m) {1},
      ProbComp.eval (Z.guess y.secParam y.desc y.state (y.views, y.outputs)) =
        PMF.pure (f y.secParam y.state
          ((iknpEncoding hash m).view.rep y.secParam y.desc 1
            (y.views ⟨1, Finset.mem_singleton_self 1⟩)))) :
    IsPPTOn (encGuessInput (iknpEncoding hash m)) encBool
      (fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) := by
  let E := iknpEncoding hash m
  have _ : ComputableInPolyTime
      (fun y : GuessInput (iknpFamily hash m) {1} =>
        ((y.secParam, y.state),
          E.view.rep y.secParam y.desc 1 (y.views ⟨1, Finset.mem_singleton_self 1⟩)))
      (encGuessInput E) (encProd (encProd encUnary encBits) encIKNPReceiverViewWords) :=
    ((encGuessInput_secParam_polyTime E .id').prod (encGuessInput_state_polyTime E .id')).prod
      (E.view.encCoalition_apply_polyTime (encGuessInput_views_polyTime E .id')
        ⟨1, Finset.mem_singleton_self 1⟩)
  have _ : ComputableInPolyTime
      (fun y : GuessInput (iknpFamily hash m) {1} =>
        f y.secParam y.state
          (E.view.rep y.secParam y.desc 1 (y.views ⟨1, Finset.mem_singleton_self 1⟩)))
      (encGuessInput E) encBool :=
    hf.comp ‹_›
  have hprog : IsPPTOn (encGuessInput E) encBool (fun y =>
      pure (f y.secParam y.state
        (E.view.rep y.secParam y.desc 1 (y.views ⟨1, Finset.mem_singleton_self 1⟩)))) := by
    realize_ppt
  exact hprog.congr fun y => (heq y).symm

private theorem advantage_iknp_bind_uniform_eq_half {hash : List Bool → Bool} {m₀ : ℕ}
    (S : SimulatorFamily (iknpFamily hash (fun _ => m₀)) {1})
    (Z : Environment (iknpFamily hash (fun _ => m₀)) (fun _ => PMF.pure ()) {1}) (n : ℕ)
    (hreal : (iknpFamily hash (fun _ => m₀)).realGame (fun k _ => batchOTWorld k (BitString m₀))
      (fun _ => PMF.pure ()) {1} Z n = PMF.pure true)
    {α : Type} (samp : PMF α) (state : α → Bool → List Bool)
    (X : α → Bool → Fin m₀ → Bool → Bool) (hX0 : ∀ a b j, X a b j false = false)
    (hchoose : ProbComp.eval (Z.choose n () (by simp [PMF.support_pure])) = samp.bind fun a =>
      (PMF.uniformOfFintype Bool).map fun b =>
        ⟨Fin.cases (motive := fun i => (batchOTSpec m₀ Bool).Query () i) (X a b)
          (fun _ _ => false), state a b⟩)
    (pred : ((i : ({1} : Finset (Fin 2))) → PartyView ((batchOTSpec m₀ Bool).Query ())
      (IKNPCoins n m₀) (iknpSchedule n m₀ Bool) i) → α → Bool)
    (hguess : ∀ a b views out,
      ProbComp.eval (Z.guess n () (state a b) (views, out)) =
        PMF.pure (pred views a == b)) :
    Game.advantage
      ((iknpFamily hash (fun _ => m₀)).realGame (fun k _ => batchOTWorld k (BitString m₀))
        (fun _ => PMF.pure ()) {1} Z n)
      ((iknpFamily hash (fun _ => m₀)).idealGame (fun _ _ => batchOTFunctionality m₀ Bool)
        (fun _ => PMF.pure ()) {1} S Z n) = 1 / 2 := by
  let inp (a : α) (b : Bool) : (i : Fin 2) → (batchOTSpec m₀ Bool).Query () i :=
    Fin.cases (motive := fun i => (batchOTSpec m₀ Bool).Query () i) (X a b) (fun _ _ => false)
  let q0 : (i : Fin 2) → (batchOTSpec m₀ Bool).Query () i :=
    Fin.cases (motive := fun i => (batchOTSpec m₀ Bool).Query () i)
      (fun _ _ => false) (fun _ _ => false)
  let a0 := batchOTAnswer q0
  have hideal :
      (iknpFamily hash (fun _ => m₀)).idealGame (fun _ _ => batchOTFunctionality m₀ Bool)
          (fun _ => PMF.pure ()) {1} S Z n = PMF.uniformOfFintype Bool := by
    simp only [ProtocolFamily.idealGame, eval_idealJoint, batchOTFunctionality,
      Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_bind, PMF.support_pure,
      Set.mem_singleton_iff, ↓reduceDIte, hchoose]
    have hsim : ∀ a b,
        S n () (({1} : Finset (Fin 2)).restrict (inp a b))
          (({1} : Finset (Fin 2)).restrict (batchOTAnswer (inp a b))) =
          S n () (({1} : Finset (Fin 2)).restrict q0) (({1} : Finset (Fin 2)).restrict a0) := by
      intro a b
      have hq : ({1} : Finset (Fin 2)).restrict (inp a b) =
          ({1} : Finset (Fin 2)).restrict q0 := by
        funext ⟨iv, hiv⟩; obtain rfl := Finset.mem_singleton.mp hiv; rfl
      have ha : batchOTAnswer (inp a b) = a0 := by
        funext i
        fin_cases i
        · rfl
        · funext j
          change X a b j false = false
          exact hX0 a b j
      rw [hq, ha]
    have hcongr : ∀ a,
        ((PMF.uniformOfFintype Bool).bind fun b =>
          (ProbComp.eval (S n () (({1} : Finset (Fin 2)).restrict (inp a b))
            (({1} : Finset (Fin 2)).restrict (batchOTAnswer (inp a b))))).bind fun views =>
            ProbComp.eval (Z.guess n () (state a b) (views, batchOTAnswer (inp a b)))) =
          PMF.uniformOfFintype Bool := fun a => by
      simp_rw [hsim a, hguess a]
      rw [PMF.bind_comm]
      refine (PMF.bind_congr_on_support _ _ _ fun views _ => ?_).trans (PMF.bind_const _ _)
      simpa [PMF.pure_map] using Game.uniform_bool_bind_map_beq_const (PMF.pure (pred views a))
    dsimp only [Functor.map, PMF.map]
    simp only [PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
    refine (PMF.bind_congr_on_support samp _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
    exact hcongr a
  rw [hreal, hideal, Game.advantage_pure_true_uniformBool]
  norm_num

/-- Environment against `iknpFamily hash (fun _ => 1)` at `κ = 0` and `m = fun _ => 1`: samples
uniform `b : Bool` as the sender's unchosen bit `X 0 true` (`X 0 false = false`, `r = 0`), stores
`[b]`, and tests `y_{0,1} ^^ hash [] = b`. -/
noncomputable def iknpZeroKappaEnv (hash : List Bool → Bool) :
    Environment (iknpFamily hash (fun _ => 1)) (fun _ => PMF.pure ()) {1} where
  choose _ _ _ := do
    let b ← ProbComp.uniform Bool
    return ⟨Fin.cases (fun _ bit => if bit then b else false) (fun _ _ => false), [b]⟩
  guess k _ state r := pure (if k = 0 then
    let (_, msg, _) := (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received
    decide ((msg rfl 0 true ^^ hash []) = state.headD false)
    else false)

/-- `iknpZeroKappaEnv hash` is uniform strict PPT for `iknpEncoding hash (fun _ => 1)`. -/
theorem isPPT_iknpZeroKappaEnv (hash : List Bool → Bool) :
    (iknpZeroKappaEnv hash).IsPPT (iknpEncoding hash (fun _ => 1)) := by
  let E := iknpEncoding hash (fun _ => 1)
  refine ⟨?_, ?_⟩
  · have hprog : IsPPTOn (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits)
        (fun _ => do
          let b ← ProbComp.uniform Bool
          pure (fun i : Fin 2 =>
              (Fin.cases (motive := fun i => E.input.Rep i)
                ([false], [b]) (fun _ => [false]) i : E.input.Rep i),
            [b])) := by
      realize_ppt
    refine (isPPTOn_encSupportedDesc_of_total hprog).congr fun ⟨⟨k, _⟩, _⟩ => ?_
    simp only [iknpZeroKappaEnv, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
    refine congrArg _ (funext fun b => congrArg PMF.pure (Prod.ext ?_ rfl))
    funext i
    fin_cases i <;> rfl
  · have hcomb : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × IKNPReceiverViewWords =>
          if p.1.1 = 0 then decide ((p.2.masked₁.headD false ^^ hash []) = p.1.2.headD false)
          else false)
        (encProd (encProd encUnary encBits) encIKNPReceiverViewWords) encBool := by
      have _ : ComputableInPolyTime (fun _ : Unit => hash []) encUnit encBool :=
        ComputableInPolyTime.const (hash [])
      have _ : ComputableInPolyTime
          (fun p : (Bool × Bool) × Bool => decide ((p.1.1 ^^ p.1.2) = p.2))
          (encProd (encProd encBool encBool) encBool) encBool :=
        ComputableInPolyTime.of_finite _
      realize_ppt
    refine isPPT_iknpGuess_of_viewWords
      (fun k state vw =>
        if k = 0 then decide ((vw.masked₁.headD false ^^ hash []) = state.headD false)
        else false)
      hcomb fun ⟨k, ⟨⟩, state, views, outs⟩ => ?_
    cases k with
    | zero => rfl
    | succ k' => simp [iknpZeroKappaEnv]

private theorem realGame_iknpZeroKappa_eq (hash : List Bool → Bool) :
    (iknpFamily hash (fun _ => 1)).realGame (fun n _ => batchOTWorld n (BitString 1))
        (fun _ => PMF.pure ()) {1} (iknpZeroKappaEnv hash) 0 = PMF.pure true := by
  rw [realGame_iknp_receiver_eq]
  simp only [CorrelationRobust.realGame, iknpReceiverToCR, iknpZeroKappaEnv, iknpReduction,
    CorrelationRobust.atLevel, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_bind, ↓reduceIte, singletonView, iknpReceiverView, Bool.add_eq_xor]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun t _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun b _ =>
        congrArg PMF.pure ?_
  have hr : Fin.cases (motive := fun i => (batchOTSpec 1 Bool).Query () i)
      (fun _ bit => if bit then b else false) (fun _ _ => false) 1 0 = false := rfl
  have hx : Fin.cases (motive := fun i => (batchOTSpec 1 Bool).Query () i)
      (fun _ bit => if bit then b else false) (fun _ _ => false) 0 0 true = b := rfl
  have h0 : List.ofFn (t 0 + s) = [] := List.ofFn_zero
  simp only [hr, hx, Bool.true_eq_false, ↓reduceIte, h0]
  cases b <;> cases hash [] <;> rfl

/-- At `κ = 0` and `m = fun _ => 1`, for **any** `hash` and **any** simulator `S`,
`iknpZeroKappaEnv hash` achieves exact advantage `1 / 2` between `realGame` and `idealGame`. -/
theorem advantage_iknpZeroKappa_eq_half (hash : List Bool → Bool)
    (S : SimulatorFamily (iknpFamily hash (fun _ => 1)) {1}) :
    Game.advantage
      ((iknpFamily hash (fun _ => 1)).realGame (fun n _ => batchOTWorld n (BitString 1))
        (fun _ => PMF.pure ()) {1} (iknpZeroKappaEnv hash) 0)
      ((iknpFamily hash (fun _ => 1)).idealGame (fun _ _ => batchOTFunctionality 1 Bool)
        (fun _ => PMF.pure ()) {1} S (iknpZeroKappaEnv hash) 0) = 1 / 2 := by
  refine advantage_iknp_bind_uniform_eq_half S (iknpZeroKappaEnv hash) 0
    (realGame_iknpZeroKappa_eq hash) (PMF.pure ()) (fun _ b => [b])
    (fun _ b _ bit => if bit then b else false) (fun _ _ _ => rfl) ?_
    (fun views _ => (views ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl 0 true ^^ hash []) ?_
  · rw [iknpZeroKappaEnv]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [Functor.map, PMF.map]
    refine congrArg (PMF.bind _) (funext fun b => congrArg PMF.pure ?_)
    congr 1
  · intro _ b views out
    have hb : ∀ x y : Bool, decide (x = y) = (x == y) := by decide
    simp only [iknpZeroKappaEnv, ProbComp.eval_pure, ↓reduceIte, List.headD_cons, hb]

/-- **Concrete `κ = 0` impossibility for `iknpFamily` at `m = fun _ => 1`:** there exists a
fixed polynomial `ControlProfile` `B` such that for any resource bound `ε` with `ε 0 B < 1 / 2`, no
`SemiHonestWithin` security holds at `κ = 0` (regardless of the simulator family). -/
theorem not_iknpFamily_zeroKappa_semiHonestWithin (hash : List Bool → Bool) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ ε : ℕ → ControlTime.ControlProfile → ℝ≥0, ε 0 B < 1 / 2 →
        ¬ (iknpFamily hash (fun _ => 1)).SemiHonestWithin
          (fun _ _ => batchOTWorld _ (BitString 1)) (fun _ _ => batchOTFunctionality 1 Bool)
          (fun _ => PMF.pure ()) {1} (iknpEncoding hash (fun _ => 1))
          (WithinIKNPControl hash (fun _ => 1) {1}) ε := by
  obtain ⟨B, hBpoly, hBZ⟩ := exists_withinIKNPControl_of_isPPT (isPPT_iknpZeroKappaEnv hash)
  refine ⟨B, hBpoly, fun ε hε ⟨S, _, hind⟩ => ?_⟩
  have hle := hind 0 B (iknpZeroKappaEnv hash) (hBZ 0)
  rw [advantage_iknpZeroKappa_eq_half] at hle
  exact not_le_of_gt hε hle

/-- `2`-query distinguisher breaking `iknpFamily (fun xs => xs.headD false) (fun _ => 2)` at
every `n : ℕ` (including `n = 0`): chooses two uniform unchosen sender bits `(b₀, b₁)`, sets
`r = 0`, and checks whether `(y_{0,1} ^^ y_{1,1} ^^ t₀[0] ^^ t₁[0]) = (b₀ ^^ b₁)` (canceling
`s[0]` when `1 ≤ n`). -/
noncomputable def iknpPairParityEnv :
    Environment (iknpFamily (fun xs => xs.headD false) (fun _ => 2))
      (fun _ => PMF.pure ()) {1} where
  choose _ _ _ := do
    let b0 ← ProbComp.uniform Bool
    let b1 ← ProbComp.uniform Bool
    return ⟨Fin.cases (fun j bit => if bit then (if j = 0 then b0 else b1) else false)
      (fun _ _ => false), [b0, b1]⟩
  guess n _ state r :=
    let v := r.1 ⟨1, Finset.mem_singleton_self 1⟩
    let (_, msg, _) := v.received
    let t0 := if h : 0 < n then (v.coins 0) ⟨0, h⟩ else false
    let t1 := if h : 0 < n then (v.coins 1) ⟨0, h⟩ else false
    pure (decide ((msg rfl 0 true ^^ msg rfl 1 true ^^ t0 ^^ t1) =
      (state.getD 0 false ^^ state.getD 1 false)))

/-- `iknpPairParityEnv` is uniform strict PPT for
`iknpEncoding (fun xs => xs.headD false) (fun _ => 2)`. -/
theorem isPPT_iknpPairParityEnv :
    iknpPairParityEnv.IsPPT (iknpEncoding (fun xs => xs.headD false) (fun _ => 2)) := by
  let E := iknpEncoding (fun xs => xs.headD false) (fun _ => 2)
  refine ⟨?_, ?_⟩
  · have hprog : IsPPTOn (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits)
        (fun _ => do
          let b0 ← ProbComp.uniform Bool
          let b1 ← ProbComp.uniform Bool
          pure (fun i : Fin 2 =>
              (Fin.cases (motive := fun i => E.input.Rep i)
                ([false, false], [b0, b1]) (fun _ => [false, false]) i : E.input.Rep i),
            [b0, b1])) := by
      realize_ppt
    refine (isPPTOn_encSupportedDesc_of_total hprog).congr fun ⟨⟨k, _⟩, _⟩ => ?_
    simp only [iknpPairParityEnv, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
    refine congrArg _ (funext fun b0 => congrArg _ (funext fun b1 => congrArg PMF.pure
      (Prod.ext ?_ rfl)))
    funext i
    fin_cases i <;> rfl
  · have hcomb : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × IKNPReceiverViewWords =>
          decide ((p.2.masked₁.getD 0 false ^^ p.2.masked₁.getD 1 false ^^
            (p.2.rows.getD 0 []).headD false ^^ (p.2.rows.getD 1 []).headD false) =
            (p.1.2.getD 0 false ^^ p.1.2.getD 1 false)))
        (encProd (encProd encUnary encBits) encIKNPReceiverViewWords) encBool := by
      have _ : ComputableInPolyTime (fun p : (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) =>
          decide ((p.1.1.1 ^^ p.1.1.2 ^^ p.1.2.1 ^^ p.1.2.2) = (p.2.1 ^^ p.2.2)))
          (encProd (encProd (encProd encBool encBool) (encProd encBool encBool))
            (encProd encBool encBool)) encBool :=
        ComputableInPolyTime.of_finite _
      realize_ppt
    refine isPPT_iknpGuess_of_viewWords
      (fun _ state vw =>
        decide ((vw.masked₁.getD 0 false ^^ vw.masked₁.getD 1 false ^^
          (vw.rows.getD 0 []).headD false ^^ (vw.rows.getD 1 []).headD false) =
          (state.getD 0 false ^^ state.getD 1 false)))
      hcomb fun ⟨k, ⟨⟩, state, views, outs⟩ => ?_
    simp only [iknpPairParityEnv, ProbComp.eval_pure]
    congr 1
    let recv : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
    have hv1 : E.view.rep k () 1 (views recv) = iknpReceiverViewWords (views recv) := rfl
    rw [hv1]
    dsimp only [iknpReceiverViewWords]
    have ht (j : Fin 2) :
        ((List.ofFn fun i : Fin 2 => List.ofFn ((views recv).coins i)).getD j.val []).headD false =
          if h : 0 < k then ((views recv).coins j) ⟨0, h⟩ else false := by
      rw [List.getD_ofFn]
      cases k with
      | zero => rfl
      | succ k' => simp [List.ofFn_succ]
    have hm (j : Fin 2) :
        (List.ofFn fun i : Fin 2 => (views recv).received.2.1 rfl i true).getD j.val false =
          (views recv).received.2.1 rfl j true := List.getD_ofFn _ j false
    have ht0 := ht 0
    have ht1 := ht 1
    have hm0 := hm 0
    have hm1 := hm 1
    simp only [Fin.val_zero, Fin.val_one] at ht0 ht1 hm0 hm1
    simp only [ht0, ht1, hm0, hm1]
    rfl

private theorem realGame_iknpPairParity_eq (n : ℕ) :
    (iknpFamily (fun xs => xs.headD false) (fun _ => 2)).realGame
        (fun _ _ => batchOTWorld _ (BitString 2))
        (fun _ => PMF.pure ()) {1} iknpPairParityEnv n = PMF.pure true := by
  rw [realGame_iknp_receiver_eq]
  simp only [CorrelationRobust.realGame, iknpReceiverToCR, iknpPairParityEnv, iknpReduction,
    CorrelationRobust.atLevel, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_bind, singletonView, iknpReceiverView, Bool.add_eq_xor]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun t _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun b0 _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun b1 _ =>
          congrArg PMF.pure ?_
  have hr : ∀ j, Fin.cases (motive := fun i => (batchOTSpec 2 Bool).Query () i)
      (fun j bit => if bit then (if j = 0 then b0 else b1) else false)
      (fun _ _ => false) 1 j = false := fun _ => rfl
  have hx0 : Fin.cases (motive := fun i => (batchOTSpec 2 Bool).Query () i)
      (fun j bit => if bit then (if j = 0 then b0 else b1) else false)
      (fun _ _ => false) 0 0 true = b0 := rfl
  have hx1 : Fin.cases (motive := fun i => (batchOTSpec 2 Bool).Query () i)
      (fun j bit => if bit then (if j = 0 then b0 else b1) else false)
      (fun _ _ => false) 0 1 true = b1 := rfl
  simp only [hr, hx0, hx1, Bool.true_eq_false, ↓reduceIte]
  cases n with
  | zero =>
    have h0 : List.ofFn (t 0 + s) = [] := List.ofFn_zero
    have h1 : List.ofFn (t 1 + s) = [] := List.ofFn_zero
    simp only [h0, h1, List.headD_nil, Nat.not_lt_zero, ↓reduceDIte]
    cases b0 <;> cases b1 <;> rfl
  | succ n' =>
    have h0 : (List.ofFn (t 0 + s)).headD false = (t 0 0 ^^ s 0) := by rw [List.ofFn_succ]; rfl
    have h1 : (List.ofFn (t 1 + s)).headD false = (t 1 0 ^^ s 0) := by rw [List.ofFn_succ]; rfl
    have ht0 : t 0 ⟨0, Nat.zero_lt_succ n'⟩ = t 0 0 := rfl
    have ht1 : t 1 ⟨0, Nat.zero_lt_succ n'⟩ = t 1 0 := rfl
    simp only [h0, h1, ht0, ht1, Nat.zero_lt_succ, ↓reduceDIte]
    cases b0 <;> cases b1 <;> cases t 0 0 <;> cases t 1 0 <;> cases s 0 <;> rfl

/-- At every security parameter `n : ℕ` (including `n = 0` and all `1 ≤ n`), `iknpPairParityEnv`
achieves exact advantage `1 / 2` against **any** simulator `S` on
`iknpFamily (fun xs => xs.headD false) (fun _ => 2)` — contrasting with `0`-error security of
`fun xs => xs.headD false` at `m _ = 1` for `1 ≤ n`. -/
theorem advantage_iknpPairParity_eq_half (n : ℕ)
    (S : SimulatorFamily (iknpFamily (fun xs => xs.headD false) (fun _ => 2)) {1}) :
    Game.advantage
      ((iknpFamily (fun xs => xs.headD false) (fun _ => 2)).realGame
        (fun k _ => batchOTWorld k (BitString 2))
        (fun _ => PMF.pure ()) {1} iknpPairParityEnv n)
      ((iknpFamily (fun xs => xs.headD false) (fun _ => 2)).idealGame
        (fun _ _ => batchOTFunctionality 2 Bool)
        (fun _ => PMF.pure ()) {1} S iknpPairParityEnv n) = 1 / 2 := by
  refine advantage_iknp_bind_uniform_eq_half S iknpPairParityEnv n (realGame_iknpPairParity_eq n)
    (PMF.uniformOfFintype Bool) (fun b0 b1 => [b0, b1])
    (fun b0 b1 j bit => if bit then (if j = 0 then b0 else b1) else false)
    (fun _ _ _ => rfl) ?_
    (fun views b0 =>
      let v := views ⟨1, Finset.mem_singleton_self 1⟩
      (v.received.2.1 rfl 0 true ^^ v.received.2.1 rfl 1 true ^^
        (if h : 0 < n then (v.coins 0) ⟨0, h⟩ else false) ^^
        (if h : 0 < n then (v.coins 1) ⟨0, h⟩ else false)) ^^ b0) ?_
  · rw [iknpPairParityEnv]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    dsimp only [Functor.map, PMF.map]
    refine congrArg (PMF.bind _) (funext fun b0 =>
      congrArg (PMF.bind _) (funext fun b1 => congrArg PMF.pure ?_))
    congr 1
  · intro b0 b1 views out
    have hxor : ∀ x y z : Bool, decide (x = (y ^^ z)) = ((x ^^ y) == z) := by decide
    simp only [iknpPairParityEnv, ProbComp.eval_pure, List.getD_cons_zero, List.getD_cons_succ,
      hxor]

/-- **Sharp `1`-query vs `2`-query separation for `fun xs => xs.headD false`:** there exists a
fixed polynomial `ControlProfile` `B` such that for every `n : ℕ` (including `n = 0` and all
`1 ≤ n`) and any `ε n B < 1 / 2`, `iknpFamily (fun xs => xs.headD false) (fun _ => 2)` fails
`SemiHonestWithin` against arbitrary simulators (even though `m = fun _ => 1` achieves `0` error
for all `1 ≤ n`). -/
theorem not_iknpFamily_headHash_twoQuery_semiHonestWithin :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (n : ℕ) (ε : ℕ → ControlTime.ControlProfile → ℝ≥0), ε n B < 1 / 2 →
        ¬ (iknpFamily (fun xs => xs.headD false) (fun _ => 2)).SemiHonestWithin
          (fun k _ => batchOTWorld k (BitString 2)) (fun _ _ => batchOTFunctionality 2 Bool)
          (fun _ => PMF.pure ()) {1} (iknpEncoding (fun xs => xs.headD false) (fun _ => 2))
          (WithinIKNPControl (fun xs => xs.headD false) (fun _ => 2) {1}) ε := by
  obtain ⟨B, hBpoly, hBZ⟩ := exists_withinIKNPControl_of_isPPT isPPT_iknpPairParityEnv
  refine ⟨B, hBpoly, fun n ε hε ⟨S, _, hind⟩ => ?_⟩
  have hle := hind n B iknpPairParityEnv (hBZ n)
  rw [advantage_iknpPairParity_eq_half] at hle
  exact not_le_of_gt hε hle

/-- Degenerate deterministic base-OT oracle world that always delivers the receiver's `0`-column
(forcing the base-OT receiver slot choice to `false` via `batchOTAnswer`). -/
@[expose] def iknpZeroSeedWorld (κ m : ℕ) : MultiOracleWorld (batchOTSpec κ (BitString m)) :=
  fun () q => pure (batchOTAnswer (Fin.cases (q 0) (fun _ _ => false)))

/-- Receiver-side distinguisher exploiting `iknpZeroSeedWorld` when the receiver sets `r 0 = true`:
XORs `y_{0,0}` with `H 0 (T 0)` to recover the sender's unchosen bit `X 0 false`. -/
def iknpZeroSeedDist {κ m : ℕ} (H : Fin (m + 1) → BitString κ → Bool) :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((batchOTSpec (m + 1) Bool).Query ()) (IKNPCoins κ (m + 1))
        (iknpSchedule κ (m + 1) Bool) i) ×
      ((i : Fin 2) → (batchOTSpec (m + 1) Bool).Answer () i) → ProbComp Bool :=
  fun p =>
    let v := p.1 ⟨1, Finset.mem_singleton_self 1⟩
    let (_, msg, _) := v.received
    pure ((msg rfl 0 false) ^^ H 0 (v.coins 0))

private theorem eval_iknpZeroSeed_realJoint {κ m : ℕ} (H : Fin (m + 1) → BitString κ → Bool)
    (r : Fin (m + 1) → Bool) (b : Bool) :
    ((iknpProtocol H).realJoint (iknpZeroSeedWorld κ (m + 1)) {1}
        (Fin.cases (fun j bit => if j = 0 ∧ bit = false then b else false) (fun _ => r))).bind
      (fun res => ProbComp.eval (iknpZeroSeedDist H res)) = PMF.pure b := by
  let x := Fin.cases (motive := fun i => (batchOTSpec (m + 1) Bool).Query () i)
    (fun j bit => if j = 0 ∧ bit = false then b else false) (fun _ => r)
  let ans : (coins : (i : Fin 2) → IKNPCoins κ (m + 1) i) →
      (sl : Fin 2) → (batchOTSpec κ (BitString (m + 1))).Answer () sl := fun coins sl =>
    batchOTAnswer (Fin.cases (fun i => iknpQuery 0 (x 1, coins 1) i) (fun _ _ => false)) sl
  have hstep : ∀ coins : (i : Fin 2) → IKNPCoins κ (m + 1) i,
      (iknpProtocol H).steps.evalWith (iknpZeroSeedWorld κ (m + 1))
        (fun i => (x i, coins i)) =
        PMF.pure (fun i =>
          (Round.deliverOracle (spec := batchOTSpec κ (BitString (m + 1))) iknpRoleReversal
            (ans coins) i,
          Round.deliverMessage (iknpSend H ((x 0, coins 0),
            Round.deliverOracle (spec := batchOTSpec κ (BitString (m + 1))) iknpRoleReversal
              (ans coins) 0)) i, ())) := by
    intro coins
    refine (Steps.evalWith_oracle _ _ _ _).trans ?_
    simp only [iknpZeroSeedWorld, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_message,
      Steps.evalWith_done, PMF.pure_map]
    rfl
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.bind_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun coins _ => ?_
  change (PMF.map _ (PMF.map _ ((iknpProtocol H).steps.evalWith (iknpZeroSeedWorld κ (m + 1))
      (fun i => (x i, coins i))))).bind _ = _
  rw [hstep, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  simp only [iknpZeroSeedDist, ProbComp.eval_pure, Prod.map, Finset.restrict]
  have hrow : iknpRows (fun i => iknpQuery 0 (x 1, coins 1) i false) 0 = coins 1 0 := by
    funext l
    change iknpColumns (x 1) (coins 1) l false 0 = coins 1 0 l
    dsimp only [iknpColumns]
    cases coins 1 0 l <;> rfl
  change PMF.pure
      (((x 0 0 false ^^ H 0 (iknpRows (fun i => iknpQuery 0 (x 1, coins 1) i false) 0)) ^^
        H 0 (coins 1 0))) =
    PMF.pure b
  rw [hrow]
  exact congrArg PMF.pure (by cases b <;> cases H 0 (coins 1 0) <;> rfl)

/-- When the base-OT world leaks the `0`-column (`iknpZeroSeedWorld`) and the receiver sets
`r 0 = true`, `iknpZeroSeedDist H` achieves `semiHonestAdvantage ≥ 1 / 2` on one of the two
unchosen bits `X 0 false ∈ {false, true}` against **any** simulator `S` and **any** `H`. -/
theorem semiHonestAdvantage_iknpZeroSeed_ge_half {κ m : ℕ}
    (H : Fin (m + 1) → BitString κ → Bool)
    (S : CoalitionSimulator (iknpSchedule κ (m + 1) Bool) ((batchOTSpec (m + 1) Bool).Query ())
      (IKNPCoins κ (m + 1)) ((batchOTSpec (m + 1) Bool).Answer ()) {1})
    (r : Fin (m + 1) → Bool) (hr0 : r 0 = true) :
    let x : Bool → (i : Fin 2) → (batchOTSpec (m + 1) Bool).Query () i := fun b =>
      Fin.cases (fun j bit => if j = 0 ∧ bit = false then b else false) (fun _ => r)
    ∃ b : Bool,
      1 / 2 ≤ semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
        (batchOTFunctionality (m + 1) Bool) {1} S (x b) (iknpZeroSeedDist H) := by
  intro x
  have hideal : idealJoint (batchOTFunctionality (m + 1) Bool) {1} S (x false) =
      idealJoint (batchOTFunctionality (m + 1) Bool) {1} S (x true) := by
    have hrestrict : ({1} : Finset (Fin 2)).restrict (x false) =
        ({1} : Finset (Fin 2)).restrict (x true) := by
      funext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl
    have hout : batchOTAnswer (x false) = batchOTAnswer (x true) := by
      funext i; fin_cases i
      · rfl
      · funext j
        change (if j = 0 ∧ r j = false then false else false) =
          if j = 0 ∧ r j = false then true else false
        by_cases hj : j = 0 <;> simp [hj, hr0]
    simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, pure_bind,
      hrestrict, hout]
  have hsum : (1 : ℝ≥0) ≤
      semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
        (batchOTFunctionality (m + 1) Bool) {1} S (x false) (iknpZeroSeedDist H) +
      semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
        (batchOTFunctionality (m + 1) Bool) {1} S (x true) (iknpZeroSeedDist H) := by
    rw [← Game.advantage_pure_of_ne Bool.false_ne_true,
      ← eval_iknpZeroSeed_realJoint H r false, ← eval_iknpZeroSeed_realJoint H r true]
    game_trans [ProbComp.eval
      (idealJoint (batchOTFunctionality (m + 1) Bool) {1} S (x false) >>= iknpZeroSeedDist H)]
    · rw [Game.advantage_comm]
    · exact le_rfl
    · simp only [semiHonestAdvantage, hideal]; exact le_rfl
  by_contra hnone
  push Not at hnone
  have hlt :
      semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
        (batchOTFunctionality (m + 1) Bool) {1} S (x false) (iknpZeroSeedDist H) +
      semiHonestAdvantage (iknpProtocol H) (iknpZeroSeedWorld κ (m + 1))
        (batchOTFunctionality (m + 1) Bool) {1} S (x true) (iknpZeroSeedDist H) <
        (1 / 2 : ℝ≥0) + 1 / 2 := add_lt_add (hnone false) (hnone true)
  exact not_le_of_gt (lt_of_lt_of_eq hlt (by norm_num)) hsum

end Separations

end Cslib.Crypto.Protocols.MPC
