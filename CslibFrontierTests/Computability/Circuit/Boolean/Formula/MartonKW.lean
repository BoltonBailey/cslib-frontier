/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.MartonTransportationKW
import CslibFrontier.Probability.PMF.Filter

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.MartonTransportationKW`

Concrete verification of:
1. 1-round non-solvability of `KW_{parity 2}` (`¬p.Solves DiffersAt ...` when `p.depth ≤ 1`);
2. Strict `< 1 / 2` expected Marton $T_1$ transportation for the 2-bit lifted protocol
   `pTwoBitBlock0On3` across `m = 3` independent `parity 2` blocks;
3. Exact outer/inner KL conservation (`expected_innerEventKL_step_eq`) versus strict slack and
   tightness in `expected_innerEventKL_step_le` on `Bool × (Fin 1 → Bool)` under outer-revealing
   (`msg z = z.1`) and inner-revealing (`msg z = z.2 0`) 1-bit messages.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.MartonKW

open Cslib Cslib.Circuits.Boolean Cslib.Communication Cslib.Probability Cslib.Probability.PMF
  Finset

/-- No 1-round (`depth ≤ 1`) protocol can solve `KW_{parity 2}`: by pigeonhole on the 4 valid input
pairs, `leafCount ≤ 2` forces two incompatible pairs to share a leaf. -/
example (p : KWProtocol (Fin 2)) (hp : p.depth ≤ 1) :
    ¬p.Solves DiffersAt {x | parity 2 x = true} {y | parity 2 y = false} := by
  intro hsolves
  let x₀ : BitString 2 := ![true, false]
  let x₁ : BitString 2 := ![false, true]
  let y₀ : BitString 2 := ![false, false]
  let y₁ : BitString 2 := ![true, true]
  have hx₀ : parity 2 x₀ = true := by decide
  have hx₁ : parity 2 x₁ = true := by decide
  have hy₀ : parity 2 y₀ = false := by decide
  have hy₁ : parity 2 y₁ = false := by decide
  have hleaves : p.leafCount ≤ 2 := by
    have h := p.leafCount_le_two_pow_depth
    have hpow : 2 ^ p.depth ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hp
    omega
  have hneq_row : p.leaf x₀ y₀ ≠ p.leaf x₀ y₁ := by
    intro heq
    have hc0 := hsolves x₀ hx₀ y₀ hy₀
    have hc1 := hsolves x₀ hx₀ y₁ hy₁
    rw [Protocol.run_eq_leafOutput_leaf] at hc0 hc1
    rw [heq] at hc0
    generalize p.leafOutput (p.leaf x₀ y₁) = c at hc0 hc1
    fin_cases c
    · exact hc1 (by decide)
    · exact hc0 (by decide)
  have hneq_col : p.leaf x₀ y₀ ≠ p.leaf x₁ y₀ := by
    intro heq
    have hc0 := hsolves x₀ hx₀ y₀ hy₀
    have hc1 := hsolves x₁ hx₁ y₀ hy₀
    rw [Protocol.run_eq_leafOutput_leaf] at hc0 hc1
    rw [heq] at hc0
    generalize p.leafOutput (p.leaf x₁ y₀) = c at hc0 hc1
    fin_cases c
    · exact hc1 (by decide)
    · exact hc0 (by decide)
  have hneq_diag : p.leaf x₀ y₁ ≠ p.leaf x₁ y₀ := by
    intro heq
    have hm1 := (Protocol.leaf_eq_iff.mp rfl : x₀ ∈ p.leafAlice (p.leaf x₀ y₁) ∧ _)
    have hm2 := (Protocol.leaf_eq_iff.mp heq.symm : x₁ ∈ p.leafAlice (p.leaf x₀ y₁) ∧
      y₀ ∈ p.leafBob (p.leaf x₀ y₁))
    have hrect : p.leaf x₀ y₀ = p.leaf x₀ y₁ := Protocol.leaf_eq_iff.mpr ⟨hm1.1, hm2.2⟩
    exact hneq_row hrect
  have hcard3 : 3 ≤ Fintype.card (Fin p.leafCount) := by
    have hsub : ({p.leaf x₀ y₀, p.leaf x₀ y₁, p.leaf x₁ y₀} :
        Finset (Fin p.leafCount)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hneq_diag]
      · simp [hneq_row, hneq_col]
    rw [← hsub]
    exact Finset.card_le_univ _
  rw [Fintype.card_fin] at hcard3
  omega

/-- Concrete 2-bit protocol lifting `pXor2` to block `0` of `m = 3` independent `parity 2` blocks,
verifying strict `< 1 / 2` expected Marton $T_1$ transportation across its 4 leaves. -/
example :
    let pTwoBitBlock0On3 : Protocol (Fin 3 → BitString 2) (Fin 3 → BitString 2) (Fin 2) :=
      pXor2.comap (fun x => x 0) (fun y => y 0)
    let ν : Unit → Fin 3 → PMF (BitString 2 × BitString 2) := fun _ _ => parity2KWPMF
    let proj : Unit × (Fin 3 → BitString 2 × BitString 2) →
        (Fin 3 → BitString 2) × (Fin 3 → BitString 2) :=
      fun uz => (fun i => (uz.2 i).1, fun i => (uz.2 i).2)
    ∑ ℓ : Fin pTwoBitBlock0On3.leafCount,
        ((liftedBlockPMF (PMF.pure ()) ν).toOuterMeasure
          (protocolLeafEvent pTwoBitBlock0On3 proj Set.univ ℓ)).toReal *
          martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ()) ν
            (protocolLeafEvent pTwoBitBlock0On3 proj Set.univ ℓ) < 1 / 2 := by
  intro pTwoBitBlock0On3 ν proj
  have hdepth : pTwoBitBlock0On3.depth ≤ 2 := by
    simp [pTwoBitBlock0On3, Protocol.depth_comap, depth_pXor2]
  exact expected_transport_twoBit_protocol_lt_half (by omega) pTwoBitBlock0On3 hdepth _

private noncomputable abbrev klFixtureOut : PMF Bool := PMF.uniformOfFintype Bool

private noncomputable abbrev klFixtureInner : Bool → Fin 1 → PMF Bool :=
  fun _ _ => PMF.uniformOfFintype Bool

private noncomputable abbrev klFixtureL : PMF (Bool × (Fin 1 → Bool)) :=
  liftedBlockPMF klFixtureOut klFixtureInner

private theorem klFixtureL_eq_uniform :
    klFixtureL = PMF.uniformOfFintype (Bool × (Fin 1 → Bool)) := by
  dsimp only [klFixtureL, liftedBlockPMF, klFixtureOut, klFixtureInner]
  simp_rw [pi_uniformOfFintype]
  exact uniformOfFintype_prod Bool (Fin 1 → Bool)

private theorem klFixture_outerEventKL_prod (s : Set Bool) (t : Set (Fin 1 → Bool))
    (hs : ∃ θ ∈ s, θ ∈ klFixtureOut.support) (ht : t.Nonempty) :
    outerEventKL klFixtureOut klFixtureInner (s ×ˢ t) =
      klSum (klFixtureOut.filter s hs) klFixtureOut := by
  have ⟨θ, hθs, _⟩ := hs
  obtain ⟨x, hxt⟩ := ht
  have ht_supp : ∃ y ∈ t, y ∈ (PMF.pi (klFixtureInner false)).support :=
    ⟨x, hxt, by rw [pi_uniformOfFintype]; exact mem_support_uniformOfFintype x⟩
  have hst : ∃ z ∈ s ×ˢ t, z ∈ klFixtureL.support :=
    ⟨(θ, x), ⟨hθs, hxt⟩, by rw [klFixtureL_eq_uniform]; exact mem_support_uniformOfFintype _⟩
  have hmap : (klFixtureL.filter (s ×ˢ t) hst).map Prod.fst = klFixtureOut.filter s hs := by
    dsimp only [klFixtureL, liftedBlockPMF]
    rw [filter_bind_pair_prod klFixtureOut (PMF.pi (klFixtureInner false)) s t hst hs ht_supp,
      map_fst_bind_pair]
  rw [outerEventKL, dite_eq_left hst, hmap]

private theorem klFixture_balanced_step (msg : Bool × (Fin 1 → Bool) → Bool) (c : ℝ)
    (hR : ∃ z ∈ (Set.univ : Set (Bool × (Fin 1 → Bool))), z ∈ klFixtureL.support)
    (hbal : (Finset.univ.filter fun z : Bool × (Fin 1 → Bool) => msg z = true).card = 2)
    (hout : ∀ b : Bool, outerEventKL klFixtureOut klFixtureInner {z | msg z = b} = c) :
    let q := stepTrueProb klFixtureL Set.univ hR msg
    ((1 - q) * outerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
        q * outerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) -
        outerEventKL klFixtureOut klFixtureInner Set.univ = c) ∧
    ((1 - q) * innerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
        q * innerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) =
      Real.log 2 - c) ∧
    innerEventKL klFixtureOut klFixtureInner Set.univ + binaryNatEntropy q = Real.log 2 := by
  intro q
  have hq : q = 1 / 2 := by
    have hfilt : klFixtureL.filter Set.univ hR = klFixtureL :=
      filter_eq_self_of_support_subset klFixtureL Set.univ hR (Set.subset_univ _)
    have hq_def : q = ((klFixtureL.filter Set.univ hR).toOuterMeasure {z | msg z = true}).toReal :=
      rfl
    rw [hq_def, hfilt, klFixtureL_eq_uniform, toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.mem_ofPred_eq, hbal]
    norm_num [Fintype.card_prod]
  have hout_univ : outerEventKL klFixtureOut klFixtureInner Set.univ = 0 := by
    linarith [eventKL_liftedBlockPMF_eq_outer_add_inner klFixtureOut klFixtureInner Set.univ,
      eventKL_univ klFixtureL, innerEventKL_univ klFixtureOut klFixtureInner]
  have hΔ : (1 - q) * outerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
      q * outerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) -
      outerEventKL klFixtureOut klFixtureInner Set.univ = c := by
    have hF : splitFalse Set.univ msg = {z | msg z = false} := by simp [splitFalse]
    have hT : splitTrue Set.univ msg = {z | msg z = true} := by simp [splitTrue]
    rw [hF, hT, hout false, hout true, hout_univ]
    ring
  have hent : binaryNatEntropy q = Real.log 2 := by rw [hq, binaryNatEntropy_half]
  have hinn : (1 - q) * innerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
      q * innerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) = Real.log 2 - c := by
    linarith [expected_innerEventKL_step_eq klFixtureOut klFixtureInner Set.univ hR msg,
      innerEventKL_univ klFixtureOut klFixtureInner, hΔ, hent]
  exact ⟨hΔ, hinn, by rw [innerEventKL_univ, zero_add, hent]⟩

/-- Outer-revealing message `msg z = z.1` on `Bool × (Fin 1 → Bool)`: outer KL increases by
`Real.log 2`, expected inner KL stays `0` (`expected_innerEventKL_step_eq`), and
`expected_innerEventKL_step_le` has strict `< Real.log 2` slack. -/
example :
    let msg : Bool × (Fin 1 → Bool) → Bool := Prod.fst
    ∀ hR : ∃ z ∈ (Set.univ : Set (Bool × (Fin 1 → Bool))), z ∈ klFixtureL.support,
      let q := stepTrueProb klFixtureL Set.univ hR msg
      (1 - q) * outerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
          q * outerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) -
          outerEventKL klFixtureOut klFixtureInner Set.univ = Real.log 2 ∧
      (1 - q) * innerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
          q * innerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) = 0 ∧
      (1 - q) * innerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
          q * innerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) <
        innerEventKL klFixtureOut klFixtureInner Set.univ + binaryNatEntropy q := by
  intro msg hR q
  have hout (b : Bool) : outerEventKL klFixtureOut klFixtureInner {z | msg z = b} = Real.log 2 := by
    have hset : ({z : Bool × (Fin 1 → Bool) | msg z = b} : Set _) = {b} ×ˢ Set.univ := by
      ext z; simp [msg]
    have hs : ∃ θ ∈ ({b} : Set Bool), θ ∈ klFixtureOut.support :=
      ⟨b, rfl, mem_support_uniformOfFintype b⟩
    rw [hset, klFixture_outerEventKL_prod {b} Set.univ hs Set.univ_nonempty, klSum_filter_eq,
      PMF.toOuterMeasure_apply_singleton]
    simp [klFixtureOut, PMF.uniformOfFintype_apply]
  obtain ⟨hΔ, hinn, hrhs⟩ :=
    klFixture_balanced_step msg (Real.log 2) hR (by decide) hout
  rw [sub_self] at hinn
  exact ⟨hΔ, hinn, by rw [hinn, hrhs]; exact Real.log_pos (by norm_num)⟩

/-- Inner-revealing message `msg z = z.2 0` on `Bool × (Fin 1 → Bool)`: outer KL stays `0` on
both branches (outer increment `0`), and expected inner KL attains the full `Real.log 2` upper
bound of `expected_innerEventKL_step_le` with equality. -/
example :
    let msg : Bool × (Fin 1 → Bool) → Bool := fun z => z.2 0
    ∀ hR : ∃ z ∈ (Set.univ : Set (Bool × (Fin 1 → Bool))), z ∈ klFixtureL.support,
      let q := stepTrueProb klFixtureL Set.univ hR msg
      (1 - q) * outerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
          q * outerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) -
          outerEventKL klFixtureOut klFixtureInner Set.univ = 0 ∧
      (1 - q) * innerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
          q * innerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) = Real.log 2 ∧
      (1 - q) * innerEventKL klFixtureOut klFixtureInner (splitFalse Set.univ msg) +
          q * innerEventKL klFixtureOut klFixtureInner (splitTrue Set.univ msg) =
        innerEventKL klFixtureOut klFixtureInner Set.univ + binaryNatEntropy q := by
  intro msg hR q
  have hout (b : Bool) : outerEventKL klFixtureOut klFixtureInner {z | msg z = b} = 0 := by
    have hset : ({z : Bool × (Fin 1 → Bool) | msg z = b} : Set _) = Set.univ ×ˢ {x | x 0 = b} := by
      ext z; simp [msg]
    have hs : ∃ θ ∈ (Set.univ : Set Bool), θ ∈ klFixtureOut.support :=
      ⟨false, trivial, mem_support_uniformOfFintype false⟩
    rw [hset, klFixture_outerEventKL_prod Set.univ {x | x 0 = b} hs ⟨fun _ => b, rfl⟩,
      filter_eq_self_of_support_subset klFixtureOut Set.univ hs (Set.subset_univ _), klSum_self]
  obtain ⟨hΔ, hinn, hrhs⟩ :=
    klFixture_balanced_step msg 0 hR (by decide) hout
  rw [sub_zero] at hinn
  exact ⟨hΔ, hinn, hinn.trans hrhs.symm⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.MartonKW
