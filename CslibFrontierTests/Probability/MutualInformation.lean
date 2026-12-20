/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Probability.AdditiveChannel
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.MutualInformation.KLBridge
import CslibFrontier.Probability.SDPI.VectorChannel
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.MutualInformation

open Cslib.Probability.MutualInformation

/-- Disjoint-support PMFs have infinite (`⊤`) KL divergence in bits. -/
example : klDivBits (PMF.pure true) (PMF.pure false) = ⊤ :=
  klDivBits_eq_top_of_not_support_subset (by simp)

/-- Identical PMFs have zero KL divergence in bits. -/
example (p : PMF Bool) : klDivBits p p = 0 :=
  klDivBits_self p

/-- `condMutualInfo_eq_sum_mutualInfo` is defined once in `DirectSum` without ambiguity. -/
example {Ω α β γ : Type*} [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    Cslib.Probability.PMF.condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        Cslib.Probability.PMF.mutualInfo
          ((Cslib.Probability.PMF.conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map
            fun ω ↦ (A ω, B ω)) :=
  condMutualInfo_eq_sum_mutualInfo ν C A B

/-- A `module` client can establish `CondIndep` from vanishing conditional mutual information and
recover `condMutualInfo ... = 0` from `CondIndep` via `condIndep_iff`. -/
example (ν : PMF Bool) : CondIndep ν id (fun _ ↦ false) id :=
  (condIndep_iff ν _ _ _).mpr <|
    Cslib.Probability.PMF.condMutualInfo_map_eq_zero_of_determined
      ν id id (fun _ ↦ false) (fun _ ↦ false) (fun _ _ ↦ rfl)

example {Ω α β γ : Type*} [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (h : CondIndep ν A B C) :
    Cslib.Probability.PMF.condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) = 0 :=
  (condIndep_iff ν A B C).mp h

/-- Concrete 2-bit channel evaluations exercising `noisyVecChannel_apply` and
`erasureVecChannel_apply` at interior bias `ρ = 1 / 2` and boundaries `ρ = 1`, `η = 0`. -/
example :
    (Cslib.Probability.noisyVecChannel 2 (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ false) (fun _ ↦ false)).toReal = 9 / 16 ∧
    (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (1 / 2 : ℝ) ^ 2)
      (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩)
      (fun _ ↦ false) (fun _ ↦ some false)).toReal = 1 / 16 ∧
    (Cslib.Probability.noisyVecChannel 2 (fun _ ↦ (1 : ℝ))
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ true) (fun _ ↦ false)).toReal = 0 ∧
    (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ))
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ true) (fun _ ↦ none)).toReal = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Cslib.Probability.noisyVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp only [Cslib.Probability.noisyBitChannel_apply_toReal, ↓reduceIte]
    norm_num
  · rw [Cslib.Probability.erasureVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp only [Cslib.Probability.erasureBitChannel_apply_toReal, ↓reduceIte]
    norm_num
  · rw [Cslib.Probability.noisyVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp [Cslib.Probability.noisyBitChannel_apply_toReal]
  · rw [Cslib.Probability.erasureVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp [Cslib.Probability.erasureBitChannel_apply_toReal]

/-- Boundary SDPI witness at `ρ = 0`: on a correlated 2-bit repetition input, `E_0` is constant
(`fun _ ↦ none`), so `mutualInfo_noisyVecChannel_le_erasureVecChannel` forces `I(U; N_0(X)) = 0`. -/
example :
    let μ : PMF (Bool × (Fin 2 → Bool)) :=
      (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b ↦ (b, fun _ ↦ b)
    Cslib.Probability.PMF.mutualInfo
      (μ.bind fun ux ↦
        (Cslib.Probability.noisyVecChannel 2 (fun _ ↦ (0 : ℝ))
          (fun _ ↦ ⟨by norm_num, by norm_num⟩) ux.2).map (ux.1, ·)) = 0 := by
  intro μ
  have hle := Cslib.Probability.mutualInfo_noisyVecChannel_le_erasureVecChannel 2 (fun _ ↦ (0 : ℝ))
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) μ
  have herase : ∀ x : Fin 2 → Bool,
      Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ) ^ 2)
        (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩) x =
      PMF.pure (fun _ ↦ none) := by
    intro x
    ext z
    by_cases hz : z = fun _ ↦ none
    · subst hz
      rw [PMF.pure_apply_self]
      have h1 : (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ) ^ 2)
          (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩) x
          (fun _ ↦ none)).toReal = 1 := by
        rw [Cslib.Probability.erasureVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
        simp [Cslib.Probability.erasureBitChannel_apply_toReal]
      exact (ENNReal.toReal_eq_one_iff _).mp h1
    · rw [PMF.pure_apply_of_ne _ _ hz]
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, z i ≠ none := by
        by_contra h
        push Not at h
        exact hz (funext h)
      have h0 : (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ) ^ 2)
          (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩) x z).toReal =
          0 := by
        rw [Cslib.Probability.erasureVecChannel_apply, ENNReal.toReal_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases hzi : z i with
        | none => exact (hi hzi).elim
        | some b => simp [Cslib.Probability.erasureBitChannel_apply_toReal]
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _)
  have hzero : Cslib.Probability.PMF.mutualInfo
      (μ.bind fun ux ↦
        (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ) ^ 2)
          (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩) ux.2).map
          (ux.1, ·)) = 0 := by
    simp_rw [herase]
    have hmap : (μ.bind fun ux ↦
          (PMF.pure (fun _ : Fin 2 ↦ (none : Option Bool))).map (ux.1, ·)) =
        (μ.map Prod.fst).bind fun u ↦
          (PMF.pure (fun _ : Fin 2 ↦ (none : Option Bool))).map (u, ·) := by
      simp [PMF.map, PMF.bind_bind, PMF.pure_bind]
    rw [hmap]
    exact Cslib.Probability.PMF.mutualInfo_bind_map_prodMk _ _
  exact le_antisymm (hle.trans_eq hzero) (Cslib.Probability.PMF.mutualInfo_nonneg _)

open Cslib.Probability.PMF

/-- A ciphertext equal to a uniform key reveals the entire key before observation.
Independent uniform noise restores a full bit of key uncertainty. -/
example :
    let j := (uniformOfFintype (ZMod 2)).map fun k => (k, k)
    1 ≤ conditionalEntropy (j.bind fun z =>
      (additiveChannel (uniformOfFintype (ZMod 2)) z.1).map (·, z.2)) := by
  intro j
  have h := entropy_sub_infoCapacity_le_conditionalEntropy j
    (additiveChannel (uniformOfFintype (ZMod 2)))
  have hs : j.map Prod.snd = uniformOfFintype (ZMod 2) :=
    (PMF.map_comp ..).trans (PMF.map_id _)
  rwa [infoCapacity_additiveChannel, entropy_uniform, sub_self, sub_zero, hs,
    entropy_uniform, ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at h

/-- Left translation works even when the shift and the input do not commute. -/
example (ν : PMF (Additive (Equiv.Perm (Fin 3)))) :
    let d := Additive.ofMul (Equiv.swap (0 : Fin 3) 1)
    let g := Additive.ofMul (Equiv.swap (1 : Fin 3) 2)
    d + g ≠ g + d ∧ additiveChannel ν (d + g) = (additiveChannel ν g).map (d + ·) := by
  intro d g
  refine ⟨fun h => ?_, additiveChannel_add ν d g⟩
  have he := congrArg (fun x : Additive (Equiv.Perm (Fin 3)) => x.toMul 0) h
  change (1 : Fin 3) = 2 at he
  exact absurd he (by decide)

/-- A constant channel has identical rows but fails the column condition. -/
example : ¬ IsWeaklySymmetric (fun _ : Bool => PMF.pure false) := by
  intro hw
  have h := congrArg entropy hw.uniform
  rw [PMF.bind_const, entropy_pure, entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two] at h
  exact zero_ne_one h

/-- The empty block carries no information even when each coordinate would be noiseless. -/
example :
    infoCapacity (piChannel fun _ : Fin 0 => additiveChannel (PMF.pure (0 : ZMod 2))) = 0 := by
  rw [infoCapacity_piChannel]
  exact Finset.sum_of_isEmpty _

/-- A noiseless two-bit block attains two bits with uniform input. -/
example :
    let W := piChannel fun _ : Fin 2 => additiveChannel (PMF.pure (0 : ZMod 2))
    mutualInfo (channelJoint (uniformOfFintype (Fin 2 → ZMod 2)) W) = 2 := by
  dsimp only
  rw [piChannel_additiveChannel, (isWeaklySymmetric_additiveChannel _).mutualInfo_uniform,
    infoCapacity_additiveChannel_pi, entropy_pure, sub_zero, ZMod.card, Fintype.card_fin,
    Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]

end CslibFrontierTests.Probability.MutualInformation
