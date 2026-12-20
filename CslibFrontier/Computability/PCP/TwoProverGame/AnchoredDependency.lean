/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.Anchoring
import CslibFrontier.Probability.Conditioning.Map
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Noisy dependency breaking for anchored questions

This is the single-coordinate sampler of
[Bavarian, Vidick and Yuen, §4.1][BavarianVidickYuen2022], arXiv:1509.07466v2.
The message sent by the designated player is a question with a lower anchor probability.
Given that message, an additional erase step completes its anchoring, independently of the
other player's question.

The joint law of the two resulting questions, with the message forgotten, is the anchored
question law for either designated player.
-/

public section

open scoped unitInterval ENNReal

namespace Cslib.PCP.AnchoredDependency

open Cslib.Probability.PMF

variable {X Y : Type*}

/-- The additional erasure rate is half the final anchor probability. -/
noncomputable def noise (α : I) : I :=
  ⟨(α : ℝ) / 2, by constructor <;> linarith [α.property.1, α.property.2]⟩

/-- The extra erase probability as a real number. -/
@[simp] theorem coe_noise (α : I) : (noise α : ℝ) = (α : ℝ) / 2 := by
  simp [noise]

/-- The reveal's anchor probability is `(α - η) / (1 - η)` for `η = α / 2`. -/
noncomputable def messageRate (α : I) : I :=
  ⟨(α : ℝ) / (2 - α), by
    have hd : 0 < 2 - (α : ℝ) := by linarith [α.property.2]
    exact ⟨div_nonneg α.property.1 hd.le, (div_le_one hd).mpr (by linarith [α.property.2])⟩⟩

private theorem coin_messageRate_or_noise (α : I) :
    (coin (messageRate α)).bind (fun i => (coin (noise α)).map fun k => i || k) = coin α := by
  have hd : (2 : ℝ) - α ≠ 0 := by linarith [α.property.2]
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [bind_apply_toReal, Fintype.sum_bool,
    show (coin (noise α)).map (fun k => false || k) = coin (noise α) from PMF.map_id _,
    show (coin (noise α)).map (fun k => true || k) = PMF.pure true from PMF.map_const _ _]
  cases b <;>
  · simp only [coin_apply_toReal, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_zero, ENNReal.toReal_one, messageRate, noise]
    field_simp
    ring

/-- The joint law of the first player's revealed message and the other player's question. -/
noncomputable def messagePair (μ : PMF (X × Y)) (α : I) :
    PMF (Option X × Option Y) :=
  anchorPair μ (messageRate α) α

/-- For every supported message, Bob uses exactly the conditional distribution from the
original anchored law, as in the source's left reveal. -/
theorem conditionalSnd_messagePair (μ : PMF (X × Y)) (α : I)
    (h₀ : 0 < (α : ℝ)) (h₁ : (α : ℝ) < 1) (m : Option X)
    (hm : m ∈ ((messagePair μ α).map Prod.fst).support) :
    conditionalSnd (messagePair μ α) m = conditionalSnd (anchorPair μ α α) m := by
  apply conditionalSnd_anchorPair_left_rate μ (messageRate α) α α m hm
  cases m <;>
    simpa only [coin_apply, Option.isNone, Bool.false_eq_true, ↓reduceIte,
      ENNReal.ofReal_ne_zero_iff] using (by linarith : (0 : ℝ) < _)

/-- The original anchored pair is dominated by the message-and-other-question law
with factor `2 / α` for positive `α`. The product form holds also at zero rate. -/
theorem noise_mul_anchorPair_le_messagePair (μ : PMF (X × Y)) (α : I)
    (q : Option X × Option Y) :
    ((α : ℝ) / 2) * (anchorPair μ α α q).toReal ≤ (messagePair μ α q).toReal := by
  have hα₀ := α.property.1
  have h1 : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr α.property.2
  have hden : 0 < 2 - (α : ℝ) := by linarith [α.property.2]
  have ha : (α : ℝ) / 2 * α ≤ messageRate α := (le_div_iff₀ hden).mpr <| by
    nlinarith [sq_nonneg (1 - (α : ℝ)), α.property.1, α.property.2]
  have hb : (α : ℝ) / 2 * (1 - α) ≤ 1 - (messageRate α : ℝ) :=
    le_sub_comm.mp <| (div_le_iff₀ hden).mpr <| by
      nlinarith [sq_nonneg (α : ℝ), α.property.1, α.property.2]
  rcases q with ⟨_ | x, _ | y⟩ <;>
  · simp only [messagePair, anchorPair_apply, ENNReal.toReal_mul, ← mul_assoc,
      ENNReal.toReal_ofReal hα₀, ENNReal.toReal_ofReal (messageRate α).property.1,
      ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal (sub_nonneg.mpr (messageRate α).property.2)]
    gcongr

/-- Erase the revealed question with the additional noise probability. -/
@[expose] noncomputable def noisyQuestion (α : I) (m : Option X) : PMF (Option X) :=
  (coin (noise α)).map fun k => if k then none else m

/-- Draw the message, then draw each player's question by its own conditional kernel. -/
noncomputable def leftLaw (μ : PMF (X × Y)) (α : I) :
    PMF (Option X × (Option X × Option Y)) :=
  ((messagePair μ α).map Prod.fst).bind fun m =>
    ((noisyQuestion α m).bind fun x =>
      (conditionalSnd (messagePair μ α) m).map (x, ·)).map (m, ·)

/-- Forgetting the further noisy question leaves the original message and the other question. -/
theorem map_messageAndBob_leftLaw (μ : PMF (X × Y)) (α : I) :
    (leftLaw μ α).map (fun (m, _, y) => (m, y)) = messagePair μ α := by
  conv_rhs => rw [← bind_conditionalSnd (messagePair μ α)]
  simp only [leftLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

/-- The point-mass factorization in Claim 4.1 for the left reveal. At positive message mass,
the two kernels therefore give independent questions conditional on the message. -/
theorem leftLaw_apply (μ : PMF (X × Y)) (α : I) (m x : Option X) (y : Option Y) :
    leftLaw μ α (m, x, y) = ((messagePair μ α).map Prod.fst) m * noisyQuestion α m x *
      conditionalSnd (messagePair μ α) m y := by
  rw [leftLaw, bind_map_prodMk_apply, bind_map_prodMk_apply, mul_assoc]

/-- Given a message, the joint chance of two anchors is at least `η α` times its probability.
The mass form holds for all messages, including unsupported ones. -/
theorem leftLaw_bothAnchors_le (μ : PMF (X × Y)) (α : I) (m : Option X) :
    ((messagePair μ α).map Prod.fst) m * ENNReal.ofReal (noise α : ℝ) *
      ENNReal.ofReal (α : ℝ) ≤ leftLaw μ α (m, none, none) := by
  by_cases hm : m ∈ ((messagePair μ α).map Prod.fst).support
  · rw [leftLaw_apply, show conditionalSnd (messagePair μ α) m none = ENNReal.ofReal (α : ℝ) from
      conditionalSnd_anchorPair_none μ (messageRate α) α m hm]
    gcongr
    simpa only [noisyQuestion, coin_apply, ite_true] using
      le_map_apply (coin (noise α)) (fun k => if k then none else m) true
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hm]

/-- The left reveal has the original anchored question marginal (Claim 4.2). -/
theorem map_snd_leftLaw (μ : PMF (X × Y)) (α : I) :
    (leftLaw μ α).map Prod.snd = anchorPair μ α α := by
  have h : (messagePair μ α).bind (fun q => (noisyQuestion α q.1).map (·, q.2)) =
      anchorPair μ α α := by
    rw [anchorPair]
    nth_rw 1 [← coin_messageRate_or_noise α]
    simp only [messagePair, anchorPair, noisyQuestion, pmf_norm]
    pmf_swap with i k j
    cases i <;> cases k <;> rfl
  rw [← h, ← bind_conditionalSnd (messagePair μ α)]
  simp only [leftLaw, pmf_norm]
  pmf_swap

/-- Draw the right reveal by exchanging the players, then restore the question order. -/
noncomputable def rightLaw (μ : PMF (X × Y)) (α : I) :
    PMF (Option Y × (Option X × Option Y)) :=
  (leftLaw (μ.map Prod.swap) α).map ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))

/-- The point-mass factorization for the right reveal. -/
theorem rightLaw_apply (μ : PMF (X × Y)) (α : I) (m y : Option Y) (x : Option X) :
    rightLaw μ α (m, x, y) = ((messagePair (μ.map Prod.swap) α).map Prod.fst) m *
      noisyQuestion α m y * conditionalSnd (messagePair (μ.map Prod.swap) α) m x := by
  rw [rightLaw, map_equiv_apply]
  exact leftLaw_apply (μ.map Prod.swap) α m y x

/-- The right reveal also has the original anchored question marginal (Claim 4.2). -/
theorem map_snd_rightLaw (μ : PMF (X × Y)) (α : I) :
    (rightLaw μ α).map Prod.snd = anchorPair μ α α := by
  rw [rightLaw, PMF.map_comp]
  change (leftLaw (μ.map Prod.swap) α).map (Prod.swap ∘ Prod.snd) = _
  rw [← PMF.map_comp, map_snd_leftLaw, map_swap_anchorPair, PMF.map_comp,
    show Prod.swap ∘ (Prod.swap : X × Y → Y × X) = id from funext Prod.swap_swap, PMF.map_id]

/-- Select the designated player fairly, then reveal that player's message and draw the pair. -/
noncomputable def law (μ : PMF (X × Y)) (α : I) :
    PMF (Sum (Option X) (Option Y) × (Option X × Option Y)) :=
  (uniformOfFintype Bool).bind fun left =>
    if left then (leftLaw μ α).map (Prod.map Sum.inl id)
    else (rightLaw μ α).map (Prod.map Sum.inr id)

private theorem law_inl_apply (μ : PMF (X × Y)) (α : I) (m : Option X)
    (q : Option X × Option Y) :
    law μ α (Sum.inl m, q) = (uniformOfFintype Bool) true * leftLaw μ α (m, q) := by
  simp only [law, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [show (Sum.inl m, q) = Prod.map Sum.inl id (m, q) from rfl,
    map_apply_of_injective _ ((Sum.inl_injective (β := Option Y)).prodMap Function.injective_id)]
  simp [PMF.map_apply, Prod.ext_iff]

private theorem law_inr_apply (μ : PMF (X × Y)) (α : I) (m : Option Y)
    (q : Option X × Option Y) :
    law μ α (Sum.inr m, q) = (uniformOfFintype Bool) false * rightLaw μ α (m, q) := by
  simp only [law, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [show (Sum.inr m, q) = Prod.map Sum.inr id (m, q) from rfl,
    map_apply_of_injective _ ((Sum.inr_injective (α := Option X)).prodMap Function.injective_id)]
  simp [PMF.map_apply, Prod.ext_iff]

/-- Choosing Alice's message tag and reading Bob's question dominates the anchored
pair for every nonnegative score. The factor `α / 4` includes the fair tag choice. -/
theorem sum_anchoredPair_le_sum_leftReveal [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (α : I) (score : Option X × Option Y → ℝ)
    (hscore : ∀ q, 0 ≤ score q) :
    ((α : ℝ) / 4) * (∑ q, (anchorPair μ α α q).toReal * score q) ≤
      ∑ z, (law μ α z).toReal *
        (match z with
        | (.inl m, _, y) => score (m, y)
        | (.inr _, _, _) => 0) := by
  rw [show (∑ z, (law μ α z).toReal *
        (match z with
        | (.inl m, _, y) => score (m, y)
        | (.inr _, _, _) => 0)) = (1 / 2) * ∑ q, (messagePair μ α q).toReal * score q by
      rw [← map_messageAndBob_leftLaw, sum_map_mul]
      simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, law_inl_apply, ENNReal.toReal_mul,
        Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, mul_zero, Finset.sum_const_zero,
        add_zero, Finset.mul_sum, mul_assoc],
    show (α : ℝ) / 4 = (1 / 2) * ((α : ℝ) / 2) by ring, mul_assoc, Finset.mul_sum]
  simp_rw [← mul_assoc]
  gcongr with q
  · exact hscore q
  · exact noise_mul_anchorPair_le_messagePair μ α q

/-- Exchanging both the message tag and the questions gives the reveal law of the exchanged
question distribution. -/
theorem map_swap_law (μ : PMF (X × Y)) (α : I) :
    (law μ α).map (Prod.map Sum.swap Prod.swap) = law (μ.map Prod.swap) α := by
  ext ⟨m, y, x⟩
  change ((law μ α).map ((Equiv.sumComm _ _).prodCongr (Equiv.prodComm _ _))) (m, y, x) = _
  rw [map_equiv_apply]
  cases m <;>
  · simp only [Equiv.prodCongr_symm, Equiv.sumComm_symm, Equiv.prodComm_symm,
      Equiv.prodCongr_apply, Equiv.sumComm_apply, Equiv.prodComm_apply,
      Prod.map_apply, Sum.swap_inl, Sum.swap_inr, Prod.swap_prod_mk,
      law_inl_apply, law_inr_apply, Probability.PMF.uniformOfFintype_apply]
    simp only [rightLaw, map_equiv_apply, PMF.map_comp,
      show Prod.swap ∘ (Prod.swap : X × Y → Y × X) = id from funext Prod.swap_swap, PMF.map_id]
    rfl

/-- Choosing Bob's message tag and reading Alice's question has the corresponding
domination bound with the players exchanged. -/
theorem sum_anchoredPair_le_sum_rightReveal [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (α : I) (score : Option X × Option Y → ℝ)
    (hscore : ∀ q, 0 ≤ score q) :
    ((α : ℝ) / 4) * (∑ q, (anchorPair μ α α q).toReal * score q) ≤
      ∑ z, (law μ α z).toReal *
        (match z with
        | (.inr m, x, _) => score (x, m)
        | (.inl _, _, _) => 0) := by
  have h := sum_anchoredPair_le_sum_leftReveal (μ.map Prod.swap) α (score ∘ Prod.swap)
    (fun q => hscore q.swap)
  rw [← map_swap_anchorPair, sum_map_mul, ← map_swap_law, sum_map_mul] at h
  simpa only [Function.comp_apply, Prod.swap_swap] using h.trans_eq (Finset.sum_congr rfl fun
    | (.inl _, _, _), _ => rfl
    | (.inr _, _, _), _ => rfl)

private theorem map_fst_law_inl (μ : PMF (X × Y)) (α : I) (m : Option X) :
    ((law μ α).map Prod.fst) (.inl m) =
      (uniformOfFintype Bool) true * ((messagePair μ α).map Prod.fst) m := by
  rw [map_fst_apply]
  simp_rw [law_inl_apply]
  rw [ENNReal.tsum_mul_left, ← map_fst_apply, leftLaw, map_fst_bind_pair]

/-- Given a supported left message, the questions are sampled independently. -/
theorem conditionalSnd_law_inl (μ : PMF (X × Y)) (α : I) (m : Option X)
    (hm : Sum.inl m ∈ ((law μ α).map Prod.fst).support) :
    conditionalSnd (law μ α) (Sum.inl m) =
      (noisyQuestion α m).bind fun x =>
        (conditionalSnd (messagePair μ α) m).map (x, ·) := by
  have hm' : m ∈ ((messagePair μ α).map Prod.fst).support :=
    (mul_ne_zero_iff.mp (by rwa [PMF.mem_support_iff, map_fst_law_inl] at hm)).2
  rw [conditionalSnd_eq_of_scaled_slices _ (leftLaw μ α) _ m 1 ((uniformOfFintype Bool) true) hm
      one_ne_zero ENNReal.one_ne_top (fun q => by rw [one_mul, law_inl_apply]),
    leftLaw]
  exact conditionalSnd_bind_pair _ _ _ hm'

/-- Given a supported right message, the questions are sampled independently. -/
theorem conditionalSnd_law_inr (μ : PMF (X × Y)) (α : I) (m : Option Y)
    (hm : Sum.inr m ∈ ((law μ α).map Prod.fst).support) :
    conditionalSnd (law μ α) (Sum.inr m) =
      (conditionalSnd (messagePair (μ.map Prod.swap) α) m).bind fun x =>
        (noisyQuestion α m).map (x, ·) := by
  have hswap : (law (μ.map Prod.swap) α).map
      ((Equiv.sumComm _ _).prodCongr (Equiv.prodComm _ _)) = law μ α := by
    change (law (μ.map Prod.swap) α).map (Prod.map Sum.swap Prod.swap) = _
    simpa only [PMF.map_comp, show Prod.swap ∘ (Prod.swap : X × Y → Y × X) = id from
      funext Prod.swap_swap, PMF.map_id] using map_swap_law (μ.map Prod.swap) α
  have hm' : Sum.inl m ∈ ((law (μ.map Prod.swap) α).map Prod.fst).support := by
    rw [← hswap, PMF.map_comp, show Prod.fst ∘ ((Equiv.sumComm _ _).prodCongr
        (Equiv.prodComm _ _)) = Equiv.sumComm _ _ ∘ Prod.fst from rfl,
      ← PMF.map_comp, PMF.mem_support_iff, map_equiv_apply] at hm
    exact hm
  rw [← hswap, show Sum.inr m = Equiv.sumComm (Option Y) (Option X) (.inl m) from rfl,
    conditionalSnd_map_prodCongr, conditionalSnd_law_inl _ _ _ hm']
  simp only [pmf_norm]
  pmf_swap

/-- Alice's question law given the tagged noisy message. -/
@[expose] noncomputable def aliceGivenMessage (μ : PMF (X × Y)) (α : I) :
    Option X ⊕ Option Y → PMF (Option X)
  | .inl x => noisyQuestion α x
  | .inr y => conditionalSnd (messagePair (μ.map Prod.swap) α) y

/-- Bob's question law given the tagged noisy message. -/
@[expose] noncomputable def bobGivenMessage (μ : PMF (X × Y)) (α : I) :
    Option X ⊕ Option Y → PMF (Option Y)
  | .inl x => conditionalSnd (messagePair μ α) x
  | .inr y => noisyQuestion α y

/-- The single-trial law is obtained by sampling the message, then the two independent
local questions. -/
theorem law_eq_bind_messages (μ : PMF (X × Y)) (α : I) :
    law μ α = ((law μ α).map Prod.fst).bind fun m =>
      ((aliceGivenMessage μ α m).bind fun x => (bobGivenMessage μ α m).map (x, ·)).map (m, ·) := by
  conv_lhs => rw [← bind_conditionalSnd (law μ α)]
  refine bind_congr_on_support _ _ _ fun m hm => ?_
  cases m with
  | inl x => exact congrArg (PMF.map (Sum.inl x, ·)) (conditionalSnd_law_inl μ α x hm)
  | inr y => exact congrArg (PMF.map (Sum.inr y, ·)) (conditionalSnd_law_inr μ α y hm)

private theorem law_bothAnchors_inl_le {X Y : Type*} (μ : PMF (X × Y)) (α : I) (m : Option X) :
    ((law μ α).map Prod.fst) (.inl m) * ENNReal.ofReal (noise α : ℝ) * ENNReal.ofReal (α : ℝ) ≤
      law μ α (.inl m, none, none) := by
  rw [map_fst_law_inl, law_inl_apply, mul_assoc, mul_assoc]
  gcongr
  simpa only [mul_assoc] using leftLaw_bothAnchors_le μ α m

/-- Conditional on each supported tagged message, the probability of two anchors is at
least `α² / 2`. The mass form also holds for unsupported messages. -/
theorem law_bothAnchors_le (μ : PMF (X × Y)) (α : I) (m : Option X ⊕ Option Y) :
    ((law μ α).map Prod.fst) m * ENNReal.ofReal (noise α : ℝ) * ENNReal.ofReal (α : ℝ) ≤
      law μ α (m, none, none) := by
  cases m with
  | inl m => exact law_bothAnchors_inl_le μ α m
  | inr m =>
    have h := law_bothAnchors_inl_le (μ.map Prod.swap) α m
    rw [← map_swap_law, show ((law μ α).map (Prod.map Sum.swap Prod.swap)).map Prod.fst =
        ((law μ α).map Prod.fst).map (Equiv.sumComm _ _) from
      (PMF.map_comp ..).trans (PMF.map_comp Prod.fst _ _).symm,
      map_equiv_apply, show Prod.map (Sum.swap (α := Option X) (β := Option Y)) Prod.swap =
        (Equiv.sumComm _ _).prodCongr (Equiv.prodComm _ _) from rfl,
      map_equiv_apply] at h
    exact h

/-- Forgetting both the designated player and the message gives the original anchored law. -/
theorem map_snd_law (μ : PMF (X × Y)) (α : I) :
    (law μ α).map Prod.snd = anchorPair μ α α := by
  rw [law, PMF.map_bind]
  refine (congrArg _ (funext fun left => ?_)).trans (PMF.bind_const _ _)
  cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
  · exact map_snd_rightLaw μ α
  · exact map_snd_leftLaw μ α

/-- Independent copies of the revealed experiment have precisely the repeated game's question law.
This is the question marginal in BVY Claim 4.3. -/
theorem map_questions_pi_law {A B : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y A B) (α : I) (n : ℕ) :
    (pi fun _ : Fin n => law G.questions α).map
      (fun samples => (Prod.fst ∘ Prod.snd ∘ samples, Prod.snd ∘ Prod.snd ∘ samples)) =
        ((G.anchored α).pow n).questions := by
  change (pi fun _ : Fin n => law G.questions α).map
      ((fun qs : Fin n → Option X × Option Y => (Prod.fst ∘ qs, Prod.snd ∘ qs)) ∘
        fun outcome i => (outcome i).2) = _
  rw [← PMF.map_comp, ← pi_map (fun _ : Fin n => law G.questions α) (fun _ => Prod.snd)]
  simp only [map_snd_law, TwoProverGame.pow, TwoProverGame.anchored_questions, Function.comp_def]

end Cslib.PCP.AnchoredDependency
