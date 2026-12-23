/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Collision
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal

/-!
# Differential encoding and its error probability

A phase modulator sends elements of a group `G`, for `M` phases the cyclic group of order `M`. A
receiver often recovers the carrier only up to an unknown element `θ` of `G`. Differential
encoding therefore puts the message `x` in the transitions: the transmitted symbols are the partial
products `Fin.partialProd x`, starting from any reference symbol, and the decoder compares each
received symbol with the one before it.

Decoding undoes encoding by `Fin.partialProd_right_inv`. This file proves what the decoder cannot
see, and what differential encoding costs when the received symbols are wrong independently.

## Main definitions

* `Cslib.Probability.differentialDecode`: the transitions between consecutive received symbols.

## Main results

* `Cslib.Probability.differentialDecode_eq_iff`: two received words decode alike exactly when they
  differ by a constant left factor. The unknown phase does no harm, and nothing else is lost.
* `Cslib.Probability.differentialDecode_error`: if the phase errors are independent with law `μ`
  and the group is commutative, each decoded symbol is wrong with probability exactly
  `1 - ∑ g, μ(g)²`. `Cslib.Probability.differentialDecode_error_eq_tsum` is the form for any group.
* `Cslib.Probability.differentialDecode_error_mem_Icc`: if each received symbol is wrong with
  probability `p`, each decoded symbol is wrong with probability between `2p(1 - p)` and
  `2p - p²`.
* `Cslib.Probability.differentialDecode_error_of_card_eq_two`: with two phases it is `2p(1 - p)`.

## References

* [J. G. Proakis and M. Salehi, *Digital Communications*][ProakisSalehi2008], §4.3-2, p. 195, and
  §4.5-5, p. 221. The source says that the error probability is twice that of absolute phase
  encoding, on p. 195 "approximately". The exact value and the two bounds are original to this
  library.
-/

public section

namespace Cslib.Probability

open _root_.Cslib.Probability.PMF

variable {G : Type*} {n : ℕ}

/-- The transitions between consecutive received symbols. -/
@[expose] def differentialDecode [Group G] (r : Fin (n + 1) → G) (i : Fin n) : G :=
  (r i.castSucc)⁻¹ * r i.succ

/-- **Phase ambiguity.** Two received words decode to the same message exactly when one is the
other multiplied on the left by a constant. -/
theorem differentialDecode_eq_iff [Group G] (r s : Fin (n + 1) → G) :
    differentialDecode r = differentialDecode s ↔ ∃ θ : G, s = θ • r := by
  constructor
  · intro h
    refine ⟨s 0 * (r 0)⁻¹, ?_⟩
    rw [← Fin.partialProd_left_inv s, ← Fin.partialProd_left_inv r]
    change s 0 • Fin.partialProd (differentialDecode s) =
      (_ * _) • r 0 • Fin.partialProd (differentialDecode r)
    simp [h, smul_smul]
  · rintro ⟨θ, rfl⟩
    funext i
    simp [differentialDecode, mul_assoc]

/-- Two consecutive draws among independent ones are two independent draws. -/
private theorem iid_map_castSucc_succ (μ : PMF G) : ∀ {n : ℕ} (i : Fin n),
    (iid μ (n + 1)).map (fun e => (e i.castSucc, e i.succ)) = μ.bind fun a => μ.map (a, ·)
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [iid, PMF.map, Function.comp_def]
    · rw [← iid_map_castSucc_succ μ j]
      simp [iid, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **Error probability of differential encoding.** Send the message `x` as the partial products
`Fin.partialProd x`, and receive them with an unknown constant phase `θ` and independent phase
errors of law `μ`. A decoded symbol is right exactly when conjugating the first of its two phase
errors by the symbol gives the second. -/
theorem differentialDecode_error_eq_tsum [Group G] (μ : PMF G) (x : Fin n → G) (θ : G)
    (i : Fin n) :
    ((iid μ (n + 1)).toOuterMeasure
      {e | differentialDecode (fun j => θ * Fin.partialProd x j * e j) i ≠ x i}).toReal =
        1 - ∑' g, (μ g).toReal * (μ ((x i)⁻¹ * g * x i)).toReal := by
  classical
  have hset : {e : Fin (n + 1) → G |
      differentialDecode (fun j => θ * Fin.partialProd x j * e j) i ≠ x i} =
        {e | decide ((x i)⁻¹ * e i.castSucc * x i = e i.succ) = true}ᶜ := by
    ext e
    simp [differentialDecode, Fin.partialProd_succ, inv_mul_eq_iff_eq_mul, mul_assoc,
      eq_comm (a := x i * _)]
  have hmap (g : G) : (μ.map fun b => decide ((x i)⁻¹ * g * x i = b)) true =
      μ ((x i)⁻¹ * g * x i) := by
    rw [PMF.map_apply, tsum_eq_single ((x i)⁻¹ * g * x i)]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  have h := congrArg (PMF.map fun z : G × G => decide ((x i)⁻¹ * z.1 * x i = z.2))
    (iid_map_castSucc_succ μ i)
  simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at h
  rw [hset, toOuterMeasure_toReal_compl, ← map_apply_eq_toOuterMeasure, h]
  simp only [bind_apply_toReal_tsum, hmap]

/-- When the group is commutative, as it is for phases, each decoded symbol is wrong with
probability one minus the collision probability `∑ g, μ(g)²`, whatever `x` and `θ` are. -/
theorem differentialDecode_error [CommGroup G] (μ : PMF G) (x : Fin n → G) (θ : G) (i : Fin n) :
    ((iid μ (n + 1)).toOuterMeasure
      {e | differentialDecode (fun j => θ * Fin.partialProd x j * e j) i ≠ x i}).toReal =
        1 - collisionProbability μ := by
  simp [differentialDecode_error_eq_tsum, collisionProbability, sq]

/-- **About twice the error probability.** If each received symbol is wrong with probability `p`,
independently of the others, then each decoded symbol is wrong with probability between
`2p(1 - p)` and `2p - p²`. -/
theorem differentialDecode_error_mem_Icc [Group G] (μ : PMF G) {p : ℝ}
    (hp : (μ 1).toReal = 1 - p) (x : Fin n → G) (θ : G) (i : Fin n) :
    ((iid μ (n + 1)).toOuterMeasure
      {e | differentialDecode (fun j => θ * Fin.partialProd x j * e j) i ≠ x i}).toReal ∈
        Set.Icc (2 * p * (1 - p)) (2 * p - p ^ 2) := by
  classical
  have h0 (g : G) : 0 ≤ (μ g).toReal := ENNReal.toReal_nonneg
  have hs : Summable fun g => (μ g).toReal * (μ ((x i)⁻¹ * g * x i)).toReal :=
    .of_nonneg_of_le (fun g => mul_nonneg (h0 _) (h0 _))
      (fun g => mul_le_of_le_one_right (h0 _) (toReal_apply_le_one μ _)) (summable_toReal μ)
  have hge := hs.le_tsum 1 fun g _ => mul_nonneg (h0 _) (h0 _)
  have hle : ∑' g, (μ g).toReal * (μ ((x i)⁻¹ * g * x i)).toReal ≤ (1 - p) ^ 2 + p ^ 2 := by
    have hm := (summable_toReal μ).mul_left p
    have h1 := hasSum_ite_eq (1 : G) ((1 - p) ^ 2 - p * (1 - p))
    calc
      _ ≤ ∑' g, (p * (μ g).toReal + if g = 1 then (1 - p) ^ 2 - p * (1 - p) else 0) := by
        refine hs.tsum_le_tsum (fun g => ?_) (hm.add h1.summable)
        split_ifs with h
        · simp [h, hp, sq]
        · have hg : (x i)⁻¹ * g * x i ≠ 1 := by simpa [mul_assoc, inv_mul_eq_one] using h
          have h2 := (summable_toReal μ).sum_le_tsum {(x i)⁻¹ * g * x i, 1} fun g _ => h0 g
          rw [Finset.sum_pair hg, tsum_toReal, hp] at h2
          nlinarith [h0 g]
      _ = _ := by
        rw [hm.tsum_add h1.summable, tsum_mul_left, tsum_toReal, h1.tsum_eq]
        ring
  simp only [mul_one, inv_mul_cancel, hp] at hge
  rw [differentialDecode_error_eq_tsum]
  constructor <;> linarith

/-- With two phases, the lower bound is exact: a decoded symbol is wrong exactly when one of its
two received symbols is wrong and the other is not. -/
theorem differentialDecode_error_of_card_eq_two [Group G] (hG : Nat.card G = 2) (μ : PMF G)
    {p : ℝ} (hp : (μ 1).toReal = 1 - p) (x : Fin n → G) (θ : G) (i : Fin n) :
    ((iid μ (n + 1)).toOuterMeasure
      {e | differentialDecode (fun j => θ * Fin.partialProd x j * e j) i ≠ x i}).toReal =
        2 * p * (1 - p) := by
  classical
  obtain ⟨b, hb, huniq⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite G
  have huniv : (Finset.univ : Finset G) = {1, b} := by
    ext g
    simpa using or_iff_not_imp_left.mpr (huniq g)
  have hconj : (x i)⁻¹ * b * x i = b := huniq _ (by simpa [mul_assoc, inv_mul_eq_one] using hb)
  have hsum := sum_toReal μ
  rw [huniv, Finset.sum_pair (Ne.symm hb), hp] at hsum
  rw [differentialDecode_error_eq_tsum, tsum_fintype, huniv, Finset.sum_pair (Ne.symm hb), hconj,
    mul_one, inv_mul_cancel, hp, show (μ b).toReal = p by linarith]
  ring

end Cslib.Probability
