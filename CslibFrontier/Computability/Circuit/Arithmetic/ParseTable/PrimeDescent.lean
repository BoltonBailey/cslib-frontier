/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.RingTheory.MvPolynomial.BoundedRelations
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageSeparator

/-!
# Bounded prime descent for the parse table

Section 17 of [OpenAI2026HamiltonianPermanent] specializes all the degree-`n`
coordinates simultaneously. The cutoff for the relations is `(2n - 1)^h`, where
`h` is the number of table parameters. The prime has polynomial bit length even
though the degree cutoff and the number of rows in the substitution matrix are exponential.

The main result, `exists_prime_preserving_coefficient_closure`, preserves the full
Zariski closure condition on a given integral coefficient vector at a single prime
avoiding the prescribed exceptional factor.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Cslib.ForMathlib.MvPolynomial

/-- Indices of the output coefficient vector, including monomials with repeated variables. -/
abbrev DegreeIndex (m n : ℕ) := {v : Fin m →₀ ℕ // v.degree = n}

noncomputable section

/-- The degree-`n` exponent vectors in `m` variables, as a finite type. It is not a global
instance; modules that need it enable it with `attribute [local instance]`. -/
local instance degreeIndexFintype (m n : ℕ) : Fintype (DegreeIndex m n) :=
  @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq (σ := Fin m) n).to_subtype

end

/-- All coefficient vectors obtained by specializing the parameters of the degree-`n` table. -/
noncomputable def coefficientImage (K : Type*) [Field K] (m s n : ℕ) : Set (DegreeIndex m n → K) :=
  Set.range fun x : Param m s n → K => fun v => spec x (coord m s n v.val)

/-- The coefficient image is the polynomial image of the universal integral table
after extending the coefficients to the given field. -/
theorem range_eval_coord_eq_coefficientImage (K : Type*) [Field K] (m s n : ℕ) :
    Set.range (fun x : Param m s n → K => fun v : DegreeIndex m n =>
      eval x (MvPolynomial.map (Int.castRingHom K) (coord m s n v.val))) =
      coefficientImage K m s n := by
  simp only [eval_map, coefficientImage, spec, coe_eval₂Hom]

private theorem two_pow_minor_estimate {E H d h B : ℕ} (hH : H ≤ B ^ d) :
    let D := d ^ h
    let N := (d * D + 1) ^ h
    let b := Nat.clog 2 E + N * N + Nat.clog 2 H * D * N + 1
    (6 * (b + 1)) ^ 2 ≤ 2 ^ (2 * (Nat.clog 2 E + B * d + (d + 1) * (h + 1) * (h + 1) * 3 + 8)) := by
  let D := d ^ h
  let N := (d * D + 1) ^ h
  let k := (d + 1) * (h + 1) * (h + 1)
  have hD : D ≤ 2 ^ (d * h) := by
    simpa [D, pow_mul] using Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le h
  have hN : N ≤ 2 ^ k := by
    have hdD : d * D ≤ 2 ^ (d * (h + 1)) := by
      simpa [Nat.mul_add, pow_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul (Nat.lt_two_pow_self (n := d)).le hD
    have hdD' : d * D + 1 ≤ 2 ^ (d * (h + 1) + 1) := by
      rw [pow_succ]
      have := Nat.two_pow_pos (d * (h + 1))
      omega
    calc N ≤ (2 ^ (d * (h + 1) + 1)) ^ h := Nat.pow_le_pow_left hdD' _
      _ ≤ 2 ^ k := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        dsimp [k]
        nlinarith
  have hdk : d * h ≤ k := calc
    d * h ≤ (d + 1) * (h + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ k := Nat.le_mul_of_pos_right _ (by omega)
  have hD' : D ≤ 2 ^ k := hD.trans (Nat.pow_le_pow_right (by decide) hdk)
  have hH' : Nat.clog 2 H ≤ B * d := (Nat.clog_le_iff_le_pow (by decide)).mpr
    (hH.trans (by simpa [pow_mul] using Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := B)).le d))
  let t := Nat.clog 2 E + B * d + k * 3
  have hE' : Nat.clog 2 E ≤ 2 ^ t := (Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_right (by decide) (by
      dsimp [t]
      omega))
  have hNN : N * N ≤ 2 ^ t := (Nat.mul_le_mul hN hN).trans (by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [t]
    omega)
  have hHDN : Nat.clog 2 H * D * N ≤ 2 ^ t :=
    (Nat.mul_le_mul (Nat.mul_le_mul (hH'.trans (Nat.lt_two_pow_self.le)) hD') hN).trans (by
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      dsimp [t]
      omega)
  have hsum : 6 * (Nat.clog 2 E + N * N + Nat.clog 2 H * D * N + 1 + 1) ≤ 2 ^ (t + 8) := by
    rw [pow_add]
    have := Nat.two_pow_pos t
    norm_num
    omega
  change _ ≤ 2 ^ (2 * (t + 8))
  rw [Nat.mul_comm 2, pow_mul]
  exact Nat.pow_le_pow_left hsum 2

/-- Prime descent for all bounded-degree equations of the parse-table image. The
exceptional factor `E` allows simultaneous reduction of a fixed set of rational identities. -/
private theorem exists_prime_preserving_coefficient_relations {L : Type*} [Field L] [CharZero L]
    (m s n E : ℕ) (hn : 1 ≤ n) (hE : 0 < E) (c : DegreeIndex m n → ℤ)
    (hc : (fun v => (c v : L)) ∈ zeroLocus L (vanishingIdeal L (coefficientImage L m s n))) :
    let h := (s + 1) * m + (s + 1) ^ 3 * (n + 1) ^ 2
    let d := 2 * n - 1
    let B := max 1 (max m (n * (s + 1) ^ 2))
    ∃ p, p.Prime ∧ p ≤ 2 ^ (2 * (Nat.clog 2 E + B * d + (d + 1) * (h + 1) * (h + 1) * 3 + 8)) ∧
      ¬p ∣ E ∧ ∀ (K : Type*) [Field K] [CharP K p] [Infinite K]
        (F : MvPolynomial (DegreeIndex m n) K),
        F.totalDegree ≤ d ^ h → F ∈ vanishingIdeal K (coefficientImage K m s n) →
          eval (fun v => (c v : K)) F = 0 := by
  have : Finite (DegreeIndex m n) := (Finsupp.finite_of_degree_eq (σ := Fin m) n).to_subtype
  let B := max 1 (max m (n * (s + 1) ^ 2))
  let d := 2 * n - 1
  let h := Fintype.card (Param m s n)
  have hm : m ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hs : n * (s + 1) ^ 2 ≤ B := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨p, hp, hpb, hpE, hv⟩ := exists_prime_preserving_bounded_relations
    (fun v : DegreeIndex m n => coord m s n v.val) c (d ^ h) d (B ^ d) E
    (fun v => totalDegree_coord_le hn _) (fun v => coeffNorm1_coord_le hm hs hn _)
    hE hc
  refine ⟨p, hp, ?_, hpE, ?_⟩
  · simpa only [h, card_param, d, B] using hpb.trans
      (two_pow_minor_estimate (d := d) (h := h) (B := B) le_rfl)
  · simpa only [h, card_param, d, coefficientImage, spec] using hv

/-- Characteristic descent preserves membership in the entire parse-table image closure.
The same prime works over every infinite field of that characteristic and avoids E. -/
theorem exists_prime_preserving_coefficient_closure {L : Type*} [Field L] [CharZero L]
    (m s n E : ℕ) (hn : 1 ≤ n) (hE : 0 < E) (c : DegreeIndex m n → ℤ)
    (hc : (fun v => (c v : L)) ∈ zeroLocus L (vanishingIdeal L (coefficientImage L m s n))) :
    let h := (s + 1) * m + (s + 1) ^ 3 * (n + 1) ^ 2
    let d := 2 * n - 1
    let B := max 1 (max m (n * (s + 1) ^ 2))
    ∃ p, p.Prime ∧ p ≤ 2 ^ (2 * (Nat.clog 2 E + B * d + (d + 1) * (h + 1) * (h + 1) * 3 + 8)) ∧
      ¬p ∣ E ∧ ∀ (K : Type*) [Field K] [CharP K p] [Infinite K],
        (fun v => (c v : K)) ∈ zeroLocus K (vanishingIdeal K (coefficientImage K m s n)) := by
  obtain ⟨p, hp, hb, havoid, hrel⟩ :=
    exists_prime_preserving_coefficient_relations m s n E hn hE c hc
  refine ⟨p, hp, hb, havoid, fun K _ _ _ => ?_⟩
  let Y (v : DegreeIndex m n) := MvPolynomial.map (Int.castRingHom K) (coord m s n v.val)
  have hY (v : DegreeIndex m n) : (Y v).totalDegree ≤ 2 * n - 1 :=
    (totalDegree_map_le _ _).trans (totalDegree_coord_le hn v.val)
  have himg : Set.range (fun x : Param m s n → K => fun v => eval x (Y v)) =
      coefficientImage K m s n := range_eval_coord_eq_coefficientImage K m s n
  rw [← himg]
  apply (mem_imageClosure_iff_bounded_relations (by omega) Y hY _).mpr
  intro F hF hvan
  rw [himg] at hvan
  exact hrel K F (by simpa only [Nat.card_eq_fintype_card, card_param] using hF) hvan

end Cslib.Circuits.Arithmetic.ParseTable
