/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.HurwitzModPrime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Jacobi's Exact Four-Square Counting Formula

Computable (`0` `noncomputable` public definitions) formalization of C. G. J. Jacobi's (1829) exact
four-square counting formula `r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d`, with a zero-`Real`, zero-`Complex`
public import closure:

* Computable `Finset` of signed integer four-square representations `fourSquareReps n` and exact
  count `fourSquareCount n = r₄(n)` with base value `fourSquareCount_zero`.
* Exact odd formula `fourSquareCount_odd` (`r₄(u) = 8 σ₁(u)`), even formula
  `fourSquareCount_two_pow_mul_odd` (`r₄(2^k · u) = 24 σ₁(u)`), unified formula
  `jacobi_fourSquareCount`, and coprime multiplicativity `fourSquareCount_coprime_mul`.

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareReps`: computable `Finset` of signed
  integer solutions `a² + b² + c² + d² = n`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount`: Jacobi's counting function
  `r₄(n) = (fourSquareReps n).card`.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.mem_fourSquareReps_iff`: membership
  characterization of `fourSquareReps n`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_zero`: base value `r₄(0) = 1`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_odd`: `r₄(n) = 8 σ₁(n)` for
  odd `n`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_two_pow_mul_odd`:
  `r₄(2^k · u) = 24 σ₁(u)` for `k ≥ 1` and odd `u`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.jacobi_fourSquareCount`: Jacobi's exact formula
  `r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d` for all `n ≥ 1`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_coprime_mul`: coprime
  multiplicativity `r₄(m n) · 8 = r₄(m) · r₄(n)`.

## Implementation notes

The proof counts Hurwitz quaternions of norm `n` (`hurwitzNormSet n`):
1. For odd `u`, each norm-`u` Hurwitz quaternion has exactly `8` of the `24` right unit multiples
   lying in the Lipschitz subring, yielding `|hurwitzNormSet u| = 3 * r₄(u)`.
2. For even `2 * m`, every norm-`(2 * m)` Hurwitz quaternion is Lipschitz and right multiplication
   by `1 + 𝐢` gives `|hurwitzNormSet (2^k * u)| = |hurwitzNormSet u|`.
3. For odd primes `p ∤ m`, the mod-`p` splitting `hurwitzPhi` and its `p + 1` norm-`p` left ideals
   from `HurwitzModPrime` yield the Hecke-type prime-power recurrence, giving
   `|hurwitzNormSet u| = 24 σ₁(u)` by strong induction on odd `u`.

`HurwitzQuaternions` and `HurwitzModPrime` are private proof imports so the public import closure
depends only on elementary `ℕ`/`ℤ`/`Finset` APIs. For qualitative four-square existence (Lagrange's
four-square theorem), Mathlib already provides `Nat.sum_four_squares`.

## References

* C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum*, Borntraeger, Königsberg,
  1829, §§40, 65–66.
* A. Hurwitz, *Ueber die Zahlentheorie der Quaternionen*, Nachr. Ges. Wiss. Göttingen Math.-Phys.
  Kl. (1896), 313–340.
-/

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

open scoped BigOperators

public section

/-! ### Signed four-square representations and Hurwitz norm sets -/

/-- Computable `Finset` of all signed integer four-square representations
`a² + b² + c² + d² = n`. -/
@[expose] def fourSquareReps (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let B : Finset ℤ := Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
    (fun ((a, b), (c, d)) => a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ))
    |>.image fun ((a, b), (c, d)) => (a, b, c, d)

private theorem int_mem_Icc_sqrt_of_sq_le {n : ℕ} (t : ℤ) (ht : t ^ 2 ≤ (n : ℤ)) :
    t ∈ Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ) := by
  have htN : t.natAbs ^ 2 ≤ n := by exact_mod_cast (Int.natAbs_sq t ▸ ht)
  have := Nat.le_sqrt.mpr (by simpa only [sq] using htN)
  rw [Finset.mem_Icc]
  omega

private theorem four_sq_mem_box {n : ℕ} {a b c d : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ)) :
    let B : Finset ℤ := Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
    ((a, b), (c, d)) ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) := by
  simp only [Finset.mem_product]
  exact ⟨⟨int_mem_Icc_sqrt_of_sq_le a (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]),
    int_mem_Icc_sqrt_of_sq_le b (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])⟩,
    ⟨int_mem_Icc_sqrt_of_sq_le c (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]),
    int_mem_Icc_sqrt_of_sq_le d (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩⟩

/-- Exact membership characterization of `fourSquareReps n`. -/
theorem mem_fourSquareReps_iff {n : ℕ} {q : ℤ × ℤ × ℤ × ℤ} :
    q ∈ fourSquareReps n ↔
      let (a, b, c, d) := q
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
  rcases q with ⟨a₀, b₀, c₀, d₀⟩
  simp only [fourSquareReps, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, fun h => ⟨((a₀, b₀), (c₀, d₀)), ⟨four_sq_mem_box h, h⟩, rfl⟩⟩
  rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨_, heq⟩, hpair⟩
  simp only [Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl, rfl, rfl⟩
  exact heq

/-- Jacobi's four-square counting function
`r₄(n) = #{(a, b, c, d) ∈ ℤ⁴ | a² + b² + c² + d² = n}`. -/
@[expose] def fourSquareCount (n : ℕ) : ℕ :=
  (fourSquareReps n).card

/-- Base value `r₄(0) = 1`. -/
theorem fourSquareCount_zero : fourSquareCount 0 = 1 := by
  decide

end

private def hurwitzNormBox (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n) : ℤ)

private def hurwitzNormSet (n : ℕ) : Finset HurwitzQuat :=
  (((hurwitzNormBox n ×ˢ hurwitzNormBox n) ×ˢ (hurwitzNormBox n ×ˢ hurwitzNormBox n)).filter
    fun ((s, x), (y, z)) =>
      s % 2 = x % 2 ∧ s % 2 = y % 2 ∧ s % 2 = z % 2 ∧
      s ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 4 * (n : ℤ)).attach.image
    fun ⟨((s, x), (y, z)), ht⟩ =>
      ⟨s, x, y, z,
        (Finset.mem_filter.mp ht).right.left,
        (Finset.mem_filter.mp ht).right.right.left,
        (Finset.mem_filter.mp ht).right.right.right.left⟩

private theorem mem_hurwitzNormSet_iff {n : ℕ} {q : HurwitzQuat} :
    q ∈ hurwitzNormSet n ↔ hurwitzNorm q = n := by
  simp only [hurwitzNormSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨s, x⟩, ⟨y, z⟩⟩, ⟨_, hx, hy, hz, hsum⟩, rfl⟩
    have h4 := four_mul_hurwitzNorm ⟨s, x, y, z, hx, hy, hz⟩
    exact_mod_cast (by linarith only [h4, hsum] : (hurwitzNorm ⟨s, x, y, z, hx, hy, hz⟩ : ℤ) = n)
  · intro hn
    have h4 := four_mul_hurwitzNorm q
    rw [hn] at h4
    have h4c : q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 = ((4 * n : ℕ) : ℤ) := by
      push_cast
      linarith only [h4]
    exact ⟨((q.s, q.x), (q.y, q.z)),
      ⟨four_sq_mem_box h4c, q.hx, q.hy, q.hz, h4.symm⟩, HurwitzQuat.ext rfl rfl rfl rfl⟩

private theorem card_hurwitzNormSet_one : (hurwitzNormSet 1).card = 24 := by
  have heq : hurwitzNormSet 1 = hurwitzUnits := by
    ext q
    rw [mem_hurwitzNormSet_iff, card_hurwitzUnits_and_mem.right]
  rw [heq, card_hurwitzUnits_and_mem.left]

private theorem hurwitz_lipschitz_coords {q : HurwitzQuat} (hev : q.s % 2 = 0) :
    ∃ a b c d : ℤ, q.s = 2 * a ∧ q.x = 2 * b ∧ q.y = 2 * c ∧ q.z = 2 * d ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (hurwitzNorm q : ℤ) := by
  have h4 := four_mul_hurwitzNorm q
  have hpar : _ ∧ _ ∧ _ := ⟨q.hx, q.hy, q.hz⟩
  have hs : q.s = 2 * (q.s / 2) := by omega
  have hx : q.x = 2 * (q.x / 2) := by omega
  have hy : q.y = 2 * (q.y / 2) := by omega
  have hz : q.z = 2 * (q.z / 2) := by omega
  refine ⟨q.s / 2, q.x / 2, q.y / 2, q.z / 2, hs, hx, hy, hz, ?_⟩
  have hmul : 4 * ((q.s / 2) ^ 2 + (q.x / 2) ^ 2 + (q.y / 2) ^ 2 + (q.z / 2) ^ 2) =
      4 * (hurwitzNorm q : ℤ) := by
    conv_rhs => rw [h4, hs, hx, hy, hz]
    ring
  linarith only [hmul]

private theorem card_lipschitz_eq_fourSquareCount (n : ℕ) :
    ((hurwitzNormSet n).filter fun q => q.s % 2 = 0).card = fourSquareCount n := by
  symm
  refine Finset.card_bij (fun (a, b, c, d) _ =>
    ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩) ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ ht
    rw [mem_fourSquareReps_iff] at ht
    rw [Finset.mem_filter, mem_hurwitzNormSet_iff]
    refine ⟨?_, Int.mul_emod_right 2 a⟩
    have h4 := four_mul_hurwitzNorm ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩
    exact_mod_cast (by linarith only [h4, ht] :
      (hurwitzNorm ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩ : ℤ) = n)
  · rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq
    have hcs : _ ∧ _ ∧ _ ∧ _ := ⟨congrArg HurwitzQuat.s heq, congrArg HurwitzQuat.x heq,
      congrArg HurwitzQuat.y heq, congrArg HurwitzQuat.z heq⟩
    dsimp only at hcs
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro q hq
    obtain ⟨hn, hev⟩ := Finset.mem_filter.mp hq
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum⟩ := hurwitz_lipschitz_coords hev
    exact ⟨(a, b, c, d), mem_fourSquareReps_iff.mpr (mem_hurwitzNormSet_iff.mp hn ▸ hsum),
      HurwitzQuat.ext ha.symm hb.symm hc.symm hd.symm⟩

/-! ### Odd-norm Lipschitz ratio (`3 : 1`) and factor-of-`2` invariance -/

private theorem hurwitz_ne_zero_of_norm_ne_zero {q : HurwitzQuat} (h : hurwitzNorm q ≠ 0) :
    q ≠ 0 := fun h0 => h ((hurwitzNorm_eq_zero_iff q).mpr h0)

private theorem hurwitz_unit_ne_zero {u : HurwitzQuat} (hu : u ∈ hurwitzUnits) : u ≠ 0 :=
  hurwitz_ne_zero_of_norm_ne_zero (((card_hurwitzUnits_and_mem.right u).mp hu).symm ▸ one_ne_zero)

private theorem hurwitz_unit_mul_mem {u v : HurwitzQuat} (hu : u ∈ hurwitzUnits)
    (hv : v ∈ hurwitzUnits) : u * v ∈ hurwitzUnits := by
  rw [card_hurwitzUnits_and_mem.right] at hu hv ⊢
  rw [hurwitzNorm_mul, hu, hv, mul_one]

private theorem hurwitz_unit_conj_mem {u : HurwitzQuat} (hu : u ∈ hurwitzUnits) :
    hurwitzConj u ∈ hurwitzUnits := by
  rw [card_hurwitzUnits_and_mem.right] at hu ⊢
  rw [hurwitzNorm_conj, hu]

private theorem hurwitz_unit_mul_conj {u : HurwitzQuat} (hu : u ∈ hurwitzUnits) :
    u * hurwitzConj u = 1 := by
  rw [hurwitz_mul_conj, (card_hurwitzUnits_and_mem.right u).mp hu, Nat.cast_one]

private theorem hurwitz_unit_conj_mul {u : HurwitzQuat} (hu : u ∈ hurwitzUnits) :
    hurwitzConj u * u = 1 := by
  rw [hurwitz_conj_mul, (card_hurwitzUnits_and_mem.right u).mp hu, Nat.cast_one]

private theorem card_units_making_lipschitz_of_odd {u : ℕ} (hu : Odd u) {q : HurwitzQuat}
    (hq : hurwitzNorm q = u) :
    (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card = 8 := by
  -- Phase 1: When `p` is already Lipschitz of odd norm, `p * v` is Lipschitz iff `v` is Lipschitz.
  have hlip_case : ∀ p : HurwitzQuat, hurwitzNorm p = u → p.s % 2 = 0 →
      (hurwitzUnits.filter fun v => (p * v).s % 2 = 0).card = 8 := by
    intro p hp hp_ev
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum_sq⟩ := hurwitz_lipschitz_coords hp_ev
    rw [hp] at hsum_sq
    have hsum_odd : (a + b + c + d) % 2 = 1 := by
      have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨(by exact_mod_cast Nat.odd_iff.mp hu : (u : ℤ) % 2 = 1),
        Int.sq_emod_two a, Int.sq_emod_two b, Int.sq_emod_two c, Int.sq_emod_two d⟩
      omega
    rw [← card_hurwitzUnits_even]
    congr 1
    refine Finset.filter_congr fun v _ => ?_
    have hmul_s := (two_mul_hurwitzMul p v).left
    rw [ha, hb, hc, hd] at hmul_s
    have hdiv := fun t : ℤ => Int.mul_ediv_add_emod t 2
    have hcomb : 2 * ((p * v).s - (a + b + c + d) * (v.s % 2)) =
        4 * (a * (v.s / 2) - b * (v.x / 2) - c * (v.y / 2) - d * (v.z / 2) -
          (b + c + d) * (v.s % 2)) := by
      linear_combination hmul_s - 2 * a * hdiv v.s + 2 * b * hdiv v.x +
        2 * c * hdiv v.y + 2 * d * hdiv v.z + 2 * b * v.hx + 2 * c * v.hy + 2 * d * v.hz
    rcases (by omega : v.s % 2 = 0 ∨ v.s % 2 = 1) with hr | hr <;> rw [hr] at hcomb ⊢ <;> omega
  -- Phase 2: Any half-integer `q` becomes Lipschitz after right-multiplying by a suitable unit `w`.
  by_cases hq_ev : q.s % 2 = 0
  · exact hlip_case q hq hq_ev
  · have hq_odd : q.s % 2 = 1 := by omega
    let sgn (t : ℤ) : ℤ := if t % 4 = q.s % 4 then -1 else 1
    have hsgn : ∀ t : ℤ, sgn t % 2 = 1 ∧ sgn t ^ 2 = 1 := fun t => by
      dsimp only [sgn]
      split_ifs <;> decide
    set w : HurwitzQuat := ⟨1, sgn q.x, sgn q.y, sgn q.z,
      (hsgn q.x).left.symm, (hsgn q.y).left.symm, (hsgn q.z).left.symm⟩
    have hw_norm : hurwitzNorm w = 1 := by
      have h4 := four_mul_hurwitzNorm w
      dsimp only [w] at h4
      have : (hurwitzNorm w : ℤ) = 1 := by
        linarith only [h4, (hsgn q.x).right, (hsgn q.y).right, (hsgn q.z).right]
      exact_mod_cast this
    have hw_mem : w ∈ hurwitzUnits := (card_hurwitzUnits_and_mem.right w).mpr hw_norm
    have hqw_ev : (q * w).s % 2 = 0 := by
      have hs := (two_mul_hurwitzMul q w).left
      simp only [w, mul_one] at hs ⊢
      have hmod4 : ∀ t : ℤ, t % 2 = 1 → (t * sgn t) % 4 = (-q.s) % 4 := fun t ht => by
        dsimp only [sgn]
        split_ifs <;> omega
      have : _ ∧ _ ∧ _ := ⟨hmod4 q.x (q.hx.symm.trans hq_odd),
        hmod4 q.y (q.hy.symm.trans hq_odd), hmod4 q.z (q.hz.symm.trans hq_odd)⟩
      omega
    have hbij : (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card =
        (hurwitzUnits.filter fun v => ((q * w) * v).s % 2 = 0).card := by
      refine Finset.card_bij' (fun v _ => hurwitzConj w * v) (fun v _ => w * v) ?_
        (fun v hv => Finset.mem_filter.mpr
          ⟨hurwitz_unit_mul_mem hw_mem (Finset.mem_filter.mp hv).1,
            mul_assoc q w v ▸ (Finset.mem_filter.mp hv).2⟩)
        (fun v _ => by rw [← mul_assoc, hurwitz_unit_mul_conj hw_mem, one_mul])
        (fun v _ => by rw [← mul_assoc, hurwitz_unit_conj_mul hw_mem, one_mul])
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hurwitz_unit_mul_mem (hurwitz_unit_conj_mem hw_mem) hv.left, ?_⟩
      rw [mul_assoc, ← mul_assoc w, hurwitz_unit_mul_conj hw_mem, one_mul]
      exact hv.right
    exact hbij.trans (hlip_case (q * w) (by rw [hurwitzNorm_mul, hq, hw_norm, mul_one]) hqw_ev)

private theorem card_hurwitzNormSet_odd_eq_three_mul {u : ℕ} (hu : Odd u) :
    (hurwitzNormSet u).card = 3 * fourSquareCount u := by
  -- Double-count pairs `(q, v) ∈ hurwitzNormSet u × hurwitzUnits` with `q * v` Lipschitz.
  set P : Finset (HurwitzQuat × HurwitzQuat) :=
    (hurwitzNormSet u ×ˢ hurwitzUnits).filter fun p => (p.fst * p.snd).s % 2 = 0
  have hway1 : P.card = 24 * fourSquareCount u := by
    have hbij : P.card =
        (((hurwitzNormSet u).filter fun q => q.s % 2 = 0) ×ˢ hurwitzUnits).card := by
      refine Finset.card_bij (fun p _ => (p.fst * p.snd, p.snd)) ?_ ?_ ?_
      · rintro ⟨q, v⟩ hp
        simp only [P, Finset.mem_filter, Finset.mem_product, mem_hurwitzNormSet_iff] at hp ⊢
        have hv := (card_hurwitzUnits_and_mem.right v).mp hp.1.2
        exact ⟨⟨by rw [hurwitzNorm_mul, hp.1.1, hv, mul_one], hp.2⟩, hp.1.2⟩
      · rintro ⟨q₁, v₁⟩ hp₁ ⟨q₂, v₂⟩ _ heq
        rcases Prod.mk.inj heq with ⟨hmul, rfl⟩
        have hv₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
        exact Prod.ext (hurwitz_mul_right_cancel (hurwitz_unit_ne_zero hv₁) hmul) rfl
      · rintro ⟨q, v⟩ hr
        simp only [Finset.mem_product, Finset.mem_filter, mem_hurwitzNormSet_iff] at hr
        have hv := (card_hurwitzUnits_and_mem.right v).mp hr.2
        refine ⟨(q * hurwitzConj v, v), ?_,
          Prod.ext (by rw [mul_assoc, hurwitz_unit_conj_mul hr.2, mul_one]) rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, mem_hurwitzNormSet_iff, mul_assoc,
          hurwitz_unit_conj_mul hr.2, mul_one]
        exact ⟨⟨by rw [hurwitzNorm_mul, hurwitzNorm_conj, hr.1.1, hv, mul_one], hr.2⟩, hr.1.2⟩
    rw [hbij, Finset.card_product, card_lipschitz_eq_fourSquareCount,
      card_hurwitzUnits_and_mem.left, mul_comm]
  have hway2 : P.card = 8 * (hurwitzNormSet u).card := by
    rw [Finset.card_filter, Finset.sum_product,
      Finset.sum_congr rfl fun q hq => (Finset.card_filter _ _).symm.trans
        (card_units_making_lipschitz_of_odd hu (mem_hurwitzNormSet_iff.mp hq)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private theorem hurwitz_even_of_norm_two_mul {m : ℕ} {q : HurwitzQuat}
    (hn : hurwitzNorm q = 2 * m) : q.s % 2 = 0 := by
  have h4 := four_mul_hurwitzNorm q
  rw [hn] at h4
  by_contra hne
  have hodd : q.s % 2 = 1 := by omega
  have hsq8 : ∀ t : ℤ, t % 2 = 1 → t ^ 2 % 8 = 1 := fun t ht => by
    have : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
    rw [sq, Int.mul_emod]
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have : _ ∧ _ ∧ _ ∧ _ := ⟨hsq8 q.s hodd, hsq8 q.x (q.hx.symm.trans hodd),
    hsq8 q.y (q.hy.symm.trans hodd), hsq8 q.z (q.hz.symm.trans hodd)⟩
  omega

private theorem fourSquareCount_two_mul_eq_card_hurwitzNormSet (m : ℕ) :
    fourSquareCount (2 * m) = (hurwitzNormSet (2 * m)).card := by
  rw [← card_lipschitz_eq_fourSquareCount (2 * m), Finset.filter_true_of_mem
    fun _ hq => hurwitz_even_of_norm_two_mul (mem_hurwitzNormSet_iff.mp hq)]

private theorem card_hurwitzNormSet_two_mul (m : ℕ) :
    (hurwitzNormSet (2 * m)).card = (hurwitzNormSet m).card := by
  -- Right multiplication by `1 + 𝐢` (norm `2`) bijects `hurwitzNormSet m` to `hurwitzNormSet (2m)`.
  set pi2 : HurwitzQuat := ⟨2, 2, 0, 0, rfl, rfl, rfl⟩
  have hpi2_norm : hurwitzNorm pi2 = 2 := by decide
  symm
  refine Finset.card_bij (fun q _ => q * pi2) ?_ ?_ ?_
  · intro q hq
    rw [mem_hurwitzNormSet_iff] at hq ⊢
    rw [hurwitzNorm_mul, hq, hpi2_norm, mul_comm]
  · exact fun _ _ _ _ h =>
      hurwitz_mul_right_cancel (hurwitz_ne_zero_of_norm_ne_zero (by omega)) h
  · intro q' hq'
    have hn' := mem_hurwitzNormSet_iff.mp hq'
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum_sq⟩ :=
      hurwitz_lipschitz_coords (hurwitz_even_of_norm_two_mul hn')
    rw [hn'] at hsum_sq
    have hpar : (a + b + c + d) % 2 = 0 := by
      have : _ ∧ _ ∧ _ ∧ _ := ⟨Int.sq_emod_two a, Int.sq_emod_two b,
        Int.sq_emod_two c, Int.sq_emod_two d⟩
      omega
    set q : HurwitzQuat := ⟨a + b, b - a, c - d, c + d, by omega, by omega, by omega⟩
    have hmul : q * pi2 = q' := by
      obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul q pi2
      dsimp only [q, pi2] at hs hx hy hz
      exact HurwitzQuat.ext (by linarith only [hs, ha]) (by linarith only [hx, hb])
        (by linarith only [hy, hc]) (by linarith only [hz, hd])
    have hq_norm : hurwitzNorm q = m := by
      have h2 := hurwitzNorm_mul q pi2
      rw [hmul, hn', hpi2_norm] at h2
      omega
    exact ⟨q, mem_hurwitzNormSet_iff.mpr hq_norm, hmul⟩

private theorem card_hurwitzNormSet_two_pow_mul (k u : ℕ) :
    (hurwitzNormSet (2 ^ k * u)).card = (hurwitzNormSet u).card := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ', mul_assoc, card_hurwitzNormSet_two_mul _, ih]

/-! ### Prime-power recurrence and divisor-sum formula for odd norms -/

/-- Shared right-multiple count: among elements of norm `m * p^n` (with `p ∤ m`), those divisible
on the right by an element `c` of norm `p^k` biject with `hurwitzNormSet (m * p^(n - k))` when
`k ≤ n` and form the empty set when `n < k`. -/
private theorem card_hurwitzNormSet_right_mul_filter {p m n k : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    {c : HurwitzQuat} (hc_norm : hurwitzNorm c = p ^ k)
    (P : HurwitzQuat → Prop) [DecidablePred P] (hP : ∀ q, P q ↔ ∃ r : HurwitzQuat, q = r * c) :
    ((hurwitzNormSet (m * p ^ n)).filter P).card =
      if k ≤ n then (hurwitzNormSet (m * p ^ (n - k))).card else 0 := by
  have hc_ne : c ≠ 0 := hurwitz_ne_zero_of_norm_ne_zero (hc_norm.symm ▸ pow_ne_zero k hp.ne_zero)
  split_ifs with hkn
  · have hpow : m * p ^ n = (m * p ^ (n - k)) * p ^ k := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
    symm
    refine Finset.card_bij (fun r _ => r * c) ?_
      (fun _ _ _ _ h => hurwitz_mul_right_cancel hc_ne h) ?_
    · intro r hr
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hP]
      exact ⟨by rw [hurwitzNorm_mul, mem_hurwitzNormSet_iff.mp hr, hc_norm, hpow], ⟨r, rfl⟩⟩
    · intro q hq
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hP] at hq
      obtain ⟨hqn, r, rfl⟩ := hq
      rw [hurwitzNorm_mul, hc_norm, hpow] at hqn
      exact ⟨r, mem_hurwitzNormSet_iff.mpr (Nat.mul_right_cancel (pow_pos hp.pos k) hqn), rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq hPq
    obtain ⟨r, rfl⟩ := (hP q).mp hPq
    have hqn := mem_hurwitzNormSet_iff.mp hq
    rw [hurwitzNorm_mul, hc_norm, show p ^ k = p ^ (k - n) * p ^ n by
      rw [← pow_add, Nat.sub_add_cancel (by omega)], ← mul_assoc] at hqn
    exact hpm (dvd_trans (dvd_pow_self p (by omega : k - n ≠ 0))
      ⟨hurwitzNorm r, ((mul_comm _ _).trans (Nat.mul_right_cancel (pow_pos hp.pos n) hqn)).symm⟩)

section PrimePowerRecurrence

variable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ca cb : ZMod p} (hcab : ca ^ 2 + cb ^ 2 = -1)

private theorem card_hurwitzNormSet_div_step {m : ℕ} (hpm : ¬ p ∣ m) (t : ℕ) :
    ((hurwitzNormSet (m * p ^ t)).filter
      fun q => hurwitzPhi hp hp2 hcab q = 0).card =
    if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 :=
  card_hurwitzNormSet_right_mul_filter hp hpm (hurwitzNorm_natCast p) _ fun q =>
    (hurwitzPhi_eq_zero_iff hp hp2 hcab q).trans
      (exists_congr fun r => by rw [(Nat.cast_commute p r).eq])

private theorem card_hurwitzNormSet_prim_fiber {m : ℕ} (hpm : ¬ p ∣ m)
    {π : HurwitzQuat} (hπ_norm : hurwitzNorm π = p) (t : ℕ) (ht1 : 1 ≤ t) :
    ((hurwitzNormSet (m * p ^ (t - 1))).filter
      fun r => hurwitzPhi hp hp2 hcab (r * π) ≠ 0).card =
    (hurwitzNormSet (m * p ^ (t - 1))).card -
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := hurwitzNormSet (m * p ^ (t - 1)))
    (p := fun r => hurwitzPhi hp hp2 hcab (r * π) = 0)
  have hbad_card : ((hurwitzNormSet (m * p ^ (t - 1))).filter
      fun r => hurwitzPhi hp hp2 hcab (r * π) = 0).card =
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 := by
    have hbad := card_hurwitzNormSet_right_mul_filter hp hpm (n := t - 1) (k := 1)
      (show hurwitzNorm (hurwitzConj π) = p ^ 1 by rw [hurwitzNorm_conj, hπ_norm, pow_one])
      (fun r => hurwitzPhi hp hp2 hcab (r * π) = 0) fun r => by
        rw [hurwitzPhi_eq_zero_iff hp hp2 hcab]
        refine ⟨?_, fun ⟨r₂, hr₂⟩ => ⟨r₂, by
          rw [hr₂, mul_assoc, hurwitz_conj_mul, hπ_norm, (Nat.cast_commute p r₂).eq]⟩⟩
        rintro ⟨r₂, hr₂⟩
        refine ⟨r₂, hurwitz_mul_right_cancel (hurwitz_natCast_ne_zero hp.ne_zero) ?_⟩
        conv_lhs => rw [← hπ_norm, ← hurwitz_mul_conj]
        rw [← mul_assoc, hr₂, mul_assoc, (Nat.cast_commute p _).eq]
    rw [hbad]
    by_cases ht2 : 2 ≤ t
    · rw [ite_eq_left (by omega), ite_eq_left ht2, show t - 1 - 1 = t - 2 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right ht2]
  rw [show ((hurwitzNormSet (m * p ^ (t - 1))).filter
      fun a => ¬ hurwitzPhi hp hp2 hcab (a * π) = 0) =
      ((hurwitzNormSet (m * p ^ (t - 1))).filter
        fun r => hurwitzPhi hp hp2 hcab (r * π) ≠ 0) from
    Finset.filter_congr fun _ _ => Iff.rfl] at hsplit
  omega

private theorem card_hurwitzNormSet_prim_step {m : ℕ} (hpm : ¬ p ∣ m)
    (π : Option (ZMod p) → HurwitzQuat) (hπ_norm : ∀ ℓ, hurwitzNorm (π ℓ) = p)
    (hπ_gen : ∀ ℓ q, Matrix.mulVec (hurwitzPhi hp hp2 hcab q) (lineVec ℓ) = 0 ↔
      ∃ r : HurwitzQuat, q = r * π ℓ) (t : ℕ) (ht1 : 1 ≤ t) :
    ((hurwitzNormSet (m * p ^ t)).filter
      fun q => hurwitzPhi hp hp2 hcab q ≠ 0).card =
    (p + 1) * ((hurwitzNormSet (m * p ^ (t - 1))).card -
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hπ_ne : ∀ ℓ, π ℓ ≠ 0 := fun ℓ =>
    hurwitz_ne_zero_of_norm_ne_zero (hπ_norm ℓ ▸ hp.ne_zero)
  have hdet0 : ∀ q, p ∣ hurwitzNorm q → Matrix.det (hurwitzPhi hp hp2 hcab q) = 0 := fun q h =>
    (hurwitzPhi_det hp hp2 hcab q).trans ((ZMod.natCast_eq_zero_iff _ p).mpr h)
  have hpow : m * p ^ t = (m * p ^ (t - 1)) * p := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel ht1]
  let fiber (ℓ : Option (ZMod p)) :=
    ((hurwitzNormSet (m * p ^ (t - 1))).filter fun r => hurwitzPhi hp hp2 hcab (r * π ℓ) ≠ 0).image
      fun r => r * π ℓ
  -- Phase 1: Decompose primitive elements by their unique kernel line `ℓ : Option (ZMod p)`.
  have hpart : ((hurwitzNormSet (m * p ^ t)).filter fun q => hurwitzPhi hp hp2 hcab q ≠ 0) =
      (Finset.univ : Finset (Option (ZMod p))).biUnion fiber := by
    ext q
    rw [Finset.mem_filter, mem_hurwitzNormSet_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hqn, hphi_ne⟩
      obtain ⟨ℓ, hℓ, _⟩ := existsUnique_lineVec_kernel hp hphi_ne
        (hdet0 q (hqn ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m))
      obtain ⟨r, rfl⟩ := (hπ_gen ℓ q).mp hℓ
      rw [hurwitzNorm_mul, hπ_norm ℓ, hpow] at hqn
      refine ⟨ℓ, Finset.mem_univ ℓ, Finset.mem_image.mpr ⟨r, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr
        ⟨mem_hurwitzNormSet_iff.mpr (Nat.mul_right_cancel hp.pos hqn), hphi_ne⟩
    · rintro ⟨ℓ, _, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
      obtain ⟨hrn, hphi_ne⟩ := Finset.mem_filter.mp hr
      exact ⟨by rw [hurwitzNorm_mul, mem_hurwitzNormSet_iff.mp hrn, hπ_norm ℓ, hpow], hphi_ne⟩
  -- Phase 2: Fibers over distinct lines are pairwise disjoint and each has the same cardinality.
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Option (ZMod p)))) fiber := by
    intro ℓ₁ _ ℓ₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
    rcases Finset.mem_image.mp hq₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨r₂, _, heq⟩
    obtain ⟨_, _, huniq⟩ := existsUnique_lineVec_kernel hp (Finset.mem_filter.mp hr₁).right
      (hdet0 _ ⟨hurwitzNorm r₁, (hurwitzNorm_mul r₁ (π ℓ₁)).trans (by rw [hπ_norm ℓ₁, mul_comm])⟩)
    exact hne ((huniq ℓ₁ ((hπ_gen ℓ₁ _).mpr ⟨r₁, rfl⟩)).trans
      (huniq ℓ₂ ((hπ_gen ℓ₂ _).mpr ⟨r₂, heq.symm⟩)).symm)
  rw [hpart, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun ℓ _ => (Finset.card_image_of_injective _
      fun _ _ h => hurwitz_mul_right_cancel (hπ_ne ℓ) h).trans
      (card_hurwitzNormSet_prim_fiber hp hp2 hcab hpm (hπ_norm ℓ) t ht1),
    Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, smul_eq_mul]

end PrimePowerRecurrence

private theorem card_hurwitzNormSet_mul_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℕ} (hpm : ¬ p ∣ m) :
    (∀ t : ℕ, 1 ≤ t →
      (hurwitzNormSet (m * p ^ t)).card =
        (if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0) +
        (p + 1) * ((hurwitzNormSet (m * p ^ (t - 1))).card -
          if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0)) ∧
    ∀ t : ℕ, (hurwitzNormSet (m * p ^ t)).card ≤ (hurwitzNormSet (m * p ^ (t + 1))).card := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ca, cb, hcab⟩ := ZMod.sq_add_sq p (-1)
  have hex_gen := fun ℓ => exists_prime_ideal_gen hp hp2 hcab ℓ
  let π : Option (ZMod p) → HurwitzQuat := fun ℓ => Classical.choose (hex_gen ℓ)
  have hπ_norm : ∀ ℓ, hurwitzNorm (π ℓ) = p := fun ℓ => (Classical.choose_spec (hex_gen ℓ)).left
  have hπ_gen : ∀ ℓ q, Matrix.mulVec (hurwitzPhi hp hp2 hcab q) (lineVec ℓ) = 0 ↔
      ∃ r : HurwitzQuat, q = r * π ℓ := fun ℓ => (Classical.choose_spec (hex_gen ℓ)).right
  constructor
  · intro t ht1
    rw [← card_hurwitzNormSet_prim_step hp hp2 hcab hpm π hπ_norm hπ_gen t ht1,
      ← card_hurwitzNormSet_div_step hp hp2 hcab hpm t]
    exact (Finset.card_filter_add_card_filter_not (s := hurwitzNormSet (m * p ^ t))
      (p := fun q => hurwitzPhi hp hp2 hcab q = 0)).symm
  · intro t
    have hne : π none ≠ 0 := hurwitz_ne_zero_of_norm_ne_zero ((hπ_norm none).symm ▸ hp.ne_zero)
    rw [← Finset.card_image_of_injective (hurwitzNormSet (m * p ^ t))
      (fun _ _ h => hurwitz_mul_right_cancel hne h)]
    refine Finset.card_le_card fun q hq => ?_
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    rw [mem_hurwitzNormSet_iff] at hr ⊢
    rw [hurwitzNorm_mul, hr, hπ_norm none, pow_succ, mul_assoc]

private theorem card_hurwitzNormSet_mul_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℕ} (hpm : ¬ p ∣ m) (k : ℕ) :
    (hurwitzNormSet (m * p ^ k)).card =
      (hurwitzNormSet m).card * ∑ j ∈ Finset.range (k + 1), p ^ j := by
  obtain ⟨hstep, hle_prev⟩ := card_hurwitzNormSet_mul_prime_pow_rec hp hp2 hpm
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp only [pow_zero, mul_one, Nat.zero_add, Finset.sum_range_one]
    | 1 =>
      have h1 := hstep 1 le_rfl
      rw [ite_eq_right (by decide : ¬ 2 ≤ 1), zero_add, Nat.sub_zero, Nat.sub_self, pow_zero,
        mul_one] at h1
      rw [h1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_comm, add_comm]
    | k' + 2 =>
      have h2 := hstep (k' + 2) (by omega)
      rw [ite_eq_left (by omega : 2 ≤ k' + 2), show k' + 2 - 1 = k' + 1 by omega,
        Nat.add_sub_cancel] at h2
      have ih1 := ih (k' + 1) (by omega)
      have ih0 := ih k' (by omega)
      have hsum_rec : (p + 1) * ∑ j ∈ Finset.range (k' + 2), p ^ j =
          (∑ j ∈ Finset.range (k' + 3), p ^ j) + p * ∑ j ∈ Finset.range (k' + 1), p ^ j := by
        rw [Finset.sum_range_succ _ (k' + 2), Finset.sum_range_succ _ (k' + 1), pow_succ']
        ring
      zify [hle_prev k'] at h2
      zify at ih1 ih0 hsum_rec ⊢
      linear_combination h2 + ((p : ℤ) + 1) * ih1 - (p : ℤ) * ih0 +
        ((hurwitzNormSet m).card : ℤ) * hsum_rec

private theorem sum_Icc_dvd_eq_sigma_one (n : ℕ) :
    ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), d = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  congr 1

private theorem card_hurwitzNormSet_odd {u : ℕ} (hu : Odd u) :
    (hurwitzNormSet u).card = 24 * ArithmeticFunction.sigma 1 u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have hu0 : u ≠ 0 := hu.pos.ne'
    by_cases hu1 : u = 1
    · rw [hu1, card_hurwitzNormSet_one, ArithmeticFunction.sigma_one, mul_one]
    · set p := u.minFac
      have hp : p.Prime := Nat.minFac_prime hu1
      set k := u.factorization p
      set m := ordCompl[p] u
      have hsplit : u = m * p ^ k :=
        (Nat.ordProj_mul_ordCompl_eq_self u p).symm.trans (mul_comm _ _)
      have hk1 : 1 ≤ k := (hp.dvd_iff_one_le_factorization hu0).mp (Nat.minFac_dvd u)
      have hm_lt : m < u := by
        have hm_pos : 0 < m := Nat.ordCompl_pos p hu0
        have := le_trans hp.two_le (Nat.le_self_pow (by omega : k ≠ 0) p)
        nlinarith only [hsplit, hm_pos, this]
      have hp2 : p ≠ 2 := fun h2 =>
        Nat.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr (h2 ▸ Nat.minFac_dvd u))
      rw [hsplit, card_hurwitzNormSet_mul_prime_pow hp hp2 (Nat.not_dvd_ordCompl hp hu0) k,
        ih m hm_lt (hu.of_dvd_nat (Nat.ordCompl_dvd u p)),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          ((Nat.coprime_ordCompl hp hu0).symm.pow_right k),
        ArithmeticFunction.sigma_one_apply_prime_pow hp, mul_assoc]

private theorem sum_div_not_four_dvd_two_pow_mul_odd {k u : ℕ} (hk : 1 ≤ k) (hu : Odd u) :
    ∑ d ∈ (Finset.Icc 1 (2 ^ k * u)).filter (fun d => d ∣ 2 ^ k * u ∧ ¬ 4 ∣ d), d =
      3 * ArithmeticFunction.sigma 1 u := by
  -- Split divisors of `2^k * u` not divisible by `4` into odd divisors `S_odd` and `2 * S_odd`.
  have h2u : ¬ 2 ∣ u := mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hu)
  have hpos : 0 < 2 ^ k * u := Nat.mul_pos (pow_pos (by decide) k) hu.pos
  have hcop2 : ∀ n m, ¬ 2 ∣ n → n ∣ 2 ^ m * u → n ∣ u := fun n m hn hd =>
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm.pow_right m).dvd_of_dvd_mul_left hd
  set S_odd := (Finset.Icc 1 u).filter (· ∣ u)
  set S_even := S_odd.image (2 * ·)
  have hdisj : Disjoint S_odd S_even := Finset.disjoint_left.mpr fun d hd1 hd2 => by
    rcases Finset.mem_image.mp hd2 with ⟨a, _, rfl⟩
    exact h2u (dvd_trans (dvd_mul_right 2 a) (Finset.mem_filter.mp hd1).right)
  have hunion : (Finset.Icc 1 (2 ^ k * u)).filter (fun d => d ∣ 2 ^ k * u ∧ ¬ 4 ∣ d) =
      S_odd ∪ S_even := by
    ext d
    simp only [S_odd, S_even, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdvd, hnd4⟩
      by_cases h2d : 2 ∣ d
      · rcases h2d with ⟨a, rfl⟩
        have h2a : ¬ 2 ∣ a := fun ⟨b, hb⟩ => hnd4 ⟨b, by omega⟩
        have ha_dvd_half : a ∣ 2 ^ (k - 1) * u := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp
          (by rwa [show 2 ^ k * u = 2 * (2 ^ (k - 1) * u) by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]] at hdvd)
        have hau : a ∣ u := hcop2 a (k - 1) h2a ha_dvd_half
        exact Or.inr ⟨a, ⟨⟨Nat.pos_of_dvd_of_pos hau hu.pos, Nat.le_of_dvd hu.pos hau⟩, hau⟩, rfl⟩
      · have hdu : d ∣ u := hcop2 d k h2d hdvd
        exact Or.inl ⟨⟨hd1, Nat.le_of_dvd hu.pos hdu⟩, hdu⟩
    · rintro (⟨⟨hd1, _⟩, hdu⟩ | ⟨a, ⟨⟨ha1, _⟩, hau⟩, rfl⟩)
      · have hdvd : d ∣ 2 ^ k * u := dvd_mul_of_dvd_right hdu _
        exact ⟨⟨hd1, Nat.le_of_dvd hpos hdvd⟩, hdvd,
          fun h4 => h2u (dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hdu)⟩
      · have hdvd : 2 * a ∣ 2 ^ k * u := mul_dvd_mul (dvd_pow_self 2 (by omega)) hau
        exact ⟨⟨by omega, Nat.le_of_dvd hpos hdvd⟩, hdvd,
          fun ⟨t, ht⟩ => h2u (dvd_trans ⟨t, by omega⟩ hau)⟩
  rw [hunion, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => by omega), ← Finset.mul_sum, sum_Icc_dvd_eq_sigma_one]
  ring

/-! ### Jacobi's exact four-square theorem and corollaries -/

public section

/-- Odd corollary: `r₄(n) = 8 σ₁(n)` for every odd `n`. -/
theorem fourSquareCount_odd {n : ℕ} (hn : Odd n) :
    fourSquareCount n = 8 * ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), d := by
  have h1 := card_hurwitzNormSet_odd_eq_three_mul hn
  have h2 := card_hurwitzNormSet_odd hn
  rw [sum_Icc_dvd_eq_sigma_one]
  omega

/-- Even corollary: `r₄(2^k · u) = 24 σ₁(u)` for every `k ≥ 1` and odd `u` (in particular
`r₄(2^k) = 24` for all `k ≥ 1`). -/
theorem fourSquareCount_two_pow_mul_odd {k u : ℕ} (hk : 1 ≤ k) (hu : Odd u) :
    fourSquareCount (2 ^ k * u) = 24 * ∑ d ∈ (Finset.Icc 1 u).filter (· ∣ u), d := by
  have h2pow : 2 ^ k * u = 2 * (2 ^ (k - 1) * u) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  rw [sum_Icc_dvd_eq_sigma_one, h2pow, fourSquareCount_two_mul_eq_card_hurwitzNormSet _, ← h2pow,
    card_hurwitzNormSet_two_pow_mul k u, card_hurwitzNormSet_odd hu]

/-- **Jacobi's (1829) Exact Four-Square Counting Theorem:** for every `n ≥ 1`,
`r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d`. -/
theorem jacobi_fourSquareCount {n : ℕ} (hn : 1 ≤ n) :
    fourSquareCount n = 8 * ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ ¬ 4 ∣ d), d := by
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, one_mul, fourSquareCount_odd hu]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun d _ => ?_) fun _ _ => rfl
    exact ⟨fun hdu => ⟨hdu, fun h4 => (Nat.not_even_iff_odd.mpr hu)
      (even_iff_two_dvd.mpr (dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hdu))⟩, And.left⟩
  · rw [fourSquareCount_two_pow_mul_odd hk hu, sum_Icc_dvd_eq_sigma_one,
      sum_div_not_four_dvd_two_pow_mul_odd hk hu]
    ring

/-- Coprime multiplicativity of `r₄(n) / 8`: `r₄(m n) · 8 = r₄(m) · r₄(n)` for coprime
`m, n ≥ 1`. -/
theorem fourSquareCount_coprime_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    fourSquareCount (m * n) * 8 = fourSquareCount m * fourSquareCount n := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  obtain ⟨b, v, hv, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hval : ∀ c w : ℕ, Odd w → fourSquareCount (2 ^ c * w) =
      (if c = 0 then 8 else 24) * ArithmeticFunction.sigma 1 w := fun c w hw => by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [pow_zero, one_mul, fourSquareCount_odd hw, sum_Icc_dvd_eq_sigma_one, ite_eq_left rfl]
    · rw [fourSquareCount_two_pow_mul_odd hc hw, sum_Icc_dvd_eq_sigma_one,
        ite_eq_right (Nat.ne_of_gt hc)]
  have hcop_uv : Nat.Coprime u v :=
    hcop.coprime_dvd_left (dvd_mul_left u _) |>.coprime_dvd_right (dvd_mul_left v _)
  have hab : a = 0 ∨ b = 0 := by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    have h2g : 2 ∣ Nat.gcd (2 ^ a * u) (2 ^ b * v) := Nat.dvd_gcd
      (dvd_mul_of_dvd_left (dvd_pow_self 2 ha) u) (dvd_mul_of_dvd_left (dvd_pow_self 2 hb) v)
    rw [hcop.gcd_eq_one] at h2g
    omega
  rw [show 2 ^ a * u * (2 ^ b * v) = 2 ^ (a + b) * (u * v) by rw [mul_mul_mul_comm, ← pow_add],
    hval _ _ (hu.mul hv), hval _ _ hu, hval _ _ hv,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_uv]
  split_ifs <;> first | omega | ring

end

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
