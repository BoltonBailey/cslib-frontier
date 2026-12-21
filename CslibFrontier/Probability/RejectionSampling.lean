/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToReal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Group.Int

/-!
# Rejection sampling of a translated uniform distribution

Draw `y` uniformly from a finite set `B` of an additive group, shift it by `v`, and keep the
result only if it lands in an acceptance set `S`; otherwise output `none` (an *abort*). When
every accepted value `z ∈ S` has its preimage `z - v` in `B`, the output law does not depend on
`v` at all: the sampler accepts with probability exactly `|S| / |B|`, and given acceptance its
value is uniform on `S` (`PMF.shiftReject_apply_some`, `PMF.shiftReject_apply_none`). This is the
exact, finite form of the rejection-sampling lemma behind Lyubashevsky's identification scheme
and signatures ([Lyubashevsky2009], [Lyubashevsky2012]).

The symmetric box instance (`PMF.boxReject`) specializes this rejection argument:
`y` is uniform in the integer box `[-γ, γ]^ι` and the shift `v` has sup norm at most `β ≤ γ`.
The accepted values are then uniform on `[-(γ - β), γ - β]^ι`, the acceptance probability is
exactly `((2 (γ - β) + 1) / (2 γ + 1)) ^ |ι|`, and the abort probability is at most
`2 |ι| β / (2 γ + 1)`. When `γ < β`, the inner acceptance box is empty and `PMF.boxReject`
unconditionally aborts (`PMF.boxReject_of_lt`). Unlike the discrete-Gaussian version, every
statement is exact.

## Main definitions

* `Cslib.Probability.intBox`: integer vectors with every coordinate in `[-γ, γ]`.
* `Cslib.Probability.PMF.shiftReject`: rejection sampling of a translate of a uniform set.
* `Cslib.Probability.PMF.boxReject`: its instance for integer boxes.

## Main results

* `Cslib.Probability.PMF.shiftReject_apply_some`, `Cslib.Probability.PMF.shiftReject_apply_none`:
  the exact law, whatever the shift.
* `Cslib.Probability.PMF.shiftReject_eq`: the law does not depend on the shift.
* `Cslib.Probability.PMF.boxReject_apply_some`, `Cslib.Probability.PMF.boxReject_apply_none`,
  `Cslib.Probability.PMF.boxReject_eq`: the same for boxes.
* `Cslib.Probability.PMF.boxReject_apply_none_le`: the abort probability is at most
  `2 |ι| β / (2 γ + 1)`.

## References

* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009]
* [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][Lyubashevsky2012]
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature
  Scheme*][DucasEtAl2018]
-/

@[expose] public section

namespace Cslib.Probability

open scoped ENNReal

/-! ### Integer boxes -/

section IntBox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integer vectors whose coordinates all lie in `[-γ, γ]`, that is, of sup norm at most
`γ`. -/
def intBox (ι : Type*) [Fintype ι] [DecidableEq ι] (γ : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(γ : ℤ)) γ

/-- A vector lies in the box `[-γ, γ]^ι` when each coordinate has absolute value at most `γ`. -/
@[simp]
theorem mem_intBox {γ : ℕ} {z : ι → ℤ} : z ∈ intBox ι γ ↔ ∀ i, |z i| ≤ γ := by
  simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- Membership in a box is decided coordinate by coordinate. -/
instance (γ : ℕ) : DecidablePred (· ∈ intBox ι γ) := fun _ =>
  decidable_of_iff _ mem_intBox.symm

/-- Every box contains the zero vector. -/
theorem zero_mem_intBox (γ : ℕ) : (0 : ι → ℤ) ∈ intBox ι γ := by
  simp

/-- Every box is nonempty, so it supports a uniform distribution. -/
theorem intBox_nonempty (γ : ℕ) : (intBox ι γ).Nonempty :=
  ⟨0, zero_mem_intBox γ⟩

/-- The box `[-γ, γ]^ι` has `(2 γ + 1) ^ |ι|` points. -/
theorem card_intBox (γ : ℕ) : (intBox ι γ).card = (2 * γ + 1) ^ Fintype.card ι := by
  rw [intBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  exact congrArg (· ^ _) (by omega)

/-- Boxes grow with their radius. -/
theorem intBox_mono {γ γ' : ℕ} (h : γ ≤ γ') : intBox ι γ ⊆ intBox ι γ' := fun _ hz =>
  mem_intBox.2 fun i => (mem_intBox.1 hz i).trans (by exact_mod_cast h)

/-- Removing a vector of sup norm at most `β` from the inner box `[-(γ - β), γ - β]^ι` stays in
the outer box `[-γ, γ]^ι`. -/
theorem sub_mem_intBox {γ β : ℕ} (hβ : β ≤ γ) {z v : ι → ℤ} (hz : z ∈ intBox ι (γ - β))
    (hv : v ∈ intBox ι β) : z - v ∈ intBox ι γ :=
  mem_intBox.2 fun i =>
    (abs_sub _ _).trans <| by grind [mem_intBox.1 hz i, mem_intBox.1 hv i]

end IntBox

namespace PMF

/-! ### Rejection sampling of a translate -/

section Shift

variable {α : Type*} [AddGroup α] [DecidableEq α]

/-- Rejection sampling of a translate: draw `y` uniformly from `B`, and output `some (y + v)`
when `y + v` lies in the acceptance set `S`, and `none` (an abort) otherwise. -/
noncomputable def shiftReject (B S : Finset α) (hB : B.Nonempty) (v : α) : PMF (Option α) :=
  (uniformOfFinset B hB).map fun y => if y + v ∈ S then some (y + v) else none

variable {B S : Finset α} {hB : B.Nonempty} {v : α}

/-- Accepted values lie in the acceptance set. -/
theorem mem_of_some_mem_support_shiftReject {z : α}
    (h : some z ∈ (shiftReject B S hB v).support) : z ∈ S := by
  obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  grind

/-- **Rejection sampling, accepted values.** If every accepted value `z ∈ S` comes from some
`z - v ∈ B`, then each `z ∈ S` is output with probability `1 / |B|`, whatever the shift. -/
theorem shiftReject_apply_some (hv : ∀ z ∈ S, z - v ∈ B) (z : α) :
    shiftReject B S hB v (some z) = if z ∈ S then (B.card : ℝ≥0∞)⁻¹ else 0 := by
  split_ifs with hz
  · rw [shiftReject, PMF.map_apply_eq_of_unique _ (a₀ := z - v) (by simp [hz])
        fun y _ hy => by split_ifs at hy; exact eq_sub_of_add_eq (Option.some.inj hy)]
    simp [hv z hz]
  · exact PMF.map_apply_eq_zero_of_forall_ne _ fun y _ hy => by
      split_ifs at hy with h; exact hz (Option.some.inj hy ▸ h)

/-- **Rejection sampling, aborts.** Under the same hypothesis, the sampler aborts with
probability exactly `1 - |S| / |B|`, whatever the shift. -/
theorem shiftReject_apply_none (hv : ∀ z ∈ S, z - v ∈ B) :
    shiftReject B S hB v none = 1 - (S.card : ℝ≥0∞) / B.card := by
  have hsome : ∑' z, shiftReject B S hB v (some z) = S.card / B.card := by
    rw [tsum_eq_sum (s := S) fun z hz => by simp [shiftReject_apply_some hv, hz]]
    simp [shiftReject_apply_some hv, div_eq_mul_inv]
  have htotal := (shiftReject B S hB v).tsum_coe
  rw [tsum_eq_add_tsum_ite none, ← (Option.some_injective α).tsum_eq
    fun | none, ho => by simp at ho | some z, _ => ⟨z, rfl⟩] at htotal
  simp only [reduceCtorEq, ite_false, hsome] at htotal
  exact ENNReal.eq_sub_of_add_eq
    (ENNReal.div_ne_top (by finiteness) (by simpa using hB.ne_empty)) htotal

/-- **Rejection sampling lemma** (exact form). Given acceptance, the output is uniform on `S`:
the probability of `some z` is the acceptance probability `|S| / |B|` times the uniform
probability of `z` in `S`. -/
theorem shiftReject_apply_some_eq_mul (hv : ∀ z ∈ S, z - v ∈ B) (hS : S.Nonempty) (z : α) :
    shiftReject B S hB v (some z) = (S.card : ℝ≥0∞) / B.card * uniformOfFinset S hS z := by
  by_cases hz : z ∈ S
  · simp only [shiftReject_apply_some hv, uniformOfFinset_apply, hz, ↓reduceIte, div_eq_mul_inv]
    rw [mul_right_comm, ENNReal.mul_inv_cancel (by simp [hS.ne_empty]) (by finiteness), one_mul]
  · simp [shiftReject_apply_some hv, uniformOfFinset_apply, hz]

/-- With probability `min(size, keep)/size`, draw a fresh value from `p`; otherwise return
`none`. The gate uses a uniform finite index and is independent of the returned value. -/
noncomputable def sampleWithRatio {β : Type*} (p : PMF β) (keep size : ℕ) (hn : 0 < size) :
    PMF (Option β) :=
  have : NeZero size := ⟨hn.ne'⟩
  let coin := (PMF.uniformOfFintype (Fin size)).map fun i => decide (i.val < keep)
  coin.bind fun b => if b then p.map some else PMF.pure none

/-- Translated rejection sampling factors as an independent cardinality-ratio gate and a
fresh uniform sample from the acceptance set, including the full probability of failure. -/
theorem shiftReject_eq_sampleWithRatio (hv : ∀ z ∈ S, z - v ∈ B) (hS : S.Nonempty) :
    shiftReject B S hB v =
      sampleWithRatio (uniformOfFinset S hS) S.card B.card (Finset.card_pos.mpr hB) := by
  classical
  have : NeZero B.card := ⟨(Finset.card_pos.mpr hB).ne'⟩
  have htrue := (uniformFin_decide_lt B.card S.card).trans <|
    by rw [min_eq_right (Finset.card_le_card_of_injOn (· - v) hv fun _ _ _ _ => sub_left_inj.mp)]
  have hfalse : _ = 1 - (S.card : ℝ≥0∞) / B.card := htrue ▸ ENNReal.eq_sub_of_add_eq
    (PMF.apply_ne_top _ _) ((add_comm _ _).trans (PMF.apply_true_add_apply_false _))
  ext (_ | z) <;> dsimp only [sampleWithRatio] <;> rw [PMF.bind_bool_apply, htrue, hfalse]
  · simp [shiftReject_apply_none hv, PMF.map_apply]
  · simp [shiftReject_apply_some_eq_mul hv hS, map_apply_of_injective _ (Option.some_injective _)]

/-- The output law of rejection sampling is the same for all admissible shifts. -/
theorem shiftReject_eq {v' : α} (hv : ∀ z ∈ S, z - v ∈ B) (hv' : ∀ z ∈ S, z - v' ∈ B) :
    shiftReject B S hB v = shiftReject B S hB v' := by
  ext (_ | z) <;> simp [shiftReject_apply_none hv, shiftReject_apply_none hv',
    shiftReject_apply_some hv, shiftReject_apply_some hv']

end Shift

/-! ### Rejection sampling in integer boxes -/

section Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rejection sampling in integer boxes: draw `y` uniformly from `[-γ, γ]^ι`, and keep `y + v`
only when `β ≤ γ` and it lies in `[-(γ - β), γ - β]^ι`. When `γ < β`, the inner acceptance box is
empty and the sampler unconditionally aborts. -/
noncomputable def boxReject (ι : Type*) [Fintype ι] [DecidableEq ι] (γ β : ℕ) (v : ι → ℤ) :
    PMF (Option (ι → ℤ)) :=
  shiftReject (intBox ι γ) (if β ≤ γ then intBox ι (γ - β) else ∅) (intBox_nonempty γ) v

variable {γ β : ℕ} {v : ι → ℤ}

/-- When `γ < β`, the inner acceptance box is empty and box rejection sampling unconditionally
aborts. -/
theorem boxReject_of_lt (h : γ < β) : boxReject ι γ β v = PMF.pure none := by
  simp only [boxReject, shiftReject, Nat.not_le.mpr h, ↓reduceIte, Finset.notMem_empty]
  exact PMF.map_const _ none

/-- The ratio of the box sizes is the acceptance probability. -/
private theorem card_div_card_intBox (γ β : ℕ) :
    ((intBox ι (γ - β)).card : ℝ≥0∞) / (intBox ι γ).card =
      ((2 * (γ - β) + 1 : ℕ) / (2 * γ + 1 : ℝ≥0∞)) ^ Fintype.card ι := by
  simp [card_intBox, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- **Box rejection sampling, accepted values.** If `‖v‖∞ ≤ β ≤ γ`, the sampler accepts with
probability `((2 (γ - β) + 1) / (2 γ + 1)) ^ |ι|`, and given acceptance its value is uniform
on `[-(γ - β), γ - β]^ι`, whatever `v`. -/
theorem boxReject_apply_some (hβ : β ≤ γ) (hv : v ∈ intBox ι β) (z : ι → ℤ) :
    boxReject ι γ β v (some z) =
      ((2 * (γ - β) + 1 : ℕ) / (2 * γ + 1 : ℝ≥0∞)) ^ Fintype.card ι *
        uniformOfFinset (intBox ι (γ - β)) (intBox_nonempty _) z := by
  simp only [boxReject, hβ, ↓reduceIte]
  rw [shiftReject_apply_some_eq_mul (fun _ hz => sub_mem_intBox hβ hz hv), card_div_card_intBox]

/-- **Box rejection sampling, aborts.** If `‖v‖∞ ≤ β ≤ γ`, the sampler aborts with probability
exactly `1 - ((2 (γ - β) + 1) / (2 γ + 1)) ^ |ι|`. -/
theorem boxReject_apply_none (hβ : β ≤ γ) (hv : v ∈ intBox ι β) :
    boxReject ι γ β v none =
      1 - ((2 * (γ - β) + 1 : ℕ) / (2 * γ + 1 : ℝ≥0∞)) ^ Fintype.card ι := by
  simp only [boxReject, hβ, ↓reduceIte]
  rw [shiftReject_apply_none (fun _ hz => sub_mem_intBox hβ hz hv), card_div_card_intBox]

/-- The law of box rejection sampling is the same for all shifts of sup norm at most `β`. -/
theorem boxReject_eq {v' : ι → ℤ} (hβ : β ≤ γ) (hv : v ∈ intBox ι β) (hv' : v' ∈ intBox ι β) :
    boxReject ι γ β v = boxReject ι γ β v' := by
  simp only [boxReject, hβ, ↓reduceIte]
  exact shiftReject_eq (fun _ hz => sub_mem_intBox hβ hz hv) (fun _ hz => sub_mem_intBox hβ hz hv')

/-- Any accepted value witnesses that the acceptance box is nonempty (`β ≤ γ`). -/
theorem le_of_some_mem_support_boxReject {z : ι → ℤ}
    (h : some z ∈ (boxReject ι γ β v).support) : β ≤ γ := by
  by_contra hlt
  simpa [hlt] using mem_of_some_mem_support_shiftReject h

/-- Accepted values lie in the inner box (and witness `β ≤ γ`, see
`le_of_some_mem_support_boxReject`). -/
theorem mem_intBox_of_some_mem_support_boxReject {z : ι → ℤ}
    (h : some z ∈ (boxReject ι γ β v).support) : z ∈ intBox ι (γ - β) := by
  simpa only [le_of_some_mem_support_boxReject h, ↓reduceIte] using
    mem_of_some_mem_support_shiftReject h

/-- **Abort bound.** If `‖v‖∞ ≤ β ≤ γ`, the sampler aborts with probability at most
`2 |ι| β / (2 γ + 1)`, by Bernoulli's inequality. -/
theorem boxReject_apply_none_le (hβ : β ≤ γ) (hv : v ∈ intBox ι β) :
    boxReject ι γ β v none ≤ 2 * Fintype.card ι * β / (2 * γ + 1) := by
  rw [boxReject_apply_none hβ hv, tsub_le_iff_right]
  ennreal_to_real
  have hβ' : (β : ℝ) ≤ γ := Nat.cast_le.mpr hβ
  have hd : (0 : ℝ) < 2 * γ + 1 := by positivity
  have hbern := one_add_mul_le_pow (a := -(2 * (β : ℝ) / (2 * γ + 1)))
    (neg_le_neg ((div_le_iff₀ hd).2 (by linarith))) (Fintype.card ι)
  rw [show ((2 * (γ - β) + 1 : ℕ) : ℝ) / (2 * γ + 1) = 1 + -(2 * β / (2 * γ + 1)) by
    push_cast [hβ]
    grind]
  grind

end Box

end PMF

end Cslib.Probability
