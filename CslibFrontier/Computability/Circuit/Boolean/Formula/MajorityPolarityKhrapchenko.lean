/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarity-split multiplicity Khrapchenko and AM–HM integrality bounds for threshold and majority

This module strengthens Khrapchenko's quadratic De Morgan formula lower bound
(`CslibFrontier/Computability/Circuit/Boolean/Khrapchenko.lean`) on canonical
`Cslib.Circuits.Formula Boolean.signature n`:

1. **Exact monotonicity** (`formulaSize_majority_le_succ`, `formulaSize_majority_mono`):
   `formulaSize (majority n) ≤ formulaSize (majority (n + 1))` for every `n`.
2. **Polarity-split per-coordinate multiplicity Khrapchenko**
   (`Formula.oriented_multiplicity_khrapchenko`): for any De Morgan formula `F` separating `A` from
   `B`, `∑ i, |E_{±,i}(A, B)|^2 / m_i^±(F) ≤ |A| * |B|`. On adjacent Hamming layers
   `(weightLayer n k, weightLayer n (k - 1))`, this yields `∑ i, (posLeafCount F i)⁻¹ ≤ n² / K`
   (`sum_inv_posLeafCount_le_of_separates_weightLayer`), charges negative leaves as dead weight
   `K + F.totalNegLeaves ≤ F.leafSize`, and proves every De Morgan formula for `majority n` has at
   most three read-once variables (`card_readOnce_le_three_of_computes_majority`).
3. **AM–HM integrality lower bounds strictly beyond Khrapchenko**
   (`amhm_integrality_le_totalPosLeaves_of_separates_weightLayer`): via the integer secant bound
   `1 / m ≥ (2q + 1 - m) / (q(q + 1))` at `q = ⌊K / n⌋`,
   `n * (q + 1) - n * q * (n * (q + 1) - K) / K ≤ F.totalPosLeaves`. Whenever `¬ n ∣ K`, this beats
   Khrapchenko by `+1`—covering all odd `majority (2 * m + 1)` (`m ≥ 1`, giving exact
   `formulaSize (majority 3) = 5` and `2 * d + 1 ≤ formulaDepth (majority (2 ^ (d + 1) - 1))`) and
   all `majority (4 * r)` (`r ≥ 1`). At `n = 2 * k * (k - 1)` (`k ≥ 2`), it proves an unconditional
   `+(k + 1) / 2 = Ω(√n)` additive lower bound strictly above Khrapchenko
   (`threshold_sqrt_excess_le_formulaSize`).

## Main definitions

* `Cslib.Circuits.Formula.polarityLeafCount`, `Cslib.Circuits.Formula.posLeafCount`,
  `Cslib.Circuits.Formula.negLeafCount`, `Cslib.Circuits.Formula.totalPosLeaves`,
  `Cslib.Circuits.Formula.totalNegLeaves`: polarity-resolved leaf counts on De Morgan formulas.
* `Cslib.Circuits.Boolean.orientedHammingEdges`: coordinate-directed Hamming-1 edge sets.

## Main results

* `Cslib.Circuits.Boolean.formulaSize_majority_mono`: monotonicity of `formulaSize (majority n)`.
* `Cslib.Circuits.Formula.oriented_multiplicity_khrapchenko`: polarity-split per-coordinate
  multiplicity Khrapchenko inequality.
* `Cslib.Circuits.Boolean.card_readOnce_le_three_of_computes_majority`: at most three read-once
  variables in any De Morgan formula for `majority n`.
* `Cslib.Circuits.Boolean.amhm_integrality_le_totalPosLeaves_of_separates_weightLayer`: master
  AM–HM integrality lower bound beyond Khrapchenko.
* `Cslib.Circuits.Boolean.majority_four_mul_formulaSize_ge_add_one`: strict `+1` bound on
  `majority (4 * r)` (`r ≥ 1`).
* `Cslib.Circuits.Boolean.threshold_sqrt_excess_le_formulaSize`: unconditional `+(k + 1) / 2`
  excess above Khrapchenko on `threshold (2 * k * (k - 1)) k` (`k ≥ 2`).
* `Cslib.Circuits.Boolean.two_mul_add_one_le_formulaDepth_majority_two_pow_sub_one`: formula depth
  lower bound `2 * d + 1 ≤ formulaDepth (majority (2 ^ (d + 1) - 1))` (`d ≥ 1`).
* `Cslib.Circuits.Boolean.formulaSize_majority_three`: exact `formulaSize (majority 3) = 5`.

## References

* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

@[expose] public section

namespace Cslib.Circuits

open Finset Function Boolean

section PolarityLeafCount

variable {n : ℕ}

/-- Count of occurrences of variable `i` in a De Morgan formula at polarity `neg` (`false` =
positive under even negation depth, `true` = negative under odd negation depth). -/
def Formula.polarityLeafCount : Formula signature n → Bool → Fin n → ℕ
  | .input j, false, i => if j = i then 1 else 0
  | .input _, true, _ => 0
  | .gate (.const _) _, _, _ => 0
  | .gate .not args, neg, i => polarityLeafCount (args 0) (!neg) i
  | .gate .and args, neg, i =>
      polarityLeafCount (args 0) neg i + polarityLeafCount (args 1) neg i
  | .gate .or args, neg, i =>
      polarityLeafCount (args 0) neg i + polarityLeafCount (args 1) neg i

/-- Positive-polarity leaf multiplicity of coordinate `i`. -/
def Formula.posLeafCount (F : Formula signature n) (i : Fin n) : ℕ := F.polarityLeafCount false i

/-- Negative-polarity leaf multiplicity of coordinate `i`. -/
def Formula.negLeafCount (F : Formula signature n) (i : Fin n) : ℕ := F.polarityLeafCount true i

/-- Total number of positive-polarity input leaves of `F`. -/
def Formula.totalPosLeaves (F : Formula signature n) : ℕ := ∑ i : Fin n, F.posLeafCount i

/-- Total number of negative-polarity input leaves of `F`. -/
def Formula.totalNegLeaves (F : Formula signature n) : ℕ := ∑ i : Fin n, F.negLeafCount i

@[simp] theorem Formula.polarityLeafCount_const (c neg : Bool) (i : Fin n) :
    (Formula.const c : Formula signature n).polarityLeafCount neg i = 0 := rfl

@[simp] theorem Formula.polarityLeafCount_not (F : Formula signature n) (neg : Bool) (i : Fin n) :
    F.not.polarityLeafCount neg i = F.polarityLeafCount (!neg) i := rfl

@[simp] theorem Formula.polarityLeafCount_and (F G : Formula signature n) (neg : Bool) (i : Fin n) :
    (F.and G).polarityLeafCount neg i = F.polarityLeafCount neg i + G.polarityLeafCount neg i := rfl

@[simp] theorem Formula.polarityLeafCount_or (F G : Formula signature n) (neg : Bool) (i : Fin n) :
    (F.or G).polarityLeafCount neg i = F.polarityLeafCount neg i + G.polarityLeafCount neg i := rfl

@[simp] theorem Formula.polarityLeafCount_nnf (F : Formula signature n) (b neg : Bool) (i : Fin n) :
    (F.nnf b).polarityLeafCount neg i = F.polarityLeafCount (neg ^^ b) i := by
  induction F generalizing b neg with
  | input j => cases b <;> cases neg <;> rfl
  | gate op args ih =>
    cases op with
    | const c => cases b <;> rfl
    | not => simp only [Formula.nnf, Formula.polarityLeafCount, ih 0]; cases b <;> cases neg <;> rfl
    | and | or =>
      cases b <;> simp only [Formula.nnf, polarityLeafCount_and, polarityLeafCount_or,
        Formula.polarityLeafCount, ih 0, ih 1, Bool.xor_false, Bool.xor_true]

/-- Positive and negative leaves partition the total leaf size of every De Morgan formula. -/
theorem Formula.totalPosLeaves_add_totalNegLeaves (F : Formula signature n) :
    F.totalPosLeaves + F.totalNegLeaves = F.leafSize := by
  rw [Formula.totalPosLeaves, Formula.totalNegLeaves, ← Finset.sum_add_distrib]
  induction F with
  | input j =>
    simp [Formula.posLeafCount, Formula.negLeafCount, Formula.polarityLeafCount,
      Formula.leafSize_input]
  | gate op args ih =>
    cases op with
    | const c =>
      simp [Formula.posLeafCount, Formula.negLeafCount, Formula.polarityLeafCount,
        Formula.leafSize_gate]
    | not =>
      rw [Formula.leafSize_gate, Fin.sum_univ_one, ← ih 0]
      exact Finset.sum_congr rfl fun _ _ => add_comm _ _
    | and | or =>
      rw [Formula.leafSize_gate, Fin.sum_univ_two, ← ih 0, ← ih 1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => add_add_add_comm _ _ _ _

@[simp] theorem Formula.totalPosLeaves_nnf_false (F : Formula signature n) :
    (F.nnf false).totalPosLeaves = F.totalPosLeaves := by
  simp [Formula.totalPosLeaves, Formula.posLeafCount]

@[simp] theorem Formula.totalNegLeaves_nnf_false (F : Formula signature n) :
    (F.nnf false).totalNegLeaves = F.totalNegLeaves := by
  simp [Formula.totalNegLeaves, Formula.negLeafCount]

end PolarityLeafCount

namespace Boolean

section Monotonicity

private def fixLast {n : ℕ} : Formula signature (n + 1) → Bool → Formula signature n
  | .input i, b => if h : i.val < n then .input ⟨i.val, h⟩ else Formula.const b
  | .gate op args, b => .gate op fun j => fixLast (args j) b

private theorem eval_fixLast {n : ℕ} (F : Formula signature (n + 1)) (b : Bool) (x : BitString n) :
    (fixLast F b).eval interpretation x = F.eval interpretation (Fin.snoc x b) := by
  induction F with
  | input i =>
    simp only [fixLast]
    split_ifs with h
    · simp only [Formula.eval_input, Fin.snoc, h, ↓reduceDIte, cast_eq]; rfl
    · obtain rfl : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      simp [Formula.eval_const, Fin.snoc]
  | gate op args ih => exact congrArg (interpretation op) (funext ih)

private theorem leafSize_fixLast_le {n : ℕ} (F : Formula signature (n + 1)) (b : Bool) :
    (fixLast F b).leafSize ≤ F.leafSize := by
  induction F with
  | input i =>
    simp only [fixLast]
    split_ifs <;> simp [Formula.leafSize_input, Formula.leafSize_const]
  | gate op args ih => exact Finset.sum_le_sum fun j _ => ih j

/-- **Exact monotonicity of `formulaSize (majority n)`**: adding one input never decreases leaf
size. -/
theorem formulaSize_majority_le_succ (n : ℕ) :
    formulaSize (majority n) ≤ formulaSize (majority (n + 1)) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq (majority (n + 1))
  rw [← hL]
  refine (formulaSize_le (F := fixLast F (decide (n % 2 = 0))) fun x => ?_).trans
    (leafSize_fixLast_le F _)
  rw [eval_fixLast, hF, majority, majority, threshold_apply, threshold_apply]
  simp only [BitString.weight_eq_sum_toNat, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, decide_eq_decide]
  by_cases hpar : n % 2 = 0
  · simp only [hpar, decide_true, Bool.toNat_true]; omega
  · simp only [hpar, decide_false, Bool.toNat_false]; omega

/-- `formulaSize (majority n)` is monotone in `n`. -/
theorem formulaSize_majority_mono : Monotone (fun n => formulaSize (majority n)) :=
  monotone_nat_of_le_succ formulaSize_majority_le_succ

end Monotonicity

section OrientedKhrapchenko

variable {n : ℕ}

/-- Oriented Hamming-1 edges along coordinate `i`: pairs `(a, b) ∈ A × B` differing only at `i`
with `a i = !neg` and `b i = neg`. -/
def orientedHammingEdges (neg : Bool) (i : Fin n) (A B : Finset (BitString n)) :
    Finset (BitString n × BitString n) :=
  (A ×ˢ B).filter fun p => p.1 i = !neg ∧ p.2 i = neg ∧ ∀ j, j ≠ i → p.1 j = p.2 j

theorem mem_orientedHammingEdges {neg : Bool} {i : Fin n} {A B : Finset (BitString n)}
    {p : BitString n × BitString n} :
    p ∈ orientedHammingEdges neg i A B ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 i = !neg ∧ p.2 i = neg ∧ ∀ j, j ≠ i → p.1 j = p.2 j := by
  simp only [orientedHammingEdges, mem_filter, mem_product, and_assoc]

private theorem card_orientedHammingEdges_swap (neg : Bool) (i : Fin n)
    (A B : Finset (BitString n)) :
    #(orientedHammingEdges neg i A B) = #(orientedHammingEdges (!neg) i B A) := by
  refine card_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
    (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
  · obtain ⟨ha, hb, h1, h2, hr⟩ := mem_orientedHammingEdges.1 hp
    exact mem_orientedHammingEdges.2 ⟨hb, ha, by simpa using h2, h1, fun j hj => (hr j hj).symm⟩
  · obtain ⟨hb, ha, h1, h2, hr⟩ := mem_orientedHammingEdges.1 hp
    exact mem_orientedHammingEdges.2 ⟨ha, hb, h2, by simpa using h1, fun j hj => (hr j hj).symm⟩

private theorem card_orientedHammingEdges_sq_le (neg : Bool) (i : Fin n)
    (A B : Finset (BitString n)) :
    (#(orientedHammingEdges neg i A B) : ℝ) ^ 2 ≤ (#A : ℝ) * #B := by
  have hfst (neg' : Bool) (X Y : Finset (BitString n)) : #(orientedHammingEdges neg' i X Y) ≤ #X :=
    card_le_card_of_injOn Prod.fst (fun p hp => (mem_orientedHammingEdges.1 hp).1) <| by
      rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (rfl : a = a')
      obtain ⟨-, -, -, hb, hr⟩ := mem_orientedHammingEdges.1 hp
      obtain ⟨-, -, -, hb', hr'⟩ := mem_orientedHammingEdges.1 hp'
      exact Prod.ext rfl <| funext fun j =>
        if hj : j = i then by subst hj; rw [hb, hb'] else (hr j hj).symm.trans (hr' j hj)
  simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).2 <|
    Nat.mul_le_mul (hfst neg A B)
      ((card_orientedHammingEdges_swap neg i A B).le.trans (hfst (!neg) B A))

private theorem card_orientedHammingEdges_filter_snd (neg : Bool) (i : Fin n)
    (A B : Finset (BitString n)) (p : BitString n → Prop) [DecidablePred p] :
    #(orientedHammingEdges neg i A (B.filter p)) +
        #(orientedHammingEdges neg i A (B.filter fun b => ¬p b)) =
      #(orientedHammingEdges neg i A B) := by
  refine (card_union_of_disjoint (Finset.disjoint_left.2 fun ⟨a, b⟩ h1 h2 =>
    (mem_filter.1 (mem_orientedHammingEdges.1 h2).2.1).2
      (mem_filter.1 (mem_orientedHammingEdges.1 h1).2.1).2)).symm.trans ?_
  exact congrArg card (ext fun ⟨a, b⟩ => by
    by_cases hpb : p b <;> simp [mem_orientedHammingEdges, hpb])

private theorem card_orientedHammingEdges_filter_fst (neg : Bool) (i : Fin n)
    (A B : Finset (BitString n)) (p : BitString n → Prop) [DecidablePred p] :
    #(orientedHammingEdges neg i (A.filter p) B) +
        #(orientedHammingEdges neg i (A.filter fun a => ¬p a) B) =
      #(orientedHammingEdges neg i A B) := by
  rw [card_orientedHammingEdges_swap neg i (A.filter p) B,
    card_orientedHammingEdges_swap neg i (A.filter fun a => ¬p a) B,
    card_orientedHammingEdges_swap neg i A B]
  exact card_orientedHammingEdges_filter_snd (!neg) i B A p

/-- Shared binary-gate combination step for `and` and `or` in oriented multiplicity Khrapchenko. -/
private theorem oriented_khrapchenko_split {neg : Bool} {A B A₁ B₁ A₂ B₂ : Finset (BitString n)}
    {G₁ G₂ : Formula signature n}
    (hcard : ∀ i, #(orientedHammingEdges neg i A₁ B₁) + #(orientedHammingEdges neg i A₂ B₂) =
      #(orientedHammingEdges neg i A B))
    (harea : (#A₁ : ℝ) * #B₁ + (#A₂ : ℝ) * #B₂ = (#A : ℝ) * #B)
    (h1 : (∀ i, G₁.polarityLeafCount neg i = 0 → orientedHammingEdges neg i A₁ B₁ = ∅) ∧
      ∑ i : Fin n, (#(orientedHammingEdges neg i A₁ B₁) : ℝ) ^ 2 /
        (G₁.polarityLeafCount neg i : ℝ) ≤ (#A₁ : ℝ) * #B₁)
    (h2 : (∀ i, G₂.polarityLeafCount neg i = 0 → orientedHammingEdges neg i A₂ B₂ = ∅) ∧
      ∑ i : Fin n, (#(orientedHammingEdges neg i A₂ B₂) : ℝ) ^ 2 /
        (G₂.polarityLeafCount neg i : ℝ) ≤ (#A₂ : ℝ) * #B₂) :
    (∀ i, G₁.polarityLeafCount neg i + G₂.polarityLeafCount neg i = 0 →
      orientedHammingEdges neg i A B = ∅) ∧
      ∑ i : Fin n, (#(orientedHammingEdges neg i A B) : ℝ) ^ 2 /
        ((G₁.polarityLeafCount neg i + G₂.polarityLeafCount neg i : ℕ) : ℝ) ≤ (#A : ℝ) * #B := by
  have htitu {e₁ e₂ m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
      (hz1 : m₁ = 0 → e₁ = 0) (hz2 : m₂ = 0 → e₂ = 0) :
      (e₁ + e₂) ^ 2 / (m₁ + m₂) ≤ e₁ ^ 2 / m₁ + e₂ ^ 2 / m₂ := by
    rcases hm₁.eq_or_lt with rfl | hm₁'
    · simp [hz1 rfl]
    rcases hm₂.eq_or_lt with rfl | hm₂'
    · simp [hz2 rfl]
    rw [div_add_div _ _ hm₁'.ne' hm₂'.ne',
      div_le_div_iff₀ (add_pos hm₁' hm₂') (mul_pos hm₁' hm₂')]
    exact le_of_sub_nonneg <| (show (e₁ ^ 2 * m₂ + m₁ * e₂ ^ 2) * (m₁ + m₂) -
      (e₁ + e₂) ^ 2 * (m₁ * m₂) = (e₁ * m₂ - e₂ * m₁) ^ 2 by ring) ▸ sq_nonneg _
  refine ⟨fun i hi => card_eq_zero.1 <| by
      have hc := hcard i
      rw [h1.1 i (by omega), h2.1 i (by omega)] at hc
      simpa using hc.symm,
    (Finset.sum_le_sum fun i _ => ?_).trans <| (Finset.sum_add_distrib.trans_le
      (add_le_add h1.2 h2.2)).trans_eq harea⟩
  rw [← hcard i, Nat.cast_add, Nat.cast_add]
  exact htitu (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (fun h0 => by simp [h1.1 i (Nat.cast_eq_zero.1 h0)])
    (fun h0 => by simp [h2.1 i (Nat.cast_eq_zero.1 h0)])

end OrientedKhrapchenko

end Boolean

section OrientedTheorem

variable {n : ℕ}

/-- **Polarity-split per-coordinate multiplicity Khrapchenko theorem.** -/
theorem Formula.oriented_multiplicity_khrapchenko (F : Formula signature n) (neg : Bool)
    {A B : Finset (BitString n)}
    (hA : ∀ a ∈ A, F.eval interpretation a = true)
    (hB : ∀ b ∈ B, F.eval interpretation b = false) :
    (∀ i, F.polarityLeafCount neg i = 0 → orientedHammingEdges neg i A B = ∅) ∧
      ∑ i : Fin n, (#(orientedHammingEdges neg i A B) : ℝ) ^ 2 /
          (F.polarityLeafCount neg i : ℝ) ≤ (#A : ℝ) * #B := by
  induction F generalizing neg A B with
  | input j =>
    have hdisj (i : Fin n) (hi : neg = true ∨ i ≠ j) : orientedHammingEdges neg i A B = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun ⟨a, b⟩ hp => by
        obtain ⟨ha, hb, hai, _, hrest⟩ := mem_orientedHammingEdges.1 hp
        rcases eq_or_ne j i with rfl | hji
        · exact hi.elim (fun h => Bool.noConfusion ((hA a ha).symm.trans (by simpa [h] using hai)))
            (fun h => h rfl)
        · exact Bool.noConfusion (((hA a ha).symm.trans (hrest j hji)).trans (hB b hb))
    cases neg with
    | true =>
      exact ⟨fun i _ => hdisj i (Or.inl rfl), by
        simp only [hdisj _ (Or.inl rfl), Finset.card_empty, Nat.cast_zero,
          zero_pow two_ne_zero, zero_div, Finset.sum_const_zero]
        positivity⟩
    | false =>
      refine ⟨fun i hi => hdisj i (Or.inr fun h => by
          subst h; simp [Formula.polarityLeafCount] at hi), ?_⟩
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [hdisj i (Or.inr hij)])
        (fun hj => absurd (mem_univ j) hj)]
      simpa only [Formula.polarityLeafCount, ↓reduceIte, Nat.cast_one, div_one] using
        card_orientedHammingEdges_sq_le false j A B
  | gate op args ih =>
    cases op with
    | const c =>
      have hempty (i : Fin n) : orientedHammingEdges neg i A B = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun ⟨a, b⟩ hp =>
          have ⟨ha, hb, _⟩ := mem_orientedHammingEdges.1 hp
          Bool.noConfusion ((hA a ha).symm.trans (hB b hb))
      exact ⟨fun i _ => hempty i, by
        simp only [hempty, Finset.card_empty, Nat.cast_zero,
          zero_pow two_ne_zero, zero_div, Finset.sum_const_zero]
        positivity⟩
    | not =>
      have ⟨h0, hsum⟩ := ih 0 (!neg) (A := B) (B := A)
        (fun b hb => by simpa [interpretation] using hB b hb)
        (fun a ha => by simpa [interpretation] using hA a ha)
      exact ⟨fun i hi => card_eq_zero.1 ((card_orientedHammingEdges_swap neg i A B).trans
          (by simp [h0 i hi])),
        by simpa only [Formula.polarityLeafCount, card_orientedHammingEdges_swap neg _ A B,
          mul_comm (#A : ℝ)] using hsum⟩
    | and =>
      have hA' {a} (ha : a ∈ A) : (args 0).eval interpretation a = true ∧
          (args 1).eval interpretation a = true := by simpa [interpretation] using hA a ha
      exact oriented_khrapchenko_split (fun i => card_orientedHammingEdges_filter_snd neg i A B _)
        (by rw [← mul_add, ← Nat.cast_add, card_filter_add_card_filter_not])
        (ih 0 neg (fun _ ha => (hA' ha).1) fun _ hb => (mem_filter.1 hb).2)
        (ih 1 neg (fun _ ha => (hA' ha).2) fun b hb => by
          simpa [interpretation, Bool.eq_true_of_not_eq_false (mem_filter.1 hb).2] using
            hB b (mem_filter.1 hb).1)
    | or =>
      have hB' {b} (hb : b ∈ B) : (args 0).eval interpretation b = false ∧
          (args 1).eval interpretation b = false := by simpa [interpretation] using hB b hb
      exact oriented_khrapchenko_split (fun i => card_orientedHammingEdges_filter_fst neg i A B _)
        (by rw [← add_mul, ← Nat.cast_add, card_filter_add_card_filter_not])
        (ih 0 neg (fun _ ha => (mem_filter.1 ha).2) fun _ hb => (hB' hb).1)
        (ih 1 neg (fun a ha => by
          simpa [interpretation, Bool.eq_false_of_not_eq_true (mem_filter.1 ha).2] using
            hA a (mem_filter.1 ha).1) fun _ hb => (hB' hb).2)

end OrientedTheorem

namespace Boolean

section ThresholdMultiplicity

/-- Exact count of positive Hamming-1 edges along coordinate `i` between adjacent weight layers. -/
theorem card_orientedHammingEdges_weightLayer {n k : ℕ} (hk1 : 1 ≤ k) (i : Fin n) :
    #(orientedHammingEdges false i (BitString.weightLayer n k) (BitString.weightLayer n (k - 1))) =
      (n - 1).choose (k - 1) := by
  have hwt (t : Finset (Fin n)) : BitString.weight (fun j => decide (j ∈ t)) = #t := by
    simp [BitString.weight]
  rw [← show #((univ.erase i).powersetCard (k - 1)) = (n - 1).choose (k - 1) by
    rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]]
  refine (Finset.card_bij (fun s _ => (fun j => decide (j ∈ insert i s), fun j => decide (j ∈ s)))
    (fun s hs => ?_) (fun _ _ _ _ heq =>
      ext fun j => by simpa using congrFun (congrArg Prod.snd heq) j)
    (fun p hp => ?_)).symm
  · obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hs
    have hi_not : i ∉ s := fun hi => (mem_erase.1 (hsub hi)).1 rfl
    exact mem_orientedHammingEdges.2
      ⟨BitString.mem_weightLayer.2 (by rw [hwt, card_insert_of_notMem hi_not, hcard]; omega),
       BitString.mem_weightLayer.2 (by rw [hwt, hcard]),
       by simp, by simp [hi_not], fun j hj => by simp [hj]⟩
  · obtain ⟨_, hb, hai, hbi, hrest⟩ := mem_orientedHammingEdges.1 hp
    refine ⟨{j ∈ univ.erase i | p.2 j = true}, mem_powersetCard.2 ⟨filter_subset _ _, ?_⟩,
      Prod.ext
        (funext fun j => if hj : j = i then by subst hj; simp [hai] else by simp [hj, hrest j hj])
        (funext fun j => if hj : j = i then by subst hj; simp [hbi] else by simp [hj])⟩
    rw [← BitString.mem_weightLayer.1 hb, BitString.weight]
    exact congrArg card (ext fun j => if hj : j = i then by subst hj; simp [hbi] else by simp [hj])

private theorem sq_choose_pred_mul_sq_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n - 1).choose (k - 1) : ℝ) ^ 2 * (n : ℝ) ^ 2 =
      (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, show n' + 1 + 1 - (k' + 1) = n' + 1 - k' by omega,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ℝ) <|
    calc n'.choose k' ^ 2 * (n' + 1) ^ 2
        = ((n' + 1) * n'.choose k') * (n'.choose k' * (n' + 1)) := by ring
      _ = ((n' + 1).choose (k' + 1) * (k' + 1)) * ((n' + 1).choose k' * (n' + 1 - k')) :=
          congrArg₂ (· * ·) (Nat.add_one_mul_choose_eq n' k') (Nat.choose_mul_succ_eq n' k')
      _ = (k' + 1) * (n' + 1 - k') * (n' + 1).choose (k' + 1) * (n' + 1).choose k' := by ring

/-- Harmonic positive-multiplicity bound on adjacent Hamming layers `(L_k, L_{k-1})`. -/
theorem sum_inv_posLeafCount_le_of_separates_weightLayer {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {F : Formula signature n}
    (hA : ∀ a ∈ BitString.weightLayer n k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer n (k - 1), F.eval interpretation b = false) :
    (∀ i : Fin n, 1 ≤ F.posLeafCount i) ∧
      ∑ i : Fin n, ((F.posLeafCount i : ℝ))⁻¹ ≤
        (n : ℝ) ^ 2 / ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) := by
  have hkh := F.oriented_multiplicity_khrapchenko false hA hB
  have hpos_edge : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  refine ⟨fun i => by_contra fun h0 => by
      have hc := card_orientedHammingEdges_weightLayer hk1 i
      rw [hkh.1 i (by unfold Formula.posLeafCount at h0; omega), card_empty] at hc
      omega,
    ?_⟩
  have hbound : ((n - 1).choose (k - 1) : ℝ) ^ 2 * ∑ i : Fin n, (F.posLeafCount i : ℝ)⁻¹ ≤
      (n.choose k : ℝ) * n.choose (k - 1) := by
    rw [Finset.mul_sum]
    simpa only [card_orientedHammingEdges_weightLayer hk1, div_eq_mul_inv, Formula.posLeafCount,
      BitString.card_weightLayer] using hkh.2
  have hKpos : 0 < (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))
  rw [le_div_iff₀ hKpos]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ((n - 1).choose (k - 1) : ℝ) ^ 2)
  rw [sq_choose_pred_mul_sq_eq hk1 hkn]
  convert mul_le_mul_of_nonneg_left hbound hKpos.le using 1 <;> ring

private theorem majority_layer_sep {n : ℕ} (hn : 1 ≤ n) {F : Formula signature n}
    (hF : F.Computes interpretation (majority n)) :
    (∀ a ∈ BitString.weightLayer n ((n + 1) / 2), F.eval interpretation a = true) ∧
      (∀ b ∈ BitString.weightLayer n ((n + 1) / 2 - 1), F.eval interpretation b = false) :=
  ⟨fun a ha => (hF a).trans (by
      simp only [majority, threshold_apply, BitString.mem_weightLayer.1 ha, decide_eq_true_eq]
      omega),
    fun b hb => (hF b).trans (by
      simp only [majority, threshold_apply, BitString.mem_weightLayer.1 hb, decide_eq_false_iff_not]
      omega)⟩

/-- For `n ≥ 1`, `r ≥ 1`, any De Morgan formula for `majority n` has `< 4 * r` coordinates of
positive multiplicity `≤ r`. -/
theorem card_posLeafCount_le_lt_four_mul_of_computes_majority {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {F : Formula signature n} (hF : F.Computes interpretation (majority n)) :
    #{i : Fin n | F.posLeafCount i ≤ r} < 4 * r := by
  let t := (n + 1) / 2
  have hsep := majority_layer_sep hn hF
  obtain ⟨hpos, hharm⟩ := sum_inv_posLeafCount_le_of_separates_weightLayer (k := t)
    (by omega) (by omega) hsep.1 hsep.2
  have hlt4 : (n : ℝ) ^ 2 / ((t : ℝ) * ((n + 1 - t : ℕ) : ℝ)) < 4 := by
    rw [div_lt_iff₀ (mul_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)))]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).2 <|
      calc n ^ 2 = n * n := sq n
        _ < n * (n + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hn
        _ ≤ (2 * t) * (2 * (n + 1 - t)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (t * (n + 1 - t)) := by ring
  let S := (univ : Finset (Fin n)).filter fun i => F.posLeafCount i ≤ r
  have hS : (#S : ℝ) / r ≤ ∑ i : Fin n, (F.posLeafCount i : ℝ)⁻¹ :=
    calc (#S : ℝ) / r = ∑ _i ∈ S, (r : ℝ)⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ ∑ i ∈ S, (F.posLeafCount i : ℝ)⁻¹ := Finset.sum_le_sum fun i hi =>
          inv_anti₀ (Nat.cast_pos.2 (hpos i)) (Nat.cast_le.2 (mem_filter.1 hi).2)
      _ ≤ ∑ i : Fin n, (F.posLeafCount i : ℝ)⁻¹ :=
          Finset.sum_le_univ_sum_of_nonneg fun i => inv_nonneg.2 (Nat.cast_nonneg _)
  exact (Nat.cast_lt (α := ℝ)).1 <| by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (div_lt_iff₀ (Nat.cast_pos.2 hr)).1 (hS.trans_lt (hharm.trans_lt hlt4))

/-- **At most three read-once variables in any De Morgan formula for `majority n`.** -/
theorem card_readOnce_le_three_of_computes_majority {n : ℕ} (hn : 1 ≤ n)
    {F : Formula signature n} (hF : F.Computes interpretation (majority n)) :
    #{i : Fin n | F.posLeafCount i + F.negLeafCount i ≤ 1} ≤ 3 := by
  have hsub : #{i : Fin n | F.posLeafCount i + F.negLeafCount i ≤ 1} ≤
      #{i : Fin n | F.posLeafCount i ≤ 1} :=
    card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, by have := (mem_filter.1 hi).2; omega⟩
  have hlt := card_posLeafCount_le_lt_four_mul_of_computes_majority hn le_rfl hF
  omega

end ThresholdMultiplicity

section AMHMIntegrality

/-- **Master AM–HM integrality lower bound for threshold separators**: for `1 ≤ k ≤ n`,
`K = k * (n + 1 - k)`, and `q = K / n`, every De Morgan formula separating `weightLayer n k` from
`weightLayer n (k - 1)` satisfies
`n * (q + 1) - n * q * (n * (q + 1) - K) / K ≤ F.totalPosLeaves`. -/
theorem amhm_integrality_le_totalPosLeaves_of_separates_weightLayer {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {F : Formula signature n}
    (hA : ∀ a ∈ BitString.weightLayer n k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer n (k - 1), F.eval interpretation b = false) :
    let K := k * (n + 1 - k)
    let q := K / n
    n * (q + 1) - n * q * (n * (q + 1) - K) / K ≤ F.totalPosLeaves := by
  intro K q
  obtain ⟨hm, hharm⟩ := sum_inv_posLeafCount_le_of_separates_weightLayer hk1 hkn hA hB
  have hn : 1 ≤ n := by omega
  have hnK : n ≤ K :=
    calc n = (k - 1) + (n + 1 - k) := by omega
      _ ≤ (k - 1) * (n + 1 - k) + (n + 1 - k) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = K := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.div_pos hnK hn)
  have hsec_nat (m : ℕ) : (2 * q + 1) * m ≤ q * (q + 1) + m * m := by
    rcases le_or_gt m q with h | h <;> obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    · exact (show q * (q + 1) + m * m = (2 * q + 1) * m + (d * d + d) by rw [hd]; ring) ▸
        Nat.le_add_right _ _
    · exact (show q * (q + 1) + m * m = (2 * q + 1) * m + (d * d + d) by
        rw [hd, Nat.succ_eq_add_one]; ring) ▸ Nat.le_add_right _ _
  have hsec (i : Fin n) :
      (2 * (q : ℝ) + 1 - F.posLeafCount i) / (q * (q + 1)) ≤ (F.posLeafCount i : ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.2 (hm i)),
      sub_mul, sub_le_iff_le_add]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).2 (hsec_nat (F.posLeafCount i))
  have hsum_sec : ((n : ℝ) * (2 * q + 1) - F.totalPosLeaves) / (q * (q + 1)) ≤ n ^ 2 / K :=
    calc ((n : ℝ) * (2 * q + 1) - F.totalPosLeaves) / (q * (q + 1))
        = ∑ i : Fin n, (2 * (q : ℝ) + 1 - F.posLeafCount i) / (q * (q + 1)) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
            card_univ, Fintype.card_fin, nsmul_eq_mul, Formula.totalPosLeaves, Nat.cast_sum]
      _ ≤ ∑ i : Fin n, (F.posLeafCount i : ℝ)⁻¹ := Finset.sum_le_sum fun i _ => hsec i
      _ ≤ n ^ 2 / K := by simpa [K, Nat.cast_mul] using hharm
  have hcross : (K : ℝ) * ((n : ℝ) * (2 * q + 1) - F.totalPosLeaves) ≤
      (n : ℝ) ^ 2 * (q * (q + 1)) := by
    rwa [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (hn.trans hnK)), mul_comm _ (K : ℝ)] at
      hsum_sec
  have hKn : K < n * (q + 1) := Nat.lt_mul_div_succ K hn
  by_cases hS : n * (q + 1) ≤ F.totalPosLeaves
  · exact (Nat.sub_le _ _).trans hS
  · have hnat : K * (n * (q + 1) - F.totalPosLeaves) ≤ n * q * (n * (q + 1) - K) := by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_mul K, Nat.cast_mul (n * q), Nat.cast_mul n q,
        Nat.cast_sub (by omega), Nat.cast_sub hKn.le, Nat.cast_mul n, Nat.cast_add, Nat.cast_one]
      exact le_of_sub_nonneg <| (show (n : ℝ) * q * (n * (q + 1) - K) -
        K * (n * (q + 1) - F.totalPosLeaves) =
        n ^ 2 * (q * (q + 1)) - K * (n * (2 * q + 1) - F.totalPosLeaves) by ring) ▸
        sub_nonneg.2 hcross
    have hdiv : n * (q + 1) - F.totalPosLeaves ≤ n * q * (n * (q + 1) - K) / K :=
      (Nat.le_div_iff_mul_le (hn.trans hnK)).2 (by rwa [mul_comm])
    omega

/-- Positive-leaf Khrapchenko with dead-weight negation penalty on adjacent Hamming layers. -/
theorem mul_add_totalNegLeaves_le_leafSize_of_separates_weightLayer {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {F : Formula signature n}
    (hA : ∀ a ∈ BitString.weightLayer n k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer n (k - 1), F.eval interpretation b = false) :
    k * (n + 1 - k) ≤ F.totalPosLeaves ∧ k * (n + 1 - k) + F.totalNegLeaves ≤ F.leafSize := by
  set K := k * (n + 1 - k)
  have hquot : n * (K / n) * (n * (K / n + 1) - K) / K ≤ n * (K / n + 1) - K :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.mul_div_le K n))
  have hpos : K ≤ F.totalPosLeaves :=
    (Nat.sub_sub_self (Nat.lt_mul_div_succ K (by omega)).le).symm.le.trans <|
      (Nat.sub_le_sub_left hquot _).trans
        (amhm_integrality_le_totalPosLeaves_of_separates_weightLayer hk1 hkn hA hB)
  exact ⟨hpos, F.totalPosLeaves_add_totalNegLeaves ▸ Nat.add_le_add_right hpos _⟩

/-- Whenever `¬ n ∣ K`, every separator of `(L_k, L_{k-1})` has at least `K + 1` positive leaves. -/
theorem khrapchenko_add_one_le_totalPosLeaves_of_not_dvd {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hndvd : ¬ n ∣ k * (n + 1 - k))
    {F : Formula signature n}
    (hA : ∀ a ∈ BitString.weightLayer n k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer n (k - 1), F.eval interpretation b = false) :
    k * (n + 1 - k) + 1 ≤ F.totalPosLeaves := by
  set K := k * (n + 1 - k)
  have hmaster : n * (K / n + 1) - n * (K / n) * (n * (K / n + 1) - K) / K ≤ F.totalPosLeaves :=
    amhm_integrality_le_totalPosLeaves_of_separates_weightLayer hk1 hkn hA hB
  have hKn : K < n * (K / n + 1) := Nat.lt_mul_div_succ K (by omega)
  have hquot : n * (K / n) * (n * (K / n + 1) - K) / K < n * (K / n + 1) - K :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).2 <|
      mul_comm K (n * (K / n + 1) - K) ▸ Nat.mul_lt_mul_of_pos_right
        (lt_of_le_of_ne (Nat.mul_div_le K n) fun h => hndvd ⟨K / n, h.symm⟩) (Nat.sub_pos_of_lt hKn)
  omega

private theorem majority_formulaSize_ge_add_one {n : ℕ} (hn : 1 ≤ n)
    (hndvd : ¬ n ∣ ((n + 1) / 2) * (n + 1 - (n + 1) / 2)) :
    ((n + 1) / 2) * (n + 1 - (n + 1) / 2) + 1 ≤ formulaSize (majority n) := by
  rw [le_formulaSize_iff]
  intro F hF
  have hsep := majority_layer_sep hn hF
  exact (khrapchenko_add_one_le_totalPosLeaves_of_not_dvd (by omega) (by omega) hndvd
    hsep.1 hsep.2).trans (F.totalPosLeaves_add_totalNegLeaves ▸ Nat.le_add_right _ _)

/-- Strict `+1` beat-Khrapchenko lower bound for all odd `majority (2 * m + 1)` (`m ≥ 1`). -/
theorem majority_odd_formulaSize_ge_add_one {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) ^ 2 + 1 ≤ formulaSize (majority (2 * m + 1)) := by
  have hk : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hK : (m + 1) * (2 * m + 1 + 1 - (m + 1)) = (m + 1) ^ 2 := by
    rw [show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega, sq]
  have hndvd : ¬ (2 * m + 1) ∣ (m + 1) ^ 2 := fun ⟨c, hc⟩ => by
    have := Nat.le_of_dvd one_pos <| (Nat.dvd_add_right (dvd_mul_right _ (2 * m + 3))).1
      ⟨4 * c, by rw [← mul_left_comm, ← hc]; ring⟩
    omega
  simpa only [hk, hK] using majority_formulaSize_ge_add_one (n := 2 * m + 1) (by omega)
    (by rwa [hk, hK])

/-- Strict `+1` beat-Khrapchenko lower bound for all even `majority (4 * r)` (`r ≥ 1`). -/
theorem majority_four_mul_formulaSize_ge_add_one {r : ℕ} (hr : 1 ≤ r) :
    2 * r * (2 * r + 1) + 1 ≤ formulaSize (majority (4 * r)) := by
  have hk : (4 * r + 1) / 2 = 2 * r := by omega
  have hK : 2 * r * (4 * r + 1 - 2 * r) = 2 * r * (2 * r + 1) := by congr 1; omega
  have hndvd : ¬ (4 * r) ∣ 2 * r * (2 * r + 1) := fun ⟨c, hc⟩ => by
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * r)
      (hc.trans (by ring : 4 * r * c = 2 * r * (2 * c)))
    omega
  simpa only [hk, hK] using majority_formulaSize_ge_add_one (n := 4 * r) (by omega)
    (by rwa [hk, hK])

/-- **Unconditional `Ω(√n)` additive excess strictly beyond Khrapchenko on threshold functions**:
for `k ≥ 2` and `n = 2 * k * (k - 1)`, `k * (n + 1 - k) + (k + 1) / 2 ≤ F.totalPosLeaves`. -/
theorem threshold_sqrt_excess_le_totalPosLeaves {k : ℕ} (hk : 2 ≤ k)
    {F : Formula signature (2 * k * (k - 1))}
    (hA : ∀ a ∈ BitString.weightLayer (2 * k * (k - 1)) k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer (2 * k * (k - 1)) (k - 1), F.eval interpretation b = false) :
    k * (2 * k * (k - 1) + 1 - k) + (k + 1) / 2 ≤ F.totalPosLeaves := by
  have hkn : k ≤ 2 * k * (k - 1) :=
    (Nat.le_mul_of_pos_left k two_pos).trans (Nat.le_mul_of_pos_right _ (by omega))
  refine le_trans ?_ (amhm_integrality_le_totalPosLeaves_of_separates_weightLayer
    (by omega) hkn hA hB)
  clear F hA hB hkn
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  set P := (m + 2) * (m + 1)
  have hP_pos : 0 < P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hK_split : P * (2 * m + 3) = 2 * P * (m + 1) + P := by ring
  have hq : P * (2 * m + 3) / (2 * P) = m + 1 := by
    rw [hK_split, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [show 2 * (m + 2) * (m + 2 - 1) = 2 * P by rw [show m + 2 - 1 = m + 1 by omega, mul_assoc],
    Nat.sub_eq_of_eq_add (show 2 * P + 1 = (m + 1) * (2 * m + 3) + (m + 2) by dsimp only [P]; ring),
    ← mul_assoc, hq, show m + 1 + 1 = m + 2 by omega,
    show 2 * P * (m + 2) = P * (2 * m + 3) + P by ring, Nat.add_sub_cancel_left]
  set d := (m + 3) / 2
  have hd_le_P : d ≤ P :=
    (show d ≤ m + 2 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hgap : (2 * m + 3) * (d - 1) < P := by
    have : 2 * ((2 * m + 3) * (d - 1)) < 2 * P :=
      ((mul_left_comm 2 _ _).le.trans
        (Nat.mul_le_mul_left _ (by omega : 2 * (d - 1) ≤ m + 1))).trans_lt
        ((show 2 * P = (2 * m + 4) * (m + 1) by dsimp only [P]; ring).symm ▸
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _))
    omega
  have hdiv_le : 2 * P * (m + 1) * P / (P * (2 * m + 3)) ≤ P - d :=
    Nat.lt_add_one_iff.1 <| (Nat.div_lt_iff_lt_mul (Nat.mul_pos hP_pos (by omega))).2 <| by
      rw [show P - d + 1 = P - (d - 1) by omega, Nat.sub_mul,
        show 2 * P * (m + 1) * P = P * (2 * P * (m + 1)) by ring,
        show P * (P * (2 * m + 3)) - (d - 1) * (P * (2 * m + 3)) =
          P * (P * (2 * m + 3) - (2 * m + 3) * (d - 1)) by rw [Nat.mul_sub]; congr 1; ring]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.lt_sub_of_add_lt (by rw [hK_split]; exact Nat.add_lt_add_left hgap _)) hP_pos
  exact Nat.le_sub_of_add_le <| by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_of_le_sub' hd_le_P hdiv_le) _

/-- Formula-size corollary: `k * (n + 1 - k) + (k + 1) / 2 ≤ formulaSize (threshold n k)` at
`n = 2 * k * (k - 1)` (`k ≥ 2`). -/
theorem threshold_sqrt_excess_le_formulaSize {k : ℕ} (hk : 2 ≤ k) :
    k * (2 * k * (k - 1) + 1 - k) + (k + 1) / 2 ≤ formulaSize (threshold (2 * k * (k - 1)) k) := by
  rw [le_formulaSize_iff]
  intro F hF
  exact (threshold_sqrt_excess_le_totalPosLeaves hk (F := F)
    (fun a ha => (hF a).trans (by simp [threshold_apply, BitString.mem_weightLayer.1 ha]))
    (fun b hb => (hF b).trans (by
      simp only [threshold_apply, BitString.mem_weightLayer.1 hb, decide_eq_false_iff_not]
      omega))).trans (F.totalPosLeaves_add_totalNegLeaves ▸ Nat.le_add_right _ _)

/-- **Formula-depth cliff improvement beyond Khrapchenko at all Mersenne majority sizes**:
for every `d ≥ 1`, `2 * d + 1 ≤ formulaDepth (majority (2 ^ (d + 1) - 1))`. -/
theorem two_mul_add_one_le_formulaDepth_majority_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    2 * d + 1 ≤ formulaDepth (majority (2 ^ (d + 1) - 1)) := by
  have hpow : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hd
  have hsz : 2 ^ (2 * d) + 1 ≤ formulaSize (majority (2 ^ (d + 1) - 1)) := by
    rw [show 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 by rw [pow_succ]; omega]
    simpa only [show 2 ^ d - 1 + 1 = 2 ^ d by omega, ← pow_mul, mul_comm d 2] using
      majority_odd_formulaSize_ge_add_one (m := 2 ^ d - 1) (by omega)
  exact Nat.le_trans ((Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega))
    (clog_le_formulaDepth_of_le_leafSize fun F hF => hsz.trans (formulaSize_le hF))

/-- Exact De Morgan formula size of `majority 3` is `5` (tight at the `+1` boundary). -/
theorem formulaSize_majority_three : formulaSize (majority 3) = 5 := by
  refine le_antisymm ?_ (by simpa using majority_odd_formulaSize_ge_add_one (m := 1) le_rfl)
  let F : Formula signature 3 :=
    ((Formula.input 0).and (Formula.input 1)).or
      (((Formula.input 0).or (Formula.input 1)).and (Formula.input 2))
  refine (formulaSize_le (F := F) fun x => ?_).trans_eq rfl
  simp only [F, Formula.eval_or, Formula.eval_and, Formula.eval_input, majority, threshold_apply,
    BitString.weight_eq_sum_toNat, Fin.sum_univ_three]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

end AMHMIntegrality

end Boolean

end Cslib.Circuits
