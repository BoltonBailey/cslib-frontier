/-
Copyright (c) 2026 Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.Internal.ReadOnceRestriction
import CslibFrontier.Foundations.Combinatorics.FunctionPlaces
import CslibFrontier.Foundations.Data.BitString.Parity.Weight
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core `m`-Bit `AC⁰` Average-Case Ceiling for Parity Halving

This module defines the Parity Halving relation (`parityHalvingAccepts`) and combines Håstad's
switching lemma [Hastad1986] (Stage 1) with the Stage 2 read-once restriction and Stage 3
complex-product Fourier bound from
`CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.Internal.ReadOnceRestriction` to prove
the Stage 3 affine ceiling (`card_agree_affine_parityHalving_le`) and the core `m`-bit finite
`AC⁰` average-case ceiling (`parityHalving_mbit_ac0_avg_win_le`) for Parity Halving
[WattsKothariSchaefferTal2019], [GrierSchaeffer2020], completely decoupled from `PoorMansCat`.

## Main definitions

* `Cslib.Quantum.parityHalvingAccepts`: the `n`-bit Parity Halving relation.

## Main results

* `Cslib.Quantum.card_agree_affine_parityHalving_le`: Stage 3 affine parity-halving ceiling
  `1 / 2 + (√2)⁻¹ ^ k`.
* `Cslib.Quantum.parityHalving_mbit_ac0_avg_win_le`: core `m`-bit finite `AC⁰` average-case
  ceiling.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. B. Watts, R. Kothari, L. Schaeffer, A. Tal, *Exponential separation between shallow quantum
  circuits and unbounded fan-in shallow classical circuits*][WattsKothariSchaefferTal2019]
* [D. Grier, L. Schaeffer, *Interactive shallow Clifford circuits: quantum advantage against NC¹
  and beyond*][GrierSchaeffer2020]
-/

public section

namespace Cslib.Quantum

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.DecisionTree Finset
open Cslib.Quantum.ParityHalvingAC0.Internal

/-! ### 1. Parity Halving relation and Stage 3 affine ceiling -/

/-- Acceptance predicate for the `n`-bit Parity Halving relation: the parity of `y` equals the
second least-significant bit `(weight x / 2) % 2` of the Hamming weight of `x`. -/
@[expose] def parityHalvingAccepts (n : ℕ) (x y : BitString n) : Prop :=
  parity n y = decide ((BitString.weight x / 2) % 2 = 1)

instance (n : ℕ) (x y : BitString n) : Decidable (parityHalvingAccepts n x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- Any affine Boolean function `parityOn S w ^^ c` on `k ≥ 1` free bits with fixed-bit weight
`W₀` agrees with the parity-halving target `((weight w + W₀) / 2) % 2` on at most a
`1 / 2 + (√2)⁻¹ ^ k` fraction of the `2 ^ (k - 1)` even-weight completions. -/
theorem card_agree_affine_parityHalving_le {k : ℕ} (hk : 1 ≤ k) (W₀ : ℕ)
    (S : Finset (Fin k)) (c : Bool) :
    ((Finset.univ.filter fun w : BitString k =>
        (BitString.weight w + W₀) % 2 = 0 ∧
        (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)).card : ℝ) ≤
      (1 / 2 + (Real.sqrt 2)⁻¹ ^ k) * (2 ^ (k - 1) : ℝ) := by
  rw [← filter_filter]
  set E := univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0
  set G := E.filter fun w => (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)
  have hIpow (w : BitString k) (hw : w ∈ E) :
      Complex.I ^ (BitString.weight w + W₀) =
        ((signVal (decide (((BitString.weight w + W₀) / 2) % 2 = 1)) : ℝ) : ℂ) := by
    have hev : (BitString.weight w + W₀) % 2 = 0 := (mem_filter.1 hw).2
    rw [show BitString.weight w + W₀ = 2 * ((BitString.weight w + W₀) / 2) by omega,
      pow_mul, Complex.I_sq]
    rcases Nat.mod_two_eq_zero_or_one ((BitString.weight w + W₀) / 2) with h | h
    · simpa [h, signVal_false] using (Nat.even_iff.2 h).neg_one_pow (α := ℂ)
    · simpa [h, signVal_true] using (Nat.odd_iff.2 h).neg_one_pow (α := ℂ)
  have hsum_val :
      ((signVal c : ℝ) : ℂ) *
          ∑ w ∈ E, ((signVal (parityOn S w) : ℝ) : ℂ) * Complex.I ^ (BitString.weight w + W₀) =
        ((2 * (G.card : ℝ) - (E.card : ℝ) : ℝ) : ℂ) := by
    rw [mul_sum, sum_congr rfl fun w hw => by
      rw [hIpow w hw, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (signVal c), ← signVal_xor,
        ← Complex.ofReal_mul, signVal_mul_signVal, apply_ite Complex.ofReal,
        Complex.ofReal_neg, Complex.ofReal_one]]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one,
      card_filter_not, Nat.cast_sub (card_filter_le _ _)]
    push_cast
    ring
  have hle : 2 * (G.card : ℝ) - (E.card : ℝ) ≤ (Real.sqrt 2) ^ k := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hsum_val, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_signVal, one_mul]
    exact norm_sum_evenWeight_sign_I_pow_le W₀ S
  have hpow_eq : (Real.sqrt 2)⁻¹ ^ k * (2 * (2 ^ (k - 1) : ℝ)) = (Real.sqrt 2) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk, ← mul_pow,
      show (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 by
        rw [inv_mul_eq_iff_eq_mul₀ (by positivity), Real.mul_self_sqrt (by norm_num)]]
  have hEcard : (E.card : ℝ) = (2 ^ (k - 1) : ℝ) := by exact_mod_cast card_evenOffset hk W₀
  linarith

/-! ### 2. Double-counting identities and Stage 1–3 combination -/

private theorem div_le_div_of_nat_mul_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : d * a ≤ c * b) : (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (mul_comm a d).trans_le h

/-- Exact subcube-average preservation by double counting whenever every `b ∈ W` agrees with
exactly `d` elements of `S` and `#S = d * 2 ^ (m - k)`. -/
private theorem sum_subcube_win_eq_of_regular {α β : Type*} {m k d : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (S : Finset α) (W : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)]
    (hreg : ∀ b ∈ W, (S.filter fun a => r a b).card = d)
    (hS : S.card = d * 2 ^ (m - k)) :
    ∑ a ∈ S, ((W.filter fun b => r a b).card : ℝ) / (2 ^ (k - 1) : ℝ) =
      (S.card : ℝ) * ((W.card : ℝ) / (2 ^ (m - 1) : ℝ)) := by
  have hdc : ∑ a ∈ S, (W.filter fun b => r a b).card = W.card * d := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact (sum_congr rfl fun b hb => (card_filter ..).symm.trans (hreg b hb)).trans (by simp)
  have hnat : 2 ^ (m - 1) * (∑ a ∈ S, (W.filter fun b => r a b).card) =
      2 ^ (k - 1) * S.card * W.card := by
    rw [hdc, hS, show 2 ^ (m - 1) = 2 ^ (k - 1) * 2 ^ (m - k) by
      rw [← pow_add]
      congr 1
      omega]
    ring
  have hreal : (2 ^ (m - 1) : ℝ) * (∑ a ∈ S, ((W.filter fun b => r a b).card : ℝ)) =
      (2 ^ (k - 1) : ℝ) * (S.card : ℝ) * (W.card : ℝ) := by exact_mod_cast hnat
  rw [← sum_div]
  field_simp [show (2 ^ (m - 1) : ℝ) ≠ 0 by positivity,
    show (2 ^ (k - 1) : ℝ) ≠ 0 by positivity]
  linarith

/-- Exact Stage 2 average preservation: averaging the subcube win rate over all Stage-2
restrictions `u : Fin m → Fin (2 * B)` reproduces the exact global even-weight win rate. -/
private theorem stageTwo_sum_subWin_eq {m B : ℕ} (hB : 2 ≤ B) (W₁ : ℕ)
    (P : BitString m → Prop) [DecidablePred P] :
    let avg : ℝ := ((Finset.univ.filter fun w : BitString m =>
      (BitString.weight w + W₁) % 2 = 0 ∧ P w).card : ℝ) / (2 ^ (m - 1) : ℝ)
    ∑ u : Fin m → Fin (2 * B),
        (if stageTwoFreeCount B u = 0 then avg
         else ((Finset.univ.filter fun w : BitString m =>
           (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ) /
           (2 ^ (stageTwoFreeCount B u - 1) : ℝ)) =
      ((Finset.univ : Finset (Fin m → Fin (2 * B))).card : ℝ) * avg := by
  intro avg
  set W := univ.filter fun w : BitString m => (BitString.weight w + W₁) % 2 = 0 ∧ P w
  obtain ⟨hAfree, hAfalse, hAtrue⟩ := card_stageTwo_buckets hB
  have hfc_mem (u : Fin m → Fin (2 * B)) : stageTwoFreeCount B u ∈ range (m + 1) :=
    mem_range.2 (Nat.lt_succ_of_le (by
      simpa only [stageTwoFreeCount, card_univ, Fintype.card_fin] using
        card_filter_le (univ : Finset (Fin m)) (fun i => (u i).val < 2)))
  rw [← sum_fiberwise_of_maps_to (g := stageTwoFreeCount B) (t := range (m + 1)) fun u _ =>
    hfc_mem u]
  refine (sum_congr rfl fun k hk => ?_).trans (by
    rw [← sum_mul, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem fun u _ => hfc_mem u])
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact (sum_congr rfl (g := fun _ => avg) fun u hu => by
      simp only [ite_eq_left (mem_filter.1 hu).2]).trans (by simp)
  · have hkm : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
    set U := univ.filter fun u : Fin m → Fin (2 * B) => stageTwoFreeCount B u = k
    have hcount_agree (w : BitString m) :
        (U.filter fun u => (stageTwoAssign B u).Agrees w).card =
          m.choose k * 2 ^ k * (B - 1) ^ (m - k) := by
      let A (i : Fin m) : Finset (Fin (2 * B)) := univ.filter fun v =>
        ∀ b, (if v.val < 2 then none else if v.val ≤ B then some false else some true) =
          some b → w i = b
      have hA_free (i : Fin m) : #{v ∈ A i | v.val < 2} = 2 := by
        convert hAfree using 2
        ext v
        simp only [A, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro h1 b hb
        simp only [ite_eq_left h1, reduceCtorEq] at hb
      have hA_fix (i : Fin m) : #{v ∈ A i | ¬ v.val < 2} = B - 1 := by
        have hmem (v : Fin (2 * B)) : (v ∈ A i ∧ ¬ v.val < 2) ↔
            ¬ v.val < 2 ∧ if w i then ¬ v.val ≤ B else v.val ≤ B := by
          simp only [A, mem_filter, mem_univ, true_and, Bool.forall_bool]
          cases w i <;> by_cases h1 : v.val < 2 <;> by_cases h2 : v.val ≤ B <;> simp [h1, h2]
        cases hwi : w i
        · exact (congrArg card (ext fun v => by simpa [mem_filter, hwi] using hmem v)).trans hAfalse
        · exact (congrArg card (ext fun v => by simpa [mem_filter, hwi] using hmem v)).trans hAtrue
      refine (congrArg card (ext fun u => ?_)).trans <|
        (card_pi_places_card A (fun v : Fin (2 * B) => v.val < 2) k).trans ?_
      · rw [mem_filter, mem_filter]
        simp only [A, stageTwoFreeCount, PartialAssignment.Agrees, stageTwoAssign,
          mem_filter, mem_univ, true_and]
        exact and_comm
      · simp_rw [hA_free, hA_fix]
        rw [sum_congr rfl fun S hS => by
          rw [prod_ite_mem_const, Fintype.card_fin, (mem_powersetCard.1 hS).2],
          sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    have hcount_U : U.card = m.choose k * 2 ^ k * (B - 1) ^ (m - k) * 2 ^ (m - k) := by
      have hnot : (univ.filter fun v : Fin (2 * B) => ¬ v.val < 2).card = 2 * (B - 1) := by
        rw [card_filter_not, card_univ, Fintype.card_fin, hAfree]
        omega
      have h := card_places_card (ι := Fin m) (fun v : Fin (2 * B) => v.val < 2) k
      simp only [Fintype.card_fin, hAfree, hnot] at h
      have hU_eq : U = univ.filter fun f : Fin m → Fin (2 * B) =>
          (univ.filter fun i : Fin m => (f i).val < 2).card = k := by
        ext u
        rw [mem_filter, mem_filter]
        simp only [stageTwoFreeCount, mem_univ, true_and]
      rw [hU_eq, h, mul_pow]
      ring
    have hcongr : ∑ u ∈ U,
        (if stageTwoFreeCount B u = 0 then avg
         else ((univ.filter fun w : BitString m =>
           (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ) /
           (2 ^ (stageTwoFreeCount B u - 1) : ℝ)) =
        ∑ u ∈ U, ((W.filter fun w => (stageTwoAssign B u).Agrees w).card : ℝ) /
          (2 ^ (k - 1) : ℝ) :=
      sum_congr rfl fun u hu => by
        rw [ite_eq_right (Nat.ne_of_gt ((mem_filter.1 hu).2.symm ▸ hkpos)), (mem_filter.1 hu).2]
        congr 3
        ext w
        simp only [W, mem_filter, mem_univ, true_and]
        tauto
    rw [hcongr]
    exact sum_subcube_win_eq_of_regular hkpos hkm U W (fun u w => (stageTwoAssign B u).Agrees w)
      (fun w _ => hcount_agree w) hcount_U

/-- Lifting a decision tree `t` on `Fin m` restricted by `ρ` (with `#ρ.free = m₁` and
`e : Fin m₁ ≃ ρ.free`) to a decision tree on `Fin m₁` of no greater depth. -/
private def pullBackTree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (t : DecisionTree (Fin m) Bool) : DecisionTree (Fin m₁) Bool :=
  match t with
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    if h : i ∈ ρ.free then
      .node (e.symm ⟨i, h⟩) (pullBackTree ρ e t₀) (pullBackTree ρ e t₁)
    else
      cond ((ρ i).getD false) (pullBackTree ρ e t₁) (pullBackTree ρ e t₀)

private def fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : BitString m :=
  fun i => if h : i ∈ ρ.free then w (e.symm ⟨i, h⟩) else (ρ i).getD false

private noncomputable def freeEquiv {m k : ℕ} (σ : PartialAssignment (Fin m))
    (hfree : σ.free.card = k) : Fin k ≃ σ.free :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfree])).symm

private theorem agrees_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : ρ.Agrees (fillFree ρ e w) := fun i b hb => by
  simp [fillFree, PartialAssignment.mem_free, hb]

private theorem fill_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : ρ.fill (fillFree ρ e w) = fillFree ρ e w :=
  PartialAssignment.agrees_iff_fill_eq.1 (agrees_fillFree ρ e w)

private theorem fillFree_restrict {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    {x : BitString m} (hx : ρ.Agrees x) :
    fillFree ρ e (fun j => x (e j).val) = x := by
  funext i
  by_cases hi : i ∈ ρ.free
  · simp [fillFree, hi]
  · cases hρi : ρ i with
    | none => exact absurd (PartialAssignment.mem_free.2 hρi) hi
    | some b => simp [fillFree, hi, hρi, (hx i b hρi).symm]

private theorem restrict_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) :
    (fun j : Fin m₁ => fillFree ρ e w (e j).val) = w :=
  funext fun j => by simp [fillFree, (e j).property]

private theorem weight_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) :
    BitString.weight (fillFree ρ e w) =
      BitString.weight w + (univ.filter fun i : Fin m => ρ i = some true).card := by
  simp only [BitString.weight_eq_sum_toNat]
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun i : Fin m => i ∈ ρ.free)]
  congr 1
  · rw [filter_mem_eq_inter, univ_inter, ← sum_attach ρ.free]
    exact sum_bij (fun a _ => e.symm a) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun j _ => ⟨e j, mem_attach _ _, e.symm_apply_apply j⟩)
      (fun a _ => by simp [fillFree, a.property])
  · rw [card_filter, ← sum_subset (filter_subset (fun i : Fin m => i ∉ ρ.free) univ)]
    · refine sum_congr rfl fun i hi => ?_
      have hni : i ∉ ρ.free := (mem_filter.1 hi).2
      cases hρ : ρ i with
      | none => exact absurd (PartialAssignment.mem_free.2 hρ) hni
      | some b => cases b <;> simp [fillFree, hni, hρ]
    · intro i _ hi
      simp [PartialAssignment.mem_free.1 (by simpa using hi)]

private theorem eval_pullBackTree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (t : DecisionTree (Fin m) Bool) (w : BitString m₁) :
    (pullBackTree ρ e t).eval w = t.eval (fillFree ρ e w) := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hi : i ∈ ρ.free
    · simp [pullBackTree, hi, fillFree, ih₀, ih₁]
    · cases h : (ρ i).getD false <;> simp [pullBackTree, hi, fillFree, h, ih₀, ih₁]

private theorem depth_pullBackTree_le {m m₁ : ℕ} (ρ : PartialAssignment (Fin m))
    (e : Fin m₁ ≃ ρ.free) (t : DecisionTree (Fin m) Bool) :
    (pullBackTree ρ e t).depth ≤ t.depth := by
  induction t with
  | leaf _ => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hi : i ∈ ρ.free
    · simp only [pullBackTree, dite_eq_left hi, DecisionTree.depth_node]
      omega
    · cases h : (ρ i).getD false <;>
        simp only [pullBackTree, dite_eq_right hi, h, Bool.cond_false, Bool.cond_true,
          DecisionTree.depth_node] <;> omega

/-- Reindexing an even-weight subcube agreeing with `σ` along `e : Fin k ≃ σ.free` shifts the
weight offset by the number of coordinates fixed to `true` by `σ`. -/
private theorem card_filter_evenWeight_agrees_eq {m k : ℕ}
    (σ : PartialAssignment (Fin m)) (e : Fin k ≃ σ.free) (W₁ : ℕ)
    (P : BitString m → Prop) [DecidablePred P] :
    (univ.filter fun w : BitString m =>
        (BitString.weight w + W₁) % 2 = 0 ∧ σ.Agrees w ∧ P w).card =
      (univ.filter fun z : BitString k =>
        (BitString.weight z +
          ((univ.filter fun i : Fin m => σ i = some true).card + W₁)) % 2 = 0 ∧
        P (fillFree σ e z)).card := by
  refine card_nbij' (fun w j => w (e j).val) (fillFree σ e) (fun w hw => ?_) (fun z hz => ?_)
    (fun w hw => fillFree_restrict σ e (mem_filter.1 hw).2.2.1) (fun z _ => restrict_fillFree σ e z)
  · obtain ⟨hev, hagr, hPw⟩ := (mem_filter.1 hw).2
    have hback := fillFree_restrict σ e hagr
    have hw' := hback ▸ weight_fillFree σ e (fun j => w (e j).val)
    exact mem_filter.2 ⟨mem_univ _, by rwa [← Nat.add_assoc, ← hw'], by rwa [hback]⟩
  · obtain ⟨hev, hPz⟩ := (mem_filter.1 hz).2
    exact mem_filter.2 ⟨mem_univ _, by rwa [weight_fillFree σ e z, Nat.add_assoc],
      agrees_fillFree σ e z, hPz⟩

/-- Reindexing a parity-halving acceptance count on an even-weight subcube along
`e : Fin k ≃ σ.free`. -/
private theorem card_parityHalving_agrees_eq {m k n : ℕ}
    (σ : PartialAssignment (Fin m)) (e : Fin k ≃ σ.free) (W₁ : ℕ)
    (f : BitString m → BitString n) :
    (univ.filter fun w : BitString m =>
        (BitString.weight w + W₁) % 2 = 0 ∧ σ.Agrees w ∧
        parity n (f w) = decide (((BitString.weight w + W₁) / 2) % 2 = 1)).card =
      (univ.filter fun z : BitString k =>
        (BitString.weight z +
          ((univ.filter fun i : Fin m => σ i = some true).card + W₁)) % 2 = 0 ∧
        parity n (f (fillFree σ e z)) =
          decide (((BitString.weight z +
            ((univ.filter fun i : Fin m => σ i = some true).card + W₁)) / 2) % 2 = 1)).card := by
  rw [card_filter_evenWeight_agrees_eq σ e W₁]
  refine congrArg card (ext fun z => ?_)
  simp only [mem_filter, mem_univ, true_and, weight_fillFree σ e z, Nat.add_assoc]

/-- Any restricted subcube with `k ≥ 1` free coordinates contains at most `2 ^ (k - 1)` even-weight
strings satisfying `P`. -/
private theorem card_filter_evenWeight_agrees_le {m k : ℕ} (hk : 1 ≤ k)
    (σ : PartialAssignment (Fin m)) (hfree : σ.free.card = k) (W₁ : ℕ)
    (P : BitString m → Prop) [DecidablePred P] :
    (univ.filter fun w : BitString m =>
        (BitString.weight w + W₁) % 2 = 0 ∧ σ.Agrees w ∧ P w).card ≤ 2 ^ (k - 1) := by
  rw [card_filter_evenWeight_agrees_eq σ (freeEquiv σ hfree) W₁ P, ← card_evenOffset hk]
  exact card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩

/-- Good/bad averaging over a nonempty finite set `S`: if `f ≤ 1` on `S`, `f ≤ bound` outside
`Bad ⊆ S`, and `∑ a ∈ S, f a = #S * avg`, then `avg ≤ #Bad / #S + bound`. -/
private theorem avg_le_bad_ratio_add_of_sum_eq {α : Type*}
    {S Bad : Finset α} (hS : 0 < S.card) (hBad : Bad ⊆ S)
    {f : α → ℝ} {avg bound : ℝ} (hbound : 0 ≤ bound)
    (havg : ∑ a ∈ S, f a = (S.card : ℝ) * avg)
    (hle1 : ∀ a ∈ S, f a ≤ 1) (hgood : ∀ a ∈ S, a ∉ Bad → f a ≤ bound) :
    avg ≤ (Bad.card : ℝ) / (S.card : ℝ) + bound := by
  classical
  have hsum_le : (S.card : ℝ) * avg ≤ (Bad.card : ℝ) + (S.card : ℝ) * bound := by
    calc (S.card : ℝ) * avg = ∑ a ∈ S, f a := havg.symm
      _ ≤ ∑ a ∈ S, ((if a ∈ Bad then (1 : ℝ) else 0) + bound) := sum_le_sum fun a ha => by
          split_ifs with hba
          · linarith [hle1 a ha]
          · simpa using hgood a ha hba
      _ = (Bad.card : ℝ) + (S.card : ℝ) * bound := by
          rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.2 hBad,
            sum_const, nsmul_eq_mul]
  have hSp : (0 : ℝ) < S.card := Nat.cast_pos.2 hS
  rw [← mul_le_mul_iff_right₀ hSp, mul_add, mul_div_cancel₀ _ hSp.ne']
  linarith

/-- Stage 2 + Stage 3 bound on a single shallow subcube: if every output `f j : BitString m₁ → Bool`
(`j : Fin n`) has a decision tree of depth `< s`, then for `B ≥ 2`, `K ≥ 1`, `2 * B * K ≤ m₁`, the
average parity-halving win rate on `{w | (weight w + W₁) % 2 = 0}` is at most
`1 / 2 + (√2)⁻¹ ^ K + (n * s ^ 2) / B ^ 2 + 4 * B / m₁`. -/
private theorem stageTwo_shallow_subcube_bound {m₁ n s B K : ℕ}
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hBK : 2 * B * K ≤ m₁) (W₁ : ℕ)
    (f : BitString m₁ → BitString n)
    (htrees : ∀ j : Fin n, ∃ t : DecisionTree (Fin m₁) Bool,
      t.Computes (fun w => f w j) ∧ t.depth < s) :
    ((Finset.univ.filter fun w : BitString m₁ =>
        (BitString.weight w + W₁) % 2 = 0 ∧
        parity n (f w) = decide (((BitString.weight w + W₁) / 2) % 2 = 1)).card : ℝ) /
      (2 ^ (m₁ - 1) : ℝ) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 + 4 * (B : ℝ) / (m₁ : ℝ) := by
  have hm₁ : 1 ≤ m₁ := by nlinarith
  choose t ht hd using htrees
  let tp : Fin n → DecisionTree (Fin m₁) Bool := fun j => (t j).prune PartialAssignment.empty
  set P : BitString m₁ → Prop :=
    fun w => parity n (f w) = decide (((BitString.weight w + W₁) / 2) % 2 = 1)
  set avg : ℝ := ((univ.filter fun w : BitString m₁ =>
    (BitString.weight w + W₁) % 2 = 0 ∧ P w).card : ℝ) / (2 ^ (m₁ - 1) : ℝ)
  let subWin : (Fin m₁ → Fin (2 * B)) → ℝ := fun u =>
    if stageTwoFreeCount B u = 0 then avg
    else ((univ.filter fun w : BitString m₁ =>
      (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ) /
      (2 ^ (stageTwoFreeCount B u - 1) : ℝ)
  have hsubWin_le_one (u : Fin m₁ → Fin (2 * B)) : subWin u ≤ 1 := by
    simp only [subWin]
    split_ifs with h0
    · rw [div_le_one (by positivity)]
      norm_cast
      rw [← card_evenOffset hm₁ W₁]
      exact card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.1⟩
    · rw [div_le_one (by positivity)]
      exact_mod_cast card_filter_evenWeight_agrees_le (by omega) (stageTwoAssign B u)
        (card_free_stageTwoAssign B u) W₁ P
  let BadFree := univ.filter fun u : Fin m₁ → Fin (2 * B) => 2 * B * stageTwoFreeCount B u ≤ m₁
  let BadDepth (j : Fin n) :=
    univ.filter fun u : Fin m₁ → Fin (2 * B) => 2 ≤ ((tp j).restrict (stageTwoAssign B u)).depth
  let Bad := BadFree ∪ univ.biUnion BadDepth
  have hgood (u : Fin m₁ → Fin (2 * B)) (hu : u ∉ Bad) :
      subWin u ≤ 1 / 2 + (Real.sqrt 2)⁻¹ ^ K := by
    have hnotFree : ¬ 2 * B * stageTwoFreeCount B u ≤ m₁ := fun hle =>
      hu (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hle⟩))
    have hK_le : K ≤ stageTwoFreeCount B u := by nlinarith
    have hkpos : 1 ≤ stageTwoFreeCount B u := by omega
    let σ := stageTwoAssign B u
    let k := stageTwoFreeCount B u
    let e := freeEquiv σ (card_free_stageTwoAssign B u)
    let Wσ := (univ.filter fun i : Fin m₁ => σ i = some true).card
    have haff_trees : ∀ j : Fin n, ∃ T : DecisionTree (Fin k) Bool,
        T.Computes (fun z => f (fillFree σ e z) j) ∧ T.depth ≤ 1 := fun j => by
      have hdep : ((tp j).restrict σ).depth ≤ 1 := by
        by_contra hgt
        exact hu (mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ j,
          mem_filter.2 ⟨mem_univ _, Nat.lt_of_not_ge hgt⟩⟩))
      refine ⟨pullBackTree σ e ((tp j).restrict σ), fun z => ?_,
        (depth_pullBackTree_le σ e _).trans hdep⟩
      rw [eval_pullBackTree, DecisionTree.eval_restrict, fill_fillFree,
        DecisionTree.eval_prune_empty, ht j]
    obtain ⟨S, c, hSc⟩ := exists_parityOn_xor_const_of_forall_depth_le_one
      (fun j z => f (fillFree σ e z) j) haff_trees
    simp only [subWin, ite_eq_right (by omega : stageTwoFreeCount B u ≠ 0)]
    rw [card_parityHalving_agrees_eq σ e W₁ f, div_le_iff₀ (by positivity)]
    have hpow : (Real.sqrt 2)⁻¹ ^ k ≤ (Real.sqrt 2)⁻¹ ^ K :=
      pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))) hK_le
    have haff := card_agree_affine_parityHalving_le hkpos (Wσ + W₁) S c
    simp_rw [← hSc] at haff
    nlinarith [show (0 : ℝ) ≤ (2 ^ (k - 1) : ℝ) by positivity]
  have huniv_card : (univ : Finset (Fin m₁ → Fin (2 * B))).card = (2 * B) ^ m₁ := by simp
  have havg_bound := avg_le_bad_ratio_add_of_sum_eq (S := univ) (Bad := Bad)
    (huniv_card ▸ by positivity) (subset_univ _) (by positivity)
    (stageTwo_sum_subWin_eq hB W₁ P) (fun u _ => hsubWin_le_one u) (fun u _ hu => hgood u hu)
  rw [huniv_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at havg_bound
  have hBad_card : (Bad.card : ℝ) / ((2 * B) ^ m₁ : ℝ) ≤
      (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 + 4 * (B : ℝ) / (m₁ : ℝ) := by
    have hcard_le : (Bad.card : ℝ) ≤ (BadFree.card : ℝ) + ∑ j : Fin n, ((BadDepth j).card : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have h1 : (BadFree.card : ℝ) / ((2 * B) ^ m₁ : ℝ) ≤ 4 * (B : ℝ) / (m₁ : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using
        div_le_div_of_nat_mul_le (by positivity) (by omega : 0 < m₁)
          (card_filter_stageTwoFreeCount_le (m := m₁) hB)
    have hsum2 : (∑ j : Fin n, ((BadDepth j).card : ℝ)) / ((2 * B) ^ m₁ : ℝ) ≤
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 := by
      rw [sum_div]
      refine (sum_le_sum (g := fun _ : Fin n => (s : ℝ) ^ 2 / (B : ℝ) ^ 2) fun j _ => ?_).trans_eq
        (by simp [mul_div_assoc])
      have hdj := hd j
      simpa [Nat.cast_mul, Nat.cast_pow] using
        div_le_div_of_nat_mul_le (by positivity) (by positivity : 0 < B ^ 2)
          ((card_filter_depth_restrict_ge_two_le hB (t j)).trans
            (Nat.mul_le_mul_right _ ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq s).symm)))
    linarith [div_le_div_of_nonneg_right hcard_le (show (0 : ℝ) ≤ ((2 * B) ^ m₁ : ℝ) by positivity),
      add_div (BadFree.card : ℝ) (∑ j : Fin n, ((BadDepth j).card : ℝ)) ((2 * B) ^ m₁ : ℝ)]
  linarith

/-- **Core `m`-bit finite average-case ceiling for `AC⁰` on Parity Halving** (exact `C.size` and
`C.depth`, no subset-wiring overhead): any unbounded fan-in circuit `C` on `m` inputs outputting `n`
bits satisfies the explicit average-case ceiling whenever `s * (16 * s + 1) ^ C.depth ≤ m` and
`2 * B * K ≤ m / (16 * s + 1) ^ C.depth`. -/
theorem parityHalving_mbit_ac0_avg_win_le {m n s B K : ℕ}
    (C : Cslib.Circuits.Circuit Unbounded.signature m n)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ C.depth ≤ m)
    (hBK : 2 * B * K ≤ m / (16 * s + 1) ^ C.depth) :
    ((Finset.univ.filter fun w : BitString m =>
        parity m w = false ∧
        parity n (C.eval Unbounded.interpretation w) =
          decide ((BitString.weight w / 2) % 2 = 1)).card : ℝ) / (2 ^ (m - 1) : ℝ) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (C.size : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((m / (16 * s + 1) ^ C.depth : ℕ) : ℝ) := by
  classical
  set m₁ := m / (16 * s + 1) ^ C.depth
  have hm₁_ge_s : s ≤ m₁ := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hm
  have hm₁_pos : 1 ≤ m₁ := by omega
  have hm₁_le : m₁ ≤ m := Nat.div_le_self _ _
  set R := PartialAssignment.withFree (Fin m) m₁
  have hR_pos : 0 < R.card := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hm₁_le) (by positivity)
  set P : BitString m → Prop := fun w =>
    parity n (C.eval Unbounded.interpretation w) = decide ((BitString.weight w / 2) % 2 = 1)
  set W := univ.filter fun w : BitString m => parity m w = false ∧ P w
  set avg : ℝ := (W.card : ℝ) / (2 ^ (m - 1) : ℝ)
  set Bad₁ := R.filter fun ρ => ∃ k, C.program.depths k ≤ C.depth ∧
    ¬ Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k
  have hBad₁_real : (Bad₁.card : ℝ) / (R.card : ℝ) ≤ (C.size : ℝ) / (2 : ℝ) ^ s := by
    simpa [Nat.cast_pow] using div_le_div_of_nat_mul_le hR_pos (by positivity : 0 < 2 ^ s)
      ((Unbounded.two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hm
        C.depth le_rfl).trans (Nat.mul_le_mul_right _
        (by simpa only [card_univ, Fintype.card_fin] using
          card_filter_le (univ : Finset (Fin C.size)) (fun k => C.program.depths k ≤ C.depth))))
  have hfilt (ρ : PartialAssignment (Fin m)) :
      (W.filter fun x => ρ.Agrees x) =
        univ.filter fun x : BitString m => (BitString.weight x + 0) % 2 = 0 ∧ ρ.Agrees x ∧
          parity n (C.eval Unbounded.interpretation x) =
            decide (((BitString.weight x + 0) / 2) % 2 = 1) := by
    ext x
    have hpar : parity m x = false ↔ BitString.weight x % 2 = 0 := by
      rw [parity_eq_decide_weight, decide_eq_false_iff_not]
      omega
    simp only [W, P, mem_filter, mem_univ, true_and, add_zero, hpar]
    tauto
  let subWin₁ (ρ : PartialAssignment (Fin m)) : ℝ :=
    ((W.filter fun x => ρ.Agrees x).card : ℝ) / (2 ^ (m₁ - 1) : ℝ)
  have hsubWin₁_le_one (ρ : PartialAssignment (Fin m)) (hρ : ρ ∈ R) : subWin₁ ρ ≤ 1 := by
    rw [div_le_one (by positivity), hfilt]
    exact_mod_cast card_filter_evenWeight_agrees_le hm₁_pos ρ (PartialAssignment.mem_withFree.1 hρ)
      0 _
  set bound := 1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
    4 * (B : ℝ) / (m₁ : ℝ)
  have hgood₁ (ρ : PartialAssignment (Fin m)) (hρ : ρ ∈ R) (hnotBad : ρ ∉ Bad₁) :
      subWin₁ ρ ≤ bound := by
    let e := freeEquiv ρ (PartialAssignment.mem_withFree.1 hρ)
    let Wρ := (univ.filter fun i : Fin m => ρ i = some true).card
    have htrees : ∀ j : Fin n, ∃ t : DecisionTree (Fin m₁) Bool,
        t.Computes (fun z => C.eval Unbounded.interpretation (fillFree ρ e z) j) ∧ t.depth < s := by
      intro j
      have hsh : Shallow s ρ fun x => C.eval Unbounded.interpretation x j := by
        change Shallow s ρ fun x => C.program.trace Unbounded.interpretation x (C.outputs j)
        cases hw : C.outputs j with
        | input i => exact shallow_proj hs ρ i
        | gate k =>
          by_contra hdeep
          exact hnotBad (mem_filter.2 ⟨hρ, k,
            by simpa only [Cslib.Circuits.Circuit.outputDepths, Function.comp_apply, hw,
              Program.wireDepths_gateWire] using C.outputDepths_le_depth j, hdeep⟩)
      obtain ⟨t, ht, hdt⟩ := hsh.exists_tree
      refine ⟨pullBackTree ρ e t, fun z => ?_, (depth_pullBackTree_le ρ e t).trans_lt hdt⟩
      rw [eval_pullBackTree, ht, fill_fillFree]
    dsimp only [subWin₁]
    rw [hfilt, card_parityHalving_agrees_eq ρ e 0 (C.eval Unbounded.interpretation)]
    simpa only [add_zero] using stageTwo_shallow_subcube_bound hB hK hBK Wρ
      (fun z => C.eval Unbounded.interpretation (fillFree ρ e z)) htrees
  have havg_eq : ∑ ρ ∈ R, subWin₁ ρ = (R.card : ℝ) * avg := by
    refine sum_subcube_win_eq_of_regular hm₁_pos hm₁_le R W (fun ρ x => ρ.Agrees x)
      (fun x _ => ?_) (by rw [PartialAssignment.card_withFree, Fintype.card_fin])
    rw [← show ((univ : Finset (Fin m)).powersetCard m₁).card = m.choose m₁ by simp]
    refine card_nbij' PartialAssignment.free (fun S => PartialAssignment.outside S x)
      (fun ρ hρ => mem_powersetCard.2
        ⟨subset_univ _, PartialAssignment.mem_withFree.1 (mem_filter.1 hρ).1⟩)
      (fun S hS => mem_filter.2 ⟨PartialAssignment.mem_withFree.2 (by
        rw [PartialAssignment.free_outside]
        exact (mem_powersetCard.1 hS).2), fun i b hb => by
        simp only [PartialAssignment.outside] at hb
        split_ifs at hb
        exact Option.some.inj hb⟩)
      (fun ρ hρ => funext fun i => by
        have hagr := (mem_filter.1 hρ).2
        cases hρi : ρ i with
        | none => simp [PartialAssignment.outside, PartialAssignment.mem_free, hρi]
        | some b => simp [PartialAssignment.outside, PartialAssignment.mem_free, hρi, hagr i b hρi])
      (fun S _ => PartialAssignment.free_outside S x)
  have hdiv := avg_le_bad_ratio_add_of_sum_eq hR_pos (filter_subset _ _) (by positivity)
    havg_eq hsubWin₁_le_one hgood₁
  dsimp only [avg, bound] at hdiv
  linarith

end Cslib.Quantum
