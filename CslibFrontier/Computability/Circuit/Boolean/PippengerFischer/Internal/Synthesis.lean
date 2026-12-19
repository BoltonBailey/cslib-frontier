/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.PippengerFischer.Internal.Simulator

import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Word
import CslibFrontier.Tactic.Synthesis
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# De Morgan circuit synthesis for hierarchical-tape simulation

Synthesizes initialization (`initSimCfg`), Phase A local TM steps (`localStep` at constant cost
`localStepCost k State`), Phase B oblivious 2-adic rebalancing (`rebalanceSimCfg` at cost
`2 * (k + 1) * rebalanceCost K stepNum`), and the full `t`-step run `complexity_simRun_out_le`,
together with the amortized `O(K · T)` gate sum `sum_rebalanceCost_le`.
-/

public section

namespace Cslib.Circuits.Boolean.PippengerFischer.Internal

open Turing Turing.MultiTapeTM Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Two-bit cell codes and general synthesis combinators -/

/-- 2-bit encoding of a 4-element (or smaller) cell alphabet. -/
private structure BitPairCode (α : Type*) where
  encode : α → Bool × Bool
  decode : Bool × Bool → α
  decode_encode : ∀ a, decode (encode a) = a

private def BitPairCode.bit {α : Type*} (code : BitPairCode α) (b : Bool) (a : α) : Bool :=
  if b then (code.encode a).2 else (code.encode a).1

private theorem synthesis_congr_eq {n : ℕ} {s : Set (BooleanFunction n)}
    {f g : BooleanFunction n} {c : ℕ} (h : Synthesis interpretation s {f} c)
    (hfg : ∀ x, f x = g x) : Synthesis interpretation s {g} c :=
  (funext hfg) ▸ h

private theorem synthesis_mux2 {n : ℕ} {s : Set (BooleanFunction n)}
    {c₁ c₂ a b d : BooleanFunction n} (hc₁ : c₁ ∈ s) (hc₂ : c₂ ∈ s)
    (ha : a ∈ s) (hb : b ∈ s) (hd : d ∈ s) :
    Synthesis interpretation s {fun x => if c₁ x then a x else if c₂ x then b x else d x} 8 :=
  (Synthesis.mux hc₂ hb hd).trans (Synthesis.mux (Or.inl hc₁) (Or.inl ha) (Or.inr rfl))

private theorem synthesis_mux3 {n : ℕ} {s : Set (BooleanFunction n)}
    {c₁ c₂ c₃ a₁ a₂ a₃ a₄ : BooleanFunction n}
    (hc₁ : c₁ ∈ s) (hc₂ : c₂ ∈ s) (hc₃ : c₃ ∈ s)
    (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (ha₃ : a₃ ∈ s) (ha₄ : a₄ ∈ s) :
    Synthesis interpretation s
      {fun x => if c₁ x then a₁ x else if c₂ x then a₂ x else if c₃ x then a₃ x else a₄ x} 12 :=
  (synthesis_mux2 hc₂ hc₃ ha₂ ha₃ ha₄).trans (Synthesis.mux (Or.inl hc₁) (Or.inl ha₁) (Or.inr rfl))

private theorem synthesis_family_const {n : ℕ} {ι : Type*} [Fintype ι]
    {s : Set (BooleanFunction n)} (f : ι → BooleanFunction n) (c : ℕ)
    (h : ∀ i : ι, Synthesis interpretation s {f i} c) :
    Synthesis interpretation s (Set.range f) (Fintype.card ι * c) :=
  (Synthesis.family f (fun _ => c) h).mono .rfl .rfl (by simp)

private theorem synthesis_iUnion_const {n : ℕ} {ι : Type*} [Fintype ι]
    {s : Set (BooleanFunction n)} (t : ι → Set (BooleanFunction n)) (c : ℕ)
    (h : ∀ i : ι, Synthesis interpretation s (t i) c) :
    Synthesis interpretation s (⋃ i : ι, t i) (Fintype.card ι * c) :=
  (Synthesis.iUnion t (fun _ => c) h).mono .rfl .rfl (by simp)

/-! ### Wire bundles for blocks, half-tapes, and bidirectional hierarchical tapes -/

private def blockWires {α : Type*} {n j : ℕ} (code : BitPairCode α)
    (b : BitString n → Block α j) : Set (BooleanFunction n) :=
  (Set.range fun r : Fin 6 => fun x => decide ((b x).cnt = r)) ∪
  (Set.range fun p : Fin 5 × Fin (2 ^ j) × Bool =>
    fun x => code.bit p.2.2 ((b x).slots p.1 p.2.1))

private theorem cnt_mem_blockWires {α : Type*} {n j : ℕ} (code : BitPairCode α)
    (b : BitString n → Block α j) (r : Fin 6) :
    (fun x => decide ((b x).cnt = r)) ∈ blockWires code b :=
  Or.inl ⟨r, rfl⟩

private theorem slot_mem_blockWires {α : Type*} {n j : ℕ} (code : BitPairCode α)
    (b : BitString n → Block α j) (r : Fin 5) (i : Fin (2 ^ j)) (bit : Bool) :
    (fun x => code.bit bit ((b x).slots r i)) ∈ blockWires code b :=
  Or.inr ⟨(r, i, bit), rfl⟩

private theorem blockWires_congr {α : Type*} {n j : ℕ} (code : BitPairCode α)
    {b₁ b₂ : BitString n → Block α j} (h : ∀ x, b₁ x = b₂ x) :
    blockWires code b₁ = blockWires code b₂ :=
  congrArg (blockWires code) (funext h)

private def halfTapeWires {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (ht : BitString n → HalfTape α K) : Set (BooleanFunction n) :=
  ⋃ j : Fin (K + 1), blockWires code fun x => ht x j

private def hierTapeWires {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (ht : BitString n → HierTape α K) : Set (BooleanFunction n) :=
  (Set.range fun bit : Bool => fun x => code.bit bit (ht x).head) ∪
  halfTapeWires code (fun x => (ht x).left) ∪
  halfTapeWires code (fun x => (ht x).right)

private theorem head_mem_hierTapeWires {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (ht : BitString n → HierTape α K) (bit : Bool) :
    (fun x => code.bit bit (ht x).head) ∈ hierTapeWires code ht :=
  Or.inl (Or.inl ⟨bit, rfl⟩)

private theorem synthesis_blockSlots {α : Type*} {n j : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)} (b : BitString n → Block α j) (slotCost : Fin 5 → ℕ)
    (h : ∀ (r : Fin 5) (i : Fin (2 ^ j)) (bit : Bool),
      Synthesis interpretation s {fun x => code.bit bit ((b x).slots r i)} (slotCost r)) :
    Synthesis interpretation s
      (Set.range fun q : Fin 5 × Fin (2 ^ j) × Bool =>
        fun x => code.bit q.2.2 ((b x).slots q.1 q.2.1))
      ((∑ r : Fin 5, slotCost r) * 2 * 2 ^ j) :=
  (Synthesis.family _ (fun q : Fin 5 × Fin (2 ^ j) × Bool => slotCost q.1)
    fun ⟨r, i, bit⟩ => h r i bit).mono .rfl .rfl (le_of_eq (by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, smul_eq_mul, ← Finset.mul_sum]
      ring))

/-! ### Block count updates and pair rebalancing synthesis -/

private theorem isBorrow_eq_true (c : Fin 6) :
    (decide (c = 0) || decide (c = 1)) = true ↔ c.val ≤ 1 := by
  fin_cases c <;> decide

private theorem isPush_eq_true (c : Fin 6) :
    (decide (c = 4) || decide (c = 5)) = true ↔ 4 ≤ c.val := by
  fin_cases c <;> decide

private def stepFin6 (dec inc : Bool) (c : Fin 6) : Fin 6 :=
  if dec then (if c.val > 0 then ⟨c.val - 1, by omega⟩ else c)
  else if inc then (if h : c.val < 5 then ⟨c.val + 1, by omega⟩ else c)
  else c

private def stepFin6Dec (r c : Fin 6) : Bool :=
  if r.val = 0 then decide (c = 0) || decide (c = 1)
  else if h : r.val + 1 < 6 then decide (c = ⟨r.val + 1, h⟩)
  else false

private def stepFin6Inc (r c : Fin 6) : Bool :=
  if r.val = 5 then decide (c = 4) || decide (c = 5)
  else if r.val = 0 then false
  else decide (c = ⟨r.val - 1, by omega⟩)

private theorem stepFin6_eq_decide (d i : Bool) (c r : Fin 6) :
    (if d then stepFin6Dec r c else if i then stepFin6Inc r c else decide (c = r)) =
      decide (stepFin6 d i c = r) := by
  revert d i c r
  decide

private theorem synthesis_blockCnt_step {n : ℕ} {s : Set (BooleanFunction n)}
    (cnt cnt' : BitString n → Fin 6) (isDec isInc : BooleanFunction n)
    (hcnt : ∀ r : Fin 6, (fun x => decide (cnt x = r)) ∈ s)
    (hDec : isDec ∈ s) (hInc : isInc ∈ s)
    (hspec : ∀ x, cnt' x = stepFin6 (isDec x) (isInc x) (cnt x)) :
    Synthesis interpretation s (Set.range fun r : Fin 6 => fun x => decide (cnt' x = r)) 60 := by
  refine (synthesis_family_const (fun r : Fin 6 => fun x => decide (cnt' x = r)) 10
    fun r => ?_).mono .rfl .rfl (by simp)
  have hfDec : Synthesis interpretation s {fun x => stepFin6Dec r (cnt x)} 1 := by
    unfold stepFin6Dec
    split_ifs
    · exact (Synthesis.of_mem (hcnt 0)).or (Synthesis.of_mem (hcnt 1))
    · exact (Synthesis.of_mem (hcnt _)).mono .rfl .rfl (by omega)
    · exact Synthesis.const false
  have hfInc : Synthesis interpretation s {fun x => stepFin6Inc r (cnt x)} 1 := by
    unfold stepFin6Inc
    split_ifs
    · exact (Synthesis.of_mem (hcnt 4)).or (Synthesis.of_mem (hcnt 5))
    · exact Synthesis.const false
    · exact (Synthesis.of_mem (hcnt _)).mono .rfl .rfl (by omega)
  have hcomb := (hfDec.union hfInc).trans (synthesis_mux2 (Or.inl hDec) (Or.inl hInc)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl (hcnt r)))
  exact (synthesis_congr_eq hcomb fun x => by
    rw [hspec x, stepFin6_eq_decide]).mono .rfl .rfl (by omega)

private theorem synthesis_rebalancePair_fstSlots {α : Type*} {n j : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)}
    (b : BitString n → Block α j) (p : BitString n → Block α (j + 1))
    (hb : blockWires code b ⊆ s) (hp : blockWires code p ⊆ s) :
    Synthesis interpretation s
      (Set.range fun q : Fin 5 × Fin (2 ^ j) × Bool =>
        fun x => code.bit q.2.2 ((rebalancePair (b x) (p x)).1.slots q.1 q.2.1))
      (32 * 2 ^ j) := by
  refine (synthesis_blockSlots code (fun x => (rebalancePair (b x) (p x)).1) ![4, 8, 4, 0, 0]
    fun r i bit => ?_).mono .rfl .rfl (by simp [Fin.sum_univ_five])
  have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
  let i0 : Fin (2 ^ (j + 1)) := ⟨i.val, by omega⟩
  let i1 : Fin (2 ^ (j + 1)) := ⟨2 ^ j + i.val, by omega⟩
  have hC (c : Fin 6) := hb (cnt_mem_blockWires code b c)
  have hB (r' : Fin 5) := hb (slot_mem_blockWires code b r' i bit)
  have hP (i' : Fin (2 ^ (j + 1))) := hp (slot_mem_blockWires code p 0 i' bit)
  fin_cases r
  · exact synthesis_congr_eq (Synthesis.mux (hC 0) (hP i0) (hB 0)) fun x => by
      simp only [rebalancePair, rebalanceFstSlots, decide_eq_true_eq, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> rfl
  · exact synthesis_congr_eq (synthesis_mux2 (hC 0) (hC 1) (hP i1) (hP i0) (hB 1)) fun x => by
      simp only [rebalancePair, rebalanceFstSlots, decide_eq_true_eq, Fin.ext_iff,
        Fin.val_zero, Fin.val_one]
      split_ifs <;> rfl
  · exact synthesis_congr_eq (Synthesis.mux (hC 1) (hP i1) (hB 2)) fun x => by
      simp only [rebalancePair, rebalanceFstSlots, decide_eq_true_eq, Fin.ext_iff, Fin.val_one]
      split_ifs <;> rfl
  · exact Synthesis.of_mem (hB 3)
  · exact Synthesis.of_mem (hB 4)

private theorem synthesis_rebalancePair_sndSlots {α : Type*} {n j : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)}
    (b : BitString n → Block α j) (p : BitString n → Block α (j + 1))
    (hb : blockWires code b ⊆ s) (hp : blockWires code p ⊆ s)
    (hBor : (fun x => decide ((b x).cnt = 0) || decide ((b x).cnt = 1)) ∈ s)
    (hPush : (fun x => decide ((b x).cnt = 4) || decide ((b x).cnt = 5)) ∈ s) :
    Synthesis interpretation s
      (Set.range fun q : Fin 5 × Fin (2 ^ (j + 1)) × Bool =>
        fun x => code.bit q.2.2 ((rebalancePair (b x) (p x)).2.slots q.1 q.2.1))
      (160 * 2 ^ j) := by
  refine (synthesis_blockSlots code (fun x => (rebalancePair (b x) (p x)).2) ![12, 8, 8, 8, 4]
    fun r i bit => ?_).mono .rfl .rfl (le_of_eq (by
      simp [Fin.sum_univ_five, pow_succ]
      ring))
  have hP (r' : Fin 5) := hp (slot_mem_blockWires code p r' i bit)
  have hmid (r' : Fin 3) := synthesis_congr_eq
    (g := fun x => code.bit bit ((rebalancePair (b x) (p x)).2.slots ⟨r'.val + 1, by omega⟩ i))
    (synthesis_mux2 hBor hPush (hP ⟨r'.val + 2, by omega⟩) (hP ⟨r'.val, by omega⟩)
      (hP ⟨r'.val + 1, by omega⟩)) fun x => by
      simp only [rebalancePair, rebalanceSnd_slots_mid, isBorrow_eq_true, isPush_eq_true]
      split_ifs <;> rfl
  fin_cases r
  · have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
    let r4 : Fin 5 := if i.val < 2 ^ j then 2 else 3
    let r5 : Fin 5 := if i.val < 2 ^ j then 3 else 4
    let i' : Fin (2 ^ j) := if h : i.val < 2 ^ j then ⟨i.val, h⟩
      else ⟨i.val - 2 ^ j, by have := i.isLt; omega⟩
    exact synthesis_congr_eq
      (synthesis_mux3 hBor (hb (cnt_mem_blockWires code b 4)) (hb (cnt_mem_blockWires code b 5))
        (hP 1) (hb (slot_mem_blockWires code b r4 i' bit))
        (hb (slot_mem_blockWires code b r5 i' bit)) (hP 0)) fun x => by
        dsimp only [rebalancePair, rebalanceSnd, r4, r5, i']
        generalize (b x).cnt = c
        fin_cases c <;> by_cases hi : i.val < 2 ^ j <;> simp [Block.push, Block.pop, mergeChunk, hi]
  · exact hmid 0
  · exact hmid 1
  · exact hmid 2
  · exact synthesis_congr_eq (Synthesis.mux hPush (hP 3) (hP 4)) fun x => by
      simp only [rebalancePair, show (⟨4, by omega⟩ : Fin 5) = 4 from rfl,
        rebalanceSnd_slots_four, isPush_eq_true]
      split_ifs <;> rfl

private theorem synthesis_rebalancePair {α : Type*} {n j : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)}
    (b : BitString n → Block α j) (p : BitString n → Block α (j + 1))
    (hb : blockWires code b ⊆ s) (hp : blockWires code p ⊆ s) :
    Synthesis interpretation s
      (blockWires code (fun x => (rebalancePair (b x) (p x)).1) ∪
        blockWires code (fun x => (rebalancePair (b x) (p x)).2))
      (270 * 2 ^ j) := by
  have hisC (r : Fin 6) : (fun x => decide ((b x).cnt = r)) ∈ s := hb (cnt_mem_blockWires code b r)
  have hBP := ((Synthesis.of_mem (hisC 0)).or (Synthesis.of_mem (hisC 1))).union
    ((Synthesis.of_mem (hisC 4)).or (Synthesis.of_mem (hisC 5)))
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  refine (hBP.trans (b := 12 + 32 * 2 ^ j + (60 + 160 * 2 ^ j)) ?_).mono .rfl Set.Subset.rfl
    (by omega)
  let s' := ((Synthesis.Builder.start interpretation s).add hBP).wires
  have hbB : blockWires code b ⊆ s' := hb.trans Set.subset_union_left
  have hpB : blockWires code p ⊆ s' := hp.trans Set.subset_union_left
  have hBor : (fun x => decide ((b x).cnt = 0) || decide ((b x).cnt = 1)) ∈ s' :=
    Or.inr (Or.inl rfl)
  have hPush : (fun x => decide ((b x).cnt = 4) || decide ((b x).cnt = 5)) ∈ s' :=
    Or.inr (Or.inr rfl)
  have hbCnt : Synthesis interpretation s'
      (Set.range fun r : Fin 6 => fun x => decide ((rebalancePair (b x) (p x)).1.cnt = r)) 12 := by
    refine (synthesis_family_const _ 2 fun r : Fin 6 => ?_).mono .rfl .rfl (by simp)
    have h23 (c₀ c₁ c₂ : Fin 6) (h : ∀ c : Fin 6,
        (decide (c = c₀) || decide (c = c₁) || decide (c = c₂)) =
          decide (rebalanceFstCnt c = r)) :=
      synthesis_congr_eq (((Synthesis.of_mem (hbB (cnt_mem_blockWires code b c₀))).or
        (Synthesis.of_mem (hbB (cnt_mem_blockWires code b c₁)))).or
        (Synthesis.of_mem (hbB (cnt_mem_blockWires code b c₂)))) fun x => h (b x).cnt
    fin_cases r <;> first | exact h23 0 2 4 (by decide) | exact h23 1 3 5 (by decide) |
      exact (Synthesis.of_forall_eq_const false fun x =>
        (by decide : ∀ c : Fin 6, decide (rebalanceFstCnt c = _) = false) (b x).cnt).mono
          .rfl .rfl (by omega)
  have hpCnt := synthesis_blockCnt_step (fun x => (p x).cnt)
    (fun x => (rebalancePair (b x) (p x)).2.cnt) _ _ (fun r => hpB (cnt_mem_blockWires code p r))
    hBor hPush fun x => by
      dsimp only [rebalancePair, rebalanceSnd, stepFin6]
      generalize (b x).cnt = c
      fin_cases c <;> rfl
  exact (hbCnt.union (synthesis_rebalancePair_fstSlots code b p hbB hpB)).union
    (hpCnt.union (synthesis_rebalancePair_sndSlots code b p hbB hpB hBor hPush))

private theorem synthesis_rebalanceOne {α : Type*} {n K j : ℕ} (code : BitPairCode α)
    (hj : j < K) {s : Set (BooleanFunction n)} (ht : BitString n → HalfTape α K)
    (hht : halfTapeWires code ht ⊆ s) :
    Synthesis interpretation s (halfTapeWires code fun x => rebalanceOne (ht x) j hj)
      (270 * 2 ^ j) := by
  have hpair := synthesis_rebalancePair code (fun x => ht x ⟨j, by omega⟩)
    (fun x => ht x ⟨j + 1, by omega⟩) ((Set.subset_iUnion _ ⟨j, by omega⟩).trans hht)
    ((Set.subset_iUnion _ ⟨j + 1, by omega⟩).trans hht)
  refine hpair.trans (Synthesis.of_subset (Set.iUnion_subset fun m => ?_))
  by_cases hmj : m.val = j
  · obtain rfl : m = ⟨j, Nat.lt_succ_of_lt hj⟩ := Fin.ext hmj
    exact (blockWires_congr code fun x => rebalanceOne_apply_eq (ht x) j hj).symm ▸
      Set.subset_union_left.trans Set.subset_union_right
  · by_cases hmj1 : m.val = j + 1
    · obtain rfl : m = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext hmj1
      exact (blockWires_congr code fun x => rebalanceOne_apply_succ (ht x) j hj).symm ▸
        Set.subset_union_right.trans Set.subset_union_right
    · exact (blockWires_congr code fun x => rebalanceOne_apply_ne (ht x) j hj m hmj hmj1).symm ▸
        ((Set.subset_iUnion _ m).trans hht).trans Set.subset_union_left

/-- Gate cost of rebalancing a single half-tape at step `stepNum`. -/
def rebalanceCost (K stepNum : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, if 2 ^ (j + 1) ∣ stepNum then 270 * 2 ^ j else 0

private theorem synthesis_rebalanceUpTo {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (stepNum : ℕ) {s : Set (BooleanFunction n)} (ht : BitString n → HalfTape α K)
    (hht : halfTapeWires code ht ⊆ s) :
    ∀ (m : ℕ) (hm : m ≤ K),
      Synthesis interpretation s (halfTapeWires code fun x => rebalanceUpTo stepNum m hm (ht x))
        (∑ j ∈ Finset.range m, if 2 ^ (j + 1) ∣ stepNum then 270 * 2 ^ j else 0)
  | 0, _ => by simpa [rebalanceUpTo] using Synthesis.of_subset (I := interpretation) hht
  | m + 1, hm => by
    have ih := synthesis_rebalanceUpTo code stepNum ht hht m (by omega)
    rw [Finset.sum_range_succ]
    by_cases hdvd : 2 ^ (m + 1) ∣ stepNum
    · simp only [rebalanceUpTo, hdvd, ↓reduceIte]
      exact ih.trans (synthesis_rebalanceOne code (by omega)
        (fun x => rebalanceUpTo stepNum m (by omega) (ht x)) Set.subset_union_right)
    · simp only [rebalanceUpTo, hdvd, ↓reduceIte, add_zero]
      exact ih

private theorem synthesis_rebalanceHierTape {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (stepNum : ℕ) {s : Set (BooleanFunction n)} (ht : BitString n → HierTape α K)
    (hht : hierTapeWires code ht ⊆ s) :
    Synthesis interpretation s (hierTapeWires code fun x => (ht x).rebalance stepNum)
      (2 * rebalanceCost K stepNum) := by
  have hH : (Set.range fun bit : Bool => fun x => code.bit bit (ht x).head) ⊆ s :=
    (Set.subset_union_left.trans Set.subset_union_left).trans hht
  have hL := synthesis_rebalanceUpTo code stepNum (fun x => (ht x).left)
    ((Set.subset_union_right.trans Set.subset_union_left).trans hht) K le_rfl
  have hR := synthesis_rebalanceUpTo code stepNum (fun x => (ht x).right)
    (Set.subset_union_right.trans hht) K le_rfl
  refine (((Synthesis.of_subset hH).union hL).union hR).mono .rfl Set.Subset.rfl ?_
  dsimp only [rebalanceCost]
  omega

/-! ### Level-0 shift and half-tape initialization synthesis -/

private theorem synthesis_block0_shift {α : Type*} {n : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)} (w : BitString n → α)
    (hw_bit : ∀ bit : Bool, (fun x => code.bit bit (w x)) ∈ s)
    (b : BitString n → Block α 0) (isPop isPush : BooleanFunction n)
    (hb : blockWires code b ⊆ s) (hPop : isPop ∈ s) (hPush : isPush ∈ s)
    (hdisj : ∀ x, ¬ (isPop x = true ∧ isPush x = true)) :
    Synthesis interpretation s
      (blockWires code fun x =>
        if isPop x then (b x).pop else if isPush x then (b x).push (fun _ => w x) else b x)
      132 := by
  let b' : BitString n → Block α 0 := fun x =>
    if isPop x then (b x).pop else if isPush x then (b x).push (fun _ => w x) else b x
  have hcnt := synthesis_blockCnt_step (fun x => (b x).cnt) (fun x => (b' x).cnt) isPop isPush
    (fun r => hb (cnt_mem_blockWires code b r)) hPop hPush fun x => by
      cases h1 : isPop x <;> cases h2 : isPush x <;>
        simp [b', h1, h2, stepFin6, Block.pop, Block.push]
  have hslots : Synthesis interpretation s
      (Set.range fun q : Fin 5 × Fin (2 ^ 0) × Bool =>
        fun x => code.bit q.2.2 ((b' x).slots q.1 q.2.1)) 72 := by
    refine (synthesis_blockSlots code b' ![8, 8, 8, 8, 4] fun r i bit => ?_).mono .rfl .rfl
      (by simp [Fin.sum_univ_five])
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    have hB (r' : Fin 5) := hb (slot_mem_blockWires code b r' 0 bit)
    fin_cases r
    · exact synthesis_congr_eq (synthesis_mux2 hPop hPush (hB 1) (hw_bit bit) (hB 0)) fun x => by
        cases h1 : isPop x <;> cases h2 : isPush x <;> simp [b', h1, h2, Block.pop, Block.push]
    · exact synthesis_congr_eq (synthesis_mux2 hPop hPush (hB 2) (hB 0) (hB 1)) fun x => by
        cases h1 : isPop x <;> cases h2 : isPush x <;> simp [b', h1, h2, Block.pop, Block.push]
    · exact synthesis_congr_eq (synthesis_mux2 hPop hPush (hB 3) (hB 1) (hB 2)) fun x => by
        cases h1 : isPop x <;> cases h2 : isPush x <;> simp [b', h1, h2, Block.pop, Block.push]
    · exact synthesis_congr_eq (synthesis_mux2 hPop hPush (hB 4) (hB 2) (hB 3)) fun x => by
        cases h1 : isPop x <;> cases h2 : isPush x <;> simp [b', h1, h2, Block.pop, Block.push]
    · refine synthesis_congr_eq (Synthesis.mux hPush (hB 3) (hB 4)) fun x => ?_
      cases h1 : isPop x with
      | false => cases h2 : isPush x <;> simp [b', h1, h2, Block.push]
      | true =>
        have h2 : isPush x = false := Bool.eq_false_iff.2 fun h => hdisj x ⟨h1, h⟩
        simp [b', h1, h2, Block.pop]
  exact (hcnt.union hslots).mono .rfl Set.Subset.rfl (by omega)

private theorem synthesis_halfTape_shift0 {α : Type*} {n K : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)} (ht : BitString n → HalfTape α K)
    (w : BitString n → α) (m : BitString n → SignType)
    (hht : halfTapeWires code ht ⊆ s)
    (hw : ∀ bit : Bool, (fun x => code.bit bit (w x)) ∈ s)
    (hmNeg : (fun x => decide (m x = .neg)) ∈ s)
    (hmPos : (fun x => decide (m x = .pos)) ∈ s) :
    Synthesis interpretation s (halfTapeWires code fun x => (ht x).shift0 (w x) (m x)) 132 := by
  have h0 := synthesis_block0_shift code w hw (fun x => ht x 0)
    (fun x => decide (m x = .neg)) (fun x => decide (m x = .pos))
    ((Set.subset_iUnion _ (0 : Fin (K + 1))).trans hht) hmNeg hmPos
    fun x ⟨h1, h2⟩ => absurd ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2)) (by decide)
  refine (h0.trans (Synthesis.of_subset (Set.iUnion_subset fun j => ?_))).mono .rfl .rfl (by omega)
  by_cases hj0 : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj0
    rw [blockWires_congr code (b₁ := fun x => (ht x).shift0 (w x) (m x) 0)
      (b₂ := fun x =>
        if decide (m x = .neg) then (ht x 0).pop
        else if decide (m x = .pos) then (ht x 0).push (fun _ => w x)
        else ht x 0) fun x => by
        cases m x <;> simp [HalfTape.shift0, HalfTape.update0]
        rfl]
    exact Set.subset_union_right
  · rw [blockWires_congr code (b₁ := fun x => (ht x).shift0 (w x) (m x) j)
      (b₂ := fun x => ht x j) fun x => by
      cases m x <;> simp [HalfTape.shift0, HalfTape.update0, hj0]]
    exact ((Set.subset_iUnion _ j).trans hht).trans Set.subset_union_left

private theorem synthesis_hierTape_shift {α : Type*} {n K : ℕ} (code : BitPairCode α)
    {s : Set (BooleanFunction n)} (ht : BitString n → HierTape α K)
    (w : BitString n → α) (m : BitString n → SignType)
    (hht : hierTapeWires code ht ⊆ s)
    (hw : ∀ bit : Bool, (fun x => code.bit bit (w x)) ∈ s)
    (hmNeg : (fun x => decide (m x = .neg)) ∈ s)
    (hmPos : (fun x => decide (m x = .pos)) ∈ s) :
    Synthesis interpretation s (hierTapeWires code fun x => (ht x).shift (w x) (m x)) 280 := by
  have hLSub : halfTapeWires code (fun x => (ht x).left) ⊆ s :=
    (Set.subset_union_right.trans Set.subset_union_left).trans hht
  have hRSub : halfTapeWires code (fun x => (ht x).right) ⊆ s :=
    Set.subset_union_right.trans hht
  have hhead : Synthesis interpretation s
      (Set.range fun bit : Bool => fun x => code.bit bit ((ht x).shift (w x) (m x)).head) 16 := by
    refine (synthesis_family_const _ 8 fun bit : Bool => ?_).mono .rfl .rfl (by simp)
    exact synthesis_congr_eq
      (synthesis_mux2 hmNeg hmPos
        (hLSub (Set.mem_iUnion.2 ⟨0, slot_mem_blockWires code _ 0 0 bit⟩))
        (hRSub (Set.mem_iUnion.2 ⟨0, slot_mem_blockWires code _ 0 0 bit⟩)) (hw bit))
      fun x => by cases m x <;> rfl
  have hL := synthesis_halfTape_shift0 code (fun x => (ht x).left) w m hLSub hw hmNeg hmPos
  have hR := synthesis_halfTape_shift0 code (fun x => (ht x).right) w (fun x => -m x) hRSub hw
    ((show (fun x => decide (m x = .pos)) = (fun x => decide (-m x = .neg)) from
      funext fun x => by cases m x <;> rfl) ▸ hmPos)
    ((show (fun x => decide (m x = .neg)) = (fun x => decide (-m x = .pos)) from
      funext fun x => by cases m x <;> rfl) ▸ hmNeg)
  exact ((hhead.union hL).union hR).mono .rfl Set.Subset.rfl (by omega)

/-- Gate budget for initializing one `HalfTape` of height `K`. -/
@[expose] def halfTapeInitCost (K : ℕ) : ℕ :=
  6 * (K + 1) + 10 * (2 ^ (K + 1) - 1)

private theorem synthesis_initHalfTape {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (f : BitString n → ℕ → α) (blank : α)
    (hf : ∀ (r : ℕ) (bit : Bool), Synthesis interpretation (inputs n)
      {fun x => code.bit bit (f x r)} 1) :
    Synthesis interpretation (inputs n)
      (halfTapeWires code fun x => initHalfTape (f x) blank K) (halfTapeInitCost K) := by
  have hblk (j : Fin (K + 1)) :
      Synthesis interpretation (inputs n)
        (blockWires code fun x => initHalfTape (f x) blank K j) (6 + 10 * 2 ^ j.val) := by
    have hcnt := (synthesis_family_const (s := inputs n)
      (fun r : Fin 6 => fun x => decide ((initHalfTape (f x) blank K j).cnt = r)) 1
      fun r => Synthesis.of_forall_eq_const (decide (⟨2, by omega⟩ = r)) fun _ => rfl).mono
      .rfl .rfl (by simp : Fintype.card (Fin 6) * 1 ≤ 6)
    have hslots := (synthesis_family_const (s := inputs n)
      (fun q : Fin 5 × Fin (2 ^ j.val) × Bool =>
        fun x => code.bit q.2.2 ((initHalfTape (f x) blank K j).slots q.1 q.2.1)) 1
      fun ⟨r, idx, bit⟩ => by
        by_cases hr : r.val < 2
        · simpa only [initHalfTape, hr, ↓reduceIte] using
            hf (2 * (2 ^ j.val - 1) + r.val * 2 ^ j.val + idx.val) bit
        · exact Synthesis.of_forall_eq_const (code.bit bit blank) fun _ => by
            simp only [initHalfTape, hr, ↓reduceIte]).mono .rfl .rfl
      (b := 10 * 2 ^ j.val) (by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega)
    exact (hcnt.union hslots).mono .rfl Set.Subset.rfl le_rfl
  refine (Synthesis.iUnion (I := interpretation)
    (fun j : Fin (K + 1) => blockWires code fun x => initHalfTape (f x) blank K j)
    (fun j => 6 + 10 * 2 ^ j.val) hblk).mono .rfl .rfl ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm (K + 1) 6, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => 2 ^ j),
    Nat.geomSum_eq (by decide : 2 ≤ 2) (K + 1)]
  simp only [Nat.reduceSub, Nat.div_one, halfTapeInitCost, le_rfl]

private theorem synthesis_initHierTape {α : Type*} {n K : ℕ} (code : BitPairCode α)
    (h : BitString n → α) (fL fR : BitString n → ℕ → α) (bL bR : α)
    (hh : ∀ bit : Bool, Synthesis interpretation (inputs n) {fun x => code.bit bit (h x)} 1)
    (hfL : ∀ (r : ℕ) (bit : Bool),
      Synthesis interpretation (inputs n) {fun x => code.bit bit (fL x r)} 1)
    (hfR : ∀ (r : ℕ) (bit : Bool),
      Synthesis interpretation (inputs n) {fun x => code.bit bit (fR x r)} 1) :
    Synthesis interpretation (inputs n)
      (hierTapeWires code fun x : BitString n =>
        { head := h x, left := initHalfTape (fL x) bL K, right := initHalfTape (fR x) bR K })
      (2 + 2 * halfTapeInitCost K) :=
  ((((synthesis_family_const (s := inputs n)
      (fun bit : Bool => fun x => code.bit bit (h x)) 1 hh).mono .rfl .rfl
      (by simp : Fintype.card Bool * 1 ≤ 2)).union
    (synthesis_initHalfTape code fL bL hfL)).union
    (synthesis_initHalfTape code fR bR hfR)).mono .rfl Set.Subset.rfl (by omega)

/-- Amortized sum of `rebalanceCost` across `T` steps is at most `270 * K * T`. -/
theorem sum_rebalanceCost_le (K T : ℕ) :
    ∑ s ∈ Finset.range T, rebalanceCost K (s + 1) ≤ 270 * K * T := by
  unfold rebalanceCost
  rw [Finset.sum_comm]
  calc ∑ j ∈ Finset.range K, ∑ s ∈ Finset.range T,
        (if 2 ^ (j + 1) ∣ s + 1 then 270 * 2 ^ j else 0)
      = ∑ j ∈ Finset.range K, (T / 2 ^ (j + 1)) * (270 * 2 ^ j) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            Nat.card_multiples]
    _ ≤ ∑ _j ∈ Finset.range K, 270 * T := Finset.sum_le_sum fun j _ => by
        have hdiv : (T / 2 ^ (j + 1)) * 2 ^ j ≤ T :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))).trans
            (Nat.div_mul_le_self T _)
        calc (T / 2 ^ (j + 1)) * (270 * 2 ^ j) = 270 * ((T / 2 ^ (j + 1)) * 2 ^ j) := by ring
          _ ≤ 270 * T := Nat.mul_le_mul_left 270 hdiv
    _ = 270 * K * T := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-! ### `SimCfg` wire representation and initial configuration synthesis -/

private def inCellCode : BitPairCode InCell where
  encode
    | .leftEnd => (false, false)
    | .rightEnd => (false, true)
    | .bit false => (true, false)
    | .bit true => (true, true)
  decode
    | (false, false) => .leftEnd
    | (false, true) => .rightEnd
    | (true, false) => .bit false
    | (true, true) => .bit true
  decode_encode a := by cases a with | bit b => cases b <;> rfl | _ => rfl

private def optBoolCode : BitPairCode (Option Bool) where
  encode
    | none => (false, false)
    | some false => (true, false)
    | some true => (true, true)
  decode
    | (false, _) => none
    | (true, false) => some false
    | (true, true) => some true
  decode_encode a := by rcases a with _ | (_ | _) <;> rfl

/-- Wire set representing a `SimCfg k State K`. -/
private def simWires {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) : Set (BooleanFunction n) :=
  (Set.range fun q : Option State => fun x => decide ((sc x).state = q)) ∪
  (Set.range fun o : OutView => fun x => decide ((sc x).out = o)) ∪
  hierTapeWires inCellCode (fun x => (sc x).inTape) ∪
  ⋃ i : Fin k, hierTapeWires optBoolCode (fun x => (sc x).workTapes i)

private theorem state_mem_simWires {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) (q : Option State) :
    (fun x => decide ((sc x).state = q)) ∈ simWires sc :=
  Or.inl (Or.inl (Or.inl ⟨q, rfl⟩))

private theorem out_mem_simWires {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) (o : OutView) :
    (fun x => decide ((sc x).out = o)) ∈ simWires sc :=
  Or.inl (Or.inl (Or.inr ⟨o, rfl⟩))

private theorem inTape_subset_simWires {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) :
    hierTapeWires inCellCode (fun x => (sc x).inTape) ⊆ simWires sc :=
  Set.subset_union_right.trans Set.subset_union_left

private theorem workTape_subset_simWires {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) (i : Fin k) :
    hierTapeWires optBoolCode (fun x => (sc x).workTapes i) ⊆ simWires sc :=
  fun _ hf => Or.inr (Set.mem_iUnion.2 ⟨i, hf⟩)

private theorem synthesis_inTapeFun_bit {n : ℕ} (z : ℤ) (bit : Bool) :
    Synthesis interpretation (inputs n)
      {fun x : BitString n => inCellCode.bit bit (inTapeFun x z)} 1 := by
  by_cases hz : z ≤ 0
  · exact Synthesis.of_forall_eq_const false fun x => by
      cases bit <;> simp [inTapeFun, hz, BitPairCode.bit, inCellCode]
  · by_cases hlt : (z - 1).toNat < n
    · have hcell (x : BitString n) : inTapeFun x z = .bit (x ⟨(z - 1).toNat, hlt⟩) := by
        simp only [inTapeFun, hz, ↓reduceIte, hlt, ↓reduceDIte]
      cases bit
      · exact Synthesis.of_forall_eq_const true fun x => by
          rw [hcell]
          cases x ⟨(z - 1).toNat, hlt⟩ <;> rfl
      · exact (synthesis_congr_eq (Synthesis.of_mem (s := inputs n) ⟨⟨(z - 1).toNat, hlt⟩, rfl⟩)
          fun x => by
            rw [hcell]
            dsimp only
            cases x ⟨(z - 1).toNat, hlt⟩ <;> rfl).mono .rfl .rfl (Nat.zero_le 1)
    · exact Synthesis.of_forall_eq_const bit fun x => by
        rw [show inTapeFun x z = .rightEnd by
          simp only [inTapeFun, hz, ↓reduceIte, hlt, ↓reduceDIte]]
        cases bit <;> rfl

/-- Gate budget for initializing `initSimCfg tm K` from `inputs n`. -/
@[expose] def initCost (k : ℕ) (State : Type) [Fintype State] (K : ℕ) : ℕ :=
  (Fintype.card State + 1) + 4 + (k + 1) * (2 + 2 * halfTapeInitCost K)

private theorem synthesis_initSimCfg {k n : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (K : ℕ) :
    Synthesis interpretation (inputs n) (simWires fun x : BitString n => initSimCfg tm K x)
      (initCost k State K) := by
  have hc (b : Bool) := Synthesis.const (s := inputs n) b
  have hst := synthesis_family_const (fun q _ => decide (some tm.q₀ = q)) 1 fun _ => hc _
  have hout := synthesis_family_const (fun o _ => decide (OutView.empty = o)) 1 fun _ => hc _
  have hin := synthesis_initHierTape (K := K) inCellCode (fun x => inTapeFun x 1)
    (fun _ _ => .leftEnd) (fun x r => inTapeFun x (2 + r)) .leftEnd .rightEnd
    (synthesis_inTapeFun_bit 1) (fun _ _ => hc _) (fun r => synthesis_inTapeFun_bit (2 + r))
  have hwk := synthesis_iUnion_const _ _ fun (_ : Fin k) =>
    synthesis_initHierTape (K := K) optBoolCode (fun _ => none) (fun _ _ => none)
      (fun _ _ => none) none none (fun _ => hc _) (fun _ _ => hc _) (fun _ _ => hc _)
  refine (((hst.union hout).union hin).union hwk).mono .rfl Set.Subset.rfl ?_
  simp only [initCost, Fintype.card_option, Fintype.card_fin,
    show Fintype.card OutView = 4 by simp, mul_one, Nat.succ_mul]
  omega

/-! ### Phase A (`localStep`), Phase B (`rebalanceSimCfg`), and full `simRun` synthesis -/

/-- Constant gate budget for Phase A (`localStep`), independent of `n`, `T`, and `K`. -/
def localStepCost (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  let S := Fintype.card (Situation k State)
  15 + 9 * k + S * (k + 3) + (Fintype.card State + 1) * (S + 3) + 4 * (4 * S * 2 + 3) +
  2 * (4 * S * 2 + 1) + k * (2 * (3 * S * 2 + 3) + 2 * (S + 1)) + (k + 1) * 280

private theorem synthesis_bitPair_eq {α : Type*} [DecidableEq α] {n : ℕ}
    {s : Set (BooleanFunction n)} (code : BitPairCode α) (v : BitString n → α) (a : α)
    (hbit : ∀ bit : Bool, (fun x => code.bit bit (v x)) ∈ s) :
    Synthesis interpretation s {fun x => decide (v x = a)} 3 := by
  have heq (x : BitString n) : decide (v x = a) = true ↔
      (decide ((code.encode (v x)).1 = (code.encode a).1) &&
        decide ((code.encode (v x)).2 = (code.encode a).2)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1', h2'⟩ => ?_⟩
    simpa only [code.decode_encode] using congrArg code.decode (Prod.ext h1' h2')
  exact Synthesis.congr_iff ((Synthesis.literal (hbit false) (code.encode a).1).and
    (Synthesis.literal (hbit true) (code.encode a).2)) fun x => (heq x).symm

private def simSitIs {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) (y : Situation k State) : BooleanFunction n :=
  fun x => decide ((sc x).state = some y.state ∧ (sc x).inTape.head.toSymbol = y.inputSymbol ∧
    ∀ i, ((sc x).workTapes i).head = y.workTapeSymbols i)

private theorem simSitIs_eq_true_iff {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) (x : BitString n) {q : State}
    (hq : (sc x).state = some q) (y : Situation k State) :
    simSitIs sc y x = true ↔ y = simSit (sc x) q := by
  rw [eq_comm (a := y)]
  obtain ⟨q', s', r'⟩ := y
  simp [simSitIs, simSit, hq, funext_iff]

private theorem synthesis_sitLookup {k n K : ℕ} {State : Type}
    [Fintype State] [DecidableEq State]
    (sc : BitString n → SimCfg k State K) {sS : Set (BooleanFunction n)}
    (hSitS : ∀ y : Situation k State, simSitIs sc y ∈ sS) (P : Situation k State → Bool) :
    Synthesis interpretation sS
      {fun x => match (sc x).state with | none => false | some q => P (simSit (sc x) q)}
      (Fintype.card (Situation k State) + 1) := by
  let idx := (Finset.univ : Finset (Situation k State)).filter fun y => P y = true
  obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := sS) idx (simSitIs sc) (c := 0)
    (m := Fintype.card (Situation k State)) (Finset.card_filter_le _ _)
    fun y _ => Synthesis.of_mem (hSitS y)
  refine (Synthesis.congr_iff hsyn fun x => ?_).mono .rfl .rfl (by omega)
  simp only [hg, idx, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hq : (sc x).state with _ | q
  · simp [simSitIs, hq]
  · simp [simSitIs_eq_true_iff sc x hq]

private theorem synthesis_auxSitLookup {α : Type*} [Fintype α] [DecidableEq α]
    {k n K : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (sc : BitString n → SimCfg k State K) {sS : Set (BooleanFunction n)}
    (hSitS : ∀ y : Situation k State, simSitIs sc y ∈ sS)
    (aux : BitString n → α) (haux : ∀ a, (fun x => decide (aux x = a)) ∈ sS)
    (P : α → Situation k State → Bool) :
    Synthesis interpretation sS
      {fun x => match (sc x).state with | none => false | some q => P (aux x) (simSit (sc x) q)}
      (Fintype.card α * Fintype.card (Situation k State) * 2 + 1) := by
  let idx := (Finset.univ : Finset (α × Situation k State)).filter fun ay => P ay.1 ay.2 = true
  obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := sS) idx
    (fun ay x => decide (aux x = ay.1) && simSitIs sc ay.2 x) (c := 1)
    (m := Fintype.card α * Fintype.card (Situation k State))
    ((Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod]))
    fun ay _ => (Synthesis.of_mem (haux ay.1)).and (Synthesis.of_mem (hSitS ay.2))
  refine Synthesis.congr_iff hsyn fun x => ?_
  simp only [hg, idx, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  rcases hq : (sc x).state with _ | q
  · simp [simSitIs, hq]
  · simp [simSitIs_eq_true_iff sc x hq]

private theorem synthesis_or_halt {k n K : ℕ} {State : Type}
    (sc : BitString n → SimCfg k State K) {sS : Set (BooleanFunction n)}
    {haltBit : BooleanFunction n} {active : State → BitString n → Bool} {c : ℕ}
    (hNone : (fun x => decide ((sc x).state = none)) ∈ sS) (hHalt : haltBit ∈ sS)
    (hAct : Synthesis interpretation sS
      {fun x => match (sc x).state with | none => false | some q => active q x} c) :
    Synthesis interpretation sS
      {fun x => match (sc x).state with | none => haltBit x | some q => active q x} (c + 2) := by
  refine (Synthesis.congr_iff (((Synthesis.of_mem hNone).and (Synthesis.of_mem hHalt)).or hAct)
    fun x => ?_).mono .rfl .rfl (by omega)
  rcases (sc x).state with _ | q <;> simp

private theorem synthesis_auxSitLookup_or_halt {α : Type*} [Fintype α] [DecidableEq α]
    {k n K : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (sc : BitString n → SimCfg k State K) {sS : Set (BooleanFunction n)}
    (hNone : (fun x => decide ((sc x).state = none)) ∈ sS)
    (hSitS : ∀ y : Situation k State, simSitIs sc y ∈ sS)
    (aux : BitString n → α) (haux : ∀ a, (fun x => decide (aux x = a)) ∈ sS)
    {haltBit : BooleanFunction n} (hHalt : haltBit ∈ sS) (P : α → Situation k State → Bool) :
    Synthesis interpretation sS
      {fun x => match (sc x).state with
        | none => haltBit x | some q => P (aux x) (simSit (sc x) q)}
      (Fintype.card α * Fintype.card (Situation k State) * 2 + 3) :=
  synthesis_or_halt sc hNone hHalt (synthesis_auxSitLookup sc hSitS aux haux P)

private theorem synthesis_activeMovePair {k n K : ℕ} {State : Type}
    (sc : BitString n → SimCfg k State K) {s : Set (BooleanFunction n)}
    (m : BitString n → SignType) (f : State → BitString n → SignType) (c : ℕ)
    (hm : ∀ x, m x = match (sc x).state with | none => .zero | some q => f q x)
    (h : ∀ d : SignType, Synthesis interpretation s
      {fun x => match (sc x).state with | none => false | some q => decide (f q x = d)} c) :
    Synthesis interpretation s
      ({fun x => decide (m x = .neg)} ∪ {fun x => decide (m x = .pos)}) (2 * c) := by
  have mk (d : SignType) (hd0 : d ≠ .zero) :
      Synthesis interpretation s {fun x => decide (m x = d)} c :=
    synthesis_congr_eq (h d) fun x => by
      rw [hm x]
      rcases (sc x).state with _ | q
      · exact (decide_eq_false (Ne.symm hd0)).symm
      · rfl
  exact ((mk .neg (by decide)).union (mk .pos (by decide))).mono .rfl .rfl (by omega)

private def localReadWires {k n K : ℕ} {State : Type} [DecidableEq State]
    (sc : BitString n → SimCfg k State K) : Set (BooleanFunction n) :=
  (Set.range fun c : InCell => fun x => decide ((sc x).inTape.head = c)) ∪
  (Set.range fun sym : Option Bool => fun x => decide ((sc x).inTape.head.toSymbol = sym)) ∪
  (Set.range fun p : Fin k × Option Bool => fun x => decide (((sc x).workTapes p.1).head = p.2)) ∪
  Set.range (simSitIs sc)

private theorem synthesis_localStep_reads {k n K : ℕ} {State : Type}
    [Fintype State] [DecidableEq State] (sc : BitString n → SimCfg k State K) :
    Synthesis interpretation (simWires sc) (localReadWires sc)
      (12 + 3 + 9 * k + Fintype.card (Situation k State) * (k + 3)) := by
  let inCellIs (c : InCell) (x : BitString n) := decide ((sc x).inTape.head = c)
  let inSymIs (sym : Option Bool) (x : BitString n) := decide ((sc x).inTape.head.toSymbol = sym)
  let wkSymIs (i : Fin k) (sym : Option Bool) := fun x => decide (((sc x).workTapes i).head = sym)
  let B1 := (Synthesis.Builder.start interpretation (simWires sc)).add (synthesis_family_const
    inCellIs 3 fun c => synthesis_bitPair_eq inCellCode (fun x => (sc x).inTape.head) c
    fun _ => inTape_subset_simWires sc (head_mem_hierTapeWires ..))
  let B2 := B1.add (synthesis_family_const inSymIs 1 fun sym => by
    rcases sym with _ | b
    · refine Synthesis.congr_iff ((Synthesis.of_mem (Or.inr ⟨.leftEnd, rfl⟩)).or
        (Synthesis.of_mem (Or.inr ⟨.rightEnd, rfl⟩))) fun x => ?_
      cases hc : (sc x).inTape.head <;> simp [inCellIs, inSymIs, InCell.toSymbol, hc]
    · refine (Synthesis.congr_iff (Synthesis.of_mem (Or.inr ⟨.bit b, rfl⟩)) fun x => ?_).mono
        .rfl .rfl (Nat.zero_le 1)
      cases hc : (sc x).inTape.head <;> simp [inCellIs, inSymIs, InCell.toSymbol, hc])
  let B3 := B2.add (synthesis_family_const (fun p : Fin k × Option Bool => wkSymIs p.1 p.2) 3
    fun p => synthesis_bitPair_eq optBoolCode (fun x => ((sc x).workTapes p.1).head) p.2
      fun _ => Or.inl (Or.inl (workTape_subset_simWires sc p.1 (head_mem_hierTapeWires ..))))
  let B4 := B3.add (synthesis_family_const (simSitIs sc) (k + 3) fun y => by
    obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_forall_mem (s := B3.wires) Finset.univ
      (fun i => wkSymIs i (y.workTapeSymbols i)) (c := 0) (m := k) (by simp)
      fun i _ => Synthesis.of_mem (Or.inr ⟨(i, y.workTapeSymbols i), rfl⟩)
    refine (Synthesis.congr_iff
      (((Synthesis.of_mem (Or.inl (Or.inl (Or.inl (state_mem_simWires sc (some y.state)))))).and
        (Synthesis.of_mem (Or.inl (Or.inr ⟨y.inputSymbol, rfl⟩)))).and hsyn) fun x => ?_).mono
      .rfl .rfl (by omega)
    simp only [Bool.and_eq_true, hg, decide_eq_true_eq, Finset.mem_univ, true_implies,
      simSitIs, inSymIs, wkSymIs, and_assoc])
  refine B4.finish (by
    simp only [localReadWires]
    refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_ <;>
      synthesis_available) ?_
  simp only [B4, B3, B2, B1, Synthesis.Builder.add, Synthesis.Builder.start, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, show Fintype.card InCell = 4 from rfl]
  omega

private theorem synthesis_localStep {k n K : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (sc : BitString n → SimCfg k State K) :
    Synthesis interpretation (simWires sc) (simWires fun x => localStep tm (sc x))
      (localStepCost k State) := by
  set S := Fintype.card (Situation k State)
  let B0 := (Synthesis.Builder.start interpretation (simWires sc)).add
    (synthesis_localStep_reads sc)
  have hstB (q) : _ ∈ B0.wires := Or.inl (state_mem_simWires sc q)
  have houtB (o) : _ ∈ B0.wires := Or.inl (out_mem_simWires sc o)
  have hSitB (y) : simSitIs sc y ∈ B0.wires := Or.inr (Or.inr ⟨y, rfl⟩)
  have hState' := synthesis_family_const (fun q' x => decide ((localStep tm (sc x)).state = q'))
    (S + 3) fun q' => synthesis_congr_eq (synthesis_or_halt sc (hstB none) (hstB q')
      (synthesis_sitLookup sc hSitB fun y => decide ((tm.actionOf y).state = q')))
      fun x => by rcases hq : (sc x).state with _ | q <;> simp [localStep, hq]
  have hOut' := synthesis_family_const (fun o' x => decide ((localStep tm (sc x)).out = o')) _
    fun o' => synthesis_congr_eq (synthesis_auxSitLookup_or_halt sc (hstB none) hSitB
      (fun x => (sc x).out) houtB (houtB o') fun o y => decide (o.push (tm.actionOf y).output = o'))
      fun x => by rcases hq : (sc x).state with _ | q <;> simp [localStep, hq]
  have hInMove := synthesis_activeMovePair sc (fun x => localInMove tm (sc x))
    (fun q x => clampInputMove (sc x).inTape.head (tm.actionOf (simSit (sc x) q)).inputTape) _
    (fun _ => rfl) fun d => synthesis_auxSitLookup sc hSitB (fun x => (sc x).inTape.head)
      (fun c => Or.inr (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩))))
      fun c y => decide (clampInputMove c (tm.actionOf y).inputTape = d)
  let wkCtrl (i : Fin k) : Set (BooleanFunction n) :=
    (Set.range fun bit : Bool => fun x => optBoolCode.bit bit (localWkWrite tm (sc x) i)) ∪
    ({fun x => decide (localWkMove tm (sc x) i = .neg)} ∪
      {fun x => decide (localWkMove tm (sc x) i = .pos)})
  have hWkCtrl := synthesis_iUnion_const (s := B0.wires) wkCtrl _ fun i =>
    (synthesis_family_const (fun b x => optBoolCode.bit b (localWkWrite tm (sc x) i)) _ fun b =>
      synthesis_congr_eq (synthesis_auxSitLookup_or_halt sc (hstB none) hSitB
        (fun x => ((sc x).workTapes i).head) (fun sym => Or.inr (Or.inl (Or.inr ⟨(i, sym), rfl⟩)))
        (Or.inl (workTape_subset_simWires sc i (head_mem_hierTapeWires optBoolCode _ b)))
        fun sym y => optBoolCode.bit b (((tm.actionOf y).workTapes i).1.getD sym))
        fun x => by rcases hq : (sc x).state with _ | q <;> simp [localWkWrite, hq]).union
    (synthesis_activeMovePair sc (fun x => localWkMove tm (sc x) i)
      (fun q x => ((tm.actionOf (simSit (sc x) q)).workTapes i).2) _ (fun _ => rfl) fun d =>
        synthesis_sitLookup sc hSitB fun y => decide (((tm.actionOf y).workTapes i).2 = d))
  let B1 := B0.add ((hState'.union hOut').union (hInMove.union hWkCtrl))
  have hSim : simWires sc ⊆ B1.wires := Set.subset_union_left.trans Set.subset_union_left
  have hWkMem {i : Fin k} {f} (hf : f ∈ wkCtrl i) : f ∈ B1.wires :=
    Or.inr (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, hf⟩)))
  let B2 := B1.add ((synthesis_hierTape_shift inCellCode (fun x => (sc x).inTape)
    (fun x => (sc x).inTape.head) (fun x => localInMove tm (sc x))
    ((inTape_subset_simWires sc).trans hSim)
    (fun bit => hSim (inTape_subset_simWires sc (head_mem_hierTapeWires ..)))
    (Or.inr (Or.inr (Or.inl (Or.inl rfl)))) (Or.inr (Or.inr (Or.inl (Or.inr rfl))))).union
    (synthesis_iUnion_const _ 280 fun i =>
      synthesis_hierTape_shift optBoolCode (fun x => (sc x).workTapes i)
        (fun x => localWkWrite tm (sc x) i) (fun x => localWkMove tm (sc x) i)
        ((workTape_subset_simWires sc i).trans hSim) (fun bit => hWkMem (Or.inl ⟨bit, rfl⟩))
        (hWkMem (Or.inr (Or.inl rfl))) (hWkMem (Or.inr (Or.inr rfl)))))
  refine B2.finish (by
    simp only [simWires]
    refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_ <;>
      synthesis_available) ?_
  simp only [B2, B1, B0, Synthesis.Builder.add, Synthesis.Builder.start, localStepCost, S,
    Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
    show Fintype.card OutView = 4 by simp, show Fintype.card InCell = 4 from rfl]
  ring_nf
  omega

private theorem synthesis_rebalanceSimCfg {k n K : ℕ} {State : Type} [DecidableEq State]
    (stepNum : ℕ) (sc : BitString n → SimCfg k State K) :
    Synthesis interpretation (simWires sc) (simWires fun x => rebalanceSimCfg stepNum (sc x))
      (2 * (k + 1) * rebalanceCost K stepNum) := by
  have hstOut := Synthesis.of_subset (I := interpretation)
    (Set.subset_union_left.trans Set.subset_union_left :
      ((Set.range fun q : Option State => fun x => decide ((sc x).state = q)) ∪
        Set.range fun o : OutView => fun x => decide ((sc x).out = o)) ⊆ simWires sc)
  have hin := synthesis_rebalanceHierTape inCellCode stepNum (fun x => (sc x).inTape)
    (inTape_subset_simWires sc)
  have hwk := synthesis_iUnion_const (fun i : Fin k =>
      hierTapeWires optBoolCode fun x => ((sc x).workTapes i).rebalance stepNum) _
    fun i => synthesis_rebalanceHierTape optBoolCode stepNum (fun x => (sc x).workTapes i)
      (workTape_subset_simWires sc i)
  refine ((hstOut.union hin).union hwk).mono .rfl Set.Subset.rfl ?_
  simp only [Fintype.card_fin]
  ring_nf
  omega

private theorem synthesis_simRun_wires {k n K : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) :
    ∀ t : ℕ, Synthesis interpretation (inputs n) (simWires fun x : BitString n => simRun tm K x t)
      (initCost k State K + t * localStepCost k State +
        ∑ s ∈ Finset.range t, 2 * (k + 1) * rebalanceCost K (s + 1))
  | 0 => by simpa [simRun] using synthesis_initSimCfg tm K
  | t + 1 => by
    have ih := synthesis_simRun_wires (n := n) (K := K) tm t
    have hstep := (synthesis_localStep tm (fun x : BitString n => simRun tm K x t)).trans
      ((synthesis_rebalanceSimCfg (t + 1)
          (fun x : BitString n => localStep tm (simRun tm K x t))).mono
        Set.subset_union_right .rfl le_rfl)
    refine (ih.trans (hstep.mono Set.subset_union_right .rfl le_rfl)).mono .rfl .rfl ?_
    rw [Finset.sum_range_succ, Nat.add_mul, one_mul]
    omega

/-- De Morgan circuit complexity of the `t`-step acceptance indicator `(simRun tm K · t).out = .one
true`. -/
theorem complexity_simRun_out_le {k n K : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (t : ℕ) :
    complexity interpretation
        (single fun x : BitString n => decide ((simRun tm K x t).out = .one true)) ≤
      initCost k State K + t * localStepCost k State +
        ∑ s ∈ Finset.range t, 2 * (k + 1) * rebalanceCost K (s + 1) :=
  open scoped Classical in
  ((synthesis_simRun_wires (n := n) (K := K) tm t).mono .rfl
    (Set.singleton_subset_iff.2 (out_mem_simWires _ (.one true))) le_rfl).complexity_le

end Cslib.Circuits.Boolean.PippengerFischer.Internal
