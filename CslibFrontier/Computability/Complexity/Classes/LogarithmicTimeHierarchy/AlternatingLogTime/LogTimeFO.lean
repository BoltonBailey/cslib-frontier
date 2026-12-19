/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
public import CslibFrontier.Logics.FirstOrder.Ordered.Packing
import CslibFrontier.Foundations.Data.Nat.Bitwise.SumTree
import CslibFrontier.Logics.FirstOrder.Ordered.BitSum
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Tactic.FirstOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `FO(≤, BIT)` packed-stream prefix counting and tape-tracking formulas

Internal `FO(≤, BIT)` building blocks used by the `BoundedAltLogTime ⊆ LH` simulation:
* packed-stream prefix popcounts (`packedPrefixCountVal`) built from `Ordered.bitSum`;
* tape head-position decoding (`tapePosOf`) and comparison formulas;
* 2-bit `Option Bool` channels (`optBoolAt`, `readOptBool`) and last-write tape reconstruction
  (`lastTapeWrite`, `cellAtNat`, `replayTape`);
* finite-length dispatch (`smallWordFormula`, `largeLengthSentence`) and the threshold growth
  bound (`exists_large_threshold`).
-/

public section

open FirstOrder Language Structure
open Cslib Cslib.BitString Cslib.Logic.FO.Ordered
open Cslib.Logic.WordMSO (wordLanguage wordStructure)
open scoped BigOperators

namespace Cslib.Complexity.LogTimeFO

/-! ### Packed bit reads and prefix popcounts -/

section Packed

variable {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)] {B : ℕ} {α : Type*}

/-- Realization of `packedBit` in terms of `readPackedBit`. -/
theorem realize_packedBit_iff (h : (language L).Term α)
    (w : Fin B → (language L).Term α) (a : (language L).Term α) (v : α → Fin n) :
    (packedBit L h w a).Realize v ↔
      readPackedBit (h.realize v).val (fun r => ((w r).realize v).val)
        (a.realize v).val = true := by
  rw [realize_packedBit, readPackedBit, decide_eq_true_eq]
  exact ⟨fun ⟨r, b, heq, hbh, hbit⟩ => ⟨r, ⟨b.val, hbh⟩, heq, hbit⟩,
    fun ⟨r, b, heq, hbit⟩ =>
      ⟨r, ⟨b.val, lt_trans b.isLt (h.realize v).isLt⟩, heq, b.isLt, hbit⟩⟩

/-- Fixed-arity sum formula `z = ∑ r : Fin B, c r` over `Ordered.addEq`. -/
private noncomputable def sumFinEq (L : Language) :
    (B : ℕ) → {α : Type*} → (Fin B → (language L).Term α) → (language L).Term α →
      (language L).Formula α
  | 0, _, _, z => natEq L 0 z
  | B + 1, _, c, z => Formula.iExs Unit
      (sumFinEq L B (fun r => (c r.castSucc).relabel Sum.inl) (.var (.inr ())) ⊓
        addEq L (.var (.inr ())) ((c (Fin.last B)).relabel Sum.inl) (z.relabel Sum.inl))

/-- Realization of `sumFinEq`: exact natural-number sum over `Fin B`. -/
private theorem realize_sumFinEq (c : Fin B → (language L).Term α) (z : (language L).Term α)
    (v : α → Fin n) :
    (sumFinEq L B c z).Realize v ↔ (z.realize v).val = ∑ r : Fin B, ((c r).realize v).val := by
  induction B generalizing α with
  | zero => fo_simp [sumFinEq, Finset.univ_eq_empty, Finset.sum_empty]
  | succ B ih =>
    fo_simp [sumFinEq, ih, Fin.sum_univ_castSucc]
    refine ⟨fun ⟨a, ha, hadd⟩ => by omega, fun hz => ?_⟩
    have hlt : (∑ r : Fin B, ((c r.castSucc).realize v).val) < n := by
      have := (z.realize v).isLt; omega
    exact ⟨fun _ => ⟨_, hlt⟩, rfl, by dsimp only; omega⟩

/-- Count set bits strictly below index `t` across `B` packed words `w : Fin B → Term α` of width
`h`, using `Ordered.bitSum` on each per-word masked prefix. -/
private noncomputable def packedPrefixCount (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (w : Fin B → (language L).Term α)
    (t z : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin B ⊕ Fin B) (
    let m := fun r : Fin B => Term.var (α := α ⊕ (Fin B ⊕ Fin B)) (.inr (.inl r))
    let c := fun r : Fin B => Term.var (α := α ⊕ (Fin B ⊕ Fin B)) (.inr (.inr r))
    (Formula.iInf fun r : Fin B =>
      Formula.iAlls Unit (
        (bit L ((m r).relabel Sum.inl) (.var (.inr ()))).iff (
          (le L (h.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not ⊓
          bit L ((w r).relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ())) ⊓
          Formula.iExs (Fin 2) (
            scaleEq L r.val (h.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl)) (.var (.inr 0)) ⊓
            addEq L (.var (.inr 0)) (.var (.inl (.inr ()))) (.var (.inr 1)) ⊓
            (le L (t.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl)) (.var (.inr 1))).not))) ⊓
      (bitSum L).subst ![m r, c r]) ⊓
    sumFinEq L B c (z.relabel Sum.inl))

/-- Exact prefix popcount of a `B`-word packed bit stream up to index `t`. -/
@[expose] def packedPrefixCountVal {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, (readPackedBit h w s).toNat

/-- Step recurrence for `packedPrefixCountVal`. -/
@[simp]
theorem packedPrefixCountVal_succ {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) :
    packedPrefixCountVal h w (t + 1) = packedPrefixCountVal h w t + (readPackedBit h w t).toNat :=
  Finset.sum_range_succ _ t

/-- Prefix popcount up to `t` is at most `t`. -/
theorem packedPrefixCountVal_le {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) :
    packedPrefixCountVal h w t ≤ t := by
  calc ∑ s ∈ Finset.range t, (readPackedBit h w s).toNat
      ≤ ∑ _s ∈ Finset.range t, 1 := Finset.sum_le_sum fun _ _ => Bool.toNat_le _
    _ = t := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

scoped grind_pattern packedPrefixCountVal_le => packedPrefixCountVal h w t

private theorem packedPrefixCount_mask_iff {B n hv tv : ℕ} (hhv_lt : hv < n)
    (hspace : B * hv < n) (wv : Fin B → ℕ) (r : Fin B) (m : Fin n) :
    (∀ b : Fin n, m.val.testBit b.val = true ↔
      b.val < hv ∧ (wv r).testBit b.val = true ∧
        ∃ u : Fin 2 → Fin n, r.val * hv = (u 0).val ∧ (u 0).val + b.val = (u 1).val ∧
          (u 1).val < tv) ↔
    m.val = Nat.ofBits (fun b : Fin hv =>
      decide (r.val * hv + b.val < tv) && (wv r).testBit b.val) := by
  have hbit_iff {b : ℕ} (hb : b < hv) :
      (b < hv ∧ (wv r).testBit b = true ∧
        ∃ u : Fin 2 → Fin n, r.val * hv = (u 0).val ∧ (u 0).val + b = (u 1).val ∧
          (u 1).val < tv) ↔
      (decide (r.val * hv + b < tv) && (wv r).testBit b) = true := by
    have hrh : r.val * hv < n := lt_of_le_of_lt (Nat.mul_le_mul_right hv r.isLt.le) hspace
    have hrhb : r.val * hv + b < n :=
      (lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right hv r.isLt)).trans hspace
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨_, hwb, u, h0, h1, h2⟩ => ⟨by omega, hwb⟩,
      fun ⟨hlt, hwb⟩ => ⟨hb, hwb, ![⟨_, hrh⟩, ⟨_, hrhb⟩], rfl, rfl, hlt⟩⟩
  refine ⟨fun hm => Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.mpr ?_, fun hm b => ?_⟩
  · by_cases hb : b < hv
    · rw [Nat.testBit_ofBits_lt _ _ hb, hm ⟨b, lt_trans hb hhv_lt⟩, hbit_iff hb]
    · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hb)]
      exact ⟨fun hbit => absurd ((hm ⟨b, lt_trans (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.ge_two_pow_of_testBit hbit)) m.isLt⟩).mp hbit).1 hb, fun h => by cases h⟩
  · rw [hm]
    by_cases hb : b.val < hv
    · rw [Nat.testBit_ofBits_lt _ _ hb, hbit_iff hb]
    · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hb)]
      exact ⟨fun h => (by cases h), fun ⟨h1, _⟩ => absurd h1 hb⟩

private theorem packedPrefixCount_sum_eq {B hv tv : ℕ} (hhpos : 0 < hv) (ht : tv ≤ B * hv)
    (wv : Fin B → ℕ) :
    (∑ r : Fin B, (Nat.ofBits (fun b : Fin hv =>
        decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)).bitIndices.length) =
    packedPrefixCountVal hv wv tv := by
  have hlt (r : Fin B) {b : ℕ} (hb : b < hv) : r.val * hv + b < B * hv :=
    lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right hv r.isLt)
  have hdivmod (r b : ℕ) (hb : b < hv) : (r * hv + b) / hv = r ∧ (r * hv + b) % hv = b :=
    ⟨by rw [Nat.mul_comm, Nat.mul_add_div hhpos, Nat.div_eq_of_lt hb, Nat.add_zero],
     by rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]⟩
  have hterm (r : Fin B) : (Nat.ofBits (fun b : Fin hv =>
        decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)).bitIndices.length =
      ∑ b ∈ Finset.range hv, (decide (r.val * hv + b < tv) && (wv r).testBit b).toNat := by
    rw [← Nat.sum_testBit_eq_length_bitIndices (Nat.ofBits_lt_two_pow _)]
    exact Finset.sum_congr rfl fun b hb => by
      rw [Nat.testBit_ofBits_lt _ _ (Finset.mem_range.mp hb)]
  simp only [hterm, packedPrefixCountVal]
  have hsplit : ∑ r : Fin B, ∑ b ∈ Finset.range hv,
      (decide (r.val * hv + b < tv) && (wv r).testBit b).toNat =
      ∑ s ∈ Finset.range (B * hv), (decide (s < tv) && readPackedBit hv wv s).toNat := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (p : Fin B × ℕ) _ => p.1.val * hv + p.2)
      (fun ⟨r, b⟩ hp =>
        Finset.mem_range.mpr (hlt r (Finset.mem_range.mp (Finset.mem_product.mp hp).2)))
      (fun ⟨r₁, b₁⟩ hp₁ ⟨r₂, b₂⟩ hp₂ heq => by
        obtain ⟨hq₁, hr₁⟩ := hdivmod r₁.val b₁ (Finset.mem_range.mp (Finset.mem_product.mp hp₁).2)
        obtain ⟨hq₂, hr₂⟩ := hdivmod r₂.val b₂ (Finset.mem_range.mp (Finset.mem_product.mp hp₂).2)
        exact Prod.ext (Fin.ext (by rw [← hq₁, ← hq₂, heq])) (by rw [← hr₁, ← hr₂, heq]))
      (fun s hs => ⟨(⟨s / hv, (Nat.div_lt_iff_lt_mul hhpos).mpr (Finset.mem_range.mp hs)⟩, s % hv),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.mod_lt s hhpos)⟩,
        by simpa only [Nat.mul_comm] using Nat.div_add_mod s hv⟩)
      (fun ⟨r, b⟩ hp => by
        have hb := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        obtain ⟨hq, hr⟩ := hdivmod r.val b hb
        rw [readPackedBit_eq_word wv (hlt r hb),
          show (⟨(r.val * hv + b) / hv, _⟩ : Fin B) = r from Fin.ext hq, hr])
  rw [hsplit, ← Finset.sum_subset (Finset.range_mono ht)]
  · exact Finset.sum_congr rfl fun _ hs => by
      simp only [Finset.mem_range.mp hs, decide_true, Bool.true_and]
  · exact fun _ _ hs => by
      simp only [Finset.mem_range.not.mp hs, decide_false, Bool.false_and, Bool.toNat_false]

/-- Realization of `packedPrefixCount` whenever `0 < h`, `2 ^ h < n`, `B * h < n`, and
`t ≤ B * h`. -/
private theorem realize_packedPrefixCount (h : (language L).Term α)
    (w : Fin B → (language L).Term α) (t z : (language L).Term α) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n) (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (packedPrefixCount L B h w t z).Realize v ↔
      (z.realize v).val = packedPrefixCountVal (h.realize v).val
        (fun r => ((w r).realize v).val) (t.realize v).val := by
  set hv := (h.realize v).val; set tv := (t.realize v).val
  set wv : Fin B → ℕ := fun r => ((w r).realize v).val
  have hmask_iff := packedPrefixCount_mask_iff (tv := tv) (h.realize v).isLt hspace wv
  have hsum_eq := packedPrefixCount_sum_eq hhpos ht wv
  let mVal (r : Fin B) : ℕ :=
    Nat.ofBits (fun b : Fin hv => decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)
  fo_simp [packedPrefixCount, realize_sumFinEq, not_le, and_assoc]
  refine ⟨fun ⟨u, hall, hz⟩ => ?_, fun hz => ?_⟩
  · have hmc (r : Fin B) : (u (.inr r)).val = (mVal r).bitIndices.length := by
      rw [(hall r).2, (hmask_iff r (u (.inl r))).mp fun b => by
        simpa only [Fin.lt_def, hv, wv, tv] using (hall r).1 (fun _ => b)]
    rw [hz]; simpa only [hmc] using hsum_eq
  · have hmLt (r : Fin B) : mVal r < n := lt_trans (Nat.ofBits_lt_two_pow _) hpow
    have hcLt (r : Fin B) : (mVal r).bitIndices.length < n :=
      lt_of_le_of_lt (by
        rw [← Nat.sum_testBit_eq_length_bitIndices (Nat.ofBits_lt_two_pow _)]
        exact (Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans_eq
          (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hv]))
        (h.realize v).isLt
    exact ⟨Sum.elim (fun r => ⟨mVal r, hmLt r⟩) (fun r => ⟨(mVal r).bitIndices.length, hcLt r⟩),
      fun r => ⟨fun b => by
        simpa only [Sum.elim_inl, Fin.lt_def, hv, wv, tv] using
          (hmask_iff r ⟨mVal r, hmLt r⟩).mpr rfl (b ()), rfl⟩,
      by change (z.realize v).val = ∑ r : Fin B, (mVal r).bitIndices.length; rw [hz, ← hsum_eq]⟩

private theorem realize_packedPrefixCount_relabel {γ : Type*} (h : (language L).Term α)
    (ws : Fin B → (language L).Term α) (tm : (language L).Term α) (v : α → Fin n)
    (u : γ → Fin n) (i : γ)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n) (htm : (tm.realize v).val ≤ B * (h.realize v).val) :
    (packedPrefixCount L B (h.relabel Sum.inl) (fun r => (ws r).relabel Sum.inl)
      (tm.relabel Sum.inl) (.var (.inr i))).Realize (Sum.elim v u) ↔
    (u i).val = packedPrefixCountVal (h.realize v).val (fun r => ((ws r).realize v).val)
      (tm.realize v).val := by
  rw [realize_packedPrefixCount _ _ _ _ _ (by simpa using hhpos) (by simpa using hpow)
    (by simpa using hspace) (by simpa using htm)]
  fo_simp

/-! ### Head positions, 2-bit channels, and last-write tape reconstruction -/

/-- Head position at step `s` decoded from packed `moveR`/`moveL` streams. -/
@[expose] def tapePosOf {B : ℕ} (h : ℕ) (moveR moveL : Fin B → ℕ) (s : ℕ) : ℤ :=
  (packedPrefixCountVal h moveR s : ℤ) - (packedPrefixCountVal h moveL s : ℤ)

/-- Step recurrence for `tapePosOf`. -/
theorem tapePosOf_succ {B : ℕ} (h : ℕ) (moveR moveL : Fin B → ℕ) (s : ℕ) :
    tapePosOf h moveR moveL (s + 1) =
      tapePosOf h moveR moveL s +
        (((readPackedBit h moveR s).toNat : ℤ) - ((readPackedBit h moveL s).toNat : ℤ)) := by
  simp only [tapePosOf, packedPrefixCountVal_succ, Nat.cast_add]; ring

/-- Two steps `s` and `t` have the same head position on a tape driven by packed `moveR` /
`moveL` streams: `R(s) + L(t) = R(t) + L(s)`. -/
private noncomputable def sameTapePos (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (moveR moveL : Fin B → (language L).Term α)
    (s t : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin 5) (
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (s.relabel Sum.inl) (.var (.inr 0)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (s.relabel Sum.inl) (.var (.inr 1)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 2)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 3)) ⊓
    addEq L (.var (.inr 0)) (.var (.inr 3)) (.var (.inr 4)) ⊓
    addEq L (.var (.inr 2)) (.var (.inr 1)) (.var (.inr 4)))

/-- Realization of `sameTapePos`: `tapePosOf s = tapePosOf t`. -/
private theorem realize_sameTapePos (h : (language L).Term α)
    (moveR moveL : Fin B → (language L).Term α) (s t : (language L).Term α) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (h2space : 2 * (B * (h.realize v).val) < n)
    (hs : (s.realize v).val ≤ B * (h.realize v).val)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (sameTapePos L B h moveR moveL s t).Realize v ↔
      tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
        (fun r => ((moveL r).realize v).val) (s.realize v).val =
      tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
        (fun r => ((moveL r).realize v).val) (t.realize v).val := by
  have hspace : B * (h.realize v).val < n := by omega
  have hr (u : Fin 5 → Fin n) ws tm htm i :=
    realize_packedPrefixCount_relabel h ws tm v u i hhpos hpow hspace htm
  fo_simp [sameTapePos, tapePosOf, and_assoc]
  set p := fun (ws : Fin B → (language L).Term α) (tm : (language L).Term α) =>
    packedPrefixCountVal (h.realize v).val (fun r => ((ws r).realize v).val) (tm.realize v).val
  refine ⟨fun ⟨u, h0, h1, h2, h3, h4, h5⟩ => by
      rw [hr u moveR s hs 0] at h0; rw [hr u moveL s hs 1] at h1
      rw [hr u moveR t ht 2] at h2; rw [hr u moveL t ht 3] at h3; omega,
    fun heq => by
      let u : Fin 5 → Fin n := ![⟨p moveR s, by grind⟩, ⟨p moveL s, by grind⟩,
        ⟨p moveR t, by grind⟩, ⟨p moveL t, by grind⟩, ⟨p moveR s + p moveL t, by grind⟩]
      exact ⟨u, (hr u moveR s hs 0).mpr rfl, (hr u moveL s hs 1).mpr rfl,
        (hr u moveR t ht 2).mpr rfl, (hr u moveL t ht 3).mpr rfl, rfl,
        by dsimp only [u, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩⟩

/-- Head position at step `t` equals the nonnegative integer `c`: `L(t) + c = R(t)`. -/
private noncomputable def tapePosEqNat (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (moveR moveL : Fin B → (language L).Term α)
    (t c : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin 2) (
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 0)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 1)) ⊓
    addEq L (.var (.inr 1)) (c.relabel Sum.inl) (.var (.inr 0)))

/-- Realization of `tapePosEqNat`: `tapePosOf t = c`. -/
private theorem realize_tapePosEqNat (h : (language L).Term α)
    (moveR moveL : Fin B → (language L).Term α) (t c : (language L).Term α) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n) (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (tapePosEqNat L B h moveR moveL t c).Realize v ↔
      tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
        (fun r => ((moveL r).realize v).val) (t.realize v).val = ((c.realize v).val : ℤ) := by
  have hr (u : Fin 2 → Fin n) ws i :=
    realize_packedPrefixCount_relabel h ws t v u i hhpos hpow hspace ht
  fo_simp [tapePosEqNat, tapePosOf, and_assoc]
  set p := fun (ws : Fin B → (language L).Term α) =>
    packedPrefixCountVal (h.realize v).val (fun r => ((ws r).realize v).val) (t.realize v).val
  refine ⟨fun ⟨u, h0, h1, hadd⟩ => by rw [hr u moveR 0] at h0; rw [hr u moveL 1] at h1; omega,
    fun heq => by
      let u : Fin 2 → Fin n := ![⟨p moveR, by grind⟩, ⟨p moveL, by grind⟩]
      exact ⟨u, (hr u moveR 0).mpr rfl, (hr u moveL 1).mpr rfl,
        by dsimp only [u, p, Matrix.cons_val_zero, Matrix.cons_val_one]; omega⟩⟩

/-- Test that a 2-bit `(present, bit)` channel at step `s` equals a concrete `sym : Option Bool`. -/
noncomputable def optBoolAt (L : Language) {B : ℕ} {α : Type*}
    (h : (language L).Term α) (pres bitW : Fin B → (language L).Term α)
    (s : (language L).Term α) : Option Bool → (language L).Formula α
  | none => (packedBit L h pres s).not
  | some false => packedBit L h pres s ⊓ (packedBit L h bitW s).not
  | some true => packedBit L h pres s ⊓ packedBit L h bitW s

/-- Decode a 2-bit `(present, bit)` packed stream at step `s` to `Option Bool`. -/
@[expose] def readOptBool {B : ℕ} (h : ℕ) (pres bitW : Fin B → ℕ) (s : ℕ) : Option Bool :=
  if readPackedBit h pres s then some (readPackedBit h bitW s) else none

/-- Realization of `optBoolAt`. -/
theorem realize_optBoolAt (h : (language L).Term α)
    (pres bitW : Fin B → (language L).Term α) (s : (language L).Term α)
    (sym : Option Bool) (v : α → Fin n) :
    (optBoolAt L h pres bitW s sym).Realize v ↔
      readOptBool (h.realize v).val (fun r => ((pres r).realize v).val)
        (fun r => ((bitW r).realize v).val) (s.realize v).val = sym := by
  have hpb (w : Fin B → (language L).Term α) := realize_packedBit_iff h w s v
  rcases sym with _ | _ | _ <;> fo_simp [optBoolAt, readOptBool, hpb] <;>
    cases readPackedBit (h.realize v).val (fun r => ((pres r).realize v).val) (s.realize v).val <;>
    cases readPackedBit (h.realize v).val (fun r => ((bitW r).realize v).val) (s.realize v).val <;>
    decide

/-- Shared last-write formula combinator parameterized by a single target-position formula
`posAt : Formula (α ⊕ Unit)`. -/
private noncomputable def lastWriteFormula (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool)
    (posAt : (language L).Formula (α ⊕ Unit)) : (language L).Formula α :=
  (Formula.iExs Unit (
    (le L (t.relabel Sum.inl) (.var (.inr ()))).not ⊓
    posAt ⊓
    Formula.iAlls Unit (
      ((le L (.var (.inr ())) (.var (.inl (.inr ())))).not ⊓
       (le L (t.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not).imp
      (posAt.relabel (Sum.map Sum.inl id)).not) ⊓
    optBoolAt L (h.relabel Sum.inl)
      (fun r => (cellPres r).relabel Sum.inl) (fun r => (cellBit r).relabel Sum.inl)
      (.var (.inr ())) sym)) ⊔
  (match sym with
   | none => Formula.iAlls Unit ((le L (t.relabel Sum.inl) (.var (.inr ()))).not.imp posAt.not)
   | some _ => ⊥)

/-- The symbol under the tape head at step `t` (determined by the last previous step `s < t` at
the same head position, or `none` if never previously visited) equals `sym`. -/
noncomputable def lastTapeWrite (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) : (language L).Formula α :=
  lastWriteFormula L B h cellPres cellBit t sym
    (sameTapePos L B (h.relabel Sum.inl)
      (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (.var (.inr ())) (t.relabel Sum.inl))

/-- The symbol at nonnegative cell `c` on a tape at step `t` equals `sym`. -/
noncomputable def cellAtNat (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t c : (language L).Term α) (sym : Option Bool) : (language L).Formula α :=
  lastWriteFormula L B h cellPres cellBit t sym
    (tapePosEqNat L B (h.relabel Sum.inl)
      (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (.var (.inr ())) (c.relabel Sum.inl))

/-- Reconstruct the tape contents at step `t` from a sequence of positions and writes. -/
@[expose] def replayTape (pos : ℕ → ℤ) (write : ℕ → Option Bool) : ℕ → ℤ → Option Bool
  | 0 => fun _ => none
  | t + 1 => Function.update (replayTape pos write t) (pos t) (write t)

/-- Initial replayed tape at step `0` is everywhere blank. -/
@[simp]
theorem replayTape_zero (pos : ℕ → ℤ) (write : ℕ → Option Bool) :
    replayTape pos write 0 = fun _ => none := rfl

/-- Step recurrence for `replayTape`. -/
@[simp]
theorem replayTape_succ (pos : ℕ → ℤ) (write : ℕ → Option Bool) (t : ℕ) :
    replayTape pos write (t + 1) = Function.update (replayTape pos write t) (pos t) (write t) := rfl

/-- `replayTape` at `(t, z)` is determined by the last `s < t` with `pos s = z`, or `none`. -/
private theorem replayTape_eq_iff (pos : ℕ → ℤ) (write : ℕ → Option Bool) (t : ℕ) (z : ℤ)
    (sym : Option Bool) :
    replayTape pos write t z = sym ↔
      (∃ s < t, pos s = z ∧ (∀ u, s < u → u < t → pos u ≠ z) ∧ write s = sym) ∨
      ((∀ s < t, pos s ≠ z) ∧ sym = none) := by
  induction t with
  | zero =>
    simp only [replayTape_zero, Nat.not_lt_zero, false_and, exists_false, false_or,
      IsEmpty.forall_iff, implies_true, true_and, eq_comm]
  | succ t ih =>
    rw [replayTape_succ]
    by_cases hz : z = pos t
    · rw [hz, Function.update_self]
      refine ⟨fun h => Or.inl ⟨t, Nat.lt_succ_self t, rfl, fun _ _ _ => by omega, h⟩, ?_⟩
      rintro (⟨s, hs, _, hlast, hws⟩ | ⟨hnone, _⟩)
      · exact (by by_contra hne; exact hlast t (by omega) (Nat.lt_succ_self t) rfl : s = t) ▸ hws
      · exact absurd rfl (hnone t (Nat.lt_succ_self t))
    · rw [Function.update_of_ne hz, ih]
      exact ⟨fun h => h.elim
          (fun ⟨s, hs, hps, hlast, hws⟩ => Or.inl ⟨s, Nat.lt_succ_of_lt hs, hps, fun u hu1 hu2 =>
            if hut : u = t then hut ▸ Ne.symm hz else hlast u hu1 (by omega), hws⟩)
          (fun ⟨hnone, hsym⟩ => Or.inr ⟨fun s hs =>
            if hst : s = t then hst ▸ Ne.symm hz else hnone s (by omega), hsym⟩),
        fun h => h.elim
          (fun ⟨s, hs, hps, hlast, hws⟩ =>
            have hst : s < t := by by_contra hge; exact hz ((show s = t by omega) ▸ hps).symm
            Or.inl ⟨s, hst, hps, fun u hu1 hu2 => hlast u hu1 (Nat.lt_succ_of_lt hu2), hws⟩)
          (fun ⟨hnone, hsym⟩ => Or.inr ⟨fun s hs => hnone s (Nat.lt_succ_of_lt hs), hsym⟩)⟩

/-- Generic realization lemma unifying `lastTapeWrite` and `cellAtNat`. -/
private theorem realize_lastWriteFormula (h : (language L).Term α)
    (cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (pos : ℕ → ℤ) (target : ℤ) (posAt : (language L).Formula (α ⊕ Unit))
    (hpos : ∀ (u : Unit → Fin n), (u ()).val < (t.realize v).val →
      (posAt.Realize (Sum.elim v u) ↔ pos (u ()).val = target)) :
    (lastWriteFormula L B h cellPres cellBit t sym posAt).Realize v ↔
      replayTape pos
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val target = sym := by
  have hpos2 (u₁ u₂ : Unit → Fin n) (hu : (u₂ ()).val < (t.realize v).val) :
      posAt.Realize (fun x => Sum.elim (Sum.elim v u₁) u₂ (Sum.map Sum.inl id x)) ↔
        pos (u₂ ()).val = target := by
    rw [show (fun x => Sum.elim (Sum.elim v u₁) u₂ (Sum.map Sum.inl id x)) = Sum.elim v u₂ from
      funext fun x => by cases x <;> rfl]
    exact hpos u₂ hu
  rw [replayTape_eq_iff, lastWriteFormula.eq_def, Formula.realize_sup]
  refine or_congr ?_ ?_
  · fo_simp [not_le, and_assoc]
    refine ⟨fun ⟨s, hst, hsp, hlast, hwr⟩ => ?_, fun ⟨s, hst, hsp, hlast, hwr⟩ => ?_⟩
    · rw [realize_optBoolAt] at hwr; fo_simp at hwr
      exact ⟨(s ()).val, hst, (hpos s hst).mp hsp, fun u hu1 hu2 =>
        (hpos2 s _ hu2).not.mp (hlast (fun _ => ⟨u, lt_trans hu2 (t.realize v).isLt⟩) ⟨hu1, hu2⟩),
        hwr⟩
    · exact ⟨fun _ => ⟨s, lt_trans hst (t.realize v).isLt⟩, hst, (hpos _ hst).mpr hsp,
        fun u ⟨hu1, hu2⟩ => (hpos2 _ u hu2).not.mpr (hlast (u ()).val hu1 hu2),
        by rw [realize_optBoolAt]; fo_simp; exact hwr⟩
  · cases sym with
    | some _ => simp only [Formula.realize_bot, reduceCtorEq, and_false]
    | none =>
      fo_simp [not_le]
      exact ⟨fun hall s hst =>
          (hpos (fun _ => ⟨s, lt_trans hst (t.realize v).isLt⟩) hst).not.mp (hall _ hst),
        fun hall s hst => (hpos s hst).not.mpr (hall (s ()).val hst)⟩

/-- Realization of `lastTapeWrite` equals `replayTape` at `(t, pos t)`. -/
theorem realize_lastTapeWrite (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (h2space : 2 * (B * (h.realize v).val) < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (lastTapeWrite L B h moveR moveL cellPres cellBit t sym).Realize v ↔
      replayTape
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val))
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val) (t.realize v).val) = sym :=
  realize_lastWriteFormula h cellPres cellBit t sym v _ _ _ fun u hu => by
    rw [realize_sameTapePos _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact h2space) (by fo_simp; exact le_trans hu.le ht) (by fo_simp; exact ht)]
    fo_simp

/-- Realization of `cellAtNat` equals `replayTape` at `(t, c)`. -/
theorem realize_cellAtNat (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t c : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (cellAtNat L B h moveR moveL cellPres cellBit t c sym).Realize v ↔
      replayTape
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val))
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val ((c.realize v).val : ℤ) = sym :=
  realize_lastWriteFormula h cellPres cellBit t sym v _ _ _ fun u hu => by
    rw [realize_tapePosEqNat _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact hspace) (by fo_simp; exact le_trans hu.le ht)]
    fo_simp

end Packed

/-! ### Finite-length word formulas and asymptotic length threshold -/

/-- Finite disjunction sentence over all words of length `2 ≤ n < N₀` belonging to `A`. -/
noncomputable def smallWordFormula (A : Set (List Bool)) (N₀ : ℕ) :
    (language (wordLanguage Bool)).Sentence :=
  letI := Classical.propDecidable
  Formula.iSup fun n : Fin N₀ =>
    if 2 ≤ n.val then
      Formula.iSup fun w : Fin n.val → Bool =>
        if List.ofFn w ∈ A then
          natEq (wordLanguage Bool) (n.val - 1) (max (wordLanguage Bool)) ⊓
          Formula.iInf fun i : Fin n.val =>
            Formula.iExs Unit (
              natEq (wordLanguage Bool) i.val (.var (.inr ())) ⊓
              Relations.formula₁
                ((LHom.sumInl : wordLanguage Bool →ᴸ language (wordLanguage Bool)).onRelation
                  (wordLanguage.letterSymb (w i)))
                (.var (.inr ())))
        else ⊥
    else ⊥

/-- `smallWordFormula A N₀` holds on `ofWord w hw` iff `w.length < N₀` and `w ∈ A`. -/
theorem realize_smallWordFormula (A : Set (List Bool)) (N₀ : ℕ) (w : List Bool)
    (hw : 2 ≤ w.length) :
    (smallWordFormula A N₀).Realize (ofWord w hw) ↔ w.length < N₀ ∧ w ∈ A := by
  classical
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  change Formula.Realize (smallWordFormula A N₀) (default : Empty → Fin w.length) ↔ _
  fo_simp [smallWordFormula]
  refine ⟨fun ⟨n, h⟩ => ?_, fun ⟨hlt, hwA⟩ => ?_⟩
  · split_ifs at h with hn2
    · fo_simp at h
      obtain ⟨f, hf⟩ := h
      split_ifs at hf with hfA
      · fo_simp at hf
        obtain ⟨hmax, hpos⟩ := hf
        have heq : List.ofFn f = w :=
          List.ext_getElem (by simp only [List.length_ofFn]; omega) fun i hi _ => by
            obtain ⟨u, hu, hlet⟩ := hpos ⟨i, by omega⟩
            rw [List.getElem_ofFn]
            rw [LHom.map_onRelation] at hlet
            simpa only [Matrix.cons_val_zero, Fin.getElem_fin, hu] using
              ((wordStructure.relMap_letterSymb w (f ⟨i, by omega⟩) _).mp hlet).symm
        exact ⟨(show w.length = n.val by omega) ▸ n.isLt, heq ▸ hfA⟩
      · exact False.elim hf
    · exact False.elim h
  · refine ⟨⟨w.length, hlt⟩, by
      simp only [hw, ↓reduceIte]
      fo_simp
      have hof : List.ofFn (fun i : Fin w.length => w[i]) = w :=
        List.ext_getElem (List.length_ofFn ..) fun _ _ _ => List.getElem_ofFn ..
      refine ⟨fun i => w[i], by
        rw [hof]
        simp only [hwA, ↓reduceIte]
        fo_simp
        exact fun i => ⟨fun _ => i, rfl, by
          rw [LHom.map_onRelation]
          exact (wordStructure.relMap_letterSymb w w[i] _).mpr rfl⟩⟩⟩

/-- Sentence asserting `N₀ ≤ w.length` on `ofWord w hw`. -/
noncomputable def largeLengthSentence (N₀ : ℕ) : (language (wordLanguage Bool)).Sentence :=
  (ltNat (wordLanguage Bool) (N₀ - 1) (max (wordLanguage Bool))).not

/-- `largeLengthSentence N₀` holds on `ofWord w hw` iff `N₀ ≤ w.length` (for `1 ≤ N₀`). -/
theorem realize_largeLengthSentence {N₀ : ℕ} (hN : 1 ≤ N₀) (w : List Bool)
    (hw : 2 ≤ w.length) :
    (largeLengthSentence N₀).Realize (ofWord w hw) ↔ N₀ ≤ w.length := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  change Formula.Realize (largeLengthSentence N₀) (default : Empty → Fin w.length) ↔ _
  fo_simp [largeLengthSentence]
  omega

private theorem two_mul_add_two_lt_two_pow (B m : ℕ) (hm : 2 * B + 4 ≤ m) :
    2 * B * m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    induction B with
    | zero => decide
    | succ B ih =>
      rw [show 2 * (B + 1) + 4 = (2 * B + 4) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
      have : 2 * B + 4 ≤ 2 ^ (2 * B + 4) := Nat.lt_two_pow_self.le; nlinarith
  | succ m hm ih =>
    rw [pow_succ]
    have : 2 * B ≤ 2 ^ m := (lt_trans (by omega : 2 * B < m) Nat.lt_two_pow_self).le; nlinarith

/-- Explicit threshold `N₀ ≥ 5` such that for all `n ≥ N₀`, letting `h = Nat.log2 (n - 1)`,
we have `2 ≤ h`, `2 ^ h < n`, `Nat.log2 n + 1 ≤ 2 * h`, and `2 * (B * h) + 2 < n`. -/
theorem exists_large_threshold (B : ℕ) :
    ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ n ≥ N₀,
      let h := Nat.log2 (n - 1)
      2 ≤ h ∧ 2 ^ h < n ∧ Nat.log2 n + 1 ≤ 2 * h ∧ 2 * (B * h) + 2 < n := by
  have h16 : 16 ≤ 2 ^ (2 * B + 4) :=
    (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨2 ^ (2 * B + 4) + 1, by omega, fun n hn => ?_⟩
  intro h
  have hn1 : n - 1 ≠ 0 := by omega
  have hhge : 2 * B + 4 ≤ h := (Nat.le_log2 hn1).mpr (by omega)
  have h2h : 2 ^ h ≤ n - 1 := Nat.log2_self_le hn1
  have hlt : n - 1 < 2 ^ (h + 1) := (Nat.log2_lt hn1).mp (by omega)
  have hlogn : Nat.log2 n ≤ h + 1 :=
    Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (by rw [pow_succ]; omega))
  have hbound := two_mul_add_two_lt_two_pow B h hhge
  exact ⟨by omega, by omega, by omega, by rw [← Nat.mul_assoc]; omega⟩

end Cslib.Complexity.LogTimeFO
