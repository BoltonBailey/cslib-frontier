/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormula
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Equisatisfiability of the constant-width Bitonic-trace 3-CNF encoding

Constructs `LinTable.ofNTM` for any finite `MultiTapeNTM k Bool State` deciding a language
`A ∈ NTIME encBits id`, and proves exact 3-CNF equisatisfiability:
`x ∈ A ↔ tbl.formula x ∈ ThreeSAT` (`exists_linTable_of_mem_NTIME_id`), with
`tbl.formula x ∈ ThreeSAT ↔ tbl.formula x ∈ SAT` (`LinTable.formula_mem_ThreeSAT_iff_mem_SAT`).

## Main definitions

* `Cslib.Complexity.TimeSpace.LinTable.ofNTM`: finite transition table of a `MultiTapeNTM`.

## Main results

* `Cslib.Complexity.TimeSpace.LinTable.formula_mem_ThreeSAT_iff_mem_SAT`: every `tbl.formula x` has
  exact 3-literal clauses, so `ThreeSAT` and `SAT` coincide on `tbl.formula x`.
* `Cslib.Complexity.TimeSpace.LinTable.acceptsAtTime_iff_formula_satisfiable`: exact equivalence
  between `2 ^ m - 1`-step acceptance of `ntm` on `x` and satisfiability of `(ofNTM ...).formula x`.
* `Cslib.Complexity.TimeSpace.exists_linTable_of_mem_NTIME_id`: every `A ∈ NTIME encBits id` has a
  fixed `tbl : LinTable` with `∀ x, x ∈ A ↔ tbl.formula x ∈ ThreeSAT`.
-/

public section

namespace Cslib.Complexity.TimeSpace

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM
open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL Cslib.Complexity

/-! ### Part 0: Private encoding, finiteness, bit-vector, and layer-index helpers -/

/-- Encode a head movement `SignType` into `{0, 1, 2}` (`-1 ↦ 0`, `0 ↦ 1`, `+1 ↦ 2`). -/
private def signCode : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

private theorem signCode_lt (s : SignType) : signCode s < 3 := by
  cases s <;> decide

/-- 2-bit encoding `(present, value)` of `Option Bool`. -/
private def optBoolBits : Option Bool → Bool × Bool
  | none => (false, false)
  | some false => (true, false)
  | some true => (true, true)

/-- Decode a 2-bit `(present, value)` pair back into `Option Bool`. -/
private def decodeOptBoolBits : Bool → Bool → Option Bool
  | false, _ => none
  | true, false => some false
  | true, true => some true

private theorem decodeOptBoolBits_optBoolBits (o : Option Bool) :
    decodeOptBoolBits (optBoolBits o).1 (optBoolBits o).2 = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

private theorem optBoolBits_valid (o : Option Bool) :
    (optBoolBits o).2 = true → (optBoolBits o).1 = true := by
  cases o with
  | none => decide
  | some b => cases b <;> decide

private theorem optBoolBits_decodeOptBoolBits {b0 b1 : Bool} (hv : b1 = true → b0 = true) :
    optBoolBits (decodeOptBoolBits b0 b1) = (b0, b1) := by
  cases b0 <;> cases b1 <;> simp only [decodeOptBoolBits, optBoolBits]
  cases hv rfl

private theorem finite_validTrans {k : ℕ} {State : Type*} [Finite State]
    (ntm : MultiTapeNTM k Bool State) : Finite (ValidTrans ntm) := by
  let f : ValidTrans ntm →
      Option State × Option Bool × (Fin k → Option Bool) × Action k Bool State :=
    fun t => (t.curState, t.inSym, t.workSyms, t.action)
  refine Finite.of_injective f ?_
  intro a b h
  cases a; cases b
  dsimp only [f] at h
  injection h with h1 h2
  injection h2 with h2 h3
  injection h3 with h3 h4
  subst h1; subst h2; subst h3; subst h4; rfl

/-- Canonical halted self-loop transition valid for every `MultiTapeNTM`. -/
private def haltValidTrans {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State) :
    ValidTrans ntm :=
  ⟨none, none, fun _ => none, ⟨0, fun _ => (none, 0), none, none⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩

private theorem one_le_of_equivFin {k : ℕ} {State : Type*} {ntm : MultiTapeNTM k Bool State}
    {N : ℕ} (e : ValidTrans ntm ≃ Fin N) : 1 ≤ N :=
  (e (haltValidTrans ntm)).pos

private theorem ofBits_eq_of_testBit {k v : ℕ} {f : Fin k → Bool} (hv : v < 2 ^ k)
    (h : ∀ b : Fin k, f b = v.testBit b) : Nat.ofBits f = v :=
  (congrArg Nat.ofBits (funext h)).trans ((Nat.ofBits_testBit v k).trans (Nat.mod_eq_of_lt hv))

private theorem halfAdder_val_eq (k : ℕ) (A S C : ℕ → Bool)
    (hC0 : C 0 = true) (hS : ∀ b < k, S b = (A b ^^ C b))
    (hC : ∀ b < k, C (b + 1) = (A b && C b)) :
    Nat.ofBits (fun b : Fin k => S b) + (C k).toNat * 2 ^ k =
      Nat.ofBits (fun b : Fin k => A b) + 1 := by
  suffices ∀ (A S C : ℕ → Bool),
      (∀ b < k, S b = (A b ^^ C b)) → (∀ b < k, C (b + 1) = (A b && C b)) →
      Nat.ofBits (fun b : Fin k => S b) + (C k).toNat * 2 ^ k =
        Nat.ofBits (fun b : Fin k => A b) + (C 0).toNat by
    simpa only [hC0, Bool.toNat_true] using this A S C hS hC
  clear hC0 hS hC
  induction k with
  | zero => intro A S C _ _; simp only [Nat.ofBits_zero, pow_zero, mul_one, zero_add]
  | succ k ih =>
    intro A S C hS hC
    have hih := ih (fun b => A (b + 1)) (fun b => S (b + 1)) (fun b => C (b + 1))
      (fun b hb => hS (b + 1) (Nat.succ_lt_succ hb))
      (fun b hb => hC (b + 1) (Nat.succ_lt_succ hb))
    rw [Nat.ofBits_succ, Nat.ofBits_succ]
    change 2 * Nat.ofBits (fun b : Fin k => S (b + 1)) + (S 0).toNat +
        (C (k + 1)).toNat * 2 ^ (k + 1) =
      2 * Nat.ofBits (fun b : Fin k => A (b + 1)) + (A 0).toNat + (C 0).toNat
    rw [hS 0 (Nat.succ_pos k)]
    rw [hC 0 (Nat.succ_pos k)] at hih
    have hmul : (C (k + 1)).toNat * 2 ^ (k + 1) = 2 * ((C (k + 1)).toNat * 2 ^ k) := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    rw [hmul]
    rcases Bool.eq_false_or_eq_true (A 0) with hA0 | hA0 <;>
      rcases Bool.eq_false_or_eq_true (C 0) with hC0' | hC0' <;>
      simp only [hA0, hC0', Bool.xor_true, Bool.xor_false, Bool.and_true, Bool.and_false,
        Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] at hih ⊢ <;> omega

private theorem prefixAndNot_val_eq (k : ℕ) (A Z : ℕ → Bool)
    (hZ0 : Z 0 = true) (hZ : ∀ b < k, Z (b + 1) = (Z b && !A b)) :
    Z k = decide (Nat.ofBits (fun b : Fin k => A b) = 0) := by
  have hiff : Z k = true ↔ ∀ b < k, A b = false := by
    induction k with
    | zero => simp only [hZ0, not_lt_zero, IsEmpty.forall_iff, implies_true]
    | succ k ih =>
      rw [hZ k (Nat.lt_succ_self k), Bool.and_eq_true, Bool.not_eq_true',
        ih fun b hb => hZ b (Nat.lt_succ_of_lt hb)]
      exact ⟨fun ⟨h1, h2⟩ b hb => (Nat.lt_succ_iff_lt_or_eq.1 hb).elim (h1 b) (· ▸ h2),
        fun h => ⟨fun b hb => h b (Nat.lt_succ_of_lt hb), h k (Nat.lt_succ_self k)⟩⟩
  have hbits : Nat.ofBits (fun b : Fin k => A b) = 0 ↔ ∀ b < k, A b = false :=
    ⟨fun h b hb => by
       simpa only [h, Nat.zero_testBit] using
         (Nat.testBit_ofBits_lt (fun i : Fin k => A i) b hb).symm,
     fun h => Nat.eq_of_testBit_eq fun b => by
       by_cases hb : b < k
       · rw [Nat.testBit_ofBits_lt _ b hb, h b hb, Nat.zero_testBit]
       · rw [Nat.testBit_ofBits_ge _ b (Nat.le_of_not_lt hb), Nat.zero_testBit]⟩
  exact Bool.eq_iff_iff.2 (hiff.trans (hbits.symm.trans decide_eq_true_iff.symm))

private theorem prefixAndEq_val_eq (k : ℕ) (A B P : ℕ → Bool)
    (hP0 : P 0 = true) (hP : ∀ b < k, P (b + 1) = (P b && (A b == B b))) :
    P k = decide (Nat.ofBits (fun b : Fin k => A b) = Nat.ofBits (fun b : Fin k => B b)) := by
  have hiff : P k = true ↔ ∀ b < k, A b = B b := by
    induction k with
    | zero => simp only [hP0, not_lt_zero, IsEmpty.forall_iff, implies_true]
    | succ k ih =>
      rw [hP k (Nat.lt_succ_self k), Bool.and_eq_true, beq_iff_eq,
        ih fun b hb => hP b (Nat.lt_succ_of_lt hb)]
      exact ⟨fun ⟨h1, h2⟩ b hb => (Nat.lt_succ_iff_lt_or_eq.1 hb).elim (h1 b) (· ▸ h2),
        fun h => ⟨fun b hb => h b (Nat.lt_succ_of_lt hb), h k (Nat.lt_succ_self k)⟩⟩
  have hbits : Nat.ofBits (fun b : Fin k => A b) = Nat.ofBits (fun b : Fin k => B b) ↔
      ∀ b < k, A b = B b :=
    ⟨fun h b hb => by simpa only [Nat.testBit_ofBits_lt _ b hb] using congrArg (·.testBit b) h,
     fun h => congrArg Nat.ofBits (funext fun b => h b b.isLt)⟩
  exact Bool.eq_iff_iff.2 (hiff.trans (hbits.symm.trans decide_eq_true_iff.symm))

private theorem ltComp_val_eq (k : ℕ) (A B lt : ℕ → Bool)
    (hlt0 : lt 0 = false)
    (hstep : ∀ b < k, lt (b + 1) = ((!A b && B b) || ((A b == B b) && lt b))) :
    lt k = decide (Nat.ofBits (fun b : Fin k => A b) < Nat.ofBits (fun b : Fin k => B b)) := by
  suffices ∀ (A B lt : ℕ → Bool),
      (∀ b < k, lt (b + 1) = ((!A b && B b) || ((A b == B b) && lt b))) →
      lt k = decide (Nat.ofBits (fun b : Fin k => A b) < Nat.ofBits (fun b : Fin k => B b) ∨
        (Nat.ofBits (fun b : Fin k => A b) = Nat.ofBits (fun b : Fin k => B b) ∧
          lt 0 = true)) by
    simpa only [hlt0, Bool.false_eq_true, and_false, or_false] using this A B lt hstep
  clear hlt0 hstep
  induction k with
  | zero =>
    intro A B lt _
    cases lt 0 <;> simp only [Nat.ofBits_zero, lt_irrefl, false_or, true_and,
      Bool.false_eq_true, decide_false, decide_true]
  | succ k ih =>
    intro A B lt hstep
    rw [ih (fun b => A (b + 1)) (fun b => B (b + 1)) (fun b => lt (b + 1))
      (fun b hb => hstep (b + 1) (Nat.succ_lt_succ hb))]
    rw [Nat.ofBits_succ, Nat.ofBits_succ, hstep 0 (Nat.succ_pos k)]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    set a := Nat.ofBits fun b : Fin k => A (b + 1)
    set b := Nat.ofBits fun b : Fin k => B (b + 1)
    change (a < b ∨ a = b ∧ ((!A 0 && B 0) || ((A 0 == B 0) && lt 0)) = true) ↔
      2 * a + (A 0).toNat < 2 * b + (B 0).toNat ∨
        (2 * a + (A 0).toNat = 2 * b + (B 0).toNat ∧ lt 0 = true)
    rcases Bool.eq_false_or_eq_true (A 0) with hA0 | hA0 <;>
      rcases Bool.eq_false_or_eq_true (B 0) with hB0 | hB0 <;>
      rcases Bool.eq_false_or_eq_true (lt 0) with hL0 | hL0 <;>
      simp only [hA0, hB0, hL0, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.or_true, Bool.or_false, beq_self_eq_true, Bool.false_eq_true,
        Bool.toNat_true, Bool.toNat_false, show (false == true) = false from rfl,
        show (true == false) = false from rfl, and_true, and_false, or_false] <;>
      omega

private def incCarry (v : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => v.testBit b && incCarry v b

private theorem incCarry_eq_val {k v : ℕ} (hv : v < 2 ^ k) :
    Nat.ofBits (fun b : Fin k => v.testBit b ^^ incCarry v b) +
      (incCarry v k).toNat * 2 ^ k = v + 1 := by
  have h := halfAdder_val_eq k v.testBit (fun b => v.testBit b ^^ incCarry v b) (incCarry v)
    rfl (fun _ _ => rfl) (fun _ _ => rfl)
  rwa [Nat.ofBits_testBit, Nat.mod_eq_of_lt hv] at h

private theorem incCarry_lt {k v : ℕ} (hv : v + 1 < 2 ^ k) :
    incCarry v k = false ∧ ∀ b < k, (v.testBit b ^^ incCarry v b) = (v + 1).testBit b := by
  have h := incCarry_eq_val (k := k) (v := v) (by omega)
  have hlt := Nat.ofBits_lt_two_pow (fun b : Fin k => v.testBit b ^^ incCarry v b)
  have hc : incCarry v k = false := by
    cases hck : incCarry v k
    · rfl
    · rw [hck, Bool.toNat_true, one_mul] at h; omega
  rw [hc, Bool.toNat_false, zero_mul, add_zero] at h
  refine ⟨hc, fun b hb => ?_⟩
  rw [← h, Nat.testBit_ofBits_lt _ b hb]

private theorem numBitonicLayers_succ (d : ℕ) :
    numBitonicLayers (d + 1) = numBitonicLayers d + (d + 1) := by
  rw [← length_bitonicLayerParams, ← length_bitonicLayerParams]
  simp only [bitonicLayerParams, List.length_append, List.length_map, List.length_range]

private theorem tri_add_lt_numBitonicLayers {m d h : ℕ} (hd : d < m) (hh : h ≤ d) :
    d * (d + 1) / 2 + (d - h) < numBitonicLayers m := by
  have h1 : d * (d + 1) / 2 + (d + 1) = (d + 1) * (d + 2) / 2 := (numBitonicLayers_succ d).symm
  dsimp only [numBitonicLayers]
  have h2 : (d + 1) * (d + 2) / 2 ≤ m * (m + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hd (by omega))
  omega

private theorem bitonicLayerParams_getElem_tri {m d h : ℕ} (hd : d < m) (hh : h ≤ d) :
    (bitonicLayerParams m)[d * (d + 1) / 2 + (d - h)]'(by
      rw [length_bitonicLayerParams]; exact tri_add_lt_numBitonicLayers hd hh) =
      (d, d - h) := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [bitonicLayerParams]
    by_cases hdk : d < k
    · rw [List.getElem_append_left (by
        rw [length_bitonicLayerParams]; exact tri_add_lt_numBitonicLayers hdk hh)]
      exact ih hdk
    · have hdeq : d = k := by omega
      subst hdeq
      rw [List.getElem_append_right (by rw [length_bitonicLayerParams, numBitonicLayers]; omega)]
      simp only [length_bitonicLayerParams, numBitonicLayers, Nat.add_sub_cancel_left,
        List.getElem_map, List.getElem_range]

private theorem exists_tri_of_lt_numBitonicLayers {m ℓ : ℕ} (hℓ : ℓ < numBitonicLayers m) :
    ∃ d h : ℕ, d < m ∧ h ≤ d ∧ ℓ = d * (d + 1) / 2 + (d - h) := by
  induction m with
  | zero => simp only [numBitonicLayers] at hℓ; omega
  | succ k ih =>
    by_cases hk : ℓ < numBitonicLayers k
    · obtain ⟨d, h, hd, hh, heq⟩ := ih hk
      exact ⟨d, h, Nat.lt_succ_of_lt hd, hh, heq⟩
    · rw [numBitonicLayers_succ] at hℓ
      dsimp only [numBitonicLayers] at hℓ hk
      let s := ℓ - k * (k + 1) / 2
      refine ⟨k, k - s, Nat.lt_succ_self k, Nat.sub_le k s, ?_⟩
      dsimp only [s]; omega

private theorem xorBitonicLayer_congr {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d : ℕ} {dir₁ dir₂ : ℕ → Bool} {b₁ b₂ : ℕ} (hdir : dir₁ = dir₂) (hb : b₁ = b₂)
    (hb₁ : b₁ < d) (hb₂ : b₂ < d) (x : Fin (2 ^ d) → α) :
    xorBitonicLayer key d dir₁ b₁ hb₁ x = xorBitonicLayer key d dir₂ b₂ hb₂ x := by
  subst hdir; subst hb; rfl

/-! ### Part 1: `LinTable.ofNTM` -/

/-- Build the finite transition lookup table `LinTable` for a fixed `MultiTapeNTM`. -/
def LinTable.ofNTM {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) : LinTable where
  k := k
  numTr := N
  initOk := List.ofFn fun a : Fin N => decide ((e.symm a).curState = some ntm.q₀)
  acceptOk := List.ofFn fun a : Fin N => decide ((e.symm a).curState = none)
  stepStateOk := List.ofFn fun idx : Fin (N * N) =>
    let a : Fin N := ⟨idx.val / N, Nat.div_lt_of_lt_mul idx.isLt⟩
    let b : Fin N := ⟨idx.val % N, Nat.mod_lt _ (one_le_of_equivFin e)⟩
    decide ((e.symm b).curState = (e.symm a).action.state)
  outStepOk := List.ofFn fun idx : Fin (3 * N * 3) =>
    let q := idx.val / 3
    let v' : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩
    let v : Fin 3 := ⟨q / N, Nat.div_lt_of_lt_mul (mul_comm 3 N ▸
      Nat.div_lt_of_lt_mul (mul_comm (3 * N) 3 ▸ idx.isLt))⟩
    let a : Fin N := ⟨q % N, Nat.mod_lt _ (one_le_of_equivFin e)⟩
    decide (v' = outViewStep v (e.symm a).action.output)
  inDirOk := List.ofFn fun idx : Fin (N * 3) =>
    let a : Fin N := ⟨idx.val / 3, Nat.div_lt_of_lt_mul (mul_comm N 3 ▸ idx.isLt)⟩
    decide (signCode (e.symm a).action.inputTape = idx.val % 3)
  wkDirOk := List.ofFn fun idx : Fin (k * N * 3) =>
    let q := idx.val / 3
    let j : Fin k := ⟨q / N, Nat.div_lt_of_lt_mul (mul_comm k N ▸
      Nat.div_lt_of_lt_mul (mul_comm (k * N) 3 ▸ idx.isLt))⟩
    let a : Fin N := ⟨q % N, Nat.mod_lt _ (one_le_of_equivFin e)⟩
    decide (signCode ((e.symm a).action.workTapes j).2 = idx.val % 3)
  wkRead0 := List.ofFn fun idx : Fin (k * N) =>
    let j : Fin k := ⟨idx.val / N, Nat.div_lt_of_lt_mul (mul_comm k N ▸ idx.isLt)⟩
    let a : Fin N := ⟨idx.val % N, Nat.mod_lt _ (one_le_of_equivFin e)⟩
    (optBoolBits ((e.symm a).workSyms j)).1
  wkRead1 := List.ofFn fun idx : Fin (k * N) =>
    let j : Fin k := ⟨idx.val / N, Nat.div_lt_of_lt_mul (mul_comm k N ▸ idx.isLt)⟩
    let a : Fin N := ⟨idx.val % N, Nat.mod_lt _ (one_le_of_equivFin e)⟩
    (optBoolBits ((e.symm a).workSyms j)).2
  wkWrite0 := List.ofFn fun idx : Fin (k * N) =>
    let j : Fin k := ⟨idx.val / N, Nat.div_lt_of_lt_mul (mul_comm k N ▸ idx.isLt)⟩
    let a : Fin N := ⟨idx.val % N, Nat.mod_lt _ (one_le_of_equivFin e)⟩
    (optBoolBits ((e.symm a).writtenSym j)).1
  wkWrite1 := List.ofFn fun idx : Fin (k * N) =>
    let j : Fin k := ⟨idx.val / N, Nat.div_lt_of_lt_mul (mul_comm k N ▸ idx.isLt)⟩
    let a : Fin N := ⟨idx.val % N, Nat.mod_lt _ (one_le_of_equivFin e)⟩
    (optBoolBits ((e.symm a).writtenSym j)).2
  c₁ := c₁
  c₂ := c₂
  inRead0 := List.ofFn fun a : Fin N => (optBoolBits (e.symm a).inSym).1
  inRead1 := List.ofFn fun a : Fin N => (optBoolBits (e.symm a).inSym).2

namespace LinTable

@[simp] theorem ofNTM_k {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) : (ofNTM ntm c₁ c₂ N e).k = k := by rfl

@[simp] theorem ofNTM_numTr {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) : (ofNTM ntm c₁ c₂ N e).numTr = N := by rfl

@[simp] theorem ofNTM_c₁ {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) : (ofNTM ntm c₁ c₂ N e).c₁ = c₁ := by rfl

@[simp] theorem ofNTM_c₂ {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) : (ofNTM ntm c₁ c₂ N e).c₂ = c₂ := by rfl

private theorem mod_mul_add {a b d : ℕ} (hb : b < d) : (a * d + b) % d = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem ofNTM_stepStateOk_getD {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    (ofNTM ntm c₁ c₂ N e).stepStateOk.getD (a * N + b) false =
      decide ((e.symm ⟨b, hb⟩).curState = (e.symm ⟨a, ha⟩).action.state) := by
  have hlt : a * N + b < N * N := Nat.mul_comm N a ▸ Nat.mul_add_lt_mul_of_lt_of_lt ha hb
  rw [ofNTM, List.getD_ofFn_of_lt _ hlt]
  simp only [Nat.mul_add_div_of_lt _ hb, mod_mul_add hb]

private theorem ofNTM_outStepOk_getD {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) {v a v' : ℕ} (hv : v < 3) (ha : a < N) (hv' : v' < 3) :
    (ofNTM ntm c₁ c₂ N e).outStepOk.getD ((v * N + a) * 3 + v') false =
      decide ((⟨v', hv'⟩ : Fin 3) = outViewStep ⟨v, hv⟩ (e.symm ⟨a, ha⟩).action.output) := by
  have h1 : v * N + a < 3 * N := Nat.mul_comm N v ▸ Nat.mul_add_lt_mul_of_lt_of_lt hv ha
  have hlt : (v * N + a) * 3 + v' < 3 * N * 3 :=
    Nat.mul_comm 3 _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h1 hv'
  rw [ofNTM, List.getD_ofFn_of_lt _ hlt]
  simp only [Nat.mul_add_div_of_lt _ hv', mod_mul_add hv', Nat.mul_add_div_of_lt _ ha,
    mod_mul_add ha]

private theorem ofNTM_inDirOk_getD {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) {a d : ℕ} (ha : a < N) (hd : d < 3) :
    (ofNTM ntm c₁ c₂ N e).inDirOk.getD (a * 3 + d) false =
      decide (signCode (e.symm ⟨a, ha⟩).action.inputTape = d) := by
  have hlt : a * 3 + d < N * 3 := by omega
  rw [ofNTM, List.getD_ofFn_of_lt _ hlt]
  simp only [Nat.mul_add_div_of_lt _ hd, mod_mul_add hd]

private theorem ofNTM_wkDirOk_getD {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) {j a d : ℕ} (hj : j < k) (ha : a < N) (hd : d < 3) :
    (ofNTM ntm c₁ c₂ N e).wkDirOk.getD ((j * N + a) * 3 + d) false =
      decide (signCode ((e.symm ⟨a, ha⟩).action.workTapes ⟨j, hj⟩).2 = d) := by
  have h1 : j * N + a < k * N := Nat.mul_comm N j ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ha
  have hlt : (j * N + a) * 3 + d < k * N * 3 :=
    Nat.mul_comm 3 _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt h1 hd
  rw [ofNTM, List.getD_ofFn_of_lt _ hlt]
  simp only [Nat.mul_add_div_of_lt _ hd, mod_mul_add hd, Nat.mul_add_div_of_lt _ ha, mod_mul_add ha]

private theorem ofNTM_wkRead0_getD {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) {j a : ℕ} (hj : j < k) (ha : a < N) :
    (ofNTM ntm c₁ c₂ N e).wkRead0.getD (j * N + a) false =
      (optBoolBits ((e.symm ⟨a, ha⟩).workSyms ⟨j, hj⟩)).1 := by
  have hlt : j * N + a < k * N := Nat.mul_comm N j ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ha
  rw [ofNTM, List.getD_ofFn_of_lt _ hlt]
  simp only [Nat.mul_add_div_of_lt _ ha, mod_mul_add ha]

private theorem ofNTM_wkRead1_getD {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) {j a : ℕ} (hj : j < k) (ha : a < N) :
    (ofNTM ntm c₁ c₂ N e).wkRead1.getD (j * N + a) false =
      (optBoolBits ((e.symm ⟨a, ha⟩).workSyms ⟨j, hj⟩)).2 := by
  have hlt : j * N + a < k * N := Nat.mul_comm N j ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ha
  rw [ofNTM, List.getD_ofFn_of_lt _ hlt]
  simp only [Nat.mul_add_div_of_lt _ ha, mod_mul_add ha]

private theorem ofNTM_wkWrite0_getD {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) {j a : ℕ} (hj : j < k) (ha : a < N) :
    (ofNTM ntm c₁ c₂ N e).wkWrite0.getD (j * N + a) false =
      (optBoolBits ((e.symm ⟨a, ha⟩).writtenSym ⟨j, hj⟩)).1 := by
  have hlt : j * N + a < k * N := Nat.mul_comm N j ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ha
  rw [ofNTM, List.getD_ofFn_of_lt _ hlt]
  simp only [Nat.mul_add_div_of_lt _ ha, mod_mul_add ha]

private theorem ofNTM_wkWrite1_getD {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) {j a : ℕ} (hj : j < k) (ha : a < N) :
    (ofNTM ntm c₁ c₂ N e).wkWrite1.getD (j * N + a) false =
      (optBoolBits ((e.symm ⟨a, ha⟩).writtenSym ⟨j, hj⟩)).2 := by
  have hlt : j * N + a < k * N := Nat.mul_comm N j ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ha
  rw [ofNTM, List.getD_ofFn_of_lt _ hlt]
  simp only [Nat.mul_add_div_of_lt _ ha, mod_mul_add ha]

/-! ### Part 2: Gadget evaluation lemmas -/

private theorem andNotCl_eval_iff (tbl : LinTable) (n : ℕ) (σ : ℕ → Bool) (a b o : ℕ) :
    (∀ off < 3, (tbl.andNotCl n a b o off).eval σ = true) ↔ σ o = (σ a && !σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 3 => (tbl.andNotCl n a b o off.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, andNotCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, binCl_eval_iff,
    triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ o <;> decide

private theorem andEqBoolCl_eval_iff (tbl : LinTable) (n : ℕ) (σ : ℕ → Bool) (a b o : ℕ)
    (target : Bool) :
    (∀ off < 3, (tbl.andEqBoolCl n a b o target off).eval σ = true) ↔
      σ o = (σ a && (σ b == target)) := by
  cases target
  · have hb : (σ b == false) = !σ b := by cases σ b <;> rfl
    rw [hb]
    simpa only [andEqBoolCl, Bool.false_eq_true, ↓reduceIte] using
      andNotCl_eval_iff tbl n σ a b o
  · simpa only [andEqBoolCl, ↓reduceIte, beq_true] using
      tbl.andCl_eval_iff n σ a b o

private theorem ite_eval_of {P : Prop} [Decidable P] {σ : ℕ → Bool} {c₁ c₂ : Clause ℕ}
    (h₁ : P → c₁.eval σ = true) (h₂ : ¬P → c₂.eval σ = true) :
    (if P then c₁ else c₂).eval σ = true := by
  split_ifs with h <;> first | exact h₁ h | exact h₂ h

private theorem eval_ite_taut {tbl : LinTable} {n : ℕ} {σ : ℕ → Bool} {P : Prop} [Decidable P]
    {c : Clause ℕ} (h : P → c.eval σ = true) :
    (if P then c else tbl.tautCl n).eval σ = true :=
  ite_eval_of h fun _ => tbl.tautCl_eval n σ

private theorem eval_ite_and_taut {tbl : LinTable} {n : ℕ} {σ : ℕ → Bool} {P Q : Prop}
    [Decidable P] [Decidable Q] {c : Clause ℕ} (h : P → Q → c.eval σ = true) :
    (if (decide P && decide Q) = true then c else tbl.tautCl n).eval σ = true :=
  eval_ite_taut fun hpq => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpq
    exact h hpq.1 hpq.2

/-- Dispatch a nested `if` range hypothesis at a concrete offset `k + off`. -/
local macro "extract_branch" h:ident : tactic =>
  `(tactic|
    repeat first
      | with_reducible exact $h
      | (rw [Nat.add_sub_cancel_left] at $h:ident
         with_reducible exact $h)
      | rw [ite_eq_left (by omega)] at $h:ident
      | rw [ite_eq_right (by omega)] at $h:ident)

/-- Bidirectional specification of the 6 `outV` 1-hot / boundary clauses `blk0OutVCl`. -/
private theorem blk0OutVCl_eval_iff (tbl : LinTable) (n t : ℕ) (σ : ℕ → Bool) :
    (∀ c < 6, (tbl.blk0OutVCl n t c).eval σ = true) ↔
      ∃ v : Fin 3,
        (∀ i < 3, σ (tbl.varIdx n t 2 0 0 i) = decide (i = v.val)) ∧
        (t = 0 → v = 0) ∧ (t + 1 = 2 ^ tbl.m n → v = 1) := by
  constructor
  · intro h
    have c0 := h 0 (by omega)
    have c1 := h 1 (by omega)
    have c2 := h 2 (by omega)
    have c3 := h 3 (by omega)
    simp only [blk0OutVCl, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      triCl_eval_iff, binCl_eval_iff] at c0 c1 c2 c3
    have h4 (ht0 : t = 0) : σ (tbl.varIdx n t 2 0 0 0) = true := by
      simpa only [blk0OutVCl, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true,
        beq_iff_eq.2 ht0, Bool.and_self, ↓reduceIte, unitCl_eval_iff] using h 4 (by omega)
    have h5 (htl : t + 1 = 2 ^ tbl.m n) : σ (tbl.varIdx n t 2 0 0 1) = true := by
      simpa only [blk0OutVCl, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true,
        Bool.false_and, beq_iff_eq.2 htl, Bool.and_self, ↓reduceIte, unitCl_eval_iff] using
        h 5 (by omega)
    rcases v0 : σ (tbl.varIdx n t 2 0 0 0) with _ | _ <;>
      rcases v1 : σ (tbl.varIdx n t 2 0 0 1) with _ | _ <;>
      rcases v2 : σ (tbl.varIdx n t 2 0 0 2) with _ | _ <;>
      simp only [v0, v1, v2, Bool.false_eq_true, Bool.true_eq_false, or_self, or_false,
        false_or] at c0 c1 c2 c3
    · refine ⟨2, fun i hi => ?_, fun ht0 => absurd (v0.symm.trans (h4 ht0)) (by decide),
        fun htl => absurd (v1.symm.trans (h5 htl)) (by decide)⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [v0, v1, v2]
    · refine ⟨1, fun i hi => ?_, fun ht0 => absurd (v0.symm.trans (h4 ht0)) (by decide),
        fun _ => rfl⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [v0, v1, v2]
    · refine ⟨0, fun i hi => ?_, fun _ => rfl,
        fun htl => absurd (v1.symm.trans (h5 htl)) (by decide)⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [v0, v1, v2]
  · rintro ⟨v, hv, h0, h1⟩ c _
    have hvlt := v.isLt
    dsimp only [blk0OutVCl]
    split_ifs with hc0 hc1 hc2 hc3 hc4 hc5
    · simp only [triCl_eval_iff, hv 0 (by omega), hv 1 (by omega), hv 2 (by omega),
        decide_eq_true_eq]
      omega
    · simp only [binCl_eval_iff, hv 0 (by omega), hv 1 (by omega), decide_eq_false_iff_not]
      omega
    · simp only [binCl_eval_iff, hv 0 (by omega), hv 2 (by omega), decide_eq_false_iff_not]
      omega
    · simp only [binCl_eval_iff, hv 1 (by omega), hv 2 (by omega), decide_eq_false_iff_not]
      omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc4
      rw [unitCl_eval_iff, hv 0 (by omega), h0 hc4.2]
      rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc5
      rw [unitCl_eval_iff, hv 1 (by omega), h1 hc5.2]
      rfl
    · exact tbl.tautCl_eval n σ

/-- Bidirectional specification of the 24 control/carry/overflow clauses `blk1CtrlCl`. -/
private theorem blk1CtrlCl_eval_iff (tbl : LinTable) (n t : ℕ) (σ : ℕ → Bool) :
    (∀ c < 24, (tbl.blk1CtrlCl n t c).eval σ = true) ↔
      let m := tbl.m n
      let v4 s := tbl.varIdx n t 4 0 0 s
      let v5 l s := tbl.varIdx n t 5 0 l s
      σ (v5 0 0) = true ∧ σ (v5 1 0) = true ∧ σ (v5 2 0) = true ∧ σ (v5 4 0) = true ∧
      (t + 1 < 2 ^ m → σ (v5 6 1) = true → σ (v5 2 (m + 1)) = false) ∧
      (t + 1 < 2 ^ m → σ (v5 6 2) = true → σ (v5 4 (m + 1)) = false) ∧
      σ (v5 6 3) = (σ (v4 0) && σ (v5 0 (m + 1))) ∧
      σ (v5 6 4) = (σ (v4 2) && σ (v5 1 (m + 1))) ∧
      σ (v5 6 5) = (σ (v4 1) || σ (v5 6 3)) ∧
      σ (v5 6 0) = (σ (v5 6 5) || σ (v5 6 4)) ∧
      σ (v5 6 1) = (σ (v4 2) && !σ (v5 1 (m + 1))) ∧
      σ (v5 6 2) = (σ (v4 0) && !σ (v5 0 (m + 1))) := by
  constructor
  · intro h
    have h' (c : ℕ) (hc : c < 24) := h c hc
    simp only [blk1CtrlCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
    refine ⟨by simpa only [↓reduceIte, unitCl_eval_iff] using h' 0 (by omega),
      by simpa only [Nat.one_ne_zero, ↓reduceIte, unitCl_eval_iff] using h' 1 (by omega),
      by simpa only [Nat.reduceEqDiff, ↓reduceIte, unitCl_eval_iff] using h' 2 (by omega),
      by simpa only [Nat.reduceEqDiff, ↓reduceIte, unitCl_eval_iff] using h' 3 (by omega),
      fun ht hg => by simpa only [Nat.reduceEqDiff, ht, and_self, ↓reduceIte, binCl_eval_iff, hg,
        Bool.true_eq_false, false_or] using h' 4 (by omega),
      fun ht hg => by simpa only [Nat.reduceEqDiff, false_and, ht, and_self, ↓reduceIte,
        binCl_eval_iff, hg, Bool.true_eq_false, false_or] using h' 5 (by omega),
      (tbl.andCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := h' (6 + o) (by omega)
        extract_branch hc,
      (tbl.andCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := h' (9 + o) (by omega)
        extract_branch hc,
      (tbl.orCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := h' (12 + o) (by omega)
        extract_branch hc,
      (tbl.orCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := h' (15 + o) (by omega)
        extract_branch hc,
      (andNotCl_eval_iff tbl n σ _ _ _).1 fun o ho => by
        have hc := h' (18 + o) (by omega)
        extract_branch hc,
      (andNotCl_eval_iff tbl n σ _ _ _).1 fun o ho => by
        have hc := h' (21 + o) (by omega)
        extract_branch hc⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ c hc
    dsimp only [blk1CtrlCl]
    refine ite_eval_of (fun _ => (unitCl_eval_iff ..).2 h0) fun _ =>
      ite_eval_of (fun _ => (unitCl_eval_iff ..).2 h1) fun _ =>
      ite_eval_of (fun _ => (unitCl_eval_iff ..).2 h2) fun _ =>
      ite_eval_of (fun _ => (unitCl_eval_iff ..).2 h3) fun _ =>
      ite_eval_of (fun c4 => ?_) fun _ => ite_eval_of (fun c5 => ?_) fun _ =>
      ite_eval_of (fun c6 => ?_) fun _ => ite_eval_of (fun c7 => ?_) fun _ =>
      ite_eval_of (fun c8 => ?_) fun _ => ite_eval_of (fun c9 => ?_) fun _ =>
      ite_eval_of (fun c10 => ?_) fun c10 => ?_
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c4
      rw [binCl_eval_iff]
      cases hg : σ (tbl.varIdx n t 5 0 6 1)
      · exact .inl rfl
      · exact .inr (h4 c4.2 hg)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c5
      rw [binCl_eval_iff]
      cases hg : σ (tbl.varIdx n t 5 0 6 2)
      · exact .inl rfl
      · exact .inr (h5 c5.2 hg)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c6
      exact (tbl.andCl_eval_iff n σ _ _ _).2 h6 _ (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c7
      exact (tbl.andCl_eval_iff n σ _ _ _).2 h7 _ (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c8
      exact (tbl.orCl_eval_iff n σ _ _ _).2 h8 _ (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c9
      exact (tbl.orCl_eval_iff n σ _ _ _).2 h9 _ (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c10
      exact (andNotCl_eval_iff tbl n σ _ _ _).2 h10 _ (by omega)
    · exact (andNotCl_eval_iff tbl n σ _ _ _).2 h11 _ (by omega)

/-- Bidirectional specification of the 28 per-bit input-head clauses `blk1BitCl`. -/
private theorem blk1BitCl_eval_iff (tbl : LinTable) (n t b : ℕ) (hb : b < tbl.m n + 1)
    (σ : ℕ → Bool) :
    (∀ c < 28, (tbl.blk1BitCl n t b c).eval σ = true) ↔
      let ip0 := tbl.varIdx n t 3 0 0 b
      let ip1 := tbl.varIdx n (t + 1) 3 0 0 b
      let v5 l s := tbl.varIdx n t 5 0 l s
      (t = 0 → σ ip0 = (b == 0)) ∧
      σ (v5 0 (b + 1)) = (σ (v5 0 b) && !σ ip0) ∧
      σ (v5 1 (b + 1)) = (σ (v5 1 b) && (σ ip0 == (n + 1).testBit b)) ∧
      (t + 1 < 2 ^ tbl.m n → ∀ c < 20,
        (tbl.headStepCl n ip0 ip1 (v5 2 b) (v5 2 (b + 1)) (v5 3 b) (v5 4 b) (v5 4 (b + 1))
          (v5 5 b) (v5 6 0) (v5 6 1) (v5 6 2) c).eval σ = true) := by
  constructor
  · intro h
    have h' (c : ℕ) (hc : c < 28) := h c hc
    simp only [blk1BitCl, hb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ↓reduceIte] at h'
    refine ⟨fun ht0 => by simpa only [ht0, ↓reduceIte, unitCl_eval_iff] using h' 0 (by omega),
      (andNotCl_eval_iff tbl n σ _ _ _).1 fun o ho => by
        have hc := h' (1 + o) (by omega)
        extract_branch hc,
      (andEqBoolCl_eval_iff tbl n σ _ _ _ _).1 fun o ho => by
        have hc := h' (4 + o) (by omega)
        extract_branch hc,
      fun ht1 c hc => by
        have h7 := h' (7 + c) (by omega)
        extract_branch h7⟩
  · rintro ⟨h0, h1, h2, h3⟩ c hc
    dsimp only [blk1BitCl]
    rw [ite_eq_left hb]
    refine ite_eval_of (fun _ => eval_ite_taut fun ht0 => (unitCl_eval_iff ..).2
        (h0 (beq_iff_eq.1 ht0))) fun hc0 =>
      ite_eval_of (fun hc14 => (andNotCl_eval_iff tbl n σ _ _ _).2 h1 (c - 1)
        (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc14; omega)) fun hc14 =>
      ite_eval_of (fun hc47 => (andEqBoolCl_eval_iff tbl n σ _ _ _ _).2 h2 (c - 4)
        (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc47; omega)) fun hc47 =>
      eval_ite_taut fun ht1 =>
        if hc27 : c < 27 then h3 ht1 (c - 7) (by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc0 hc14 hc47
          omega)
        else by
          simp only [headStepCl, show ¬(c - 7 < 4) by omega, show ¬(c - 7 < 7) by omega,
            show ¬(c - 7 < 11) by omega, show ¬(c - 7 < 14) by omega, show ¬(c - 7 < 16) by omega,
            show ¬(c - 7 < 18) by omega, show ¬(c - 7 < 20) by omega, ↓reduceIte]
          exact tbl.tautCl_eval n σ

/-- Bidirectional specification of the 14 input-tape layer-0 symbol clauses `blk4SymCl`. -/
private theorem blk4SymCl_eval_iff (tbl : LinTable) (n p : ℕ) (σ : ℕ → Bool) :
    (∀ c < 14, (tbl.blk4SymCl n p c).eval σ = true) ↔
      let W := 2 ^ tbl.m n
      let L := tbl.m n + 1
      let inS0 := tbl.varIdx n p 4 0 0 3
      let inS1 := tbl.varIdx n p 4 0 0 4
      σ (tbl.varIdx n p 8 tbl.k 0 (2 * L + 1)) = false ∧
      σ (tbl.varIdx n p 8 tbl.k 0 (2 * L + 2)) = false ∧
      (n ≤ p → σ (tbl.varIdx n p 8 tbl.k 0 (2 * L + 3)) = false ∧
        σ (tbl.varIdx n p 8 tbl.k 0 (2 * L + 4)) = false) ∧
      σ (tbl.varIdx n (W + p) 8 tbl.k 0 (2 * L + 1)) = σ inS0 ∧
      σ (tbl.varIdx n (W + p) 8 tbl.k 0 (2 * L + 2)) = σ inS1 ∧
      σ (tbl.varIdx n (W + p) 8 tbl.k 0 (2 * L + 3)) = σ inS0 ∧
      σ (tbl.varIdx n (W + p) 8 tbl.k 0 (2 * L + 4)) = σ inS1 := by
  constructor
  · intro h
    have h' (c : ℕ) (hc : c < 14) := h c hc
    simp only [blk4SymCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
    refine ⟨by simpa only [↓reduceIte, unitCl_eval_iff] using h' 0 (by omega),
      by simpa only [Nat.one_ne_zero, ↓reduceIte, unitCl_eval_iff] using h' 1 (by omega),
      fun hnp =>
        ⟨by
          simpa only [Nat.reduceEqDiff, hnp, ↓reduceIte, unitCl_eval_iff] using h' 2 (by omega),
         by
          simpa only [Nat.reduceEqDiff, hnp, ↓reduceIte, unitCl_eval_iff] using h' 3 (by omega)⟩,
      (tbl.eqCl_eval_iff n σ _ _).1 fun o ho => by
        have hc := h' (4 + o) (by omega)
        extract_branch hc,
      (tbl.eqCl_eval_iff n σ _ _).1 fun o ho => by
        have hc := h' (6 + o) (by omega)
        extract_branch hc,
      (tbl.eqCl_eval_iff n σ _ _).1 fun o ho => by
        have hc := h' (8 + o) (by omega)
        extract_branch hc,
      (tbl.eqCl_eval_iff n σ _ _).1 fun o ho => by
        have hc := h' (10 + o) (by omega)
        extract_branch hc⟩
  · rintro ⟨h0, h1, h23, h4, h5, h6, h7⟩ c hc
    dsimp only [blk4SymCl]
    refine ite_eval_of (fun _ => (unitCl_eval_iff ..).2 h0) fun _ =>
      ite_eval_of (fun _ => (unitCl_eval_iff ..).2 h1) fun _ =>
      ite_eval_of (fun _ => eval_ite_taut fun hnp => (unitCl_eval_iff ..).2 (h23 hnp).1) fun _ =>
      ite_eval_of (fun _ => eval_ite_taut fun hnp => (unitCl_eval_iff ..).2 (h23 hnp).2) fun _ =>
      ite_eval_of (fun c4 => (tbl.eqCl_eval_iff n σ _ _).2 h4 (c - 4)
        (by simp only [Bool.and_eq_true, decide_eq_true_eq] at c4; omega)) fun _ =>
      ite_eval_of (fun c6 => (tbl.eqCl_eval_iff n σ _ _).2 h5 (c - 6)
        (by simp only [Bool.and_eq_true, decide_eq_true_eq] at c6; omega)) fun _ =>
      ite_eval_of (fun c8 => (tbl.eqCl_eval_iff n σ _ _).2 h6 (c - 8)
        (by simp only [Bool.and_eq_true, decide_eq_true_eq] at c8; omega)) fun _ =>
      eval_ite_taut fun c10 => (tbl.eqCl_eval_iff n σ _ _).2 h7 (c - 10)
        (by simp only [Bool.and_eq_true, decide_eq_true_eq] at c10; omega)

/-- Bidirectional specification of the 13 comparator-prefix clauses `sortCmpCl`. -/
private theorem sortCmpCl_eval_iff (tbl : LinTable) (n tape L ℓ i p sub : ℕ) (σ : ℕ → Bool) :
    (∀ c < 13, (tbl.sortCmpCl n tape L ℓ i p sub c).eval σ = true) ↔
      let a := σ (tbl.varIdx n p 8 tape ℓ sub)
      let b := σ (tbl.varIdx n i 8 tape ℓ sub)
      let eqv := σ (tbl.varIdx n i 10 tape ℓ sub)
      let ltS := σ (tbl.varIdx n i 11 tape ℓ sub)
      let eqL := σ (tbl.varIdx n i 11 tape ℓ (2 * L + 1 + sub))
      let lt0 := σ (tbl.varIdx n i 9 tape ℓ sub)
      let lt1 := σ (tbl.varIdx n i 9 tape ℓ (sub + 1))
      eqv = (a == b) ∧ ltS = (b && !a) ∧ eqL = (eqv && lt0) ∧ lt1 = (ltS || eqL) := by
  constructor
  · intro h
    have h' (c : ℕ) (hc : c < 13) := h c hc
    dsimp only [sortCmpCl] at h'
    exact ⟨(tbl.xnorCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := h' o (by omega)
        extract_branch hc,
      (andNotCl_eval_iff tbl n σ _ _ _).1 fun o ho => by
        have hc := h' (4 + o) (by omega)
        extract_branch hc,
      (tbl.andCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := h' (7 + o) (by omega)
        extract_branch hc,
      (tbl.orCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := h' (10 + o) (by omega)
        extract_branch hc⟩
  · rintro ⟨heqv, hltS, heqL, hlt1⟩ c hc
    dsimp only [sortCmpCl]
    split_ifs
    · exact (tbl.xnorCl_eval_iff n σ _ _ _).2 heqv c (by omega)
    · exact (andNotCl_eval_iff tbl n σ _ _ _).2 hltS (c - 4) (by omega)
    · exact (tbl.andCl_eval_iff n σ _ _ _).2 heqL (c - 7) (by omega)
    · exact (tbl.orCl_eval_iff n σ _ _ _).2 hlt1 (c - 10) (by omega)

/-- Bidirectional specification of the 8 conditional-swap clauses `sortSwapCl`. -/
private theorem sortSwapCl_eval_iff (tbl : LinTable) (n tape ℓ i p sw sub : ℕ) (σ : ℕ → Bool) :
    (∀ c < 8, (tbl.sortSwapCl n tape ℓ i p sw sub c).eval σ = true) ↔
      σ (tbl.varIdx n i 8 tape (ℓ + 1) sub) =
        (if σ sw then σ (tbl.varIdx n p 8 tape ℓ sub) else σ (tbl.varIdx n i 8 tape ℓ sub)) ∧
      σ (tbl.varIdx n p 8 tape (ℓ + 1) sub) =
        (if σ sw then σ (tbl.varIdx n i 8 tape ℓ sub) else σ (tbl.varIdx n p 8 tape ℓ sub)) := by
  constructor
  · intro h
    have h' (c : ℕ) (hc : c < 8) := h c hc
    dsimp only [sortSwapCl] at h'
    cases hsw : σ sw
    · refine ⟨(tbl.guardEqCl_eval_iff n σ (sw, true) _ _).1 (fun o ho => ?_) hsw,
        (tbl.guardEqCl_eval_iff n σ (sw, true) _ _).1 (fun o ho => ?_) hsw⟩
      · have hc := h' (2 + o) (by omega)
        extract_branch hc
      · have hc := h' (6 + o) (by omega)
        extract_branch hc
    · refine ⟨(tbl.guardEqCl_eval_iff n σ (sw, false) _ _).1 (fun o ho => ?_) hsw,
        (tbl.guardEqCl_eval_iff n σ (sw, false) _ _).1 (fun o ho => ?_) hsw⟩
      · have hc := h' o (by omega)
        extract_branch hc
      · have hc := h' (4 + o) (by omega)
        extract_branch hc
  · rintro ⟨hi, hp⟩ c hc
    dsimp only [sortSwapCl]
    split_ifs
    · exact (tbl.guardEqCl_eval_iff n σ (sw, false) _ _).2 (fun hg => by simpa [hg] using hi) c
        (by omega)
    · exact (tbl.guardEqCl_eval_iff n σ (sw, true) _ _).2 (fun hg => by simpa [hg] using hi)
        (c - 2) (by omega)
    · exact (tbl.guardEqCl_eval_iff n σ (sw, false) _ _).2 (fun hg => by simpa [hg] using hp)
        (c - 4) (by omega)
    · exact (tbl.guardEqCl_eval_iff n σ (sw, true) _ _).2 (fun hg => by simpa [hg] using hp)
        (c - 6) (by omega)

/-! ### Part 3: Inverse coordinate decoding for completeness -/

/-- Decode `raw = rawVar n wire blk tape layer sub` back to `(wire, blk, tape, layer, sub)`. -/
private def decodeRaw (tbl : LinTable) (n raw : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let sub := raw % tbl.rSub n
  let q1 := raw / tbl.rSub n
  let lay := q1 % tbl.rLay n
  let q2 := q1 / tbl.rLay n
  let tape := q2 % tbl.rTape
  let q3 := q2 / tbl.rTape
  let blk := q3 % rBlk
  let wire := q3 / rBlk
  (wire, blk, tape, lay, sub)

private theorem decodeRaw_rawVar (tbl : LinTable) (n : ℕ) {wire blk tape lay sub : ℕ}
    (hb : blk < rBlk) (ht : tape < tbl.rTape) (hl : lay < tbl.rLay n) (hs : sub < tbl.rSub n) :
    tbl.decodeRaw n (tbl.rawVar n wire blk tape lay sub) = (wire, blk, tape, lay, sub) := by
  dsimp only [decodeRaw, rawVar]
  rw [mod_mul_add hs, Nat.mul_add_div_of_lt _ hs, mod_mul_add hl, Nat.mul_add_div_of_lt _ hl,
    mod_mul_add ht, Nat.mul_add_div_of_lt _ ht, mod_mul_add hb, Nat.mul_add_div_of_lt _ hb]

/-! ### Part 4: Unified Bitonic-sort and sorted-adjacency CNF equivalence -/

/-- Record bit-value `sub < 2 * L + 5` of `r : TapeRec L`. -/
private def recBit {L : ℕ} (r : TapeRec L) (sub : ℕ) : Bool :=
  if sub < L then r.time.val.testBit sub
  else if sub < 2 * L + 1 then r.pos.val.testBit (sub - L)
  else if sub = 2 * L + 1 then (optBoolBits r.readSym).1
  else if sub = 2 * L + 2 then (optBoolBits r.readSym).2
  else if sub = 2 * L + 3 then (optBoolBits r.writtenSym).1
  else (optBoolBits r.writtenSym).2

private theorem recBit_time {L : ℕ} (r : TapeRec L) {b : ℕ} (hb : b < L) :
    recBit r b = r.time.val.testBit b := ite_eq_left hb

private theorem recBit_pos {L : ℕ} (r : TapeRec L) {b : ℕ} (hb : b < L + 1) :
    recBit r (L + b) = r.pos.val.testBit b := by
  simp [recBit, show ¬(L + b < L) by omega, show L + b < 2 * L + 1 by omega]

private theorem recBit_read0 {L : ℕ} (r : TapeRec L) :
    recBit r (2 * L + 1) = (optBoolBits r.readSym).1 := by
  simp [recBit, show ¬(2 * L + 1 < L) by omega]

private theorem recBit_read1 {L : ℕ} (r : TapeRec L) :
    recBit r (2 * L + 2) = (optBoolBits r.readSym).2 := by
  simp [recBit, show ¬(2 * L + 2 < L) by omega, show ¬(2 * L + 2 < 2 * L + 1) by omega]

private theorem recBit_write0 {L : ℕ} (r : TapeRec L) :
    recBit r (2 * L + 3) = (optBoolBits r.writtenSym).1 := by
  simp [recBit, show ¬(2 * L + 3 < L) by omega, show ¬(2 * L + 3 < 2 * L + 1) by omega]

private theorem recBit_write1 {L : ℕ} (r : TapeRec L) :
    recBit r (2 * L + 4) = (optBoolBits r.writtenSym).2 := by
  simp [recBit, show ¬(2 * L + 4 < L) by omega, show ¬(2 * L + 4 < 2 * L + 1) by omega]

private theorem xor_two_pow_lt {L h i : ℕ} (hh : h < L) (hi : i < 2 ^ L) :
    i ^^^ 2 ^ h < 2 ^ L := by
  simpa only [Nat.shiftLeft_eq, one_mul] using xor_pow_two_lt hi hh

private theorem xor_two_pow_testBit_self {h i : ℕ} (hi : i.testBit h = true) :
    (i ^^^ 2 ^ h).testBit h = false := by
  rw [Nat.testBit_xor, hi, Nat.testBit_two_pow_self]; rfl

private theorem xor_two_pow_invol (h i : ℕ) : (i ^^^ 2 ^ h) ^^^ 2 ^ h = i := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem bitonicDir_true_eq (stage L u : ℕ) :
    bitonicDir L true stage u = ((stage + 1 == L) || !u.testBit (stage + 1)) := by
  dsimp only [bitonicDir]
  by_cases he : stage + 1 = L <;> simp [he]

private theorem decide_eq_false_or_of_equiv {α : Type*} {N : ℕ} (e : α ≃ Fin N)
    (tr : α) {a : ℕ} (ha : a < N) {b : Bool} (f : α → Bool) (hf : b = f tr) :
    decide (a = (e tr).val) = false ∨ b = f (e.symm ⟨a, ha⟩) := by
  by_cases h : a = (e tr).val
  · right
    have heq : (⟨a, ha⟩ : Fin N) = e tr := Fin.ext h
    rw [heq, Equiv.symm_apply_apply, hf]
  · left; exact decide_eq_false h

private theorem signCode_eq_zero_iff (s : SignType) : signCode s = 0 ↔ s = -1 := by
  cases s <;> decide

private theorem signCode_eq_one_iff (s : SignType) : signCode s = 1 ↔ s = 0 := by
  cases s <;> decide

private theorem signCode_eq_two_iff (s : SignType) : signCode s = 2 ↔ s = 1 := by
  cases s <;> decide

private theorem moveInputPos_val_cases {n : ℕ} (p : Fin (n + 2)) (dir : SignType) :
    (moveInputPos p dir).val =
      if signCode dir = 0 then (if p.val = 0 then 0 else p.val - 1)
      else if signCode dir = 1 then p.val
      else (if p.val = n + 1 then n + 1 else p.val + 1) := by
  have hp := p.isLt
  have hval := val_moveInputPos_eq p dir
  cases dir with
  | neg =>
    simp only [signCode, ↓reduceIte, SignType.neg_eq_neg_one, SignType.coe_neg_one] at hval ⊢
    split_ifs <;> omega
  | zero =>
    simp only [signCode, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, SignType.zero_eq_zero,
      SignType.coe_zero] at hval ⊢
    omega
  | pos =>
    simp only [signCode, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      SignType.pos_eq_one, SignType.coe_one] at hval ⊢
    split_ifs <;> omega

private theorem ofBits_recBit_key {L : ℕ} (r : TapeRec L) :
    Nat.ofBits (fun b : Fin (2 * L + 1) => recBit r b) = tapeRecKey r := by
  have hlt : tapeRecKey r < 2 ^ (2 * L + 1) := by
    dsimp only [tapeRecKey]
    have hp := r.pos.isLt
    have ht := r.time.isLt
    have hpow : 2 ^ (2 * L + 1) = 2 ^ (L + 1) * 2 ^ L := by rw [← pow_add]; congr 1; omega
    rw [hpow]
    have h1 : (r.pos.val + 1) * 2 ^ L ≤ 2 ^ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  rw [← Nat.mod_eq_of_lt hlt, ← Nat.ofBits_testBit]
  refine congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => ?_)
  dsimp only [recBit, tapeRecKey]
  by_cases hbl : b < L
  · rw [ite_eq_left hbl]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ L = 2 ^ b * 2 ^ (L - b) := by rw [← pow_add, Nat.add_sub_cancel' hbl.le]
    have h1 : (r.pos.val * 2 ^ L + r.time.val) / 2 ^ b =
        r.pos.val * 2 ^ (L - b) + r.time.val / 2 ^ b := by
      have hdiv := Nat.mul_add_div (Nat.two_pow_pos b) (r.pos.val * 2 ^ (L - b)) r.time.val
      have hmul : 2 ^ b * (r.pos.val * 2 ^ (L - b)) = r.pos.val * 2 ^ L := by
        rw [hpow, Nat.mul_left_comm]
      rw [hmul] at hdiv
      exact hdiv
    have heven : 2 ∣ 2 ^ (L - b) := by
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L - b by omega)
      rw [hq, pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨q, hq⟩ := heven
    rw [h1, hq, ← mul_assoc, mul_comm r.pos.val 2, mul_assoc, Nat.mul_add_mod_self_left]
  · rw [ite_eq_right hbl, ite_eq_left hb]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ b = 2 ^ L * 2 ^ (b - L) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm, Nat.mul_add_div (Nat.two_pow_pos L),
      Nat.div_eq_of_lt r.time.isLt, add_zero]

/-- Decode a `TapeRec L` from `σ` at `(blk = 8, tape, layer, i)`. -/
private def decodeTapeRec (tbl : LinTable) (n tape L ℓ i : ℕ) (σ : ℕ → Bool) : TapeRec L where
  time := ⟨Nat.ofBits fun b : Fin L => σ (tbl.varIdx n i 8 tape ℓ b), Nat.ofBits_lt_two_pow _⟩
  pos := ⟨Nat.ofBits fun b : Fin (L + 1) => σ (tbl.varIdx n i 8 tape ℓ (L + b)),
    Nat.ofBits_lt_two_pow _⟩
  readSym := decodeOptBoolBits (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 1)))
    (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 2)))
  writtenSym := decodeOptBoolBits (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 3)))
    (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 4)))

private theorem recBit_decodeTapeRec (tbl : LinTable) (n tape L ℓ i : ℕ) (σ : ℕ → Bool)
    (hrv : σ (tbl.varIdx n i 8 tape ℓ (2 * L + 2)) = true →
      σ (tbl.varIdx n i 8 tape ℓ (2 * L + 1)) = true)
    (hwv : σ (tbl.varIdx n i 8 tape ℓ (2 * L + 4)) = true →
      σ (tbl.varIdx n i 8 tape ℓ (2 * L + 3)) = true)
    {sub : ℕ} (hsub : sub < 2 * L + 5) :
    recBit (tbl.decodeTapeRec n tape L ℓ i σ) sub = σ (tbl.varIdx n i 8 tape ℓ sub) := by
  dsimp only [recBit, decodeTapeRec]
  by_cases h1 : sub < L
  · rw [ite_eq_left h1]; exact Nat.testBit_ofBits_lt _ sub h1
  · rw [ite_eq_right h1]
    by_cases h2 : sub < 2 * L + 1
    · rw [ite_eq_left h2]
      have h := Nat.testBit_ofBits_lt
        (fun b : Fin (L + 1) => σ (tbl.varIdx n i 8 tape ℓ (L + b))) (sub - L) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at h
    · rw [ite_eq_right h2]
      by_cases h3 : sub = 2 * L + 1
      · subst h3; simp only [↓reduceIte, optBoolBits_decodeOptBoolBits hrv]
      · rw [ite_eq_right h3]
        by_cases h4 : sub = 2 * L + 2
        · subst h4; simp only [↓reduceIte, optBoolBits_decodeOptBoolBits hrv]
        · rw [ite_eq_right h4]
          by_cases h5 : sub = 2 * L + 3
          · subst h5; simp only [↓reduceIte, optBoolBits_decodeOptBoolBits hwv]
          · rw [ite_eq_right h5]
            have h6 : sub = 2 * L + 4 := by omega
            subst h6; simp only [optBoolBits_decodeOptBoolBits hwv]

private theorem tapeRec_eq_of_recBit {L : ℕ} {r₁ r₂ : TapeRec L}
    (h : ∀ sub < 2 * L + 5, recBit r₁ sub = recBit r₂ sub) : r₁ = r₂ := by
  have hkey : r₁.pos.val * 2 ^ L + r₁.time.val = r₂.pos.val * 2 ^ L + r₂.time.val :=
    (ofBits_recBit_key r₁).symm.trans <|
      (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => h b (by omega))).trans (ofBits_recBit_key r₂)
  obtain ⟨hpos, htime⟩ := Nat.mul_add_inj_right r₁.time.isLt r₂.time.isLt hkey
  refine TapeRec.ext (Fin.ext hpos) (Fin.ext htime) ?_ ?_
  · rw [← decodeOptBoolBits_optBoolBits r₁.readSym, ← decodeOptBoolBits_optBoolBits r₂.readSym,
      ← recBit_read0, ← recBit_read0, ← recBit_read1, ← recBit_read1,
      h (2 * L + 1) (by omega), h (2 * L + 2) (by omega)]
  · rw [← decodeOptBoolBits_optBoolBits r₁.writtenSym,
      ← decodeOptBoolBits_optBoolBits r₂.writtenSym,
      ← recBit_write0, ← recBit_write0, ← recBit_write1, ← recBit_write1,
      h (2 * L + 3) (by omega), h (2 * L + 4) (by omega)]

/-- Soundness of one Bitonic-sort layer `(stage, h)` from `sortCl`. -/
private theorem sortCl_sound (tbl : LinTable) (n tape L stage h : ℕ) (σ : ℕ → Bool)
    (htape : tape < tbl.rTape) (hst : stage < L) (hh : h ≤ stage)
    (hvalid : ∀ i < 2 ^ L,
      let ℓ := stage * (stage + 1) / 2 + (stage - h)
      (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 2)) = true →
        σ (tbl.varIdx n i 8 tape ℓ (2 * L + 1)) = true) ∧
      (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 4)) = true →
        σ (tbl.varIdx n i 8 tape ℓ (2 * L + 3)) = true))
    (hcl : ∀ i < 2 ^ L, ∀ sub < 2 * L + 5, ∀ csel < 24,
      (tbl.sortCl n tape L stage h i sub csel).eval σ = true) :
    let ℓ := stage * (stage + 1) / 2 + (stage - h)
    (∀ i < 2 ^ L,
      (σ (tbl.varIdx n i 8 tape (ℓ + 1) (2 * L + 2)) = true →
        σ (tbl.varIdx n i 8 tape (ℓ + 1) (2 * L + 1)) = true) ∧
      (σ (tbl.varIdx n i 8 tape (ℓ + 1) (2 * L + 4)) = true →
        σ (tbl.varIdx n i 8 tape (ℓ + 1) (2 * L + 3)) = true)) ∧
    (fun i : Fin (2 ^ L) => tbl.decodeTapeRec n tape L (ℓ + 1) i.val σ) =
      xorBitonicLayer tapeRecKey L (bitonicDir L true stage) h (by omega)
        (fun i : Fin (2 ^ L) => tbl.decodeTapeRec n tape L ℓ i.val σ) := by
  set ℓ := stage * (stage + 1) / 2 + (stage - h)
  let key u := tapeRecKey (tbl.decodeTapeRec n tape L ℓ u σ)
  let swPair (u v : ℕ) : Bool :=
    if ((stage + 1 == L) || !u.testBit (stage + 1)) then decide (key v < key u)
    else decide (¬key v < key u)
  have hpair (i : ℕ) (hi : i < 2 ^ L) (hbit0 : i.testBit h = false) :
      let p := i ^^^ 2 ^ h
      ∀ sub < 2 * L + 5,
        σ (tbl.varIdx n i 8 tape (ℓ + 1) sub) =
          (if swPair i p then σ (tbl.varIdx n p 8 tape ℓ sub)
            else σ (tbl.varIdx n i 8 tape ℓ sub)) ∧
        σ (tbl.varIdx n p 8 tape (ℓ + 1) sub) =
          (if swPair i p then σ (tbl.varIdx n i 8 tape ℓ sub)
            else σ (tbl.varIdx n p 8 tape ℓ sub)) := by
    intro p
    have hp_lt : p < 2 ^ L := xor_two_pow_lt (by omega) hi
    have hcond_true : ∀ sub < 2 * L + 5,
        ((decide (tape < tbl.rTape) && decide (stage < L) && decide (h ≤ stage) &&
          decide (i < 2 ^ L) && !i.testBit h && decide (sub < 2 * L + 5)) = true) :=
      fun sub hsub => by simp [htape, hst, hh, hi, hbit0, hsub]
    have hlt0 : σ (tbl.varIdx n i 9 tape ℓ 0) = false := by
      have hc := hcl i hi 0 (by omega) 13 (by omega)
      dsimp only [sortCl] at hc
      rw [ite_eq_left (hcond_true 0 (by omega))] at hc
      simpa only [show ¬(13 < 13) by omega, show (13 < 16) by omega, beq_self_eq_true,
        ↓reduceIte, unitCl_eval_iff] using hc
    have hlt_val := ltComp_val_eq (2 * L + 1) (fun b => σ (tbl.varIdx n p 8 tape ℓ b))
      (fun b => σ (tbl.varIdx n i 8 tape ℓ b)) (fun b => σ (tbl.varIdx n i 9 tape ℓ b))
      hlt0 fun b hb => by
        obtain ⟨heqv, hltS, heqL, hlt1⟩ :=
          (sortCmpCl_eval_iff tbl n tape L ℓ i p b σ).1 fun c hc => by
          have h := hcl i hi b (by omega) c (by omega)
          dsimp only [sortCl] at h
          rwa [ite_eq_left (hcond_true b (by omega)), ite_eq_left hc, ite_eq_left hb] at h
        rw [hlt1, hltS, heqL, heqv, Bool.and_comm]
    have hkey (u : ℕ) (hu : u < 2 ^ L) :
        Nat.ofBits (fun b : Fin (2 * L + 1) => σ (tbl.varIdx n u 8 tape ℓ b)) = key u :=
      (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ =>
        (tbl.recBit_decodeTapeRec n tape L ℓ u σ (hvalid u hu).1 (hvalid u hu).2
          (by omega)).symm)).trans (ofBits_recBit_key _)
    rw [hkey p hp_lt, hkey i hi] at hlt_val
    have hsw_eq : σ (tbl.varIdx n i 9 tape ℓ (2 * L + 2)) = swPair i p := by
      have c14 := hcl i hi 0 (by omega) 14 (by omega)
      have c15 := hcl i hi 0 (by omega) 15 (by omega)
      dsimp only [sortCl] at c14 c15
      rw [ite_eq_left (hcond_true 0 (by omega))] at c14 c15
      simp only [show ¬(14 < 13) by omega, show 14 < 16 by omega, show ¬(15 < 13) by omega,
        show 15 < 16 by omega, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        binCl_eval_iff] at c14 c15
      rw [hlt_val] at c14 c15
      dsimp only [swPair, ℓ] at c14 c15 ⊢
      cases hasc : ((stage + 1 == L) || !i.testBit (stage + 1)) <;>
        cases hlt : decide (key p < key i) <;>
        cases hsv :
            σ (tbl.varIdx n i 9 tape (stage * (stage + 1) / 2 + (stage - h)) (2 * L + 2)) <;>
        simp only [hasc, hlt, hsv, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
          or_self, or_false, false_or, decide_not, Bool.not_true, Bool.not_false] at c14 c15 ⊢
    intro sub hsub
    rw [← hsw_eq]
    exact (sortSwapCl_eval_iff tbl n tape ℓ i p (tbl.varIdx n i 9 tape ℓ (2 * L + 2)) sub σ).1
      fun c hc => by
        have h := hcl i hi sub hsub (16 + c) (by omega)
        dsimp only [sortCl] at h
        rwa [ite_eq_left (hcond_true sub hsub), ite_eq_right (by omega),
          ite_eq_right (by omega), Nat.add_sub_cancel_left] at h
  have hwire (i : ℕ) (hi : i < 2 ^ L) (sub : ℕ) (hsub : sub < 2 * L + 5) :
      let p := i ^^^ 2 ^ h
      let sw := if i.testBit h = false then swPair i p else swPair p i
      σ (tbl.varIdx n i 8 tape (ℓ + 1) sub) =
        if sw then σ (tbl.varIdx n p 8 tape ℓ sub) else σ (tbl.varIdx n i 8 tape ℓ sub) := by
    intro p sw
    by_cases hb : i.testBit h = false
    · simpa only [sw, hb, ↓reduceIte] using (hpair i hi hb sub hsub).1
    · simp only [sw, ite_eq_right hb]
      exact xor_two_pow_invol h i ▸ (hpair p (xor_two_pow_lt (by omega) hi)
        (xor_two_pow_testBit_self (Bool.eq_true_of_not_eq_false hb)) sub hsub).2
  have hvalid_next : ∀ i < 2 ^ L,
      (σ (tbl.varIdx n i 8 tape (ℓ + 1) (2 * L + 2)) = true →
        σ (tbl.varIdx n i 8 tape (ℓ + 1) (2 * L + 1)) = true) ∧
      (σ (tbl.varIdx n i 8 tape (ℓ + 1) (2 * L + 4)) = true →
        σ (tbl.varIdx n i 8 tape (ℓ + 1) (2 * L + 3)) = true) := fun i hi => by
    have hp_lt : i ^^^ 2 ^ h < 2 ^ L := xor_two_pow_lt (by omega) hi
    rw [hwire i hi _ (by omega), hwire i hi _ (by omega),
      hwire i hi _ (by omega), hwire i hi _ (by omega)]
    split_ifs <;> first | exact hvalid _ hp_lt | exact hvalid i hi
  refine ⟨hvalid_next, funext fun i => tapeRec_eq_of_recBit fun sub hsub => ?_⟩
  rw [tbl.recBit_decodeTapeRec n tape L (ℓ + 1) i.val σ (hvalid_next i.val i.isLt).1
    (hvalid_next i.val i.isLt).2 hsub, hwire i.val i.isLt sub hsub]
  dsimp only [xorBitonicLayer]
  have hp_lt : i.val ^^^ 2 ^ h < 2 ^ L := xor_two_pow_lt (by omega) i.isLt
  have hp_fin : (⟨i.val ^^^ (1 <<< h), xor_pow_two_lt i.isLt (by omega)⟩ : Fin (2 ^ L)) =
      ⟨i.val ^^^ 2 ^ h, hp_lt⟩ := Fin.ext (by simp only [Nat.shiftLeft_eq, one_mul])
  have hrec_eq : ∀ u (hu : u < 2 ^ L),
      σ (tbl.varIdx n u 8 tape ℓ sub) = recBit (tbl.decodeTapeRec n tape L ℓ u σ) sub :=
    fun u hu => (tbl.recBit_decodeTapeRec n tape L ℓ u σ (hvalid u hu).1 (hvalid u hu).2 hsub).symm
  rw [hrec_eq _ hp_lt, hrec_eq _ i.isLt]
  cases hb : i.val.testBit h <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, hp_fin,
      bitonicDir_true_eq, swPair, key, decide_not, apply_ite (fun r => recBit r sub)]

/-- Soundness of sorted-adjacency clauses `adjCl` for tape `tape` of log-width `L`. -/
private theorem adjCl_sound (tbl : LinTable) (n tape L : ℕ) (σ : ℕ → Bool)
    (htape : tape < tbl.rTape)
    (hcl : ∀ u < 2 ^ L, ∀ sub < L + 1, ∀ csel < 16,
      (tbl.adjCl n tape L u sub csel).eval σ = true) :
    let Llast := L * (L + 1) / 2
    let arr := fun u : Fin (2 ^ L) => tbl.decodeTapeRec n tape L Llast u.val σ
    (arr ⟨0, Nat.two_pow_pos L⟩).readSym = none ∧
    ∀ (u : ℕ) (hu : u + 1 < 2 ^ L),
      (arr ⟨u + 1, hu⟩).readSym =
        if (arr ⟨u + 1, hu⟩).pos = (arr ⟨u, by omega⟩).pos then
          (arr ⟨u, by omega⟩).writtenSym
        else none := by
  set Llast := L * (L + 1) / 2
  have hcond : ∀ u < 2 ^ L, ∀ sub < L + 1,
      ((decide (tape < tbl.rTape) && decide (u < 2 ^ L) && decide (sub < L + 1)) = true) :=
    fun u hu sub hsub => by simp [htape, hu, hsub]
  constructor
  · have c0 := hcl 0 (Nat.two_pow_pos L) 0 (Nat.succ_pos L) 0 (by omega)
    dsimp only [adjCl] at c0
    rw [ite_eq_left (hcond 0 (Nat.two_pow_pos L) 0 (Nat.succ_pos L))] at c0
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, unitCl_eval_iff] at c0
    dsimp only [decodeTapeRec]
    rw [c0]
    rfl
  · intro u hu
    have hcl_u (sub : ℕ) (hsub : sub < L + 1) (c : ℕ) (hc2 : 2 ≤ c) (hc16 : c < 16) :
        (tbl.adjStepCl n tape L u sub c).eval σ = true := by
      have hc := hcl u (by omega) sub hsub c hc16
      dsimp only [adjCl] at hc
      rw [ite_eq_left (hcond u (by omega) sub hsub)] at hc
      simpa only [beq_eq_false_iff_ne.2 (by omega : c ≠ 0),
        beq_eq_false_iff_ne.2 (by omega : c ≠ 1), Bool.false_eq_true, hu, ↓reduceIte] using hc
    have hpe0 : σ (tbl.varIdx n u 12 tape 1 0) = true := by
      simpa only [adjStepCl, beq_self_eq_true, ↓reduceIte, unitCl_eval_iff] using
        hcl_u 0 (Nat.succ_pos L) 2 (by omega) (by omega)
    have hpe_step : ∀ b < L + 1,
        σ (tbl.varIdx n u 12 tape 1 (b + 1)) =
          (σ (tbl.varIdx n u 12 tape 1 b) &&
            (σ (tbl.varIdx n u 8 tape Llast (L + b)) ==
              σ (tbl.varIdx n (u + 1) 8 tape Llast (L + b)))) := fun b hb => by
      have hbe := (tbl.xnorCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := hcl_u b hb (3 + o) (by omega) (by omega)
        simp only [adjStepCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        extract_branch hc
      have hpe := (tbl.andCl_eval_iff n σ _ _ _).1 fun o ho => by
        have hc := hcl_u b hb (7 + o) (by omega) (by omega)
        simp only [adjStepCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        extract_branch hc
      rw [hpe, hbe]
    have hsame_eq := prefixAndEq_val_eq (L + 1)
      (fun b => σ (tbl.varIdx n u 8 tape Llast (L + b)))
      (fun b => σ (tbl.varIdx n (u + 1) 8 tape Llast (L + b)))
      (fun b => σ (tbl.varIdx n u 12 tape 1 b)) hpe0 hpe_step
    by_cases hpos : (tbl.decodeTapeRec n tape L Llast (u + 1) σ).pos =
        (tbl.decodeTapeRec n tape L Llast u σ).pos
    · rw [ite_eq_left hpos]
      have hpos' := congrArg Fin.val hpos
      dsimp only [decodeTapeRec] at hpos'
      have hsame_t : σ (tbl.varIdx n u 12 tape 1 (L + 1)) = true := by
        rw [hsame_eq, decide_eq_true hpos'.symm]
      have hge (base : ℕ) (hb : base = 10 ∨ base = 12) :
          σ (tbl.varIdx n (u + 1) 8 tape Llast (2 * L + if base = 10 then 1 else 2)) =
            σ (tbl.varIdx n u 8 tape Llast (2 * L + if base = 10 then 3 else 4)) :=
        (tbl.guardEqCl_eval_iff n σ (tbl.varIdx n u 12 tape 1 (L + 1), false) _ _).1
          (fun o ho => by
            have hc := hcl_u 0 (Nat.succ_pos L) (base + o) (by omega) (by omega)
            rcases hb with rfl | rfl <;>
              (simp only [adjStepCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                ↓reduceIte] at hc
               simp only [↓reduceIte, show (12 : ℕ) ≠ 10 by decide]
               extract_branch hc)) hsame_t
      have h0 := hge 10 (.inl rfl)
      have h1 := hge 12 (.inr rfl)
      simp only [↓reduceIte, show (12 : ℕ) ≠ 10 by decide] at h0 h1
      dsimp only [decodeTapeRec]
      rw [h0, h1]
    · rw [ite_eq_right hpos]
      have hsame_f : σ (tbl.varIdx n u 12 tape 1 (L + 1)) = false := by
        rw [hsame_eq, decide_eq_false fun h => hpos (Fin.ext h.symm)]
      have c14 := hcl_u 0 (Nat.succ_pos L) 14 (by omega) (by omega)
      simp only [adjStepCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c14
      split_ifs at c14 <;> try omega
      simp only [binCl_eval_iff, hsame_f, Bool.false_eq_true, false_or] at c14
      dsimp only [decodeTapeRec]
      rw [c14]
      rfl

/-! ### Part 5: Completeness of `sortCl`, `adjCl`, and full witness assignment -/

/-- Canonical recursive bit-comparator `lt` for two key-bit functions `A, B`. -/
private def ltBits (A B : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | b + 1 => (B b && !A b) || ((A b == B b) && ltBits A B b)

/-- Canonical prefix-AND `∀ j < b, !v.testBit j`. -/
private def prefZero (v : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => prefZero v b && !v.testBit b

/-- Canonical prefix-AND `∀ j < b, v.testBit j == w.testBit j`. -/
private def prefEq (v w : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => prefEq v w b && (v.testBit b == w.testBit b)

private theorem ltBits_eq_decide {k : ℕ} (A B : ℕ → Bool) :
    ltBits A B k =
      decide (Nat.ofBits (fun b : Fin k => A b) < Nat.ofBits (fun b : Fin k => B b)) :=
  ltComp_val_eq k A B (ltBits A B) rfl fun _ _ => by simp only [ltBits, Bool.and_comm]

private theorem prefZero_eq {k v : ℕ} (hv : v < 2 ^ k) : prefZero v k = decide (v = 0) := by
  have h := prefixAndNot_val_eq k v.testBit (prefZero v) rfl fun _ _ => rfl
  rwa [Nat.ofBits_testBit, Nat.mod_eq_of_lt hv] at h

private theorem prefEq_eq {k v w : ℕ} (hv : v < 2 ^ k) (hw : w < 2 ^ k) :
    prefEq v w k = decide (v = w) := by
  have h := prefixAndEq_val_eq k v.testBit w.testBit (prefEq v w) rfl fun _ _ => rfl
  rwa [Nat.ofBits_testBit, Nat.mod_eq_of_lt hv, Nat.ofBits_testBit, Nat.mod_eq_of_lt hw] at h

/-- Completeness of `sortCl` for a single Bitonic layer `(stage, h)` on tape `tape`. -/
private theorem sortCl_complete (tbl : LinTable) (n tape L : ℕ) (σ : ℕ → Bool)
    (layers : Fin (numBitonicLayers L + 1) → Fin (2 ^ L) → TapeRec L)
    (hstep : ∀ ℓ : Fin (numBitonicLayers L),
      let p := (bitonicLayerParams L)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams L).symm)
      layers ℓ.succ =
        xorBitonicLayer tapeRecKey L (bitonicDir L true p.1) (p.1 - p.2)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
          (layers ℓ.castSucc))
    (hrec : ∀ (ℓ : Fin (numBitonicLayers L + 1)) (i : Fin (2 ^ L)) (sub : ℕ),
      sub < 2 * L + 5 → σ (tbl.varIdx n i.val 8 tape ℓ.val sub) = recBit (layers ℓ i) sub)
    (haux : ∀ (stage h : ℕ) (hst : stage < L) (hh : h ≤ stage) (i : Fin (2 ^ L)),
      i.val.testBit h = false →
      let ℓ := stage * (stage + 1) / 2 + (stage - h)
      let hℓ : ℓ < numBitonicLayers L := tri_add_lt_numBitonicLayers hst hh
      let p : Fin (2 ^ L) := ⟨i.val ^^^ 2 ^ h, xor_two_pow_lt (by omega) i.isLt⟩
      let A := recBit (layers ⟨ℓ, Nat.lt_succ_of_le hℓ.le⟩ p)
      let B := recBit (layers ⟨ℓ, Nat.lt_succ_of_le hℓ.le⟩ i)
      let asc : Bool := (stage + 1 == L) || !i.val.testBit (stage + 1)
      (∀ sub ≤ 2 * L + 1, σ (tbl.varIdx n i.val 9 tape ℓ sub) = ltBits A B sub) ∧
      σ (tbl.varIdx n i.val 9 tape ℓ (2 * L + 2)) =
        (if asc then ltBits A B (2 * L + 1) else !ltBits A B (2 * L + 1)) ∧
      (∀ sub < 2 * L + 1,
        σ (tbl.varIdx n i.val 10 tape ℓ sub) = (A sub == B sub) ∧
        σ (tbl.varIdx n i.val 11 tape ℓ sub) = (B sub && !A sub) ∧
        σ (tbl.varIdx n i.val 11 tape ℓ (2 * L + 1 + sub)) =
          ((A sub == B sub) && ltBits A B sub))) :
    ∀ stage h i sub csel, (tbl.sortCl n tape L stage h i sub csel).eval σ = true := by
  intro stage h i sub csel
  dsimp only [sortCl]
  refine eval_ite_taut fun hcond => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
  obtain ⟨⟨⟨⟨⟨_, hst⟩, hh⟩, hi⟩, hbit0⟩, hsub⟩ := hcond
  set ℓ := stage * (stage + 1) / 2 + (stage - h)
  have hℓ : ℓ < numBitonicLayers L := tri_add_lt_numBitonicLayers hst hh
  set pVal := i ^^^ 2 ^ h
  have hp_lt : pVal < 2 ^ L := xor_two_pow_lt (by omega) hi
  let iFin : Fin (2 ^ L) := ⟨i, hi⟩
  let pFin : Fin (2 ^ L) := ⟨pVal, hp_lt⟩
  let ℓFin : Fin (numBitonicLayers L + 1) := ⟨ℓ, Nat.lt_succ_of_le hℓ.le⟩
  let ℓNext : Fin (numBitonicLayers L + 1) := ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩
  obtain ⟨hlt_eq, hsw_eq, haux_b⟩ := haux stage h hst hh iFin hbit0
  refine ite_eval_of (fun hc13 => eval_ite_taut fun hsub' => ?_) (fun hc13 =>
    ite_eval_of (fun hc16 => eval_ite_taut fun _ => ?_) (fun hc16 => ?_))
  · exact (sortCmpCl_eval_iff tbl n tape L ℓ i pVal sub σ).2
      ⟨by rw [hrec ℓFin pFin sub hsub, hrec ℓFin iFin sub hsub, (haux_b sub hsub').1],
       by rw [hrec ℓFin pFin sub hsub, hrec ℓFin iFin sub hsub, (haux_b sub hsub').2.1],
       by rw [(haux_b sub hsub').1, hlt_eq sub (by omega), (haux_b sub hsub').2.2],
       by rw [(haux_b sub hsub').2.1, (haux_b sub hsub').2.2, hlt_eq (sub + 1) (by omega)]; rfl⟩
      csel hc13
  · split_ifs
    · rw [unitCl_eval_iff]
      exact hlt_eq 0 (by omega)
    all_goals
      rw [binCl_eval_iff, hsw_eq, hlt_eq (2 * L + 1) le_rfl]
      cases ((stage + 1 == L) || !i.testBit (stage + 1)) <;>
        cases ltBits (recBit (layers ℓFin pFin)) (recBit (layers ℓFin iFin)) (2 * L + 1) <;> simp
  · by_cases hc24 : csel < 24
    · have hlayer : layers ℓNext =
          xorBitonicLayer tapeRecKey L (bitonicDir L true stage) h (by omega) (layers ℓFin) := by
        have hget := bitonicLayerParams_getElem_tri (m := L) hst hh
        exact (hstep ⟨ℓ, hℓ⟩).trans (xorBitonicLayer_congr tapeRecKey
          (by rw [hget]) (by simpa only [ℓ, hget] using Nat.sub_sub_self hh) _ (by omega) _)
      have hlt_dec : ltBits (recBit (layers ℓFin pFin)) (recBit (layers ℓFin iFin)) (2 * L + 1) =
          decide (tapeRecKey (layers ℓFin pFin) < tapeRecKey (layers ℓFin iFin)) := by
        rw [ltBits_eq_decide, ofBits_recBit_key, ofBits_recBit_key]
      have hsh : (1 <<< h : ℕ) = 2 ^ h := by rw [Nat.shiftLeft_eq, one_mul]
      have hp1 : pVal.testBit h = true := by
        dsimp only [pVal]
        rw [Nat.testBit_xor, hbit0, Nat.testBit_two_pow_self]
        rfl
      have hpart_i : (⟨iFin.val ^^^ (1 <<< h), xor_pow_two_lt iFin.isLt (by omega)⟩ : Fin (2 ^ L)) =
          pFin := Fin.ext (congrArg (i ^^^ ·) hsh)
      have hpart_p : (⟨pFin.val ^^^ (1 <<< h), xor_pow_two_lt pFin.isLt (by omega)⟩ : Fin (2 ^ L)) =
          iFin := Fin.ext ((congrArg (pVal ^^^ ·) hsh).trans (xor_two_pow_invol h i))
      have hi_eq := congr_fun hlayer iFin
      have hp_eq := congr_fun hlayer pFin
      dsimp only [xorBitonicLayer] at hi_eq hp_eq
      simp only [hpart_i, show iFin.val.testBit h = false from hbit0, Bool.false_eq_true,
        ↓reduceIte, bitonicDir_true_eq] at hi_eq
      simp only [hpart_p, show pFin.val.testBit h = true from hp1, ↓reduceIte,
        bitonicDir_true_eq] at hp_eq
      have hsw_val : σ (tbl.varIdx n i 9 tape ℓ (2 * L + 2)) =
          if ((stage + 1 == L) || !i.testBit (stage + 1)) = true then
            decide (tapeRecKey (layers ℓFin pFin) < tapeRecKey (layers ℓFin iFin))
          else !decide (tapeRecKey (layers ℓFin pFin) < tapeRecKey (layers ℓFin iFin)) := by
        rw [hsw_eq, hlt_dec]
      refine (sortSwapCl_eval_iff tbl n tape ℓ i pVal
          (tbl.varIdx n i 9 tape ℓ (2 * L + 2)) sub σ).2 ⟨?_, ?_⟩ (csel - 16) (by omega)
      · rw [hrec ℓNext iFin sub hsub, hrec ℓFin pFin sub hsub, hrec ℓFin iFin sub hsub,
          hsw_val, hi_eq]
        split_ifs <;> rfl
      · rw [hrec ℓNext pFin sub hsub, hrec ℓFin iFin sub hsub, hrec ℓFin pFin sub hsub,
          hsw_val, hp_eq]
        split_ifs <;> rfl
    · dsimp only [sortSwapCl]
      split_ifs <;> first | omega | exact tbl.tautCl_eval n σ

/-- Completeness of `adjCl` for tape `tape` of log-width `L`. -/
private theorem adjCl_complete (tbl : LinTable) (n tape L : ℕ) (σ : ℕ → Bool)
    (arr : Fin (2 ^ L) → TapeRec L)
    (hfirst : (arr ⟨0, Nat.two_pow_pos L⟩).readSym = none)
    (hadj : ∀ (u : ℕ) (hu : u + 1 < 2 ^ L),
      (arr ⟨u + 1, hu⟩).readSym =
        if (arr ⟨u + 1, hu⟩).pos = (arr ⟨u, by omega⟩).pos then
          (arr ⟨u, by omega⟩).writtenSym
        else none)
    (hrec : ∀ (u : Fin (2 ^ L)) (sub : ℕ), sub < 2 * L + 5 →
      σ (tbl.varIdx n u.val 8 tape (L * (L + 1) / 2) sub) = recBit (arr u) sub)
    (haux : ∀ (u : ℕ) (hu : u + 1 < 2 ^ L),
      (∀ b < L + 1, σ (tbl.varIdx n u 12 tape 0 b) =
        ((arr ⟨u, by omega⟩).pos.val.testBit b == (arr ⟨u + 1, hu⟩).pos.val.testBit b)) ∧
      (∀ b ≤ L + 1, σ (tbl.varIdx n u 12 tape 1 b) =
        prefEq (arr ⟨u, by omega⟩).pos.val (arr ⟨u + 1, hu⟩).pos.val b)) :
    ∀ u sub csel, (tbl.adjCl n tape L u sub csel).eval σ = true := by
  intro u sub csel
  dsimp only [adjCl, adjStepCl]
  refine eval_ite_taut fun hcond => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨_, hu⟩, hsub⟩ := hcond
  refine ite_eval_of (fun _ => eval_ite_taut fun _ => ?_) fun _ =>
    ite_eval_of (fun _ => eval_ite_taut fun _ => ?_) fun _ => eval_ite_taut fun hu1 =>
    ite_eval_of (fun _ => eval_ite_taut fun _ => ?_) fun _ =>
    ite_eval_of (fun hc37 => ?_) fun _ => ite_eval_of (fun hc710 => ?_) fun _ =>
    eval_ite_taut fun _ => ?_
  · rw [unitCl_eval_iff, hrec ⟨0, Nat.two_pow_pos L⟩ _ (by omega), recBit_read0, hfirst]
    rfl
  · rw [unitCl_eval_iff, hrec ⟨0, Nat.two_pow_pos L⟩ _ (by omega), recBit_read1, hfirst]
    rfl
  · rw [unitCl_eval_iff]
    exact (haux u hu1).2 0 (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc37
    exact (tbl.xnorCl_eval_iff n σ _ _ _).2 (by
      rw [hrec ⟨u, hu⟩ (L + sub) (by omega), recBit_pos _ hsub,
        hrec ⟨u + 1, hu1⟩ (L + sub) (by omega), recBit_pos _ hsub, (haux u hu1).1 sub hsub])
      (csel - 3) (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc710
    exact (tbl.andCl_eval_iff n σ _ _ _).2 (by
      rw [(haux u hu1).2 sub (by omega), (haux u hu1).1 sub hsub,
        (haux u hu1).2 (sub + 1) (by omega)]
      rfl) (csel - 7) (by omega)
  · have hsame : σ (tbl.varIdx n u 12 tape 1 (L + 1)) =
        decide ((arr ⟨u, hu⟩).pos.val = (arr ⟨u + 1, hu1⟩).pos.val) := by
      rw [(haux u hu1).2 (L + 1) le_rfl,
        prefEq_eq (arr ⟨u, hu⟩).pos.isLt (arr ⟨u + 1, hu1⟩).pos.isLt]
    have hpos_of_same : σ (tbl.varIdx n u 12 tape 1 (L + 1)) = !false →
        (arr ⟨u + 1, hu1⟩).readSym = (arr ⟨u, hu⟩).writtenSym := fun hg => by
      rw [hsame] at hg
      have hpeq_val : (arr ⟨u, hu⟩).pos.val = (arr ⟨u + 1, hu1⟩).pos.val :=
        of_decide_eq_true (by simpa using hg)
      have hpeq : (arr ⟨u + 1, hu1⟩).pos = (arr ⟨u, hu⟩).pos := Fin.ext hpeq_val.symm
      rw [hadj u hu1, ite_eq_left hpeq]
    have hnone_or_same : ∀ f : Option Bool → Bool, f none = false →
        σ (tbl.varIdx n u 12 tape 1 (L + 1)) = true ∨ f (arr ⟨u + 1, hu1⟩).readSym = false :=
      fun f hf => by
        rw [hsame]
        by_cases hpeq : (arr ⟨u + 1, hu1⟩).pos = (arr ⟨u, hu⟩).pos
        · exact Or.inl (decide_eq_true (congrArg Fin.val hpeq).symm)
        · rw [hadj u hu1, ite_eq_right hpeq, hf]
          exact Or.inr rfl
    refine ite_eval_of (fun hc1012 => ?_) fun _ => ite_eval_of (fun hc1214 => ?_) fun _ =>
      ite_eval_of (fun _ => ?_) fun _ => eval_ite_taut fun _ => ?_
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1012
      exact (tbl.guardEqCl_eval_iff n σ _ _ _).2 (fun hg => by
        rw [hrec ⟨u + 1, hu1⟩ (2 * L + 1) (by omega), recBit_read0,
          hrec ⟨u, hu⟩ (2 * L + 3) (by omega), recBit_write0, hpos_of_same hg])
        (csel - 10) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1214
      exact (tbl.guardEqCl_eval_iff n σ _ _ _).2 (fun hg => by
        rw [hrec ⟨u + 1, hu1⟩ (2 * L + 2) (by omega), recBit_read1,
          hrec ⟨u, hu⟩ (2 * L + 4) (by omega), recBit_write1, hpos_of_same hg])
        (csel - 12) (by omega)
    · rw [binCl_eval_iff, hrec ⟨u + 1, hu1⟩ (2 * L + 1) (by omega), recBit_read0]
      exact hnone_or_same (fun o => (optBoolBits o).1) rfl
    · rw [binCl_eval_iff, hrec ⟨u + 1, hu1⟩ (2 * L + 2) (by omega), recBit_read1]
      exact hnone_or_same (fun o => (optBoolBits o).2) rfl

/-! ### Part 6: Completeness (`BitonicTraceWitness` + `InputSortValid` → `Satisfiable`) -/

/-- Auxiliary evaluator for Bitonic comparator (`blk ∈ {9, 10, 11}`) and adjacency (`12`). -/
private def sortAuxVal {L : ℕ}
    (layers : Fin (numBitonicLayers L + 1) → Fin (2 ^ L) → TapeRec L)
    (blk wire lay sub : ℕ) : Bool :=
  match blk with
  | 8 =>
    if hℓ : lay < numBitonicLayers L + 1 then
      if hi : wire < 2 ^ L then recBit (layers ⟨lay, hℓ⟩ ⟨wire, hi⟩) sub else false
    else false
  | 9 | 10 | 11 =>
    if hℓ : lay < numBitonicLayers L then
      if hi : wire < 2 ^ L then
        let lh := (bitonicLayerParams L)[lay]'(hℓ.trans_eq (length_bitonicLayerParams L).symm)
        let stage := lh.1
        let h := lh.1 - lh.2
        if hh : h < L then
          let p : Fin (2 ^ L) := ⟨wire ^^^ 2 ^ h, xor_two_pow_lt hh hi⟩
          let A := recBit (layers ⟨lay, Nat.lt_succ_of_le hℓ.le⟩ p)
          let B := recBit (layers ⟨lay, Nat.lt_succ_of_le hℓ.le⟩ ⟨wire, hi⟩)
          let asc : Bool := (stage + 1 == L) || !wire.testBit (stage + 1)
          match blk with
          | 9 =>
            if sub ≤ 2 * L + 1 then ltBits A B sub
            else if asc then ltBits A B (2 * L + 1) else !ltBits A B (2 * L + 1)
          | 10 => A sub == B sub
          | _ =>
            if sub < 2 * L + 1 then B sub && !A sub
            else (A (sub - (2 * L + 1)) == B (sub - (2 * L + 1))) && ltBits A B (sub - (2 * L + 1))
        else false
      else false
    else false
  | _ =>
    if hu : wire + 1 < 2 ^ L then
      let prev := layers (Fin.last _) ⟨wire, by omega⟩
      let curr := layers (Fin.last _) ⟨wire + 1, hu⟩
      if lay = 0 then prev.pos.val.testBit sub == curr.pos.val.testBit sub
      else prefEq prev.pos.val curr.pos.val sub
    else false

private theorem rLay_lt_of_lt_eight (tbl : LinTable) (n l : ℕ) (hl : l < 8) : l < tbl.rLay n := by
  have hm := tbl.two_le_m n
  have hmul : 5 * 5 ≤ (tbl.m n + 3) * (tbl.m n + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  dsimp only [rLay]
  omega

private def blk5Val (n v vN d l s : ℕ) : Bool :=
  match l with
  | 0 => prefZero v s
  | 1 => prefEq v (n + 1) s
  | 2 => incCarry v s
  | 3 => v.testBit s ^^ incCarry v s
  | 4 => incCarry vN s
  | 5 => vN.testBit s ^^ incCarry vN s
  | _ =>
    match s with
    | 0 => ((d == 1) || ((d == 0) && decide (v = 0))) || ((d == 2) && decide (v = n + 1))
    | 1 => (d == 2) && !decide (v = n + 1)
    | 2 => (d == 0) && !decide (v = 0)
    | 3 => (d == 0) && decide (v = 0)
    | 4 => (d == 2) && decide (v = n + 1)
    | _ => (d == 1) || ((d == 0) && decide (v = 0))

private def blk7Val (v vN l s : ℕ) : Bool :=
  match l with
  | 0 => incCarry v s
  | 1 => v.testBit s ^^ incCarry v s
  | 2 => incCarry vN s
  | _ => vN.testBit s ^^ incCarry vN s

private theorem eval_binCl_tr_lookup {α : Type*} {N : ℕ} (e : α ≃ Fin N)
    {σ : ℕ → Bool} {v₁ v₂ : ℕ} {tr : α} {a : ℕ} (ha : a < N) {look : Bool}
    (f : α → Bool) (hv₁ : σ v₁ = decide (a = (e tr).val)) (hv₂ : σ v₂ = f tr)
    (hlook : look = f (e.symm ⟨a, ha⟩)) :
    (binCl (v₁, false) (v₂, look)).eval σ = true := by
  rw [binCl_eval_iff, hv₁, hv₂, hlook]
  exact decide_eq_false_or_of_equiv e tr ha f rfl

/-- Shared completeness of the 20-clause per-bit half-adder and 3-way guarded head-step gadget
`headStepCl` (used by both `blk1Cl_complete` and `blk2Cl_complete`). -/
private theorem headStep_clauses_complete (tbl : LinTable) (n k b c : ℕ) (σ : ℕ → Bool)
    (v0 v1 p0 p1 incC0 incC1 incS decC0 decC1 decS stF incF decF : ℕ) (hb : b < k)
    (hp0 : σ p0 = v0.testBit b) (hp1 : σ p1 = v1.testBit b)
    (hic0 : σ incC0 = incCarry v0 b) (hic1 : σ incC1 = incCarry v0 (b + 1))
    (his : σ incS = (v0.testBit b ^^ incCarry v0 b))
    (hdc0 : σ decC0 = incCarry v1 b) (hdc1 : σ decC1 = incCarry v1 (b + 1))
    (hds : σ decS = (v1.testBit b ^^ incCarry v1 b))
    (hst : σ stF = true → v1 = v0)
    (hinc : σ incF = true → v1 = v0 + 1 ∧ v0 + 1 < 2 ^ k)
    (hdec : σ decF = true → v1 + 1 = v0 ∧ v1 + 1 < 2 ^ k) :
    (tbl.headStepCl n p0 p1 incC0 incC1 incS decC0 decC1 decS stF incF decF c).eval σ = true := by
  dsimp only [headStepCl]
  refine ite_eval_of (fun hc => (tbl.xorCl_eval_iff n σ _ _ _).2 (by rw [hp0, hic0, his]) c hc)
    fun hc1 => ite_eval_of (fun hc => (tbl.andCl_eval_iff n σ _ _ _).2 (by
      rw [hp0, hic0, hic1]
      rfl) (c - 4) (by omega))
    fun hc2 => ite_eval_of (fun hc => (tbl.xorCl_eval_iff n σ _ _ _).2
      (by rw [hp1, hdc0, hds]) (c - 7) (by omega))
    fun hc3 => ite_eval_of (fun hc => (tbl.andCl_eval_iff n σ _ _ _).2 (by
      rw [hp1, hdc0, hdc1]
      rfl) (c - 11) (by omega))
    fun hc4 => ite_eval_of (fun hc => (tbl.guardEqCl_eval_iff n σ _ _ _).2
      (fun hg => by rw [hp0, hp1, hst hg]) (c - 14) (by omega))
    fun hc5 => ite_eval_of (fun hc => (tbl.guardEqCl_eval_iff n σ _ _ _).2 (fun hg => by
      obtain ⟨heq, hlt⟩ := hinc hg
      rw [his, hp1, heq]
      exact (incCarry_lt hlt).2 b hb) (c - 16) (by omega))
    fun hc6 => eval_ite_taut fun hc => (tbl.guardEqCl_eval_iff n σ _ _ _).2 (fun hg => by
      obtain ⟨heq, hlt⟩ := hdec hg
      rw [hds, hp0, ← heq]
      exact (incCarry_lt hlt).2 b hb) (c - 18) (by omega)

section Completeness

variable {k : ℕ} {State : Type*} [DecidableEq State]
  (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
  (e : ValidTrans ntm ≃ Fin N) (x : List Bool)
  (w : BitonicTraceWitness ntm x ((ofNTM ntm c₁ c₂ N e).m x.length))
  (inLayer : Fin (numBitonicLayers ((ofNTM ntm c₁ c₂ N e).m x.length + 1) + 1) →
    Fin (2 ^ ((ofNTM ntm c₁ c₂ N e).m x.length + 1)) →
    TapeRec ((ofNTM ntm c₁ c₂ N e).m x.length + 1))

private noncomputable def witnessAssignCoord (wire blk tape lay sub : ℕ) : Bool :=
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  match blk with
  | 0 => if ht : wire < 2 ^ m then decide (sub = (e (w.trans ⟨wire, ht⟩)).val) else false
  | 1 => if ht : wire < 2 ^ m then decide ((e (w.trans ⟨wire, ht⟩)).val ≤ sub) else false
  | 2 => if ht : wire < 2 ^ m then decide (sub = (w.outV ⟨wire, ht⟩).val) else false
  | 3 => if ht : wire < 2 ^ m then (w.inPos ⟨wire, ht⟩).val.testBit sub else false
  | 4 =>
    if ht : wire < 2 ^ m then
      if sub < 3 then decide (signCode (w.trans ⟨wire, ht⟩).action.inputTape = sub)
      else if sub = 3 then (optBoolBits (w.trans ⟨wire, ht⟩).inSym).1
      else (optBoolBits (w.trans ⟨wire, ht⟩).inSym).2
    else false
  | 5 =>
    if ht : wire < 2 ^ m then
      let v := (w.inPos ⟨wire, ht⟩).val
      let vN := if ht1 : wire + 1 < 2 ^ m then (w.inPos ⟨wire + 1, ht1⟩).val else 0
      let d := signCode (w.trans ⟨wire, ht⟩).action.inputTape
      blk5Val n v vN d lay sub
    else false
  | 6 =>
    if hj : tape < k then
      if ht : wire < 2 ^ m then
        if lay = 0 then (w.workPos ⟨tape, hj⟩ ⟨wire, ht⟩).val.testBit sub
        else decide (signCode ((w.trans ⟨wire, ht⟩).action.workTapes ⟨tape, hj⟩).2 = sub)
      else false
    else false
  | 7 =>
    if hj : tape < k then
      if ht : wire < 2 ^ m then
        let v := (w.workPos ⟨tape, hj⟩ ⟨wire, ht⟩).val
        let vN :=
          if ht1 : wire + 1 < 2 ^ m then (w.workPos ⟨tape, hj⟩ ⟨wire + 1, ht1⟩).val else 0
        blk7Val v vN lay sub
      else false
    else false
  | _ =>
    if hj : tape < k then sortAuxVal (w.sortLayer ⟨tape, hj⟩) blk wire lay sub
    else sortAuxVal inLayer blk wire lay sub

private noncomputable def witnessAssign (v : ℕ) : Bool :=
  let tbl := ofNTM ntm c₁ c₂ N e
  let (wire, blk, tape, lay, sub) := tbl.decodeRaw x.length (v - tbl.padVar x.length)
  witnessAssignCoord ntm c₁ c₂ N e x w inLayer wire blk tape lay sub

private theorem witnessAssign_varIdx (wire blk tape lay sub : ℕ)
    (hb : blk < rBlk) (ht : tape < (ofNTM ntm c₁ c₂ N e).rTape)
    (hl : lay < (ofNTM ntm c₁ c₂ N e).rLay x.length)
    (hs : sub < (ofNTM ntm c₁ c₂ N e).rSub x.length) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length wire blk tape lay sub) =
      witnessAssignCoord ntm c₁ c₂ N e x w inLayer wire blk tape lay sub := by
  dsimp only [witnessAssign, varIdx, padVar]
  rw [Nat.add_sub_cancel_left, (ofNTM ntm c₁ c₂ N e).decodeRaw_rawVar x.length hb ht hl hs]

private theorem wa_blk0 {t a : ℕ}
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) (ha : a < N) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 0 0 0 a) =
      decide (a = (e (w.trans ⟨t, ht⟩)).val) := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 0 0 0 a
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape]; omega)
    (rLay_lt_of_lt_eight _ _ 0 (by omega))
    (by dsimp only [rSub, ofNTM]; omega)]
  simp only [witnessAssignCoord, ht, ↓reduceDIte]

private theorem wa_blk1 {t a : ℕ}
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) (ha : a < N) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 1 0 0 a) =
      decide ((e (w.trans ⟨t, ht⟩)).val ≤ a) := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 1 0 0 a
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape]; omega)
    (rLay_lt_of_lt_eight _ _ 0 (by omega))
    (by dsimp only [rSub, ofNTM]; omega)]
  simp only [witnessAssignCoord, ht, ↓reduceDIte]

private theorem wa_blk2 {t v : ℕ}
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) (hv : v < 3) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 2 0 0 v) =
      decide (v = (w.outV ⟨t, ht⟩).val) := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 2 0 0 v
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape]; omega)
    (rLay_lt_of_lt_eight _ _ 0 (by omega)) (by dsimp only [rSub]; omega)]
  simp only [witnessAssignCoord, ht, ↓reduceDIte]

private theorem wa_blk3 {t b : ℕ}
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)
    (hb : b < (ofNTM ntm c₁ c₂ N e).m x.length + 1) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 3 0 0 b) =
      (w.inPos ⟨t, ht⟩).val.testBit b := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 3 0 0 b
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape]; omega)
    (rLay_lt_of_lt_eight _ _ 0 (by omega)) (by dsimp only [rSub]; omega)]
  simp only [witnessAssignCoord, ht, ↓reduceDIte]

private theorem wa_blk4 {t s : ℕ}
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) (hs : s < 5) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 4 0 0 s) =
      (if s < 3 then decide (signCode (w.trans ⟨t, ht⟩).action.inputTape = s)
       else if s = 3 then (optBoolBits (w.trans ⟨t, ht⟩).inSym).1
       else (optBoolBits (w.trans ⟨t, ht⟩).inSym).2) := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 4 0 0 s
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape]; omega)
    (rLay_lt_of_lt_eight _ _ 0 (by omega)) (by dsimp only [rSub]; omega)]
  simp only [witnessAssignCoord, ht, ↓reduceDIte]

private theorem wa_blk5 {t l s : ℕ}
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)
    (hl : l < 7) (hs : s < (ofNTM ntm c₁ c₂ N e).m x.length + 7) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 5 0 l s) =
      blk5Val x.length (w.inPos ⟨t, ht⟩).val
        (if ht1 : t + 1 < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length then
          (w.inPos ⟨t + 1, ht1⟩).val else 0)
        (signCode (w.trans ⟨t, ht⟩).action.inputTape) l s := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 5 0 l s
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape]; omega)
    (rLay_lt_of_lt_eight _ _ l (by omega)) (by dsimp only [rSub]; omega)]
  simp only [witnessAssignCoord, ht, ↓reduceDIte]

private theorem wa_blk6 {t j l s : ℕ} (hj : j < k)
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)
    (hl : l < 2) (hs : s < (ofNTM ntm c₁ c₂ N e).m x.length + 2) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 6 j l s) =
      (if l = 0 then (w.workPos ⟨j, hj⟩ ⟨t, ht⟩).val.testBit s
       else decide (signCode ((w.trans ⟨t, ht⟩).action.workTapes ⟨j, hj⟩).2 = s)) := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 6 j l s
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape, ofNTM]; omega)
    (rLay_lt_of_lt_eight _ _ l (by omega)) (by dsimp only [rSub]; omega)]
  simp only [witnessAssignCoord, hj, ht, ↓reduceDIte]

private theorem wa_blk7 {t j l s : ℕ} (hj : j < k)
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)
    (hl : l < 4) (hs : s < (ofNTM ntm c₁ c₂ N e).m x.length + 2) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 7 j l s) =
      blk7Val (w.workPos ⟨j, hj⟩ ⟨t, ht⟩).val
        (if ht1 : t + 1 < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length then
          (w.workPos ⟨j, hj⟩ ⟨t + 1, ht1⟩).val else 0) l s := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 7 j l s
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape, ofNTM]; omega)
    (rLay_lt_of_lt_eight _ _ l (by omega)) (by dsimp only [rSub]; omega)]
  simp only [witnessAssignCoord, hj, ht, ↓reduceDIte]

private theorem wa_blk8_work {t j s : ℕ} (hj : j < k)
    (ht : t < 2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)
    (hs : s < 2 * (ofNTM ntm c₁ c₂ N e).m x.length + 5) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length t 8 j 0 s) =
      recBit (w.sortLayer ⟨j, hj⟩ 0 ⟨t, ht⟩) s := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer t 8 j 0 s
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape, ofNTM]; omega)
    (rLay_lt_of_lt_eight _ _ 0 (by omega)) (by dsimp only [rSub]; omega)]
  simp only [witnessAssignCoord, sortAuxVal, hj, Nat.zero_lt_succ, ht, ↓reduceDIte]; rfl

private theorem wa_blk8_in {wi s : ℕ}
    (hwi : wi < 2 ^ ((ofNTM ntm c₁ c₂ N e).m x.length + 1))
    (hs : s < 2 * ((ofNTM ntm c₁ c₂ N e).m x.length + 1) + 5) :
    witnessAssign ntm c₁ c₂ N e x w inLayer
        ((ofNTM ntm c₁ c₂ N e).varIdx x.length wi 8 k 0 s) =
      recBit (inLayer 0 ⟨wi, hwi⟩) s := by
  rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer wi 8 k 0 s
    (by dsimp only [rBlk]; omega) (by dsimp only [rTape, ofNTM]; omega)
    (rLay_lt_of_lt_eight _ _ 0 (by omega)) (by dsimp only [rSub]; omega)]
  simp only [witnessAssignCoord, sortAuxVal, lt_irrefl, Nat.zero_lt_succ, hwi, ↓reduceDIte]; rfl

private theorem blk0Cl_complete
    (hv : w.Valid ((ofNTM ntm c₁ c₂ N e).one_le_m x.length)) (idx : ℕ) :
    ((ofNTM ntm c₁ c₂ N e).blk0Cl x.length idx).eval
      (witnessAssign ntm c₁ c₂ N e x w inLayer) = true := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  let σ := witnessAssign ntm c₁ c₂ N e x w inLayer
  change (tbl.blk0Cl n idx).eval σ = true
  dsimp only [blk0Cl]
  rw [ofNTM_numTr, show tbl.m n = m from rfl]
  set t := idx / tbl.blk0PerStep
  set r := idx % tbl.blk0PerStep
  refine eval_ite_taut fun ht => ?_
  have htr_val : ∀ a < N, σ (tbl.varIdx n t 0 0 0 a) =
      decide (a = (e (w.trans ⟨t, ht⟩)).val) :=
    fun _ ha => wa_blk0 ntm c₁ c₂ N e x w inLayer ht ha
  have hout_val : ∀ v < 3, σ (tbl.varIdx n t 2 0 0 v) =
      decide (v = (w.outV ⟨t, ht⟩).val) :=
    fun _ hv' => wa_blk2 ntm c₁ c₂ N e x w inLayer ht hv'
  have hsym_of : ∀ {u : Fin (2 ^ m)} {a : ℕ} (ha : a < N),
      a = (e (w.trans u)).val → e.symm ⟨a, ha⟩ = w.trans u := fun {u a} ha heq => by
    rw [show (⟨a, ha⟩ : Fin N) = e (w.trans u) from Fin.ext heq, Equiv.symm_apply_apply]
  have hunit_tr : ∀ (a : ℕ) (ha : a < N) (P : ValidTrans ntm → Prop) [DecidablePred P]
      (_ : P (w.trans ⟨t, ht⟩)) (hlook : Bool),
      hlook = decide (P (e.symm ⟨a, ha⟩)) → hlook = false →
      σ (tbl.varIdx n t 0 0 0 a) = false := fun a ha P _ hP hlook hget hnok => by
    rw [htr_val a ha, decide_eq_false]
    intro heq
    rw [hsym_of ha heq, decide_eq_true hP] at hget
    exact absurd (hget.symm.trans hnok) (by decide)
  refine ite_eval_of (fun hr1 => ?_) fun hr1 =>
    ite_eval_of (fun hr2 => eval_ite_taut fun hcond2 => ?_) fun hr2 =>
    ite_eval_of (fun hr3 => eval_ite_taut fun hcond3 => ?_) fun hr3 =>
    ite_eval_of (fun hr4 => eval_ite_taut fun hcond4 => ?_) fun hr4 =>
    ite_eval_of (fun hr5 => ?_) fun hr5 => eval_ite_taut fun hcond6 => ?_
  · exact (tbl.oneHotCl_eval_iff n t 0 1 N (one_le_of_equivFin e) σ).2
      ⟨e (w.trans ⟨t, ht⟩), htr_val, fun _ ha => wa_blk1 ntm c₁ c₂ N e x w inLayer ht ha⟩
      (r / 5) (Nat.div_lt_of_lt_mul (by omega)) (r % 5) (Nat.mod_lt _ (by omega))
  · rw [unitCl_eval_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond2
    have hinit : (w.trans ⟨t, ht⟩).curState = some ntm.q₀ :=
      (show (⟨t, ht⟩ : Fin (2 ^ m)) = ⟨0, Nat.two_pow_pos m⟩ from Fin.ext hcond2.1) ▸ hv.init_state
    exact hunit_tr (r - 5 * N) (by omega) (fun tr => tr.curState = some ntm.q₀) hinit _
      (List.getD_ofFn_of_lt _ (by omega : r - 5 * N < N) false)
      hcond2.2
  · rw [unitCl_eval_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond3
    have h2m_pos := Nat.two_pow_pos m
    have hacc : (w.trans ⟨t, ht⟩).curState = none :=
      (show (⟨t, ht⟩ : Fin (2 ^ m)) = ⟨2 ^ m - 1, Nat.sub_lt h2m_pos Nat.one_pos⟩
        from Fin.ext (by dsimp only; omega)) ▸ hv.accept_state
    exact hunit_tr (r - 6 * N) (by omega) (fun tr => tr.curState = none) hacc _
      (List.getD_ofFn_of_lt _ (by omega : r - 6 * N < N) false)
      hcond3.2
  · rw [binCl_eval_iff]
    dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond4
    have ha : (r - 7 * N) / N < N := Nat.div_lt_of_lt_mul (by omega)
    have hb : (r - 7 * N) % N < N := Nat.mod_lt _ (one_le_of_equivFin e)
    have htr_next : σ (tbl.varIdx n (t + 1) 0 0 0 ((r - 7 * N) % N)) =
        decide ((r - 7 * N) % N = (e (w.trans ⟨t + 1, hcond4.1⟩)).val) :=
      wa_blk0 ntm c₁ c₂ N e x w inLayer hcond4.1 hb
    rw [htr_val _ ha, htr_next]
    by_cases hae : (r - 7 * N) / N = (e (w.trans ⟨t, ht⟩)).val
    · refine .inr (decide_eq_false fun hbe => ?_)
      have hget := ofNTM_stepStateOk_getD ntm c₁ c₂ N e ha hb
      rw [hsym_of ha hae, hsym_of hb hbe, hv.step_state t hcond4.1, decide_eq_true rfl] at hget
      exact absurd (hget.symm.trans hcond4.2) (by decide)
    · exact .inl (decide_eq_false hae)
  · refine (blk0OutVCl_eval_iff tbl n t σ).2 ⟨w.outV ⟨t, ht⟩, hout_val,
      fun ht0 => (show (⟨t, ht⟩ : Fin (2 ^ m)) = ⟨0, Nat.two_pow_pos m⟩ from Fin.ext ht0) ▸
        hv.init_outV,
      fun htl => (show (⟨t, ht⟩ : Fin (2 ^ m)) = ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m)
        Nat.one_pos⟩ from Fin.ext (by
          have := Nat.two_pow_pos m
          change t + 1 = 2 ^ m at htl
          dsimp only
          omega)) ▸
        hv.accept_outV⟩ _ (by omega)
  · rw [triCl_eval_iff]
    dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond6
    obtain ⟨⟨ht1, hv3⟩, hnok⟩ := hcond6
    set q := r - (7 * N + N * N + 6)
    have hv' : q % 3 < 3 := Nat.mod_lt _ (by omega)
    have ha : q / 3 % N < N := Nat.mod_lt _ (one_le_of_equivFin e)
    have hout_next : σ (tbl.varIdx n (t + 1) 2 0 0 (q % 3)) =
        decide (q % 3 = (w.outV ⟨t + 1, ht1⟩).val) :=
      wa_blk2 ntm c₁ c₂ N e x w inLayer ht1 hv'
    rw [hout_val _ hv3, htr_val _ ha, hout_next]
    by_cases hve : q / 3 / N = (w.outV ⟨t, ht⟩).val
    · by_cases hae : q / 3 % N = (e (w.trans ⟨t, ht⟩)).val
      · refine .inr (.inr (decide_eq_false fun hv'e => ?_))
        have hget := ofNTM_outStepOk_getD ntm c₁ c₂ N e hv3 ha hv'
        rw [hsym_of ha hae, show (⟨q / 3 / N, hv3⟩ : Fin 3) = w.outV ⟨t, ht⟩ from Fin.ext hve,
          show (⟨q % 3, hv'⟩ : Fin 3) = w.outV ⟨t + 1, ht1⟩ from Fin.ext hv'e,
          hv.step_outV t ht1, decide_eq_true rfl] at hget
        exact absurd (hget.symm.trans hnok) (by decide)
      · exact .inr (.inl (decide_eq_false hae))
    · exact .inl (decide_eq_false hve)

private theorem blk1Cl_complete
    (hv : w.Valid ((ofNTM ntm c₁ c₂ N e).one_le_m x.length)) (idx : ℕ) :
    ((ofNTM ntm c₁ c₂ N e).blk1Cl x.length idx).eval
      (witnessAssign ntm c₁ c₂ N e x w inLayer) = true := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  let σ := witnessAssign ntm c₁ c₂ N e x w inLayer
  have hnx : n + 2 ≤ 2 ^ m := tbl.n_add_two_le_two_pow_m n
  change (tbl.blk1Cl n idx).eval σ = true
  dsimp only [blk1Cl]
  rw [ofNTM_numTr, show tbl.m n = m from rfl]
  set t := idx / tbl.blk1PerStep n
  set r := idx % tbl.blk1PerStep n
  refine eval_ite_taut fun ht => ?_
  have htr_val : ∀ a < N, σ (tbl.varIdx n t 0 0 0 a) =
      decide (a = (e (w.trans ⟨t, ht⟩)).val) :=
    fun _ ha => wa_blk0 ntm c₁ c₂ N e x w inLayer ht ha
  have h4_val : ∀ s < 5, σ (tbl.varIdx n t 4 0 0 s) =
      if s < 3 then decide (signCode (w.trans ⟨t, ht⟩).action.inputTape = s)
      else if s = 3 then (optBoolBits (w.trans ⟨t, ht⟩).inSym).1
      else (optBoolBits (w.trans ⟨t, ht⟩).inSym).2 :=
    fun _ hs => wa_blk4 ntm c₁ c₂ N e x w inLayer ht hs
  set v := (w.inPos ⟨t, ht⟩).val
  set vN := if ht1 : t + 1 < 2 ^ m then (w.inPos ⟨t + 1, ht1⟩).val else 0
  set d := signCode (w.trans ⟨t, ht⟩).action.inputTape
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hv_lt : v < 2 ^ (m + 1) := lt_of_lt_of_le (w.inPos ⟨t, ht⟩).isLt (by omega)
  have h5_val : ∀ l < 7, ∀ s < m + 7,
      σ (tbl.varIdx n t 5 0 l s) = blk5Val n v vN d l s :=
    fun _ hl _ hs => wa_blk5 ntm c₁ c₂ N e x w inLayer ht hl hs
  have h6 (s : ℕ) (hs : s < 6) : σ (tbl.varIdx n t 5 0 6 s) = blk5Val n v vN d 6 s :=
    h5_val 6 (by omega) s (by omega)
  refine ite_eval_of (fun hr1 => ?_) fun hr1 => ite_eval_of (fun hr2 => ?_) fun hr2 =>
    ite_eval_of (fun hr3 => ?_) fun hr3 => ite_eval_of (fun hr4 => ?_) fun hr4 => ?_
  · have ha : r / 3 < N := Nat.div_lt_of_lt_mul (by omega)
    exact eval_binCl_tr_lookup e ha (fun tr => decide (signCode tr.action.inputTape = r % 3))
      (htr_val _ ha) ((h4_val _ (by omega)).trans (ite_eq_left (Nat.mod_lt _ (by omega))))
      (ofNTM_inDirOk_getD ntm c₁ c₂ N e ha (Nat.mod_lt _ (by omega)))
  · exact eval_binCl_tr_lookup e (by omega) (fun tr => (optBoolBits tr.inSym).1)
      (htr_val _ (by omega)) ((h4_val 3 (by omega)).trans (by simp)) (List.getD_ofFn_of_lt _ _ _)
  · exact eval_binCl_tr_lookup e (by omega) (fun tr => (optBoolBits tr.inSym).2)
      (htr_val _ (by omega)) ((h4_val 4 (by omega)).trans (by simp)) (List.getD_ofFn_of_lt _ _ _)
  · have h4d (s : ℕ) (hs : s < 3) : σ (tbl.varIdx n t 4 0 0 s) = (d == s) :=
      (h4_val s (by omega)).trans ((ite_eq_left hs).trans (by by_cases hds : d = s <;> simp [hds]))
    have hinZ : σ (tbl.varIdx n t 5 0 0 (tbl.m n + 1)) = decide (v = 0) :=
      (h5_val 0 (by omega) (m + 1) (by omega)).trans (prefZero_eq hv_lt)
    have hinM : σ (tbl.varIdx n t 5 0 1 (tbl.m n + 1)) = decide (v = n + 1) :=
      (h5_val 1 (by omega) (m + 1) (by omega)).trans (prefEq_eq hv_lt (by omega))
    have hcarry (p : Fin (2 ^ m)) : incCarry (w.inPos p).val (m + 1) = false :=
      (incCarry_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (w.inPos p).isLt 1) (by omega))).1
    refine (blk1CtrlCl_eval_iff tbl n t σ).2 ⟨h5_val 0 (by omega) 0 (by omega),
      h5_val 1 (by omega) 0 (by omega), h5_val 2 (by omega) 0 (by omega),
      h5_val 4 (by omega) 0 (by omega),
      fun _ _ => (h5_val 2 (by omega) (m + 1) (by omega)).trans (hcarry ⟨t, ht⟩),
      fun ht1 _ => (h5_val 4 (by omega) (m + 1) (by omega)).trans
        ((congrArg (fun u => incCarry u (m + 1)) (dite_eq_left ht1)).trans (hcarry ⟨t + 1, ht1⟩)),
      by simp only [h4d 0 (by omega), hinZ, h6 3 (by omega), blk5Val],
      by simp only [h4d 2 (by omega), hinM, h6 4 (by omega), blk5Val],
      by simp only [h4d 1 (by omega), h6 3 (by omega), h6 5 (by omega), blk5Val],
      by simp only [h6 5 (by omega), h6 4 (by omega), h6 0 (by omega), blk5Val],
      by simp only [h4d 2 (by omega), hinM, h6 1 (by omega), blk5Val],
      by simp only [h4d 0 (by omega), hinZ, h6 2 (by omega), blk5Val]⟩ _ (by omega)
  · set b := (r - (5 * N + 24)) / 28
    by_cases hb : b < m + 1
    · have hip0 : σ (tbl.varIdx n t 3 0 0 b) = v.testBit b :=
        wa_blk3 ntm c₁ c₂ N e x w inLayer ht hb
      refine (blk1BitCl_eval_iff tbl n t b hb σ).2 ⟨fun ht0 => ?_,
        by simp only [h5_val 0 (by omega) b (by omega), hip0,
          h5_val 0 (by omega) (b + 1) (by omega), blk5Val, prefZero],
        by simp only [h5_val 1 (by omega) b (by omega), hip0,
          h5_val 1 (by omega) (b + 1) (by omega), blk5Val, prefEq],
        fun ht1 c _ => ?_⟩ _ (Nat.mod_lt _ (by omega))
      · have hv1 : v = 1 := (congrArg (fun i => (w.inPos i).val)
          (Fin.ext ht0 : (⟨t, ht⟩ : Fin (2 ^ m)) = ⟨0, Nat.two_pow_pos m⟩)).trans
          (congrArg Fin.val hv.init_inPos)
        rw [hip0, hv1]
        cases b <;> simp [Nat.testBit_succ]
      · have hvN_eq : vN = (w.inPos ⟨t + 1, ht1⟩).val := dite_eq_left ht1
        have hmv : vN = if d = 0 then (if v = 0 then 0 else v - 1)
            else if d = 1 then v else (if v = n + 1 then n + 1 else v + 1) :=
          (hvN_eq.trans (congrArg Fin.val (hv.step_inPos t ht1))).trans (moveInputPos_val_cases _ _)
        have hv_bd : v < n + 2 := (w.inPos ⟨t, ht⟩).isLt
        refine headStep_clauses_complete tbl n (m + 1) b c σ v vN _ _ _ _ _ _ _ _ _ _ _
          hb hip0 ((wa_blk3 ntm c₁ c₂ N e x w inLayer ht1 hb).trans (by rw [hvN_eq]))
          (h5_val 2 (by omega) b (by omega)) (h5_val 2 (by omega) (b + 1) (by omega))
          (h5_val 3 (by omega) b (by omega)) (h5_val 4 (by omega) b (by omega))
          (h5_val 4 (by omega) (b + 1) (by omega)) (h5_val 5 (by omega) b (by omega))
          (fun hg => by
            simp only [h6 0 (by omega), blk5Val, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq] at hg
            rw [hmv]
            rcases hg with (hd1 | ⟨hd0, hv0⟩) | ⟨hd2, hvm⟩ <;> simp [*])
          (fun hg => by
            simp only [h6 1 (by omega), blk5Val, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
              decide_eq_false_iff_not] at hg
            exact ⟨by simp [hmv, hg.1, hg.2], by omega⟩)
          (fun hg => by
            simp only [h6 2 (by omega), blk5Val, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
              decide_eq_false_iff_not] at hg
            simp only [hmv, hg.1, ↓reduceIte, hg.2]
            omega)
    · simpa only [blk1BitCl, show tbl.m n = m from rfl, ite_eq_right hb] using tbl.tautCl_eval n σ

private theorem blk2Cl_complete
    (hv : w.Valid ((ofNTM ntm c₁ c₂ N e).one_le_m x.length)) (idx : ℕ) :
    ((ofNTM ntm c₁ c₂ N e).blk2Cl x.length idx).eval
      (witnessAssign ntm c₁ c₂ N e x w inLayer) = true := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  let σ := witnessAssign ntm c₁ c₂ N e x w inLayer
  change (tbl.blk2Cl n idx).eval σ = true
  dsimp only [blk2Cl, blk2CtrlCl, blk2BitCl]
  rw [ofNTM_numTr, ofNTM_k, show tbl.m n = m from rfl]
  set jt := idx / tbl.blk2PerStep n
  set r := idx % tbl.blk2PerStep n
  set j := jt / 2 ^ m
  set t := jt % 2 ^ m
  refine eval_ite_and_taut fun hj ht => ?_
  set v := (w.workPos ⟨j, hj⟩ ⟨t, ht⟩).val
  set vN := if ht1 : t + 1 < 2 ^ m then (w.workPos ⟨j, hj⟩ ⟨t + 1, ht1⟩).val else 0
  set d := signCode ((w.trans ⟨t, ht⟩).action.workTapes ⟨j, hj⟩).2
  have h6_val : ∀ l < 2, ∀ s < m + 2, σ (tbl.varIdx n t 6 j l s) =
      if l = 0 then v.testBit s else decide (d = s) :=
    fun _ hl _ hs => wa_blk6 ntm c₁ c₂ N e x w inLayer hj ht hl hs
  have h7_val : ∀ l < 4, ∀ s < m + 2, σ (tbl.varIdx n t 7 j l s) = blk7Val v vN l s :=
    fun _ hl _ hs => wa_blk7 ntm c₁ c₂ N e x w inLayer hj ht hl hs
  have hm2 : 2 ≤ m := tbl.two_le_m n
  have hstep_rel (ht1 : t + 1 < 2 ^ m) :
      (d = 1 → vN = v) ∧
      (d = 2 → vN = v + 1 ∧ v + 1 < 2 ^ (m + 1)) ∧
      (d = 0 → vN + 1 = v ∧ vN + 1 < 2 ^ (m + 1)) := by
    have hvN_eq : vN = (w.workPos ⟨j, hj⟩ ⟨t + 1, ht1⟩).val := dite_eq_left ht1
    have hmv := hv.step_workPos ⟨j, hj⟩ t ht1
    have hlt0 : v < 2 ^ (m + 1) := (w.workPos ⟨j, hj⟩ ⟨t, ht⟩).isLt
    have hlt1 : vN < 2 ^ (m + 1) := hvN_eq ▸ (w.workPos ⟨j, hj⟩ ⟨t + 1, ht1⟩).isLt
    rw [← hvN_eq] at hmv
    refine ⟨fun hd1 => ?_, fun hd2 => ?_, fun hd0 => ?_⟩
    · rw [(signCode_eq_one_iff _).1 hd1, SignType.coe_zero, add_zero] at hmv
      exact_mod_cast hmv
    · rw [(signCode_eq_two_iff _).1 hd2, SignType.coe_one] at hmv
      change (vN : ℤ) = (v : ℤ) + 1 at hmv
      omega
    · rw [(signCode_eq_zero_iff _).1 hd0, SignType.coe_neg, SignType.coe_one] at hmv
      change (vN : ℤ) = (v : ℤ) + -1 at hmv
      omega
  refine ite_eval_of (fun hr1 => ?_) fun hr1 => ite_eval_of (fun hr2 => ?_) fun hr2 => ?_
  · have ha : r / 3 < N := Nat.div_lt_of_lt_mul (by omega)
    have hd : r % 3 < 3 := Nat.mod_lt _ (by omega)
    exact eval_binCl_tr_lookup e ha
      (fun tr => decide (signCode (tr.action.workTapes ⟨j, hj⟩).2 = r % 3))
      (wa_blk0 ntm c₁ c₂ N e x w inLayer ht ha)
      ((h6_val 1 (by omega) _ (by omega)).trans (ite_eq_right (by decide : (1 : ℕ) ≠ 0)))
      (ofNTM_wkDirOk_getD ntm c₁ c₂ N e hj ha hd)
  · have hno_ovf (l s : ℕ) (hl : l < 4) (hs : s < 3)
        (himp : d = s → blk7Val v vN l (m + 1) = false) :
        (binCl (tbl.varIdx n t 6 j 1 s, false) (tbl.varIdx n t 7 j l (m + 1), false)).eval σ =
          true := by
      rw [binCl_eval_iff, h6_val 1 (by omega) s (by omega), h7_val l hl (m + 1) (by omega),
        ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      exact if hds : d = s then .inr (himp hds) else .inl (decide_eq_false hds)
    refine ite_eval_of (fun _ => ?_) fun _ => ite_eval_of (fun _ => ?_) fun _ =>
      ite_eval_of (fun h2 => ?_) fun _ => eval_ite_taut fun h3 => ?_
    · exact (unitCl_eval_iff ..).2 (h7_val 0 (by omega) 0 (by omega))
    · exact (unitCl_eval_iff ..).2 (h7_val 2 (by omega) 0 (by omega))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact hno_ovf 0 2 (by omega) (by omega) fun hd2 =>
        (incCarry_lt ((hstep_rel h2.2).2.1 hd2).2).1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      exact hno_ovf 2 0 (by omega) (by omega) fun hd0 =>
        (incCarry_lt ((hstep_rel h3.2).2.2 hd0).2).1
  · set b := (r - (3 * N + 4)) / 22
    set c := (r - (3 * N + 4)) % 22
    refine eval_ite_taut fun hb => ?_
    have hwp0 : σ (tbl.varIdx n t 6 j 0 b) = v.testBit b := h6_val 0 (by omega) b (by omega)
    refine ite_eval_of (fun _ => eval_ite_taut fun ht0 => ?_) fun _ => eval_ite_taut fun ht1 => ?_
    · rw [unitCl_eval_iff, hwp0]
      simp only [beq_iff_eq] at ht0
      have hv0 : v = 2 ^ m := by
        dsimp only [v]
        rw [show (⟨t, ht⟩ : Fin (2 ^ m)) = ⟨0, Nat.two_pow_pos m⟩ from Fin.ext ht0]
        exact hv.init_workPos ⟨j, hj⟩
      rw [hv0, Nat.testBit_two_pow]
      exact Bool.eq_iff_iff.2 ((Iff.of_eq decide_eq_true_eq).trans (eq_comm.trans beq_iff_eq.symm))
    · have hvN_eq : vN = (w.workPos ⟨j, hj⟩ ⟨t + 1, ht1⟩).val := dite_eq_left ht1
      have hwp1 : σ (tbl.varIdx n (t + 1) 6 j 0 b) = vN.testBit b :=
        (wa_blk6 ntm c₁ c₂ N e x w inLayer hj ht1 (by omega)
          (by change b < m + 2; omega)).trans (by rw [hvN_eq]; rfl)
      have hd_of (s : ℕ) (hs : s < 3) (hg : σ (tbl.varIdx n t 6 j 1 s) = true) : d = s := by
        rw [h6_val 1 (by omega) s (by omega)] at hg
        exact of_decide_eq_true (by simpa using hg)
      exact headStep_clauses_complete tbl n (m + 1) b (c - 1) σ v vN _ _ _ _ _ _ _ _ _ _ _ hb
        hwp0 hwp1 (h7_val 0 (by omega) b (by omega)) (h7_val 0 (by omega) (b + 1) (by omega))
        (h7_val 1 (by omega) b (by omega)) (h7_val 2 (by omega) b (by omega))
        (h7_val 2 (by omega) (b + 1) (by omega)) (h7_val 3 (by omega) b (by omega))
        (fun hg => (hstep_rel ht1).1 (hd_of 1 (by omega) hg))
        (fun hg => (hstep_rel ht1).2.1 (hd_of 2 (by omega) hg))
        (fun hg => (hstep_rel ht1).2.2 (hd_of 0 (by omega) hg))

private theorem blk3Cl_complete
    (hv : w.Valid ((ofNTM ntm c₁ c₂ N e).one_le_m x.length)) (idx : ℕ) :
    ((ofNTM ntm c₁ c₂ N e).blk3Cl x.length idx).eval
      (witnessAssign ntm c₁ c₂ N e x w inLayer) = true := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  let σ := witnessAssign ntm c₁ c₂ N e x w inLayer
  change (tbl.blk3Cl n idx).eval σ = true
  dsimp only [blk3Cl]
  rw [ofNTM_numTr, ofNTM_k, show tbl.m n = m from rfl]
  set jt := idx / tbl.blk3PerStep n
  set r := idx % tbl.blk3PerStep n
  set j := jt / 2 ^ m
  set t := jt % 2 ^ m
  refine eval_ite_and_taut fun hj ht => ?_
  have h8_val : ∀ s < 2 * m + 5, σ (tbl.varIdx n t 8 j 0 s) =
      recBit (L := m) (w.sortLayer ⟨j, hj⟩ 0 ⟨t, ht⟩) s :=
    fun _ hs => wa_blk8_work ntm c₁ c₂ N e x w inLayer hj ht hs
  have hlay0 := hv.layer0 ⟨j, hj⟩ ⟨t, ht⟩
  by_cases hr1 : r < 3 * (m + 1)
  · rw [ite_eq_left hr1]
    have hb : r / 3 < m + 1 := Nat.div_lt_of_lt_mul (by omega)
    split_ifs with hc0 hbm
    · rw [unitCl_eval_iff, h8_val _ (by omega), hlay0, recBit_time _ hbm]
    · exact tbl.tautCl_eval n σ
    · have hmod : r % 3 < 3 := Nat.mod_lt _ (by omega)
      simp only [beq_iff_eq] at hc0
      have h6 : σ (tbl.varIdx n t 6 j 0 (r / 3)) =
          (w.workPos ⟨j, hj⟩ ⟨t, ht⟩).val.testBit (r / 3) :=
        (wa_blk6 ntm c₁ c₂ N e x w inLayer hj ht (by omega)
          (by change r / 3 < m + 2; omega)).trans (ite_eq_left rfl)
      exact (tbl.eqCl_eval_iff n σ _ _).2 (by
        rw [h8_val _ (by omega), hlay0, recBit_pos _ hb, h6]) (r % 3 - 1) (by omega)
  · rw [ite_eq_right hr1]
    have hrmod : r < tbl.blk3PerStep n := Nat.mod_lt _ (by dsimp only [blk3PerStep]; omega)
    set q := r - 3 * (m + 1)
    have ha : q / 4 < N := by
      dsimp only [q, blk3PerStep] at hrmod ⊢
      rw [ofNTM_numTr, show tbl.m n = m from rfl] at hrmod
      exact Nat.div_lt_of_lt_mul (by omega)
    have htr : σ (tbl.varIdx n t 0 0 0 (q / 4)) =
        decide (q / 4 = (e (w.trans ⟨t, ht⟩)).val) :=
      wa_blk0 ntm c₁ c₂ N e x w inLayer ht ha
    have hlu (s : ℕ) (hs : s < 2 * m + 5) (f : ValidTrans ntm → Bool) {look : Bool}
        (hrec : recBit (L := m) (w.sortLayer ⟨j, hj⟩ 0 ⟨t, ht⟩) s = f (w.trans ⟨t, ht⟩))
        (hlook : look = f (e.symm ⟨q / 4, ha⟩)) :
        (binCl (tbl.varIdx n t 0 0 0 (q / 4), false)
          (tbl.varIdx n t 8 j 0 s, look)).eval σ = true :=
      eval_binCl_tr_lookup e ha f htr ((h8_val s hs).trans hrec) hlook
    split_ifs
    · exact hlu _ (by omega) (fun tr => (optBoolBits (tr.workSyms ⟨j, hj⟩)).1)
        (by rw [hlay0, recBit_read0]) (ofNTM_wkRead0_getD ntm c₁ c₂ N e hj ha)
    · exact hlu _ (by omega) (fun tr => (optBoolBits (tr.workSyms ⟨j, hj⟩)).2)
        (by rw [hlay0, recBit_read1]) (ofNTM_wkRead1_getD ntm c₁ c₂ N e hj ha)
    · exact hlu _ (by omega) (fun tr => (optBoolBits (tr.writtenSym ⟨j, hj⟩)).1)
        (by rw [hlay0, recBit_write0]) (ofNTM_wkWrite0_getD ntm c₁ c₂ N e hj ha)
    · exact hlu _ (by omega) (fun tr => (optBoolBits (tr.writtenSym ⟨j, hj⟩)).2)
        (by rw [hlay0, recBit_write1]) (ofNTM_wkWrite1_getD ntm c₁ c₂ N e hj ha)

private theorem blk4Cl_complete
    (hin : InputSortValid x ((ofNTM ntm c₁ c₂ N e).n_add_two_le_two_pow_m x.length)
      w.inPos (fun t => (w.trans t).inSym) inLayer) (idx : ℕ) :
    ((ofNTM ntm c₁ c₂ N e).blk4Cl x.length idx).eval
      (witnessAssign ntm c₁ c₂ N e x w inLayer) = true := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  let σ := witnessAssign ntm c₁ c₂ N e x w inLayer
  have hnx : n + 2 ≤ 2 ^ m := tbl.n_add_two_le_two_pow_m n
  change (tbl.blk4Cl n idx).eval σ = true
  dsimp only [blk4Cl, blk4BitCl]
  rw [ofNTM_k, show tbl.m n = m from rfl]
  set p := idx / tbl.blk4PerStep n
  set r := idx % tbl.blk4PerStep n
  refine eval_ite_taut fun hp => ?_
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hp_lt_w2 : p < 2 ^ (m + 1) := by omega
  have h2m_p : 2 ^ m + p < 2 ^ (m + 1) := by omega
  have h8k : ∀ (wi : ℕ) (hwi : wi < 2 ^ (m + 1)) (s : ℕ), s < 2 * (m + 1) + 5 →
      σ (tbl.varIdx n wi 8 k 0 s) = recBit (L := m + 1) (inLayer 0 ⟨wi, hwi⟩) s :=
    fun _ hwi _ hs => wa_blk8_in ntm c₁ c₂ N e x w inLayer hwi hs
  have hinit_p := hin.layer0_init ⟨p, hp⟩
  have hread_p := hin.layer0_read ⟨p, hp⟩
  by_cases hr1 : r < 5 * (m + 2)
  · rw [ite_eq_left hr1]
    have hb : r / 5 < m + 2 := Nat.div_lt_of_lt_mul (by omega)
    have hc_lt : r % 5 < 5 := Nat.mod_lt _ (by omega)
    refine ite_eval_of (fun _ => eval_ite_taut fun hbl0 => ?_) fun hc0 =>
      ite_eval_of (fun _ => ?_) fun hc1 =>
      ite_eval_of (fun _ => ite_eval_of (fun hbl2 => ?_) fun hbl2 => ?_) fun hc2 =>
      eval_ite_taut fun hbl3 => ?_
    · rw [unitCl_eval_iff, h8k p hp_lt_w2 (r / 5) (by omega), hinit_p]
      by_cases hpn : p < x.length <;> simp [hpn, recBit_time _ hbl0]
    · rw [unitCl_eval_iff, h8k p hp_lt_w2 (m + 1 + r / 5) (by omega), hinit_p]
      by_cases hpn : p < x.length
      · simp [hpn, n, recBit_pos _ hb]
      · simp only [hpn, n, ↓reduceDIte, ↓reduceIte, recBit_pos _ hb]
        rfl
    · rw [unitCl_eval_iff, h8k (2 ^ m + p) h2m_p (r / 5) (by omega), hread_p, recBit_time _ hbl2]
    · rw [unitCl_eval_iff, h8k (2 ^ m + p) h2m_p (m + 1 + (m + 1)) (by omega),
        recBit_pos (L := m + 1) _ (by omega), hread_p]
      have hlt : (w.inPos ⟨p, hp⟩).val < n + 2 := (w.inPos ⟨p, hp⟩).isLt
      exact Nat.testBit_lt_two_pow (by dsimp only; omega)
    · simp only [beq_iff_eq] at hc0 hc1 hc2
      have h3 : σ (tbl.varIdx n p 3 0 0 (r / 5)) = (w.inPos ⟨p, hp⟩).val.testBit (r / 5) :=
        wa_blk3 ntm c₁ c₂ N e x w inLayer hp hbl3
      exact (tbl.eqCl_eval_iff n σ _ _).2 (by
        rw [h8k (2 ^ m + p) h2m_p (m + 1 + r / 5) (by omega), hread_p, recBit_pos _ hb, h3])
        (r % 5 - 3) (by omega)
  · rw [ite_eq_right hr1]
    have hrmod : r < tbl.blk4PerStep n := Nat.mod_lt _ (by dsimp only [blk4PerStep]; omega)
    have hper : tbl.blk4PerStep n = 5 * (m + 2) + 14 := rfl
    have hs43 : σ (tbl.varIdx n p 4 0 0 3) = (optBoolBits (w.trans ⟨p, hp⟩).inSym).1 :=
      (wa_blk4 ntm c₁ c₂ N e x w inLayer hp (by omega)).trans (by simp)
    have hs44 : σ (tbl.varIdx n p 4 0 0 4) = (optBoolBits (w.trans ⟨p, hp⟩).inSym).2 :=
      (wa_blk4 ntm c₁ c₂ N e x w inLayer hp (by omega)).trans (by simp)
    refine (blk4SymCl_eval_iff tbl n p σ).2 ?_ _ (by omega)
    dsimp only
    rw [ofNTM_k, show tbl.m n = m from rfl]
    refine ⟨?_, ?_, fun hnp => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [h8k p hp_lt_w2 (2 * (m + 1) + 1) (by omega), hinit_p]
      split_ifs <;> simp [recBit_read0, optBoolBits]
    · rw [h8k p hp_lt_w2 (2 * (m + 1) + 2) (by omega), hinit_p]
      split_ifs <;> simp [recBit_read1, optBoolBits]
    · rw [h8k p hp_lt_w2 (2 * (m + 1) + 3) (by omega), hinit_p,
        dite_eq_right (show ¬(p < x.length) by change ¬(p < n); omega), recBit_write0]
      rfl
    · rw [h8k p hp_lt_w2 (2 * (m + 1) + 4) (by omega), hinit_p,
        dite_eq_right (show ¬(p < x.length) by change ¬(p < n); omega), recBit_write1]
      rfl
    · rw [h8k (2 ^ m + p) h2m_p (2 * (m + 1) + 1) (by omega), hread_p, recBit_read0, hs43]
    · rw [h8k (2 ^ m + p) h2m_p (2 * (m + 1) + 2) (by omega), hread_p, recBit_read1, hs44]
    · rw [h8k (2 ^ m + p) h2m_p (2 * (m + 1) + 3) (by omega), hread_p, recBit_write0, hs43]
    · rw [h8k (2 ^ m + p) h2m_p (2 * (m + 1) + 4) (by omega), hread_p, recBit_write1, hs44]

private theorem sortAux_complete (tape L : ℕ) (htape : tape < (ofNTM ntm c₁ c₂ N e).rTape)
    (hL : L ≤ (ofNTM ntm c₁ c₂ N e).m x.length + 1)
    (layers : Fin (numBitonicLayers L + 1) → Fin (2 ^ L) → TapeRec L)
    (hmatch : ∀ blk ∈ ({8, 9, 10, 11, 12} : Finset ℕ), ∀ wire lay sub,
      witnessAssignCoord ntm c₁ c₂ N e x w inLayer wire blk tape lay sub =
        sortAuxVal layers blk wire lay sub)
    (hstep : ∀ ℓ : Fin (numBitonicLayers L),
      let p := (bitonicLayerParams L)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams L).symm)
      layers ℓ.succ =
        xorBitonicLayer tapeRecKey L (bitonicDir L true p.1) (p.1 - p.2)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
          (layers ℓ.castSucc))
    (hfirst : (layers (Fin.last _) ⟨0, Nat.two_pow_pos L⟩).readSym = none)
    (hadj : ∀ (u : ℕ) (hu : u + 1 < 2 ^ L),
      (layers (Fin.last _) ⟨u + 1, hu⟩).readSym =
        if (layers (Fin.last _) ⟨u + 1, hu⟩).pos = (layers (Fin.last _) ⟨u, by omega⟩).pos then
          (layers (Fin.last _) ⟨u, by omega⟩).writtenSym
        else none) :
    (∀ stage h i sub csel, ((ofNTM ntm c₁ c₂ N e).sortCl x.length tape L stage h i sub csel).eval
        (witnessAssign ntm c₁ c₂ N e x w inLayer) = true) ∧
    (∀ u sub csel, ((ofNTM ntm c₁ c₂ N e).adjCl x.length tape L u sub csel).eval
        (witnessAssign ntm c₁ c₂ N e x w inLayer) = true) := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  let σ := witnessAssign ntm c₁ c₂ N e x w inLayer
  have hm_eq : tbl.m n = m := rfl
  have hm2 : 2 ≤ m := tbl.two_le_m n
  have hLm : L ≤ m + 1 := hL
  have hLlay : ∀ l ≤ numBitonicLayers L, l < tbl.rLay n := fun l hl => by
    dsimp only [numBitonicLayers] at hl
    have hhalf : L * (L + 1) / 2 ≤ L * (L + 1) := Nat.div_le_self _ _
    have hmul : L * (L + 1) < (m + 3) * (m + 3) :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    dsimp only [rLay]
    rw [hm_eq]
    omega
  have hsub_lt : ∀ s ≤ 4 * L + 5, s < tbl.rSub n := fun s hs => by
    dsimp only [rSub]
    rw [hm_eq]
    omega
  have haux_σ : ∀ blk ∈ ({8, 9, 10, 11, 12} : Finset ℕ), ∀ wire lay sub,
      lay < tbl.rLay n → sub < tbl.rSub n →
      σ (tbl.varIdx n wire blk tape lay sub) = sortAuxVal layers blk wire lay sub := by
    intro blk hblk wire lay sub hlay hsub
    have hblk_lt : blk < rBlk := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hblk
      dsimp only [rBlk]
      omega
    dsimp only [σ, tbl, n]
    rw [witnessAssign_varIdx ntm c₁ c₂ N e x w inLayer wire blk tape lay sub
      hblk_lt htape hlay hsub, hmatch blk hblk]
  have hrec : ∀ (ℓ : Fin (numBitonicLayers L + 1)) (i : Fin (2 ^ L)) (sub : ℕ),
      sub < 2 * L + 5 → σ (tbl.varIdx n i.val 8 tape ℓ.val sub) = recBit (layers ℓ i) sub := by
    intro ℓ i sub hsub
    rw [haux_σ 8 (by simp) i.val ℓ.val sub (hLlay ℓ.val (by omega)) (hsub_lt sub (by omega))]
    simp only [sortAuxVal, ℓ.isLt, i.isLt, ↓reduceDIte]
  refine ⟨tbl.sortCl_complete n tape L σ layers hstep hrec ?_,
    tbl.adjCl_complete n tape L σ (layers (Fin.last _)) hfirst hadj (fun u sub hsub => ?_) ?_⟩
  · intro stage h hst hh i _
    let ℓ := stage * (stage + 1) / 2 + (stage - h)
    have hℓ : ℓ < numBitonicLayers L := tri_add_lt_numBitonicLayers hst hh
    have hget := bitonicLayerParams_getElem_tri (m := L) hst hh
    have hsub_h : stage - (stage - h) = h := Nat.sub_sub_self hh
    have hℓlay : ℓ < tbl.rLay n := hLlay ℓ hℓ.le
    refine ⟨fun sub hsub => ?_, ?_, fun sub hsub => ⟨?_, ?_, ?_⟩⟩
    · rw [haux_σ 9 (by simp) i.val ℓ sub hℓlay (hsub_lt sub (by omega))]
      simp only [sortAuxVal, ℓ, hℓ, i.isLt, hget, hsub_h, show h < L by omega, hsub, ↓reduceIte,
        ↓reduceDIte]
    · rw [haux_σ 9 (by simp) i.val ℓ (2 * L + 2) hℓlay (hsub_lt _ (by omega))]
      simp only [sortAuxVal, ℓ, hℓ, i.isLt, hget, hsub_h, show h < L by omega,
        show ¬(2 * L + 2 ≤ 2 * L + 1) by omega, ↓reduceIte, ↓reduceDIte]
    · rw [haux_σ 10 (by simp) i.val ℓ sub hℓlay (hsub_lt sub (by omega))]
      simp only [sortAuxVal, ℓ, hℓ, i.isLt, hget, hsub_h, show h < L by omega, ↓reduceDIte]
    · rw [haux_σ 11 (by simp) i.val ℓ sub hℓlay (hsub_lt sub (by omega))]
      simp only [sortAuxVal, ℓ, hℓ, i.isLt, hget, hsub_h, show h < L by omega, hsub, ↓reduceIte,
        ↓reduceDIte]
    · rw [haux_σ 11 (by simp) i.val ℓ (2 * L + 1 + sub) hℓlay (hsub_lt _ (by omega))]
      simp only [sortAuxVal, ℓ, hℓ, i.isLt, hget, hsub_h, show h < L by omega,
        show ¬(2 * L + 1 + sub < 2 * L + 1) by omega, Nat.add_sub_cancel_left,
        ↓reduceIte, ↓reduceDIte]
  · simpa only [Fin.val_last, numBitonicLayers] using hrec (Fin.last _) u sub hsub
  · intro u hu
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rw [haux_σ 12 (by simp) u 0 b (rLay_lt_of_lt_eight _ _ 0 (by omega)) (hsub_lt b (by omega))]
      simp only [sortAuxVal, hu, ↓reduceIte, ↓reduceDIte]
    · rw [haux_σ 12 (by simp) u 1 b (rLay_lt_of_lt_eight _ _ 1 (by omega)) (hsub_lt b (by omega))]
      simp only [sortAuxVal, hu, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, ↓reduceDIte]

/-- Completeness: a valid `BitonicTraceWitness` and `InputSortValid` satisfy `tbl.formula x`. -/
private theorem satisfiable_of_witness
    (hv : w.Valid ((ofNTM ntm c₁ c₂ N e).one_le_m x.length))
    (hin : InputSortValid x ((ofNTM ntm c₁ c₂ N e).n_add_two_le_two_pow_m x.length)
      w.inPos (fun t => (w.trans t).inSym) inLayer) :
    ((ofNTM ntm c₁ c₂ N e).formula x).Satisfiable := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  let σ := witnessAssign ntm c₁ c₂ N e x w inLayer
  change (tbl.formula x).Satisfiable
  have hnx : n + 2 ≤ 2 ^ m := tbl.n_add_two_le_two_pow_m n
  have hwork_sort : ∀ (j : ℕ) (hj : j < k),
      (∀ stage h i sub csel, (tbl.sortCl n j m stage h i sub csel).eval σ = true) ∧
      (∀ u sub csel, (tbl.adjCl n j m u sub csel).eval σ = true) := fun j hj =>
    sortAux_complete ntm c₁ c₂ N e x w inLayer j m
      (by dsimp only [rTape, tbl, ofNTM]; omega) (Nat.le_succ m) (w.sortLayer ⟨j, hj⟩)
      (fun blk hblk _ _ _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hblk
        rcases hblk with rfl | rfl | rfl | rfl | rfl <;>
          simp only [witnessAssignCoord, hj, ↓reduceDIte])
      (hv.layer_step ⟨j, hj⟩) (hv.sorted_first ⟨j, hj⟩) (hv.sorted_adj ⟨j, hj⟩)
  have hin_sort :
      (∀ stage h i sub csel, (tbl.sortCl n k (m + 1) stage h i sub csel).eval σ = true) ∧
      (∀ u sub csel, (tbl.adjCl n k (m + 1) u sub csel).eval σ = true) :=
    sortAux_complete ntm c₁ c₂ N e x w inLayer k (m + 1)
      (by dsimp only [rTape, tbl, ofNTM]; omega) le_rfl inLayer
      (fun blk hblk _ _ _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hblk
        rcases hblk with rfl | rfl | rfl | rfl | rfl <;>
          simp only [witnessAssignCoord, lt_irrefl, ↓reduceDIte])
      hin.layer_step hin.sorted_first hin.sorted_adj
  refine ⟨σ, (CNF.eval_eq_true_iff σ (tbl.formula x)).2 fun cl hcl => ?_⟩
  simp only [formula, List.mem_append, List.mem_map, List.mem_range] at hcl
  rcases hcl with ⟨idx, _, rfl⟩ | ⟨idx, hidx, rfl⟩
  · dsimp only [indepClauseAt]
    refine ite_eval_of (fun _ => blk0Cl_complete ntm c₁ c₂ N e x w inLayer hv _) fun _ =>
      ite_eval_of (fun _ => blk1Cl_complete ntm c₁ c₂ N e x w inLayer hv _) fun _ =>
      ite_eval_of (fun _ => blk2Cl_complete ntm c₁ c₂ N e x w inLayer hv _) fun _ =>
      ite_eval_of (fun _ => blk3Cl_complete ntm c₁ c₂ N e x w inLayer hv _) fun _ =>
      ite_eval_of (fun _ => blk4Cl_complete ntm c₁ c₂ N e x w inLayer hin _) fun _ =>
      ite_eval_of (fun _ => by
        dsimp only [blk5aCl]
        exact eval_ite_taut fun hj5 => (hwork_sort _ hj5).1 _ _ _ _ _) fun _ =>
      ite_eval_of (fun _ => by
        dsimp only [blk5bCl]
        exact hin_sort.1 _ _ _ _ _) fun _ =>
      ite_eval_of (fun _ => by
        dsimp only [blk6aCl]
        exact eval_ite_taut fun hj7 => (hwork_sort _ hj7).2 _ _ _) fun _ => by
        dsimp only [blk6bCl]
        exact eval_ite_taut fun _ => hin_sort.2 _ _ _
  · dsimp only [inputClauseAt]
    rw [show tbl.k = k from rfl, show tbl.m n = m from rfl]
    have hp_lt_n : idx / 2 < n := by omega
    have hp_lt_W : idx / 2 < 2 ^ m := by omega
    have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    have hp_lt_w2 : idx / 2 < 2 ^ (m + 1) := by omega
    have hinit_p := hin.layer0_init ⟨idx / 2, hp_lt_W⟩
    have hw (s : ℕ) (hs : s < 2 * (m + 1) + 5) :
        σ (tbl.varIdx n (idx / 2) 8 k 0 s) =
          recBit (L := m + 1) (inLayer 0 ⟨idx / 2, hp_lt_w2⟩) s :=
      wa_blk8_in ntm c₁ c₂ N e x w inLayer hp_lt_w2 hs
    rw [ite_eq_left hp_lt_W]
    split_ifs
    · rw [unitCl_eval_iff, hw _ (by omega), hinit_p, dite_eq_left hp_lt_n, recBit_write0]
      cases x[idx / 2] <;> rfl
    · rw [unitCl_eval_iff, hw _ (by omega), hinit_p, dite_eq_left hp_lt_n, recBit_write1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt_n, Option.getD_some]
      cases x[idx / 2] <;> rfl

end Completeness

/-! ### Part 7: Soundness (`Satisfiable` → `BitonicTraceWitness` + `InputSortValid`) -/

private theorem eq_of_binCl_tr_eval {σ : ℕ → Bool} {v₁ v₂ : ℕ} {b : Bool} {N : ℕ} {a : Fin N}
    (hcl : (binCl (v₁, false) (v₂, b)).eval σ = true)
    (htr : σ v₁ = decide (a.val = a.val)) : σ v₂ = b := by
  simpa only [binCl_eval_iff, htr, decide_true, Bool.true_eq_false, false_or] using hcl

private theorem eval_indep_blocks (tbl : LinTable) (x : List Bool) (σ : ℕ → Bool)
    (hsat : (tbl.formula x).eval σ = true) :
    (∀ idx < tbl.blk0Size x.length, (tbl.blk0Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk1Size x.length, (tbl.blk1Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk2Size x.length, (tbl.blk2Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk3Size x.length, (tbl.blk3Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk4Size x.length, (tbl.blk4Cl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk5aSize x.length, (tbl.blk5aCl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk5bSize x.length, (tbl.blk5bCl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk6aSize x.length, (tbl.blk6aCl x.length idx).eval σ = true) ∧
    (∀ idx < tbl.blk6bSize x.length, (tbl.blk6bCl x.length idx).eval σ = true) := by
  have hmem : ∀ idx < tbl.numIndepClauses x.length,
      (tbl.indepClauseAt x.length idx).eval σ = true := fun idx hidx => by
    refine (CNF.eval_eq_true_iff σ (tbl.formula x)).1 hsat _ ?_
    simp only [formula, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨idx, hidx, rfl⟩
  set n := x.length
  let o1 := tbl.blk0Size n
  let o2 := o1 + tbl.blk1Size n
  let o3 := o2 + tbl.blk2Size n
  let o4 := o3 + tbl.blk3Size n
  let o5 := o4 + tbl.blk4Size n
  let o6 := o5 + tbl.blk5aSize n
  let o7 := o6 + tbl.blk5bSize n
  let o8 := o7 + tbl.blk6aSize n
  have hnum : tbl.numIndepClauses n = o8 + tbl.blk6bSize n := rfl
  dsimp only [indepClauseAt] at hmem
  refine ⟨fun idx h => ?_, fun idx h => ?_, fun idx h => ?_, fun idx h => ?_, fun idx h => ?_,
    fun idx h => ?_, fun idx h => ?_, fun idx h => ?_, fun idx h => ?_⟩
  · have hev := hmem idx (by omega)
    extract_branch hev
  · have hev := hmem (o1 + idx) (by omega)
    extract_branch hev
  · have hev := hmem (o2 + idx) (by omega)
    extract_branch hev
  · have hev := hmem (o3 + idx) (by omega)
    extract_branch hev
  · have hev := hmem (o4 + idx) (by omega)
    extract_branch hev
  · have hev := hmem (o5 + idx) (by omega)
    extract_branch hev
  · have hev := hmem (o6 + idx) (by omega)
    extract_branch hev
  · have hev := hmem (o7 + idx) (by omega)
    extract_branch hev
  · have hev := hmem (o8 + idx) (by omega)
    extract_branch hev

private theorem eval_sort_work_of_blk5a (tbl : LinTable) (n : ℕ) (σ : ℕ → Bool)
    (h5a : ∀ idx < tbl.blk5aSize n, (tbl.blk5aCl n idx).eval σ = true)
    {j stage h i sub csel : ℕ} (hj : j < tbl.k) (hst : stage < tbl.m n)
    (hh : h < tbl.m n) (hi : i < 2 ^ tbl.m n) (hsub : sub < 2 * tbl.m n + 5) (hcs : csel < 24) :
    (tbl.sortCl n j (tbl.m n) stage h i sub csel).eval σ = true := by
  set idx1 := j * tbl.m n + stage
  set idx2 := idx1 * tbl.m n + h
  set idx3 := idx2 * 2 ^ tbl.m n + i
  set idx4 := idx3 * (2 * tbl.m n + 5) + sub
  set idx5 := idx4 * 24 + csel
  have h1 : idx1 < tbl.k * tbl.m n :=
    lt_of_eq_of_lt (congrArg (· + stage) (Nat.mul_comm j _))
      (Nat.mul_add_lt_mul_of_lt_of_lt hj hst)
  have h2 : idx2 < tbl.k * tbl.m n * tbl.m n :=
    lt_of_eq_of_lt (congrArg (· + h) (Nat.mul_comm idx1 _))
      (Nat.mul_add_lt_mul_of_lt_of_lt h1 hh)
  have h3 : idx3 < tbl.k * tbl.m n * tbl.m n * 2 ^ tbl.m n :=
    lt_of_eq_of_lt (congrArg (· + i) (Nat.mul_comm idx2 _))
      (Nat.mul_add_lt_mul_of_lt_of_lt h2 hi)
  have h4 : idx4 < tbl.k * tbl.m n * tbl.m n * 2 ^ tbl.m n * (2 * tbl.m n + 5) :=
    lt_of_eq_of_lt (congrArg (· + sub) (Nat.mul_comm idx3 _))
      (Nat.mul_add_lt_mul_of_lt_of_lt h3 hsub)
  have hev := h5a idx5 (lt_of_eq_of_lt (congrArg (· + csel) (Nat.mul_comm idx4 _))
    (Nat.mul_add_lt_mul_of_lt_of_lt h4 hcs))
  have hq1 : idx5 / 24 = idx4 := Nat.mul_add_div_of_lt _ hcs
  have hcs1 : idx5 % 24 = csel := mod_mul_add hcs
  have hq2 : idx4 / (2 * tbl.m n + 5) = idx3 := Nat.mul_add_div_of_lt _ hsub
  have hsub1 : idx4 % (2 * tbl.m n + 5) = sub := mod_mul_add hsub
  have hq3 : idx3 / 2 ^ tbl.m n = idx2 := Nat.mul_add_div_of_lt _ hi
  have hi1 : idx3 % 2 ^ tbl.m n = i := mod_mul_add hi
  have hq4 : idx2 / tbl.m n = idx1 := Nat.mul_add_div_of_lt _ hh
  have hh1 : idx2 % tbl.m n = h := mod_mul_add hh
  have hj1 : idx1 / tbl.m n = j := Nat.mul_add_div_of_lt _ hst
  have hst1 : idx1 % tbl.m n = stage := mod_mul_add hst
  dsimp only [blk5aCl] at hev
  rwa [hcs1, hq1, hsub1, hq2, hi1, hq3, hh1, hq4, hst1, hj1, ite_eq_left hj] at hev

private theorem eval_sort_in_of_blk5b (tbl : LinTable) (n : ℕ) (σ : ℕ → Bool)
    (h5b : ∀ idx < tbl.blk5bSize n, (tbl.blk5bCl n idx).eval σ = true)
    {stage h i sub csel : ℕ} (hst : stage < tbl.m n + 1) (hh : h < tbl.m n + 1)
    (hi : i < 2 ^ (tbl.m n + 1)) (hsub : sub < 2 * (tbl.m n + 1) + 5) (hcs : csel < 24) :
    (tbl.sortCl n tbl.k (tbl.m n + 1) stage h i sub csel).eval σ = true := by
  set idx1 := stage * (tbl.m n + 1) + h
  set idx2 := idx1 * 2 ^ (tbl.m n + 1) + i
  set idx3 := idx2 * (2 * (tbl.m n + 1) + 5) + sub
  set idx4 := idx3 * 24 + csel
  have h1 : idx1 < (tbl.m n + 1) * (tbl.m n + 1) :=
    lt_of_eq_of_lt (congrArg (· + h) (Nat.mul_comm stage _))
      (Nat.mul_add_lt_mul_of_lt_of_lt hst hh)
  have h2 : idx2 < (tbl.m n + 1) * (tbl.m n + 1) * 2 ^ (tbl.m n + 1) :=
    lt_of_eq_of_lt (congrArg (· + i) (Nat.mul_comm idx1 _))
      (Nat.mul_add_lt_mul_of_lt_of_lt h1 hi)
  have h3 : idx3 < (tbl.m n + 1) * (tbl.m n + 1) * 2 ^ (tbl.m n + 1) * (2 * (tbl.m n + 1) + 5) :=
    lt_of_eq_of_lt (congrArg (· + sub) (Nat.mul_comm idx2 _))
      (Nat.mul_add_lt_mul_of_lt_of_lt h2 hsub)
  have hev := h5b idx4 (lt_of_eq_of_lt (congrArg (· + csel) (Nat.mul_comm idx3 _))
    (Nat.mul_add_lt_mul_of_lt_of_lt h3 hcs))
  have hq1 : idx4 / 24 = idx3 := Nat.mul_add_div_of_lt _ hcs
  have hcs1 : idx4 % 24 = csel := mod_mul_add hcs
  have hq2 : idx3 / (2 * (tbl.m n + 1) + 5) = idx2 := Nat.mul_add_div_of_lt _ hsub
  have hsub1 : idx3 % (2 * (tbl.m n + 1) + 5) = sub := mod_mul_add hsub
  have hq3 : idx2 / 2 ^ (tbl.m n + 1) = idx1 := Nat.mul_add_div_of_lt _ hi
  have hi1 : idx2 % 2 ^ (tbl.m n + 1) = i := mod_mul_add hi
  have hst1 : idx1 / (tbl.m n + 1) = stage := Nat.mul_add_div_of_lt _ hh
  have hh1 : idx1 % (tbl.m n + 1) = h := mod_mul_add hh
  dsimp only [blk5bCl] at hev
  rwa [hcs1, hq1, hsub1, hq2, hi1, hq3, hh1, hst1] at hev

private theorem eval_adj_work_of_blk6a (tbl : LinTable) (n : ℕ) (σ : ℕ → Bool)
    (h6a : ∀ idx < tbl.blk6aSize n, (tbl.blk6aCl n idx).eval σ = true)
    {j u sub csel : ℕ} (hj : j < tbl.k) (hu : u < 2 ^ tbl.m n)
    (hsub : sub < tbl.m n + 1) (hcs : csel < 16) :
    (tbl.adjCl n j (tbl.m n) u sub csel).eval σ = true := by
  set idx1 := j * 2 ^ tbl.m n + u
  set idx2 := idx1 * (tbl.m n + 1) + sub
  set idx3 := idx2 * 16 + csel
  have h1 : idx1 < tbl.k * 2 ^ tbl.m n :=
    lt_of_eq_of_lt (congrArg (· + u) (Nat.mul_comm j _))
      (Nat.mul_add_lt_mul_of_lt_of_lt hj hu)
  have h2 : idx2 < tbl.k * 2 ^ tbl.m n * (tbl.m n + 1) :=
    lt_of_eq_of_lt (congrArg (· + sub) (Nat.mul_comm idx1 _))
      (Nat.mul_add_lt_mul_of_lt_of_lt h1 hsub)
  have hev := h6a idx3 (lt_of_eq_of_lt (congrArg (· + csel) (Nat.mul_comm idx2 _))
    (Nat.mul_add_lt_mul_of_lt_of_lt h2 hcs))
  have hq1 : idx3 / 16 = idx2 := Nat.mul_add_div_of_lt _ hcs
  have hcs1 : idx3 % 16 = csel := mod_mul_add hcs
  have hq2 : idx2 / (tbl.m n + 1) = idx1 := Nat.mul_add_div_of_lt _ hsub
  have hsub1 : idx2 % (tbl.m n + 1) = sub := mod_mul_add hsub
  have hj1 : idx1 / 2 ^ tbl.m n = j := Nat.mul_add_div_of_lt _ hu
  have hu1 : idx1 % 2 ^ tbl.m n = u := mod_mul_add hu
  dsimp only [blk6aCl] at hev
  rwa [hcs1, hq1, hsub1, hq2, hu1, hj1, ite_eq_left hj] at hev

private theorem eval_adj_in_of_blk6b (tbl : LinTable) (n : ℕ) (σ : ℕ → Bool)
    (h6b : ∀ idx < tbl.blk6bSize n, (tbl.blk6bCl n idx).eval σ = true)
    {u sub csel : ℕ} (hu : u < 2 ^ (tbl.m n + 1)) (hsub : sub < tbl.m n + 2) (hcs : csel < 16) :
    (tbl.adjCl n tbl.k (tbl.m n + 1) u sub csel).eval σ = true := by
  set idx1 := u * (tbl.m n + 1 + 1) + sub
  set idx2 := idx1 * 16 + csel
  have h1 : idx1 < 2 ^ (tbl.m n + 1) * (tbl.m n + 1 + 1) :=
    lt_of_eq_of_lt (congrArg (· + sub) (Nat.mul_comm u _))
      (Nat.mul_add_lt_mul_of_lt_of_lt hu hsub)
  have hev := h6b idx2 (lt_of_eq_of_lt (congrArg (· + csel) (Nat.mul_comm idx1 _))
    (Nat.mul_add_lt_mul_of_lt_of_lt h1 hcs))
  have hq1 : idx2 / 16 = idx1 := Nat.mul_add_div_of_lt _ hcs
  have hcs1 : idx2 % 16 = csel := mod_mul_add hcs
  have hu1 : idx1 / (tbl.m n + 1 + 1) = u := Nat.mul_add_div_of_lt _ hsub
  have hsub1 : idx1 % (tbl.m n + 1 + 1) = sub := mod_mul_add hsub
  dsimp only [blk6bCl] at hev
  rwa [hcs1, hq1, hsub1, hu1, ite_eq_left hu] at hev

private theorem eval_input_of_formula (tbl : LinTable) (x : List Bool) (σ : ℕ → Bool)
    (hsat : (tbl.formula x).eval σ = true) {p : ℕ} (hp : p < x.length) :
    σ (tbl.varIdx x.length p 8 tbl.k 0 (2 * (tbl.m x.length + 1) + 3)) = true ∧
    σ (tbl.varIdx x.length p 8 tbl.k 0 (2 * (tbl.m x.length + 1) + 4)) = x[p] := by
  have hnx := tbl.n_add_two_le_two_pow_m x.length
  have hpW : p < 2 ^ tbl.m x.length := by omega
  have hmem : ∀ sub < 2, (tbl.inputClauseAt x.length p (x.getD p false) sub).eval σ = true := by
    intro sub hsub
    have hev := (CNF.eval_eq_true_iff σ (tbl.formula x)).1 hsat
      (tbl.inputClauseAt x.length ((2 * p + sub) / 2)
        (x.getD ((2 * p + sub) / 2) false) ((2 * p + sub) % 2))
      (by
        simp only [formula, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨2 * p + sub, by omega, rfl⟩)
    rwa [show (2 * p + sub) / 2 = p by omega, show (2 * p + sub) % 2 = sub by omega] at hev
  constructor
  · have h0 := hmem 0 (by omega)
    dsimp only [inputClauseAt] at h0
    simpa only [hpW, beq_self_eq_true, ↓reduceIte, unitCl_eval_iff] using h0
  · have h1 := hmem 1 (by omega)
    dsimp only [inputClauseAt] at h1
    simp only [hpW, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, unitCl_eval_iff] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at h1
    exact h1

/-- Induction across all Bitonic sorting layers using `sortCl_sound`. -/
private theorem sort_layers_sound (tbl : LinTable) (n tape L : ℕ) (σ : ℕ → Bool)
    (htape : tape < tbl.rTape)
    (hvalid0 : ∀ i < 2 ^ L,
      (σ (tbl.varIdx n i 8 tape 0 (2 * L + 2)) = true →
        σ (tbl.varIdx n i 8 tape 0 (2 * L + 1)) = true) ∧
      (σ (tbl.varIdx n i 8 tape 0 (2 * L + 4)) = true →
        σ (tbl.varIdx n i 8 tape 0 (2 * L + 3)) = true))
    (hcl : ∀ stage < L, ∀ h < L, ∀ i < 2 ^ L, ∀ sub < 2 * L + 5, ∀ csel < 24,
      (tbl.sortCl n tape L stage h i sub csel).eval σ = true) :
    ∀ ℓ : Fin (numBitonicLayers L),
      let p := (bitonicLayerParams L)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams L).symm)
      (fun i : Fin (2 ^ L) => tbl.decodeTapeRec n tape L ℓ.succ.val i.val σ) =
        xorBitonicLayer tapeRecKey L (bitonicDir L true p.1) (p.1 - p.2)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
          (fun i : Fin (2 ^ L) => tbl.decodeTapeRec n tape L ℓ.castSucc.val i.val σ) := by
  have hinv : ∀ (ℓ : ℕ), ℓ ≤ numBitonicLayers L →
      (∀ i < 2 ^ L,
        (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 2)) = true →
          σ (tbl.varIdx n i 8 tape ℓ (2 * L + 1)) = true) ∧
        (σ (tbl.varIdx n i 8 tape ℓ (2 * L + 4)) = true →
          σ (tbl.varIdx n i 8 tape ℓ (2 * L + 3)) = true)) := by
    intro ℓ
    induction ℓ with
    | zero => intro _; exact hvalid0
    | succ ℓ ih =>
      intro hle
      have hℓ : ℓ < numBitonicLayers L := by omega
      obtain ⟨stage, h, hst, hh, heq⟩ := exists_tri_of_lt_numBitonicLayers hℓ
      have hval := ih hℓ.le
      rw [heq] at hval ⊢
      exact (tbl.sortCl_sound n tape L stage h σ htape hst hh hval
        (fun i hi sub hsub csel hcs => hcl stage hst h (by omega) i hi sub hsub csel hcs)).1
  intro ℓ
  obtain ⟨stage, h, hst, hh, heq⟩ := exists_tri_of_lt_numBitonicLayers ℓ.isLt
  have hget : (bitonicLayerParams L)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams L).symm) =
      (stage, stage - h) := by
    have htri := bitonicLayerParams_getElem_tri (m := L) hst hh
    convert htri using 2
  have hval := hinv ℓ.val ℓ.isLt.le
  dsimp only [Fin.val_succ, Fin.val_castSucc]
  have hsnd := (tbl.sortCl_sound n tape L stage h σ htape hst hh (heq ▸ hval)
    (fun i hi sub hsub csel hcs => hcl stage hst h (by omega) i hi sub hsub csel hcs)).2
  rw [← heq] at hsnd
  exact hsnd.trans (xorBitonicLayer_congr tapeRecKey
    (by rw [hget]) (by rw [hget]; exact (Nat.sub_sub_self hh).symm) (by omega) _ _)

/-- Shared soundness of the 20-clause per-bit half-adder and 3-way guarded head-step gadget
`headStepCl` (used by both `blk1_sound` and `blk2_sound`). -/
private theorem headStep_clauses_sound (tbl : LinTable) (n k : ℕ) (σ : ℕ → Bool)
    (p0 p1 incC incS decC decS : ℕ → ℕ) (stF incF decF : ℕ)
    (hinc0 : σ (incC 0) = true) (hdec0 : σ (decC 0) = true)
    (hnoInc : σ incF = true → σ (incC k) = false)
    (hnoDec : σ decF = true → σ (decC k) = false)
    (hcl : ∀ b < k, ∀ c < 20,
      (tbl.headStepCl n (p0 b) (p1 b) (incC b) (incC (b + 1)) (incS b)
        (decC b) (decC (b + 1)) (decS b) stF incF decF c).eval σ = true) :
    (σ stF = true →
      Nat.ofBits (fun b : Fin k => σ (p1 b)) = Nat.ofBits (fun b : Fin k => σ (p0 b))) ∧
    (σ incF = true →
      Nat.ofBits (fun b : Fin k => σ (p1 b)) = Nat.ofBits (fun b : Fin k => σ (p0 b)) + 1) ∧
    (σ decF = true →
      Nat.ofBits (fun b : Fin k => σ (p1 b)) + 1 = Nat.ofBits (fun b : Fin k => σ (p0 b))) := by
  have hcl' (b : ℕ) (hb : b < k) (c : ℕ) (hc : c < 20) := hcl b hb c hc
  dsimp only [headStepCl] at hcl'
  have hinc_add : Nat.ofBits (fun b : Fin k => σ (incS b)) + (σ (incC k)).toNat * 2 ^ k =
      Nat.ofBits (fun b : Fin k => σ (p0 b)) + 1 :=
    halfAdder_val_eq k (fun b => σ (p0 b)) (fun b => σ (incS b)) (fun b => σ (incC b)) hinc0
      (fun b hb => (tbl.xorCl_eval_iff n σ _ _ _).1 fun o ho => by
        have h := hcl' b hb o (by omega)
        extract_branch h)
      (fun b hb => (tbl.andCl_eval_iff n σ _ _ _).1 fun o ho => by
        have h := hcl' b hb (4 + o) (by omega)
        extract_branch h)
  have hdec_add : Nat.ofBits (fun b : Fin k => σ (decS b)) + (σ (decC k)).toNat * 2 ^ k =
      Nat.ofBits (fun b : Fin k => σ (p1 b)) + 1 :=
    halfAdder_val_eq k (fun b => σ (p1 b)) (fun b => σ (decS b)) (fun b => σ (decC b)) hdec0
      (fun b hb => (tbl.xorCl_eval_iff n σ _ _ _).1 fun o ho => by
        have h := hcl' b hb (7 + o) (by omega)
        extract_branch h)
      (fun b hb => (tbl.andCl_eval_iff n σ _ _ _).1 fun o ho => by
        have h := hcl' b hb (11 + o) (by omega)
        extract_branch h)
  refine ⟨fun hg => (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => (tbl.guardEqCl_eval_iff n σ _ _ _).1
      (fun o ho => by
        have h := hcl' b hb (14 + o) (by omega)
        extract_branch h) hg)).symm,
    fun hg => ?_, fun hg => ?_⟩
  · have hbits : Nat.ofBits (fun b : Fin k => σ (p1 b)) =
        Nat.ofBits (fun b : Fin k => σ (incS b)) :=
      (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => (tbl.guardEqCl_eval_iff n σ _ _ _).1
        (fun o ho => by
          have h := hcl' b hb (16 + o) (by omega)
          extract_branch h) hg)).symm
    rw [hnoInc hg, Bool.toNat_false, zero_mul, add_zero] at hinc_add
    omega
  · have hbits : Nat.ofBits (fun b : Fin k => σ (p0 b)) =
        Nat.ofBits (fun b : Fin k => σ (decS b)) :=
      (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => (tbl.guardEqCl_eval_iff n σ _ _ _).1
        (fun o ho => by
          have h := hcl' b hb (18 + o) (by omega)
          extract_branch h) hg)).symm
    rw [hnoDec hg, Bool.toNat_false, zero_mul, add_zero] at hdec_add
    omega

section Soundness

variable {k : ℕ} {State : Type*} [DecidableEq State]
  (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
  (e : ValidTrans ntm ≃ Fin N) (x : List Bool)

/-- Soundness of Sub-block 0 (`blk0Cl`): extracts transitions and output views. -/
private theorem blk0_sound (σ : ℕ → Bool)
    (hblk0 : ∀ idx < (ofNTM ntm c₁ c₂ N e).blk0Size x.length,
      ((ofNTM ntm c₁ c₂ N e).blk0Cl x.length idx).eval σ = true) :
    let tbl := ofNTM ntm c₁ c₂ N e
    let n := x.length
    let m := tbl.m n
    ∃ (trIdx : Fin (2 ^ m) → Fin N) (outV : Fin (2 ^ m) → Fin 3),
      (∀ (t : Fin (2 ^ m)) (a : ℕ), a < N →
        σ (tbl.varIdx n t.val 0 0 0 a) = decide (a = (trIdx t).val)) ∧
      (∀ (t : Fin (2 ^ m)) (v : ℕ), v < 3 →
        σ (tbl.varIdx n t.val 2 0 0 v) = decide (v = (outV t).val)) ∧
      (e.symm (trIdx ⟨0, Nat.two_pow_pos m⟩)).curState = some ntm.q₀ ∧
      (e.symm (trIdx ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩)).curState = none ∧
      (∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
        (e.symm (trIdx ⟨t + 1, ht⟩)).curState =
          (e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.state) ∧
      outV ⟨0, Nat.two_pow_pos m⟩ = 0 ∧
      outV ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩ = 1 ∧
      (∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
        outV ⟨t + 1, ht⟩ =
          outViewStep (outV ⟨t, Nat.lt_of_succ_lt ht⟩)
            (e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.output) := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  have hN_eq : tbl.numTr = N := rfl
  have hm_eq : tbl.m n = m := rfl
  have hper : tbl.blk0PerStep = 16 * N + N * N + 6 := by
    change N * (N + 16) + 6 = 16 * N + N * N + 6
    rw [Nat.mul_add, Nat.mul_comm N 16, Nat.add_comm (N * N)]
  have hstep_cl (t : Fin (2 ^ m)) (r : ℕ) (hr : r < tbl.blk0PerStep) :
      (tbl.blk0Cl n (t.val * tbl.blk0PerStep + r)).eval σ = true :=
    hblk0 _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt t.isLt hr)
  have htr_ex (t : Fin (2 ^ m)) : ∃ a : Fin N,
      ∀ i < N, σ (tbl.varIdx n t.val 0 0 0 i) = decide (i = a.val) :=
    ((tbl.oneHotCl_eval_iff n t.val 0 1 N (one_le_of_equivFin e) σ).1 fun idx hidx csel hcsel => by
      have hrb : idx * 5 + csel < tbl.blk0PerStep := by omega
      simpa only [blk0Cl, hN_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb,
        ite_eq_left t.isLt, ite_eq_left (show idx * 5 + csel < 5 * N by omega),
        Nat.mul_add_div_of_lt _ hcsel, mod_mul_add hcsel] using hstep_cl t (idx * 5 + csel) hrb).imp
      fun _ h => h.1
  choose trIdx htr using htr_ex
  have hout_ex (t : Fin (2 ^ m)) : ∃ v : Fin 3,
      (∀ i < 3, σ (tbl.varIdx n t.val 2 0 0 i) = decide (i = v.val)) ∧
      (t.val = 0 → v = 0) ∧ (t.val + 1 = 2 ^ m → v = 1) :=
    (blk0OutVCl_eval_iff tbl n t.val σ).1 fun c hc => by
      have hrb : 7 * N + N * N + c < tbl.blk0PerStep := by omega
      have h := hstep_cl t (7 * N + N * N + c) hrb
      dsimp only [blk0Cl] at h
      rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb, ite_eq_left t.isLt] at h
      extract_branch h
  choose outV hout hout0 houtL using hout_ex
  have htr_t (t : Fin (2 ^ m)) : σ (tbl.varIdx n t.val 0 0 0 (trIdx t).val) = true :=
    (htr t _ (trIdx t).isLt).trans (decide_eq_true rfl)
  have hout_t (t : Fin (2 ^ m)) : σ (tbl.varIdx n t.val 2 0 0 (outV t).val) = true :=
    (hout t _ (outV t).isLt).trans (decide_eq_true rfl)
  have hok_true {c b : Bool} {cl : Clause ℕ}
      (h : (if (c && !b) = true then cl else tbl.tautCl n).eval σ = true)
      (hc : c = true) (hfalse : cl.eval σ = true → False) : b = true :=
    match b, h with
    | true, _ => rfl
    | false, h =>
      absurd (by simpa only [hc, Bool.not_false, Bool.and_self, ↓reduceIte] using h) hfalse
  let tL : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩
  have h2m_pos := Nat.two_pow_pos m
  refine ⟨trIdx, outV, htr, hout, ?_, ?_, ?_, hout0 ⟨0, h2m_pos⟩ rfl,
    houtL tL (by dsimp only [tL]; omega), ?_⟩
  · have ha := (trIdx ⟨0, h2m_pos⟩).isLt
    have hrb : 5 * N + (trIdx ⟨0, h2m_pos⟩).val < tbl.blk0PerStep := by omega
    have hcl := hstep_cl ⟨0, h2m_pos⟩ (5 * N + (trIdx ⟨0, h2m_pos⟩).val) hrb
    dsimp only [blk0Cl] at hcl
    rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb, ite_eq_left h2m_pos] at hcl
    extract_branch hcl
    rw [Nat.add_sub_cancel_left] at hcl
    exact of_decide_eq_true ((show tbl.initOk.getD (trIdx ⟨0, h2m_pos⟩).val false =
        decide ((e.symm ⟨_, ha⟩).curState = some ntm.q₀) from List.getD_ofFn_of_lt _ ha false) ▸
      hok_true hcl rfl fun hev =>
        Bool.noConfusion ((htr_t ⟨0, h2m_pos⟩).symm.trans ((unitCl_eval_iff ..).1 hev)))
  · have ha := (trIdx tL).isLt
    have hrb : 6 * N + (trIdx tL).val < tbl.blk0PerStep := by omega
    have hcl := hstep_cl tL (6 * N + (trIdx tL).val) hrb
    dsimp only [blk0Cl] at hcl
    rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb, ite_eq_left tL.isLt] at hcl
    extract_branch hcl
    rw [Nat.add_sub_cancel_left] at hcl
    exact of_decide_eq_true ((show tbl.acceptOk.getD (trIdx tL).val false =
        decide ((e.symm ⟨_, ha⟩).curState = none) from List.getD_ofFn_of_lt _ ha false) ▸
      hok_true hcl (beq_iff_eq.2 (by dsimp only [tL]; omega)) fun hev =>
        Bool.noConfusion ((htr_t tL).symm.trans ((unitCl_eval_iff ..).1 hev)))
  · intro t ht
    let tF : Fin (2 ^ m) := ⟨t, Nat.lt_of_succ_lt ht⟩
    have ha := (trIdx tF).isLt
    have hb := (trIdx ⟨t + 1, ht⟩).isLt
    have hNN : (trIdx tF).val * N + (trIdx ⟨t + 1, ht⟩).val < N * N :=
      Nat.mul_comm N _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt ha hb
    have hrb : 7 * N + ((trIdx tF).val * N + (trIdx ⟨t + 1, ht⟩).val) < tbl.blk0PerStep := by omega
    have hcl := hstep_cl tF (7 * N + ((trIdx tF).val * N + (trIdx ⟨t + 1, ht⟩).val)) hrb
    dsimp only [blk0Cl] at hcl
    rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb, ite_eq_left tF.isLt] at hcl
    extract_branch hcl
    rw [Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hb,
      mod_mul_add hb] at hcl
    exact of_decide_eq_true ((ofNTM_stepStateOk_getD ntm c₁ c₂ N e ha hb) ▸
      hok_true hcl (decide_eq_true ht) fun hev => ((binCl_eval_iff ..).1 hev).elim
        (fun h => Bool.noConfusion ((htr_t tF).symm.trans h))
        (fun h => Bool.noConfusion ((htr_t ⟨t + 1, ht⟩).symm.trans h)))
  · intro t ht
    let tF : Fin (2 ^ m) := ⟨t, Nat.lt_of_succ_lt ht⟩
    have hv := (outV tF).isLt
    have ha := (trIdx tF).isLt
    have hv' := (outV ⟨t + 1, ht⟩).isLt
    have h3N : ((outV tF).val * N + (trIdx tF).val) * 3 + (outV ⟨t + 1, ht⟩).val < 9 * N := by
      have h1 : (outV tF).val * N + (trIdx tF).val < 3 * N :=
        Nat.mul_comm N _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hv ha
      omega
    have hrb : 7 * N + N * N + 6 +
        (((outV tF).val * N + (trIdx tF).val) * 3 + (outV ⟨t + 1, ht⟩).val) < tbl.blk0PerStep := by
      omega
    have hcl := hstep_cl tF
      (7 * N + N * N + 6 + (((outV tF).val * N + (trIdx tF).val) * 3 + (outV ⟨t + 1, ht⟩).val)) hrb
    dsimp only [blk0Cl] at hcl
    rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb, ite_eq_left tF.isLt] at hcl
    extract_branch hcl
    rw [Nat.add_sub_cancel_left, mod_mul_add hv', Nat.mul_add_div_of_lt _ hv', mod_mul_add ha,
      Nat.mul_add_div_of_lt _ ha] at hcl
    exact of_decide_eq_true ((ofNTM_outStepOk_getD ntm c₁ c₂ N e hv ha hv') ▸
      hok_true hcl ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true ht, decide_eq_true hv⟩) fun hev =>
        ((triCl_eval_iff ..).1 hev).elim
          (fun h => Bool.noConfusion ((hout_t tF).symm.trans h))
          (fun h => h.elim (fun h => Bool.noConfusion ((htr_t tF).symm.trans h))
            (fun h => Bool.noConfusion ((hout_t ⟨t + 1, ht⟩).symm.trans h))))

/-- Soundness of Sub-block 1 (`blk1Cl`): extracts `inPos`, `inSym` bits, and input movement. -/
private theorem blk1_sound (σ : ℕ → Bool)
    (trIdx : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) → Fin N)
    (htr : ∀ (t : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)) (a : ℕ), a < N →
      σ ((ofNTM ntm c₁ c₂ N e).varIdx x.length t.val 0 0 0 a) = decide (a = (trIdx t).val))
    (hblk1 : ∀ idx < (ofNTM ntm c₁ c₂ N e).blk1Size x.length,
      ((ofNTM ntm c₁ c₂ N e).blk1Cl x.length idx).eval σ = true) :
    let tbl := ofNTM ntm c₁ c₂ N e
    let n := x.length
    let m := tbl.m n
    ∃ inPos : Fin (2 ^ m) → Fin (n + 2),
      (∀ (t : Fin (2 ^ m)) (b : ℕ), b < m + 1 →
        σ (tbl.varIdx n t.val 3 0 0 b) = (inPos t).val.testBit b) ∧
      (∀ t : Fin (2 ^ m),
        σ (tbl.varIdx n t.val 4 0 0 3) = (optBoolBits (e.symm (trIdx t)).inSym).1 ∧
        σ (tbl.varIdx n t.val 4 0 0 4) = (optBoolBits (e.symm (trIdx t)).inSym).2) ∧
      inPos ⟨0, Nat.two_pow_pos m⟩ = 1 ∧
      ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
        inPos ⟨t + 1, ht⟩ =
          moveInputPos (inPos ⟨t, Nat.lt_of_succ_lt ht⟩)
            (e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.inputTape := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  have hN_eq : tbl.numTr = N := rfl
  have hm_eq : tbl.m n = m := rfl
  have hper : tbl.blk1PerStep n = 5 * N + 28 * (m + 1) + 24 := rfl
  have hnx : n + 2 ≤ 2 ^ m := tbl.n_add_two_le_two_pow_m n
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hstep_cl (t : Fin (2 ^ m)) (r : ℕ) (hr : r < tbl.blk1PerStep n) :
      (tbl.blk1Cl n (t.val * tbl.blk1PerStep n + r)).eval σ = true :=
    hblk1 _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt t.isLt hr)
  have hdir (t : Fin (2 ^ m)) (d : ℕ) (hd : d < 3) :
      σ (tbl.varIdx n t.val 4 0 0 d) =
        decide (signCode (e.symm (trIdx t)).action.inputTape = d) := by
    have ha := (trIdx t).isLt
    have hcl := hstep_cl t ((trIdx t).val * 3 + d) (by omega)
    dsimp only [blk1Cl] at hcl
    rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ (by omega), mod_mul_add (by omega),
      ite_eq_left t.isLt, ite_eq_left (by omega), Nat.mul_add_div_of_lt _ hd, mod_mul_add hd] at hcl
    exact (eq_of_binCl_tr_eval hcl (htr t _ ha)).trans
      (by simpa only [Fin.eta] using ofNTM_inDirOk_getD ntm c₁ c₂ N e ha hd)
  have hinSym (t : Fin (2 ^ m)) :
      σ (tbl.varIdx n t.val 4 0 0 3) = (optBoolBits (e.symm (trIdx t)).inSym).1 ∧
      σ (tbl.varIdx n t.val 4 0 0 4) = (optBoolBits (e.symm (trIdx t)).inSym).2 := by
    have ha := (trIdx t).isLt
    have h0 := hstep_cl t (3 * N + (trIdx t).val) (by omega)
    have h1 := hstep_cl t (4 * N + (trIdx t).val) (by omega)
    dsimp only [blk1Cl] at h0 h1
    rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ (by omega), mod_mul_add (by omega),
      ite_eq_left t.isLt] at h0 h1
    extract_branch h0
    extract_branch h1
    rw [Nat.add_sub_cancel_left] at h0 h1
    exact ⟨(eq_of_binCl_tr_eval h0 (htr t _ ha)).trans
        (by simpa only [tbl, ofNTM, Fin.eta] using
          List.getD_ofFn_of_lt (fun a => (optBoolBits (e.symm a).inSym).1) ha false),
      (eq_of_binCl_tr_eval h1 (htr t _ ha)).trans
        (by simpa only [tbl, ofNTM, Fin.eta] using
          List.getD_ofFn_of_lt (fun a => (optBoolBits (e.symm a).inSym).2) ha false)⟩
  let inPosNat (t : ℕ) : ℕ := Nat.ofBits fun b : Fin (m + 1) => σ (tbl.varIdx n t 3 0 0 b)
  have hbit_spec (t : Fin (2 ^ m)) (b : ℕ) (hb : b < m + 1) :=
    (blk1BitCl_eval_iff tbl n t.val b hb σ).1 fun c hc => by
      have h := hstep_cl t (5 * N + 24 + (b * 28 + c)) (by omega)
      dsimp only [blk1Cl] at h
      rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ (by omega), mod_mul_add (by omega),
        ite_eq_left t.isLt] at h
      extract_branch h
      rwa [Nat.add_sub_cancel_left, Nat.mul_add_div_of_lt _ hc, mod_mul_add hc] at h
  have hinit0 : inPosNat 0 = 1 :=
    ofBits_eq_of_testBit (Nat.one_lt_two_pow (Nat.succ_ne_zero m)) fun ⟨b, hb⟩ => by
      rw [(hbit_spec ⟨0, Nat.two_pow_pos m⟩ b hb).1 rfl]
      cases b <;> simp [Nat.testBit_succ]
  have hstep_nat (t : ℕ) (ht : t + 1 < 2 ^ m) :
      let d := signCode (e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.inputTape
      inPosNat (t + 1) =
        if d = 0 then (if inPosNat t = 0 then 0 else inPosNat t - 1)
        else if d = 1 then inPosNat t
        else (if inPosNat t = n + 1 then n + 1 else inPosNat t + 1) := by
    intro d
    let tF : Fin (2 ^ m) := ⟨t, Nat.lt_of_succ_lt ht⟩
    let v5 l s := tbl.varIdx n t 5 0 l s
    obtain ⟨hz0, hm0, hic0, hdc0, hnoI, hnoD, hd0Z, hd2M, hst1, hstF, hincF, hdecF⟩ :=
      (blk1CtrlCl_eval_iff tbl n t σ).1 fun c hc => by
        have h := hstep_cl tF (5 * N + c) (by omega)
        dsimp only [blk1Cl] at h
        rw [hN_eq, hm_eq, Nat.mul_add_div_of_lt _ (by omega), mod_mul_add (by omega),
          ite_eq_left tF.isLt] at h
        extract_branch h
    have hinZ : σ (tbl.varIdx n t 5 0 0 (tbl.m n + 1)) = decide (inPosNat t = 0) :=
      prefixAndNot_val_eq (m + 1) (fun b => σ (tbl.varIdx n t 3 0 0 b)) (fun b => σ (v5 0 b)) hz0
        fun b hb => (hbit_spec tF b hb).2.1
    have hinM : σ (tbl.varIdx n t 5 0 1 (tbl.m n + 1)) = decide (inPosNat t = n + 1) :=
      (prefixAndEq_val_eq (m + 1) (fun b => σ (tbl.varIdx n t 3 0 0 b)) (n + 1).testBit
        (fun b => σ (v5 1 b)) hm0 fun b hb => (hbit_spec tF b hb).2.2.1).trans
        (congrArg (fun k => decide (inPosNat t = k)) (ofBits_eq_of_testBit (by omega) fun _ => rfl))
    have hdir' (c : ℕ) (hc : c < 3) : σ (tbl.varIdx n t 4 0 0 c) = decide (d = c) := hdir tF c hc
    simp only [hst1, hd0Z, hd2M, hdir' 0 (by omega), hdir' 1 (by omega),
      hdir' 2 (by omega), hinZ, hinM] at hstF hincF hdecF
    obtain ⟨hstay, hinc, hdec⟩ := headStep_clauses_sound tbl n (m + 1) σ
      (fun b => tbl.varIdx n t 3 0 0 b) (fun b => tbl.varIdx n (t + 1) 3 0 0 b)
      (v5 2) (v5 3) (v5 4) (v5 5) (v5 6 0) (v5 6 1) (v5 6 2) hic0 hdc0 (hnoI ht) (hnoD ht)
      fun b hb c hc => (hbit_spec tF b hb).2.2.2 ht c hc
    have hd_lt : d < 3 := signCode_lt _
    split_ifs with hd0 h0 hd1 hm'
    · exact (hstay (hstF.trans (by simp [hd0, h0]))).trans h0
    · exact Nat.eq_sub_of_add_eq (hdec (hdecF.trans (by simp [hd0, h0])))
    · exact hstay (hstF.trans (by simp [hd1]))
    · exact (hstay (hstF.trans (by simp [show d = 2 by omega, hm']))).trans hm'
    · exact hinc (hincF.trans (by simp [show d = 2 by omega, hm']))
  have hinPos_lt : ∀ t < 2 ^ m, inPosNat t < n + 2 := fun t => Nat.rec (fun _ => hinit0 ▸ by omega)
    (fun t ih ht => by
      have := ih (by omega)
      rw [show inPosNat (t + 1) = _ from hstep_nat t ht]
      split_ifs <;> omega) t
  refine ⟨fun t => ⟨inPosNat t.val, hinPos_lt t.val t.isLt⟩,
    fun t b hb => (Nat.testBit_ofBits_lt
      (fun b : Fin (m + 1) => σ (tbl.varIdx n t.val 3 0 0 b)) b hb).symm,
    hinSym, Fin.ext hinit0, fun t ht => Fin.ext ((hstep_nat t ht).trans
      (moveInputPos_val_cases ⟨inPosNat t, hinPos_lt t (Nat.lt_of_succ_lt ht)⟩ _).symm)⟩

/-- Soundness of Sub-block 2 (`blk2Cl`): extracts `workPos` and proves `init_workPos` &
`step_workPos`. -/
private theorem blk2_sound (σ : ℕ → Bool)
    (trIdx : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) → Fin N)
    (htr : ∀ (t : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)) (a : ℕ), a < N →
      σ ((ofNTM ntm c₁ c₂ N e).varIdx x.length t.val 0 0 0 a) = decide (a = (trIdx t).val))
    (hblk2 : ∀ idx < (ofNTM ntm c₁ c₂ N e).blk2Size x.length,
      ((ofNTM ntm c₁ c₂ N e).blk2Cl x.length idx).eval σ = true) :
    let tbl := ofNTM ntm c₁ c₂ N e
    let n := x.length
    let m := tbl.m n
    let workPos : Fin k → Fin (2 ^ m) → Fin (2 ^ (m + 1)) :=
      fun j t => ⟨Nat.ofBits fun b : Fin (m + 1) => σ (tbl.varIdx n t.val 6 j.val 0 b),
        Nat.ofBits_lt_two_pow _⟩
    (∀ j : Fin k, (workPos j ⟨0, Nat.two_pow_pos m⟩).val = 2 ^ m) ∧
    ∀ (j : Fin k) (t : ℕ) (ht : t + 1 < 2 ^ m),
      ((workPos j ⟨t + 1, ht⟩).val : ℤ) =
        ((workPos j ⟨t, Nat.lt_of_succ_lt ht⟩).val : ℤ) +
          ((e.symm (trIdx ⟨t, Nat.lt_of_succ_lt ht⟩)).action.workTapes j).2 := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  have hN_eq : tbl.numTr = N := rfl
  have hk_eq : tbl.k = k := rfl
  have hm_eq : tbl.m n = m := rfl
  have hper : tbl.blk2PerStep n = 3 * N + 22 * (m + 1) + 4 := rfl
  let workPos : Fin k → Fin (2 ^ m) → Fin (2 ^ (m + 1)) :=
    fun j t => ⟨Nat.ofBits fun b : Fin (m + 1) => σ (tbl.varIdx n t.val 6 j.val 0 b),
      Nat.ofBits_lt_two_pow _⟩
  have hstep_cl : ∀ (j : Fin k) (t : Fin (2 ^ m)) (r : ℕ) (_ : r < tbl.blk2PerStep n),
      (tbl.blk2Cl n ((j.val * 2 ^ m + t.val) * tbl.blk2PerStep n + r)).eval σ = true :=
    fun j t r hr => hblk2 _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt j.isLt t.isLt) hr)
  have hjt_cond : ∀ (j : Fin k) (t : Fin (2 ^ m)),
      (decide (j.val < k) && decide (t.val < 2 ^ m)) = true := fun j t => by simp [j.isLt, t.isLt]
  have hwkDir : ∀ (j : Fin k) (t : Fin (2 ^ m)) (d : ℕ), d < 3 →
      σ (tbl.varIdx n t.val 6 j.val 1 d) =
        decide (signCode ((e.symm (trIdx t)).action.workTapes j).2 = d) := fun j t d hd => by
    have ha := (trIdx t).isLt
    have hrb : (trIdx t).val * 3 + d < tbl.blk2PerStep n := by omega
    have hcl := hstep_cl j t ((trIdx t).val * 3 + d) hrb
    dsimp only [blk2Cl] at hcl
    rw [hN_eq, hk_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb,
      Nat.mul_add_div_of_lt _ t.isLt, mod_mul_add t.isLt, ite_eq_left (hjt_cond j t),
      ite_eq_left (by omega), Nat.mul_add_div_of_lt _ hd, mod_mul_add hd] at hcl
    have hg := ofNTM_wkDirOk_getD ntm c₁ c₂ N e j.isLt ha hd
    rw [Fin.eta] at hg
    exact (eq_of_binCl_tr_eval hcl (htr t _ ha)).trans hg
  have hbit_cl (j : Fin k) (t : Fin (2 ^ m)) (b : ℕ) (hb : b < m + 1) (c : ℕ) (hc : c < 22) :
      (tbl.blk2BitCl n j.val t.val b c).eval σ = true := by
    have hrb : 3 * N + 4 + (b * 22 + c) < tbl.blk2PerStep n := by omega
    have h := hstep_cl j t (3 * N + 4 + (b * 22 + c)) hrb
    dsimp only [blk2Cl] at h
    rw [hN_eq, hk_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb,
      Nat.mul_add_div_of_lt _ t.isLt, mod_mul_add t.isLt, ite_eq_left (hjt_cond j t),
      ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      Nat.mul_add_div_of_lt _ hc, mod_mul_add hc] at h
    exact h
  constructor
  · intro j
    refine ofBits_eq_of_testBit (k := m + 1)
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)) fun ⟨b, hb⟩ => ?_
    have hcl := hbit_cl j ⟨0, Nat.two_pow_pos m⟩ b hb 0 (by omega)
    simp only [blk2BitCl, hm_eq, hb, beq_self_eq_true, ↓reduceIte, unitCl_eval_iff] at hcl
    rw [hcl, Nat.testBit_two_pow]
    exact Bool.eq_iff_iff.2 (beq_iff_eq.trans (eq_comm.trans (Iff.of_eq decide_eq_true_eq).symm))
  · intro j t ht
    let tF : Fin (2 ^ m) := ⟨t, Nat.lt_of_succ_lt ht⟩
    have h4 (c : ℕ) (hc : c < 4) : (tbl.blk2CtrlCl n j.val t c).eval σ = true := by
      have hrb : 3 * N + c < tbl.blk2PerStep n := by omega
      have h := hstep_cl j tF (3 * N + c) hrb
      dsimp only [blk2Cl] at h
      rw [hN_eq, hk_eq, hm_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb,
        Nat.mul_add_div_of_lt _ tF.isLt, mod_mul_add tF.isLt, ite_eq_left (hjt_cond j tF)] at h
      extract_branch h
    have ht' : t + 1 < 2 ^ m := ht
    obtain ⟨hstay, hinc, hdec⟩ := headStep_clauses_sound tbl n (m + 1) σ
      (fun b => tbl.varIdx n t 6 j.val 0 b) (fun b => tbl.varIdx n (t + 1) 6 j.val 0 b)
      (fun b => tbl.varIdx n t 7 j.val 0 b) (fun b => tbl.varIdx n t 7 j.val 1 b)
      (fun b => tbl.varIdx n t 7 j.val 2 b) (fun b => tbl.varIdx n t 7 j.val 3 b)
      (tbl.varIdx n t 6 j.val 1 1) (tbl.varIdx n t 6 j.val 1 2) (tbl.varIdx n t 6 j.val 1 0)
      (by simpa only [blk2CtrlCl, beq_self_eq_true, ↓reduceIte, unitCl_eval_iff] using
        h4 0 (by omega))
      (by simpa only [blk2CtrlCl, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
        unitCl_eval_iff] using h4 1 (by omega))
      (fun hg => by simpa only [blk2CtrlCl, hm_eq, Nat.reduceBEq, Bool.false_eq_true,
        beq_self_eq_true, decide_eq_true ht', Bool.true_and, ↓reduceIte, binCl_eval_iff, hg,
        Bool.true_eq_false, false_or] using h4 2 (by omega))
      (fun hg => by simpa only [blk2CtrlCl, hm_eq, Nat.reduceBEq, Bool.false_and,
        Bool.false_eq_true, beq_self_eq_true, decide_eq_true ht', Bool.true_and, ↓reduceIte,
        binCl_eval_iff, hg, Bool.true_eq_false, false_or] using h4 3 (by omega))
      fun b hb c hc => by
        have hbm : b < m + 1 := hb
        have h := hbit_cl j tF b hbm (1 + c) (by omega)
        simpa only [blk2BitCl, hm_eq, hbm, show tF.val = t from rfl,
          beq_eq_false_iff_ne.2 (by omega : 1 + c ≠ 0), Bool.false_eq_true, ht',
          Nat.add_sub_cancel_left, ↓reduceIte] using h
    cases hsign : ((e.symm (trIdx tF)).action.workTapes j).2 with
    | zero =>
      have heq := hstay (by rw [hwkDir j tF 1 (by omega), hsign]; rfl)
      change ((workPos j ⟨t + 1, ht⟩).val : ℤ) = ((workPos j tF).val : ℤ) + (0 : ℤ)
      rw [show (workPos j ⟨t + 1, ht⟩).val = (workPos j tF).val from heq, add_zero]
    | neg =>
      have h1 : (workPos j ⟨t + 1, ht⟩).val + 1 = (workPos j tF).val :=
        hdec (by rw [hwkDir j tF 0 (by omega), hsign]; rfl)
      change ((workPos j ⟨t + 1, ht⟩).val : ℤ) = ((workPos j tF).val : ℤ) + (-1 : ℤ)
      omega
    | pos =>
      have h1 : (workPos j ⟨t + 1, ht⟩).val = (workPos j tF).val + 1 :=
        hinc (by rw [hwkDir j tF 2 (by omega), hsign]; rfl)
      change ((workPos j ⟨t + 1, ht⟩).val : ℤ) = ((workPos j tF).val : ℤ) + (1 : ℤ)
      omega

/-- Soundness of Sub-block 3 (`blk3Cl`): proves `layer0` and layer-0 `optBoolBits` validity on
all `k` work tapes. -/
private theorem blk3_sound (σ : ℕ → Bool)
    (trIdx : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) → Fin N)
    (htr : ∀ (t : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)) (a : ℕ), a < N →
      σ ((ofNTM ntm c₁ c₂ N e).varIdx x.length t.val 0 0 0 a) = decide (a = (trIdx t).val))
    (hblk3 : ∀ idx < (ofNTM ntm c₁ c₂ N e).blk3Size x.length,
      ((ofNTM ntm c₁ c₂ N e).blk3Cl x.length idx).eval σ = true) :
    let tbl := ofNTM ntm c₁ c₂ N e
    let n := x.length
    let m := tbl.m n
    ∀ (j : Fin k) (t : Fin (2 ^ m)),
      (σ (tbl.varIdx n t.val 8 j.val 0 (2 * m + 2)) = true →
        σ (tbl.varIdx n t.val 8 j.val 0 (2 * m + 1)) = true) ∧
      (σ (tbl.varIdx n t.val 8 j.val 0 (2 * m + 4)) = true →
        σ (tbl.varIdx n t.val 8 j.val 0 (2 * m + 3)) = true) ∧
      tbl.decodeTapeRec n j.val m 0 t.val σ =
        ⟨⟨Nat.ofBits fun b : Fin (m + 1) => σ (tbl.varIdx n t.val 6 j.val 0 b),
          Nat.ofBits_lt_two_pow _⟩,
         t, (e.symm (trIdx t)).workSyms j, (e.symm (trIdx t)).writtenSym j⟩ := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  have hN_eq : tbl.numTr = N := rfl
  have hk_eq : tbl.k = k := rfl
  dsimp only
  intro j t
  have hstep_cl : ∀ (r : ℕ) (_ : r < tbl.blk3PerStep n),
      (tbl.blk3Cl n ((j.val * 2 ^ tbl.m n + t.val) * tbl.blk3PerStep n + r)).eval σ = true :=
    fun r hr => hblk3 _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt j.isLt t.isLt) hr)
  have htlt : t.val < 2 ^ tbl.m n := t.isLt
  have hjt_cond : (decide (j.val < k) && decide (t.val < 2 ^ tbl.m n)) = true := by
    simp [j.isLt, htlt]
  have ha := (trIdx t).isLt
  have hsym_cl : ∀ c (_ : c < 4),
      σ (tbl.varIdx n t.val 8 j.val 0 (2 * tbl.m n + 1 + c)) =
        if c = 0 then tbl.wkRead0.getD (j.val * N + (trIdx t).val) false
        else if c = 1 then tbl.wkRead1.getD (j.val * N + (trIdx t).val) false
        else if c = 2 then tbl.wkWrite0.getD (j.val * N + (trIdx t).val) false
        else tbl.wkWrite1.getD (j.val * N + (trIdx t).val) false := fun c hc => by
    have hrb : 3 * (tbl.m n + 1) + ((trIdx t).val * 4 + c) < tbl.blk3PerStep n := by
      dsimp only [blk3PerStep]
      rw [hN_eq]
      omega
    have hcl := hstep_cl (3 * (tbl.m n + 1) + ((trIdx t).val * 4 + c)) hrb
    dsimp only [blk3Cl] at hcl
    rw [hN_eq, hk_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb, Nat.mul_add_div_of_lt _ htlt,
      mod_mul_add htlt, ite_eq_left hjt_cond, ite_eq_right (by omega), Nat.add_sub_cancel_left,
      Nat.mul_add_div_of_lt _ hc, mod_mul_add hc] at hcl
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hcl
       exact eq_of_binCl_tr_eval hcl (htr t _ ha))
  have hr0 : σ (tbl.varIdx n t.val 8 j.val 0 (2 * tbl.m n + 1)) =
      (optBoolBits ((e.symm (trIdx t)).workSyms j)).1 :=
    (hsym_cl 0 (by omega)).trans (by
      simpa only [↓reduceIte, Fin.eta] using ofNTM_wkRead0_getD ntm c₁ c₂ N e j.isLt ha)
  have hr1 : σ (tbl.varIdx n t.val 8 j.val 0 (2 * tbl.m n + 2)) =
      (optBoolBits ((e.symm (trIdx t)).workSyms j)).2 :=
    (hsym_cl 1 (by omega)).trans (by
      simpa only [Nat.reduceEqDiff, ↓reduceIte, Fin.eta] using
        ofNTM_wkRead1_getD ntm c₁ c₂ N e j.isLt ha)
  have hw0 : σ (tbl.varIdx n t.val 8 j.val 0 (2 * tbl.m n + 3)) =
      (optBoolBits ((e.symm (trIdx t)).writtenSym j)).1 :=
    (hsym_cl 2 (by omega)).trans (by
      simpa only [Nat.reduceEqDiff, ↓reduceIte, Fin.eta] using
        ofNTM_wkWrite0_getD ntm c₁ c₂ N e j.isLt ha)
  have hw1 : σ (tbl.varIdx n t.val 8 j.val 0 (2 * tbl.m n + 4)) =
      (optBoolBits ((e.symm (trIdx t)).writtenSym j)).2 :=
    (hsym_cl 3 (by omega)).trans (by
      simpa only [Nat.reduceEqDiff, ↓reduceIte, Fin.eta] using
        ofNTM_wkWrite1_getD ntm c₁ c₂ N e j.isLt ha)
  refine ⟨fun h => by rw [hr0]; exact optBoolBits_valid _ (hr1 ▸ h),
    fun h => by rw [hw0]; exact optBoolBits_valid _ (hw1 ▸ h), ?_⟩
  ext
  · dsimp only [decodeTapeRec]
    refine congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => (tbl.eqCl_eval_iff n σ _ _).1 fun o ho => ?_)
    have hbm : b < tbl.m n + 1 := hb
    have hrb : b * 3 + (1 + o) < tbl.blk3PerStep n := by
      dsimp only [blk3PerStep]
      rw [hN_eq]
      omega
    have hcl := hstep_cl (b * 3 + (1 + o)) hrb
    dsimp only [blk3Cl] at hcl
    rw [hN_eq, hk_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb, Nat.mul_add_div_of_lt _ htlt,
      mod_mul_add htlt, ite_eq_left hjt_cond, ite_eq_left (by omega),
      Nat.mul_add_div_of_lt _ (by omega : 1 + o < 3), mod_mul_add (by omega : 1 + o < 3),
      ite_eq_right (by simp [beq_eq_false_iff_ne.2 (show 1 + o ≠ 0 by omega)]),
      Nat.add_sub_cancel_left] at hcl
    exact hcl
  · dsimp only [decodeTapeRec]
    refine (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => ?_)).trans
      ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt t.isLt))
    have hbm : b < tbl.m n := hb
    have hrb : b * 3 + 0 < tbl.blk3PerStep n := by
      dsimp only [blk3PerStep]
      rw [hN_eq]
      omega
    have hcl := hstep_cl (b * 3 + 0) hrb
    dsimp only [blk3Cl] at hcl
    rw [hN_eq, hk_eq, Nat.mul_add_div_of_lt _ hrb, mod_mul_add hrb, Nat.mul_add_div_of_lt _ htlt,
      mod_mul_add htlt, ite_eq_left hjt_cond, ite_eq_left (by omega),
      Nat.mul_add_div_of_lt _ (by omega : 0 < 3), mod_mul_add (by omega : 0 < 3)] at hcl
    simpa only [beq_self_eq_true, hbm, ↓reduceIte, unitCl_eval_iff] using hcl
  · dsimp only [decodeTapeRec]
    rw [hr0, hr1, decodeOptBoolBits_optBoolBits]
  · dsimp only [decodeTapeRec]
    rw [hw0, hw1, decodeOptBoolBits_optBoolBits]

/-- Soundness of Sub-block 4 (`blk4Cl`) + input unit clauses: proves `layer0_init`,
`layer0_read`, and layer-0 `optBoolBits` validity on the input sorting network. -/
private theorem blk4_sound (σ : ℕ → Bool)
    (trIdx : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) → Fin N)
    (inPos : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length) → Fin (x.length + 2))
    (hinPos_bit : ∀ (t : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length)) (b : ℕ),
      b < (ofNTM ntm c₁ c₂ N e).m x.length + 1 →
      σ ((ofNTM ntm c₁ c₂ N e).varIdx x.length t.val 3 0 0 b) = (inPos t).val.testBit b)
    (hinSym : ∀ t : Fin (2 ^ (ofNTM ntm c₁ c₂ N e).m x.length),
      σ ((ofNTM ntm c₁ c₂ N e).varIdx x.length t.val 4 0 0 3) =
        (optBoolBits (e.symm (trIdx t)).inSym).1 ∧
      σ ((ofNTM ntm c₁ c₂ N e).varIdx x.length t.val 4 0 0 4) =
        (optBoolBits (e.symm (trIdx t)).inSym).2)
    (hblk4 : ∀ idx < (ofNTM ntm c₁ c₂ N e).blk4Size x.length,
      ((ofNTM ntm c₁ c₂ N e).blk4Cl x.length idx).eval σ = true)
    (hinp : ∀ p (_ : p < x.length),
      σ ((ofNTM ntm c₁ c₂ N e).varIdx x.length p 8 k 0
          (2 * ((ofNTM ntm c₁ c₂ N e).m x.length + 1) + 3)) = true ∧
      σ ((ofNTM ntm c₁ c₂ N e).varIdx x.length p 8 k 0
          (2 * ((ofNTM ntm c₁ c₂ N e).m x.length + 1) + 4)) = x[p]) :
    let tbl := ofNTM ntm c₁ c₂ N e
    let n := x.length
    let m := tbl.m n
    (∀ i < 2 ^ (m + 1),
      (σ (tbl.varIdx n i 8 k 0 (2 * (m + 1) + 2)) = true →
        σ (tbl.varIdx n i 8 k 0 (2 * (m + 1) + 1)) = true) ∧
      (σ (tbl.varIdx n i 8 k 0 (2 * (m + 1) + 4)) = true →
        σ (tbl.varIdx n i 8 k 0 (2 * (m + 1) + 3)) = true)) ∧
    (∀ p : Fin (2 ^ m),
      tbl.decodeTapeRec n k (m + 1) 0 p.val σ =
        if hp : p.val < x.length then
          ⟨⟨p.val + 1, by rw [pow_succ, pow_succ]; have := p.isLt; omega⟩,
           ⟨0, Nat.two_pow_pos _⟩, none, some (x[p.val]'hp)⟩
        else
          ⟨⟨2 ^ (m + 1) + p.val, by rw [pow_succ, pow_succ]; have := p.isLt; omega⟩,
           ⟨0, Nat.two_pow_pos _⟩, none, none⟩) ∧
    (∀ t : Fin (2 ^ m),
      tbl.decodeTapeRec n k (m + 1) 0 (2 ^ m + t.val) σ =
        ⟨⟨(inPos t).val, by
            have h1 : (inPos t).val < n + 2 := (inPos t).isLt
            have h2 : n + 2 ≤ 2 ^ m := tbl.n_add_two_le_two_pow_m n
            rw [pow_succ, pow_succ]; omega⟩,
         ⟨t.val + 1, by rw [pow_succ]; have := t.isLt; omega⟩,
         (e.symm (trIdx t)).inSym, (e.symm (trIdx t)).inSym⟩) := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  have hk_eq : tbl.k = k := rfl
  have hm_eq : tbl.m n = m := rfl
  have hper : tbl.blk4PerStep n = 5 * (m + 2) + 14 := rfl
  have hnx : n + 2 ≤ 2 ^ m := tbl.n_add_two_le_two_pow_m n
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
  have hstep_cl (p : Fin (2 ^ m)) (r : ℕ) (hr : r < tbl.blk4PerStep n) :
      (tbl.blk4Cl n (p.val * tbl.blk4PerStep n + r)).eval σ = true :=
    hblk4 _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt p.isLt hr)
  have hbc (p : Fin (2 ^ m)) (b c : ℕ) (hb : b < m + 2) (hc : c < 5) :
      (tbl.blk4BitCl n p.val b c).eval σ = true := by
    have h := hstep_cl p (b * 5 + c) (by omega)
    dsimp only [blk4Cl] at h
    rwa [hm_eq, Nat.mul_add_div_of_lt _ (by omega), mod_mul_add (by omega), ite_eq_left p.isLt,
      ite_eq_left (by omega), Nat.mul_add_div_of_lt _ hc, mod_mul_add hc] at h
  have hsym (p : Fin (2 ^ m)) :
      σ (tbl.varIdx n p.val 8 k 0 (2 * (m + 1) + 1)) = false ∧
      σ (tbl.varIdx n p.val 8 k 0 (2 * (m + 1) + 2)) = false ∧
      (n ≤ p.val → σ (tbl.varIdx n p.val 8 k 0 (2 * (m + 1) + 3)) = false ∧
        σ (tbl.varIdx n p.val 8 k 0 (2 * (m + 1) + 4)) = false) ∧
      σ (tbl.varIdx n (2 ^ m + p.val) 8 k 0 (2 * (m + 1) + 1)) = σ (tbl.varIdx n p.val 4 0 0 3) ∧
      σ (tbl.varIdx n (2 ^ m + p.val) 8 k 0 (2 * (m + 1) + 2)) = σ (tbl.varIdx n p.val 4 0 0 4) ∧
      σ (tbl.varIdx n (2 ^ m + p.val) 8 k 0 (2 * (m + 1) + 3)) = σ (tbl.varIdx n p.val 4 0 0 3) ∧
      σ (tbl.varIdx n (2 ^ m + p.val) 8 k 0 (2 * (m + 1) + 4)) =
        σ (tbl.varIdx n p.val 4 0 0 4) := by
    have h := (blk4SymCl_eval_iff tbl n p.val σ).1 fun c hc => by
      have h := hstep_cl p (5 * (m + 2) + c) (by omega)
      dsimp only [blk4Cl] at h
      rwa [hm_eq, Nat.mul_add_div_of_lt _ (by omega), mod_mul_add (by omega), ite_eq_left p.isLt,
        ite_eq_right (by omega), Nat.add_sub_cancel_left] at h
    dsimp only at h
    rwa [hk_eq, hm_eq] at h
  refine ⟨?_, ?_, ?_⟩
  · intro i (hi : i < 2 ^ (m + 1))
    by_cases hlt : i < 2 ^ m
    · obtain ⟨_, hr1, hge, -⟩ := hsym ⟨i, hlt⟩
      refine ⟨fun h => Bool.noConfusion (hr1.symm.trans h),
        fun h => if hpn : i < n then (hinp i hpn).1
          else Bool.noConfusion ((hge (Nat.le_of_not_lt hpn)).2.symm.trans h)⟩
    · let t : Fin (2 ^ m) := ⟨i - 2 ^ m, by omega⟩
      have hi_eq : 2 ^ m + t.val = i := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
      obtain ⟨_, _, _, hr0, hr1, hw0, hw1⟩ := hsym t
      rw [hi_eq, (hinSym t).1] at hr0 hw0
      rw [hi_eq, (hinSym t).2] at hr1 hw1
      exact ⟨fun h => hr0.symm ▸ optBoolBits_valid _ (hr1 ▸ h),
        fun h => hw0.symm ▸ optBoolBits_valid _ (hw1 ▸ h)⟩
  · intro (p : Fin (2 ^ m))
    have hp := p.isLt
    obtain ⟨hr0, hr1, hge, -⟩ := hsym p
    have htime0 : Nat.ofBits (fun b : Fin (m + 1) => σ (tbl.varIdx n p.val 8 k 0 b)) = 0 :=
      ofBits_eq_of_testBit (Nat.two_pow_pos (m + 1)) fun ⟨b, hb⟩ => by
        simpa only [blk4BitCl, hk_eq, hm_eq, beq_self_eq_true, hb, ↓reduceIte, unitCl_eval_iff,
          Nat.zero_testBit] using hbc p b 0 (by omega) (by omega)
    have hpos_val : Nat.ofBits (fun b : Fin (m + 2) => σ (tbl.varIdx n p.val 8 k 0 (m + 1 + b))) =
        if p.val < n then p.val + 1 else 2 ^ (m + 1) + p.val :=
      ofBits_eq_of_testBit (by split_ifs <;> omega) fun ⟨b, hb⟩ => by
        simpa only [blk4BitCl, hk_eq, hm_eq, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true,
          ↓reduceIte, unitCl_eval_iff] using hbc p b 1 hb (by omega)
    split_ifs with hpn
    · exact TapeRec.ext (Fin.ext (hpos_val.trans (ite_eq_left hpn))) (Fin.ext htime0)
        (congrArg₂ decodeOptBoolBits hr0 hr1)
        ((congrArg₂ decodeOptBoolBits (hinp p.val hpn).1 (hinp p.val hpn).2).trans
          (by cases x[p.val] <;> rfl))
    · exact TapeRec.ext (Fin.ext (hpos_val.trans (ite_eq_right hpn))) (Fin.ext htime0)
        (congrArg₂ decodeOptBoolBits hr0 hr1)
        (congrArg₂ decodeOptBoolBits (hge (Nat.le_of_not_lt hpn)).1 (hge (Nat.le_of_not_lt hpn)).2)
  · intro (t : Fin (2 ^ m))
    obtain ⟨_, _, _, hr0, hr1, hw0, hw1⟩ := hsym t
    refine TapeRec.ext (Fin.ext ?_) (Fin.ext ?_)
      ((congrArg₂ decodeOptBoolBits (hr0.trans (hinSym t).1) (hr1.trans (hinSym t).2)).trans
        (decodeOptBoolBits_optBoolBits _))
      ((congrArg₂ decodeOptBoolBits (hw0.trans (hinSym t).1) (hw1.trans (hinSym t).2)).trans
        (decodeOptBoolBits_optBoolBits _))
    · have h1 : (inPos t).val < n + 2 := (inPos t).isLt
      refine ofBits_eq_of_testBit (k := m + 2) (v := (inPos t).val) (by omega) fun ⟨b, hb⟩ => ?_
      by_cases hbl : b < m + 1
      · rw [← hinPos_bit t b hbl]
        exact (tbl.eqCl_eval_iff n σ _ _).1 fun o ho => by
          have h := hbc t b (3 + o) hb (by omega)
          simp only [blk4BitCl, hk_eq, hm_eq, beq_iff_eq, hbl, ↓reduceIte] at h
          extract_branch h
      · obtain rfl : b = m + 1 := by omega
        have h := hbc t (m + 1) 2 (by omega) (by omega)
        simp only [blk4BitCl, hk_eq, hm_eq, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true,
          lt_irrefl, ↓reduceIte, unitCl_eval_iff] at h
        exact h.trans (Nat.testBit_lt_two_pow (show (inPos t).val < 2 ^ (m + 1) by omega)).symm
    · exact ofBits_eq_of_testBit (k := m + 1)
        (lt_of_lt_of_le (Nat.add_lt_add_right t.isLt 1) (by omega)) fun ⟨b, hb⟩ => by
          simpa only [blk4BitCl, hk_eq, hm_eq, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true,
            hb, ↓reduceIte, unitCl_eval_iff] using hbc t b 2 (by omega) (by omega)

/-- Soundness: any satisfying assignment of `(ofNTM ...).formula x` yields a valid
`BitonicTraceWitness`. -/
private theorem witness_of_satisfiable
    (hsat : ((ofNTM ntm c₁ c₂ N e).formula x).Satisfiable) :
    ∃ w : BitonicTraceWitness ntm x ((ofNTM ntm c₁ c₂ N e).m x.length),
      w.Valid ((ofNTM ntm c₁ c₂ N e).one_le_m x.length) := by
  let tbl := ofNTM ntm c₁ c₂ N e
  let n := x.length
  let m := tbl.m n
  obtain ⟨σ, hσ⟩ := hsat
  obtain ⟨h0, h1, h2, h3, h4, h5a, h5b, h6a, h6b⟩ := eval_indep_blocks tbl x σ hσ
  obtain ⟨trIdx, outV, htr, _, hinit_s, hacc_s, hstep_s, hinit_o, hacc_o, hstep_o⟩ :=
    blk0_sound ntm c₁ c₂ N e x σ h0
  obtain ⟨inPos, hinPos_bit, hinSym, hinit_ip, hstep_ip⟩ :=
    blk1_sound ntm c₁ c₂ N e x σ trIdx htr h1
  obtain ⟨hinit_wp, hstep_wp⟩ := blk2_sound ntm c₁ c₂ N e x σ trIdx htr h2
  have hblk3 := blk3_sound ntm c₁ c₂ N e x σ trIdx htr h3
  obtain ⟨hin_val0, hin_init0, hin_read0⟩ :=
    blk4_sound ntm c₁ c₂ N e x σ trIdx inPos hinPos_bit hinSym h4
      (fun _ hp => eval_input_of_formula tbl x σ hσ hp)
  let inLayer : Fin (numBitonicLayers (m + 1) + 1) → Fin (2 ^ (m + 1)) → TapeRec (m + 1) :=
    fun ℓ i => tbl.decodeTapeRec n k (m + 1) ℓ.val i.val σ
  have hin_step := sort_layers_sound tbl n k (m + 1) σ
    (by dsimp only [tbl, rTape, ofNTM]; omega)
    hin_val0 (fun _ hst _ hh _ hi _ hsub _ hcs =>
      eval_sort_in_of_blk5b tbl n σ h5b hst hh hi hsub hcs)
  obtain ⟨hin_first, hin_adj⟩ := adjCl_sound tbl n k (m + 1) σ
    (by dsimp only [tbl, rTape, ofNTM]; omega)
    (fun _ hu _ hsub _ hcs => eval_adj_in_of_blk6b tbl n σ h6b hu hsub hcs)
  have hin_valid : InputSortValid x (tbl.n_add_two_le_two_pow_m n) inPos
      (fun t => (e.symm (trIdx t)).inSym) inLayer :=
    { layer0_init := hin_init0
      layer0_read := hin_read0
      layer_step := hin_step
      sorted_first := hin_first
      sorted_adj := hin_adj }
  have hin_read : ∀ t : Fin (2 ^ m), (e.symm (trIdx t)).inSym = inputSymAt x (inPos t).val :=
    (inRead_iff_exists_inputSortValid x (tbl.n_add_two_le_two_pow_m n) inPos
      (fun t => (e.symm (trIdx t)).inSym)).2 ⟨inLayer, hin_valid⟩
  have hwk_adj := fun j : Fin k => adjCl_sound tbl n j.val m σ
    (by dsimp only [tbl, rTape, ofNTM]; have := j.isLt; omega)
    (fun _ hu _ hsub _ hcs => eval_adj_work_of_blk6a tbl n σ h6a j.isLt hu hsub hcs)
  refine ⟨{ trans := fun t => e.symm (trIdx t)
            outV := outV
            inPos := inPos
            workPos := fun j t =>
              ⟨Nat.ofBits fun b : Fin (m + 1) => σ (tbl.varIdx n t.val 6 j.val 0 b),
                Nat.ofBits_lt_two_pow _⟩
            sortLayer := fun j ℓ i => tbl.decodeTapeRec n j.val m ℓ.val i.val σ }, ?_⟩
  exact
    { init_state := hinit_s
      init_outV := hinit_o
      init_inPos := hinit_ip
      init_workPos := hinit_wp
      accept_state := hacc_s
      accept_outV := hacc_o
      step_state := hstep_s
      step_outV := hstep_o
      step_inPos := hstep_ip
      step_workPos := hstep_wp
      in_read := hin_read
      layer0 := fun j t => (hblk3 j t).2.2
      layer_step := fun j ℓ =>
        sort_layers_sound tbl n j.val m σ
          (by dsimp only [tbl, rTape, ofNTM]; have := j.isLt; omega)
          (fun i hi => ⟨(hblk3 j ⟨i, hi⟩).1, (hblk3 j ⟨i, hi⟩).2.1⟩)
          (fun _ hst _ hh _ hi _ hsub _ hcs =>
            eval_sort_work_of_blk5a tbl n σ h5a j.isLt hst hh hi hsub hcs) ℓ
      sorted_first := fun j => (hwk_adj j).1
      sorted_adj := fun j => (hwk_adj j).2 }

end Soundness

/-! ### Part 8: Main Equisatisfiability Theorems -/

/-- Exact equisatisfiability between `2 ^ m - 1`-step acceptance of `ntm` on `x` and
satisfiability of `(LinTable.ofNTM ...).formula x`. -/
theorem acceptsAtTime_iff_formula_satisfiable {k : ℕ} {State : Type*} [DecidableEq State]
    (ntm : MultiTapeNTM k Bool State) (c₁ c₂ N : ℕ)
    (e : ValidTrans ntm ≃ Fin N) (x : List Bool) :
    (∃ p : ntm.ComputationPath x,
      p.time = 2 ^ ((ofNTM ntm c₁ c₂ N e).m x.length) - 1 ∧
      p.last.Halted ∧ p.last.output = [true]) ↔
    ((ofNTM ntm c₁ c₂ N e).formula x).Satisfiable := by
  let tbl := ofNTM ntm c₁ c₂ N e
  rw [acceptsAtTime_iff_exists_bitonicTraceWitness ntm x (tbl.one_le_m x.length)]
  constructor
  · rintro ⟨w, hv⟩
    obtain ⟨inLayer, hin⟩ :=
      (inRead_iff_exists_inputSortValid x (tbl.n_add_two_le_two_pow_m x.length) w.inPos
        (fun t => (w.trans t).inSym)).1 hv.in_read
    exact satisfiable_of_witness ntm c₁ c₂ N e x w inLayer hv hin
  · exact witness_of_satisfiable ntm c₁ c₂ N e x

/-- Every clause of `tbl.formula x` has exact length `3`, so membership in `ThreeSAT` and `SAT`
coincide on `tbl.formula x`. -/
theorem formula_mem_ThreeSAT_iff_mem_SAT (tbl : LinTable) (x : List Bool) :
    tbl.formula x ∈ ThreeSAT ↔ tbl.formula x ∈ SAT :=
  ⟨fun h => h.2, fun h => ⟨fun _ hc => (tbl.length_eq_three_of_mem_formula x hc).le, h⟩⟩

end LinTable

/-- Every language `A ∈ NTIME encBits id` has a fixed finite transition table `tbl : LinTable`
such that `x ∈ A ↔ tbl.formula x ∈ ThreeSAT` for every binary input `x`. -/
theorem exists_linTable_of_mem_NTIME_id {A : Set (List Bool)} (hA : A ∈ NTIME encBits id) :
    ∃ tbl : LinTable, ∀ x : List Bool, x ∈ A ↔ tbl.formula x ∈ ThreeSAT := by
  classical
  rcases hA with ⟨c₁, c₂, k, State, hfin, ntm, hdec⟩
  have : Finite State := hfin
  have : Finite (ValidTrans ntm) := finite_validTrans ntm
  let e : ValidTrans ntm ≃ Fin (Nat.card (ValidTrans ntm)) := Finite.equivFin (ValidTrans ntm)
  refine ⟨LinTable.ofNTM ntm c₁ c₂ (Nat.card (ValidTrans ntm)) e, fun x => ?_⟩
  obtain ⟨hrun, hiff⟩ := hdec x
  simp only [encBits_apply] at hrun hiff
  have hrun_m : ntm.RunsInTime x (2 ^ ((LinTable.ofNTM ntm c₁ c₂ _ e).m x.length) - 1) :=
    hrun.mono ((LinTable.ofNTM ntm c₁ c₂ _ e).time_le_two_pow_m_sub_one x.length)
  rw [hiff, (LinTable.ofNTM ntm c₁ c₂ _ e).formula_mem_ThreeSAT_iff_mem_SAT x, mem_SAT,
    ← LinTable.acceptsAtTime_iff_formula_satisfiable ntm c₁ c₂ _ e x,
    MultiTapeNTM.accepts_iff_exists_time_eq hrun_m]
  constructor
  · rintro ⟨p, ht, hout⟩
    exact ⟨p, ht, hrun_m p ht.ge, hout⟩
  · rintro ⟨p, ht, -, hout⟩
    exact ⟨p, ht, hout⟩

end Cslib.Complexity.TimeSpace
