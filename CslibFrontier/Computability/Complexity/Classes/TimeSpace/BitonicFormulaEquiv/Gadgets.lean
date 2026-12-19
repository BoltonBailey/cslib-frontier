/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormula
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv.Table
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Encodings, lookup context, and bidirectional 3-CNF gadget specifications

Internal Layer-A foundation for `BitonicFormulaEquiv`:
1. `SignType` / `Option Bool` encodings, bit-vector arithmetic, and the bundled `EquivCtx` lookup
   context for `LinTable.ofNTM`.
2. Interval-splitting combinators (`forall_Ico_*`) and bidirectional `*_eval_iff` specs for every
   3-CNF sub-block gadget (`headStepCl`, `blk0OutVCl`, `blk1CtrlCl`, `blk1BitCl`, `blk2CtrlCl`,
   `blk2BitCl`, `blk4BitCl`, `blk4SymCl`, `sortCmpCl`, `sortSwapCl`, `adjStepCl`).
-/

public section

namespace Cslib.Complexity.TimeSpace.BitonicEquiv

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM
open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL Cslib.Complexity
open Cslib.Complexity.TimeSpace Cslib.Complexity.TimeSpace.LinTable

/-! ### Part 1: Encodings and bit-vector arithmetic -/

/-- Encode a head movement `SignType` into `{0, 1, 2}` (`-1 ↦ 0`, `0 ↦ 1`, `+1 ↦ 2`). -/
@[expose] def signCode : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

/-- Every `signCode` lies below `3`. -/
theorem signCode_lt (s : SignType) : signCode s < 3 := by
  cases s <;> decide

/-- 2-bit encoding `(present, value)` of `Option Bool`. -/
@[expose] def optBoolBits : Option Bool → Bool × Bool
  | none => (false, false)
  | some false => (true, false)
  | some true => (true, true)

/-- Decode a 2-bit `(present, value)` pair back into `Option Bool`. -/
@[expose] def decodeOptBoolBits : Bool → Bool → Option Bool
  | false, _ => none
  | true, false => some false
  | true, true => some true

/-- Left inverse of `optBoolBits`. -/
theorem decodeOptBoolBits_optBoolBits (o : Option Bool) :
    decodeOptBoolBits (optBoolBits o).1 (optBoolBits o).2 = o := by
  rcases o with _ | _ | _ <;> rfl

/-- Reconstruct `v < 2 ^ k` from its `k` low bits. -/
theorem ofBits_eq_of_testBit {k v : ℕ} {f : Fin k → Bool} (hv : v < 2 ^ k)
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
  | zero => exact fun _ _ _ _ _ => by simp only [Nat.ofBits_zero, pow_zero, mul_one, zero_add]
  | succ k ih =>
    intro A S C hS hC
    have hih := ih (fun b => A (b + 1)) (fun b => S (b + 1)) (fun b => C (b + 1))
      (fun b hb => hS (b + 1) (Nat.succ_lt_succ hb))
      (fun b hb => hC (b + 1) (Nat.succ_lt_succ hb))
    simp only [Nat.ofBits_succ, Function.comp_def, Fin.val_succ, Fin.val_zero,
      hS 0 (Nat.succ_pos k), pow_succ, ← Nat.mul_assoc]
    rw [hC 0 (Nat.succ_pos k)] at hih
    cases hA0 : A 0 <;> cases hC0' : C 0 <;> simp_all <;> omega

/-- Prefix-AND bit-equality chain decides `Nat.ofBits A = Nat.ofBits B`. -/
theorem prefixAndEq_val_eq (k : ℕ) (A B P : ℕ → Bool)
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

/-- Prefix-AND zero-check chain decides `Nat.ofBits A = 0`. -/
theorem prefixAndNot_val_eq (k : ℕ) (A Z : ℕ → Bool)
    (hZ0 : Z 0 = true) (hZ : ∀ b < k, Z (b + 1) = (Z b && !A b)) :
    Z k = decide (Nat.ofBits (fun b : Fin k => A b) = 0) :=
  (ofBits_eq_of_testBit (Nat.two_pow_pos k) fun _ => (Nat.zero_testBit _).symm) ▸
    prefixAndEq_val_eq k A (fun _ => false) Z hZ0 fun b hb => by
      rw [hZ b hb, show (A b == false) = !A b by cases A b <;> rfl]

/-- LSB-to-MSB strict bit-comparator chain decides `Nat.ofBits A < Nat.ofBits B`. -/
theorem ltComp_val_eq (k : ℕ) (A B lt : ℕ → Bool)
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
  | zero => exact fun _ _ lt _ => by cases lt 0 <;> simp [Nat.ofBits_zero]
  | succ k ih =>
    intro A B lt hstep
    rw [ih (fun b => A (b + 1)) (fun b => B (b + 1)) (fun b => lt (b + 1))
      (fun b hb => hstep (b + 1) (Nat.succ_lt_succ hb)), hstep 0 (Nat.succ_pos k)]
    simp only [Nat.ofBits_succ, Function.comp_def, Fin.val_succ, Fin.val_zero]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    cases hA0 : A 0 <;> cases hB0 : B 0 <;> cases hL0 : lt 0 <;> simp <;> omega

/-- Carry chain for incrementing `v` by `1`. -/
@[expose] def incCarry (v : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => v.testBit b && incCarry v b

/-- When `v + 1 < 2 ^ k`, the increment carry-out is `false` and the sum bits match `v + 1`. -/
theorem incCarry_lt {k v : ℕ} (hv : v + 1 < 2 ^ k) :
    incCarry v k = false ∧ ∀ b < k, (v.testBit b ^^ incCarry v b) = (v + 1).testBit b := by
  have h := halfAdder_val_eq k v.testBit (fun b => v.testBit b ^^ incCarry v b) (incCarry v)
    rfl (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt (by omega : v < 2 ^ k)] at h
  have hlt := Nat.ofBits_lt_two_pow (fun b : Fin k => v.testBit b ^^ incCarry v b)
  cases hc : incCarry v k
  · rw [hc, Bool.toNat_false, zero_mul, add_zero] at h
    exact ⟨rfl, fun b hb => by rw [← h, Nat.testBit_ofBits_lt _ b hb]⟩
  · rw [hc, Bool.toNat_true, one_mul] at h
    omega

/-- Canonical recursive bit-comparator `lt` for two key-bit functions `A, B`. -/
@[expose] def ltBits (A B : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | b + 1 => (B b && !A b) || ((A b == B b) && ltBits A B b)

/-- Canonical prefix-AND `∀ j < b, !v.testBit j`. -/
@[expose] def prefZero (v : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => prefZero v b && !v.testBit b

/-- Canonical prefix-AND `∀ j < b, v.testBit j == w.testBit j`. -/
@[expose] def prefEq (v w : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => prefEq v w b && (v.testBit b == w.testBit b)

/-- `ltBits A B k` decides `Nat.ofBits A < Nat.ofBits B`. -/
theorem ltBits_eq_decide {k : ℕ} (A B : ℕ → Bool) :
    ltBits A B k =
      decide (Nat.ofBits (fun b : Fin k => A b) < Nat.ofBits (fun b : Fin k => B b)) :=
  ltComp_val_eq k A B (ltBits A B) rfl fun _ _ => by simp only [ltBits, Bool.and_comm]

/-- `prefZero v k` decides `v = 0` for `v < 2 ^ k`. -/
theorem prefZero_eq {k v : ℕ} (hv : v < 2 ^ k) : prefZero v k = decide (v = 0) := by
  have h := prefixAndNot_val_eq k v.testBit (prefZero v) rfl fun _ _ => rfl
  rwa [Nat.ofBits_testBit, Nat.mod_eq_of_lt hv] at h

/-- `prefEq v w k` decides `v = w` for `v, w < 2 ^ k`. -/
theorem prefEq_eq {k v w : ℕ} (hv : v < 2 ^ k) (hw : w < 2 ^ k) :
    prefEq v w k = decide (v = w) := by
  have h := prefixAndEq_val_eq k v.testBit w.testBit (prefEq v w) rfl fun _ _ => rfl
  rwa [Nat.ofBits_testBit, Nat.mod_eq_of_lt hv, Nat.ofBits_testBit, Nat.mod_eq_of_lt hw] at h

/-- Clamped input-head movement expressed by cases on `signCode dir`. -/
theorem moveInputPos_val_cases {n : ℕ} (p : Fin (n + 2)) (dir : SignType) :
    (moveInputPos p dir).val =
      if signCode dir = 0 then (if p.val = 0 then 0 else p.val - 1)
      else if signCode dir = 1 then p.val
      else (if p.val = n + 1 then n + 1 else p.val + 1) := by
  have hp := p.isLt
  have hval := val_moveInputPos_eq p dir
  cases dir <;> simp only [signCode, SignType.neg_eq_neg_one, SignType.coe_neg_one,
    SignType.zero_eq_zero, SignType.coe_zero, SignType.pos_eq_one, SignType.coe_one,
    Nat.reduceEqDiff, ↓reduceIte] at hval ⊢ <;> (try split_ifs) <;> omega

/-- Every layer coordinate `< 8` lies within `tbl.rLay n`. -/
theorem rLay_lt_of_lt_eight (tbl : LinTable) (n l : ℕ) (hl : l < 8) : l < tbl.rLay n := by
  have hm := tbl.two_le_m n
  have hmul : 5 * 5 ≤ (tbl.m n + 3) * (tbl.m n + 3) := Nat.mul_le_mul (by omega) (by omega)
  dsimp only [rLay]
  omega

/-- Completeness helper for 1-hot transition lookup clauses `binCl (tr_a, false) (v, look)`. -/
theorem eval_binCl_tr_lookup {α : Type*} {N : ℕ} (e : α ≃ Fin N)
    {σ : ℕ → Bool} {v₁ v₂ : ℕ} {tr : α} {a : ℕ} (ha : a < N) {look : Bool}
    (f : α → Bool) (hv₁ : σ v₁ = decide (a = (e tr).val)) (hv₂ : σ v₂ = f tr)
    (hlook : look = f (e.symm ⟨a, ha⟩)) :
    (binCl (v₁, false) (v₂, look)).eval σ = true := by
  rw [binCl_eval_iff, hv₁, hv₂, hlook]
  by_cases h : a = (e tr).val
  · right
    rw [show (⟨a, ha⟩ : Fin N) = e tr from Fin.ext h, Equiv.symm_apply_apply]
  · exact .inl (decide_eq_false h)

/-- Soundness helper extracting `σ v₂ = b` from a triggered 1-hot transition lookup clause. -/
theorem eq_of_binCl_tr_eval {σ : ℕ → Bool} {v₁ v₂ a : ℕ} {b : Bool}
    (hcl : (binCl (v₁, false) (v₂, b)).eval σ = true)
    (htr : σ v₁ = decide (a = a)) : σ v₂ = b := by
  simpa only [binCl_eval_iff, htr, decide_true, Bool.true_eq_false, false_or] using hcl

/-! ### Part 2: Bundled `EquivCtx` and `LinTable.ofNTM` lookup equations -/

/-- Bundled fixed-machine parameters for `BitonicFormulaEquiv` completeness and soundness. -/
structure EquivCtx (k : ℕ) (State : Type*) [DecidableEq State] where
  /-- Underlying `k`-work-tape NTM. -/
  ntm : MultiTapeNTM k Bool State
  /-- Multiplicative linear-time constant. -/
  c₁ : ℕ
  /-- Additive linear-time constant. -/
  c₂ : ℕ
  /-- Number of valid transitions. -/
  N : ℕ
  /-- Enumeration of `ValidTrans ntm`. -/
  e : ValidTrans ntm ≃ Fin N
  /-- Input bitstring. -/
  x : List Bool

namespace EquivCtx

variable {k : ℕ} {State : Type*} [DecidableEq State] (ctx : EquivCtx k State)

/-- Transition lookup table `LinTable.ofNTM` for `ctx`. -/
abbrev tbl : LinTable := LinTable.ofNTM ctx.ntm ctx.c₁ ctx.c₂ ctx.N ctx.e

/-- `1 ≤ ctx.N` (witnessed by the canonical halted self-loop transition). -/
theorem one_le_N : 1 ≤ ctx.N :=
  (ctx.e ⟨none, none, fun _ => none, ⟨0, fun _ => (none, 0), none, none⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩).pos

/-- Lookup equation for `initOk`. -/
theorem initOk_getD {a : ℕ} (ha : a < ctx.N) :
    ctx.tbl.initOk.getD a false = decide ((ctx.e.symm ⟨a, ha⟩).curState = some ctx.ntm.q₀) :=
  List.getD_ofFn_of_lt _ ha false

/-- Lookup equation for `acceptOk`. -/
theorem acceptOk_getD {a : ℕ} (ha : a < ctx.N) :
    ctx.tbl.acceptOk.getD a false = decide ((ctx.e.symm ⟨a, ha⟩).curState = none) :=
  List.getD_ofFn_of_lt _ ha false

/-- Lookup equation for `stepStateOk`. -/
theorem stepStateOk_getD {a b : ℕ} (ha : a < ctx.N) (hb : b < ctx.N) :
    ctx.tbl.stepStateOk.getD (a * ctx.N + b) false =
      decide ((ctx.e.symm ⟨b, hb⟩).curState = (ctx.e.symm ⟨a, ha⟩).action.state) := by
  simp only [tbl, ofNTM,
    List.getD_ofFn_of_lt _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt ha hb),
    Nat.mul_add_div_of_lt _ hb, Nat.mul_add_mod_of_lt hb]

/-- Lookup equation for `outStepOk`. -/
theorem outStepOk_getD {v a v' : ℕ} (hv : v < 3) (ha : a < ctx.N) (hv' : v' < 3) :
    ctx.tbl.outStepOk.getD ((v * ctx.N + a) * 3 + v') false =
      decide ((⟨v', hv'⟩ : Fin 3) = outViewStep ⟨v, hv⟩ (ctx.e.symm ⟨a, ha⟩).action.output) := by
  simp only [tbl, ofNTM, List.getD_ofFn_of_lt _ (Nat.mul_comm 3 _ ▸
      Nat.mul_add_lt_mul_of_lt_of_lt (Nat.mul_comm ctx.N v ▸ Nat.mul_add_lt_mul_of_lt_of_lt hv ha)
        hv'),
    Nat.mul_add_div_of_lt _ hv', Nat.mul_add_mod_of_lt hv',
    Nat.mul_add_div_of_lt _ ha, Nat.mul_add_mod_of_lt ha]

/-- Lookup equation for `inDirOk`. -/
theorem inDirOk_getD {a d : ℕ} (ha : a < ctx.N) (hd : d < 3) :
    ctx.tbl.inDirOk.getD (a * 3 + d) false =
      decide (signCode (ctx.e.symm ⟨a, ha⟩).action.inputTape = d) := by
  simp only [tbl, ofNTM, signCode,
    List.getD_ofFn_of_lt _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt ha hd),
    Nat.mul_add_div_of_lt _ hd, Nat.mul_add_mod_of_lt hd]
  rfl

/-- Lookup equations for `inRead0` and `inRead1`. -/
theorem inRead_getD {a : ℕ} (ha : a < ctx.N) :
    ctx.tbl.inRead0.getD a false = (optBoolBits (ctx.e.symm ⟨a, ha⟩).inSym).1 ∧
    ctx.tbl.inRead1.getD a false = (optBoolBits (ctx.e.symm ⟨a, ha⟩).inSym).2 :=
  ⟨List.getD_ofFn_of_lt _ ha false, List.getD_ofFn_of_lt _ ha false⟩

/-- Lookup equation for `wkDirOk`. -/
theorem wkDirOk_getD {j a d : ℕ} (hj : j < k) (ha : a < ctx.N) (hd : d < 3) :
    ctx.tbl.wkDirOk.getD ((j * ctx.N + a) * 3 + d) false =
      decide (signCode ((ctx.e.symm ⟨a, ha⟩).action.workTapes ⟨j, hj⟩).2 = d) := by
  simp only [tbl, ofNTM, signCode, List.getD_ofFn_of_lt _ (Nat.mul_comm 3 _ ▸
      Nat.mul_add_lt_mul_of_lt_of_lt (Nat.mul_comm ctx.N j ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ha)
        hd),
    Nat.mul_add_div_of_lt _ hd, Nat.mul_add_mod_of_lt hd,
    Nat.mul_add_div_of_lt _ ha, Nat.mul_add_mod_of_lt ha]
  rfl

/-- Lookup equations for `wkRead0` and `wkRead1`. -/
theorem wkRead_getD {j a : ℕ} (hj : j < k) (ha : a < ctx.N) :
    ctx.tbl.wkRead0.getD (j * ctx.N + a) false =
      (optBoolBits ((ctx.e.symm ⟨a, ha⟩).workSyms ⟨j, hj⟩)).1 ∧
    ctx.tbl.wkRead1.getD (j * ctx.N + a) false =
      (optBoolBits ((ctx.e.symm ⟨a, ha⟩).workSyms ⟨j, hj⟩)).2 := by
  constructor <;>
    (simp only [tbl, ofNTM, optBoolBits,
       List.getD_ofFn_of_lt _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ha),
       Nat.mul_add_div_of_lt _ ha, Nat.mul_add_mod_of_lt ha]
     rfl)

/-- Lookup equations for `wkWrite0` and `wkWrite1`. -/
theorem wkWrite_getD {j a : ℕ} (hj : j < k) (ha : a < ctx.N) :
    ctx.tbl.wkWrite0.getD (j * ctx.N + a) false =
      (optBoolBits ((ctx.e.symm ⟨a, ha⟩).writtenSym ⟨j, hj⟩)).1 ∧
    ctx.tbl.wkWrite1.getD (j * ctx.N + a) false =
      (optBoolBits ((ctx.e.symm ⟨a, ha⟩).writtenSym ⟨j, hj⟩)).2 := by
  constructor <;>
    (simp only [tbl, ofNTM, optBoolBits,
       List.getD_ofFn_of_lt _ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj ha),
       Nat.mul_add_div_of_lt _ ha, Nat.mul_add_mod_of_lt ha]
     rfl)

end EquivCtx

/-! ### Part 3: Interval-splitting clause combinators and gadget specifications -/

/-- Branch-wise clause evaluation helper for `if P then c₁ else c₂`. -/
theorem ite_eval_of {P : Prop} [Decidable P] {σ : ℕ → Bool} {c₁ c₂ : Clause ℕ}
    (h₁ : P → c₁.eval σ = true) (h₂ : ¬P → c₂.eval σ = true) :
    (if P then c₁ else c₂).eval σ = true := by
  split_ifs with h <;> first | exact h₁ h | exact h₂ h

/-- Evaluate a tautology-padded conditional clause `if P then c else tbl.tautCl n`. -/
theorem eval_ite_taut {tbl : LinTable} {n : ℕ} {σ : ℕ → Bool} {P : Prop} [Decidable P]
    {c : Clause ℕ} (h : P → c.eval σ = true) :
    (if P then c else tbl.tautCl n).eval σ = true :=
  ite_eval_of h fun _ => tbl.tautCl_eval n σ

/-- Evaluate a conjunctive tautology-padded conditional clause. -/
theorem eval_ite_and_taut {tbl : LinTable} {n : ℕ} {σ : ℕ → Bool} {P Q : Prop}
    [Decidable P] [Decidable Q] {c : Clause ℕ} (h : P → Q → c.eval σ = true) :
    (if (decide P && decide Q) = true then c else tbl.tautCl n).eval σ = true :=
  eval_ite_taut fun hpq => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpq
    exact h hpq.1 hpq.2

/-- Clause evaluation distributes over `if P then c₁ else c₂`. -/
theorem eval_ite_iff {P : Prop} [Decidable P] {σ : ℕ → Bool} {c₁ c₂ : Clause ℕ} :
    (if P then c₁ else c₂).eval σ = true ↔ if P then c₁.eval σ = true else c₂.eval σ = true := by
  split_ifs <;> rfl

private theorem binCl_imp_iff {σ : ℕ → Bool} {v₁ v₂ : ℕ} {p₁ p₂ : Bool} :
    (binCl (v₁, p₁) (v₂, p₂)).eval σ = true ↔ (σ v₁ = !p₁ → σ v₂ = p₂) := by
  rw [binCl_eval_iff]
  cases σ v₁ <;> cases p₁ <;> simp

private theorem forall_lt_iff_Ico {b : ℕ} {P : ℕ → Prop} :
    (∀ c < b, P c) ↔ ∀ c, 0 ≤ c → c < b → P c :=
  ⟨fun h c _ hc => h c hc, fun h c hc => h c (Nat.zero_le c) hc⟩

/-- Split `[a, b)` at `m ∈ [a, b]` when the body tests `c < m`. -/
theorem forall_Ico_ite_lt {a b m : ℕ} (ham : a ≤ m) (hmb : m ≤ b) {P Q : ℕ → Prop} :
    (∀ c, a ≤ c → c < b → if c < m then P c else Q c) ↔
      (∀ o < m - a, P (a + o)) ∧ ∀ c, m ≤ c → c < b → Q c :=
  ⟨fun h => ⟨fun o ho => by
      simpa only [show a + o < m by omega, ↓reduceIte] using h (a + o) (by omega) (by omega),
    fun c h1 h2 => by simpa only [show ¬(c < m) by omega, ↓reduceIte] using h c (by omega) h2⟩,
   fun ⟨hP, hQ⟩ c h1 h2 => by
     split_ifs with h
     · simpa only [Nat.add_sub_cancel' h1] using hP (c - a) (by omega)
     · exact hQ c (by omega) h2⟩

/-- Split `∀ c < b` at `m ≤ b` when the body tests `c < m`. -/
theorem forall_lt_ite_lt {b m : ℕ} (hmb : m ≤ b) {P Q : ℕ → Prop} :
    (∀ c < b, if c < m then P c else Q c) ↔
      (∀ c < m, P c) ∧ ∀ c, m ≤ c → c < b → Q c := by
  rw [forall_lt_iff_Ico, forall_Ico_ite_lt (Nat.zero_le m) hmb]
  simp only [Nat.sub_zero, Nat.zero_add]

private theorem forall_Ico_ite_and_lt {a b m : ℕ} (ham : a ≤ m) (hmb : m ≤ b) {P Q : ℕ → Prop} :
    (∀ c, a ≤ c → c < b → if a ≤ c ∧ c < m then P c else Q c) ↔
      (∀ o < m - a, P (a + o)) ∧ ∀ c, m ≤ c → c < b → Q c :=
  (forall_congr' fun _ => imp_congr_right fun h1 => imp_congr_right fun _ => by
    simp only [h1, true_and]).trans (forall_Ico_ite_lt ham hmb)

private theorem forall_Ico_ite_eq {a b : ℕ} (hab : a < b) {P : Prop} {Q : ℕ → Prop} :
    (∀ c, a ≤ c → c < b → if c = a then P else Q c) ↔
      P ∧ ∀ c, a + 1 ≤ c → c < b → Q c :=
  ⟨fun h => ⟨by simpa only [↓reduceIte] using h a le_rfl hab,
    fun c h1 h2 => by simpa only [show c ≠ a by omega, ↓reduceIte] using h c (by omega) h2⟩,
   fun ⟨hP, hQ⟩ c h1 h2 => by
     split_ifs with h <;> first | exact hP | exact hQ c (by omega) h2⟩

private theorem forall_Ico_ite_eq_and {a b : ℕ} (hab : a < b) {P : Prop} [Decidable P]
    {R : Prop} {Q : ℕ → Prop} :
    (∀ c, a ≤ c → c < b → if c = a ∧ P then R else Q c) ↔
      (if P then R else Q a) ∧ ∀ c, a + 1 ≤ c → c < b → Q c :=
  (forall_congr' fun c => imp_congr_right fun _ => imp_congr_right fun _ => by
    by_cases hca : c = a <;> simp [hca]).trans (forall_Ico_ite_eq hab)

/-- Reindex `[a, b)` as `∀ o < b - a, P (a + o)`. -/
theorem forall_Ico_shift {a b : ℕ} {P : ℕ → Prop} :
    (∀ c, a ≤ c → c < b → P c) ↔ ∀ o < b - a, P (a + o) :=
  ⟨fun h o ho => h (a + o) (by omega) (by omega),
   fun h c h1 h2 => by simpa only [Nat.add_sub_cancel' h1] using h (c - a) (by omega)⟩

private theorem forall_Ico_imp {a b : ℕ} {P : Prop} {Q : ℕ → Prop} :
    (∀ c, a ≤ c → c < b → P → Q c) ↔ (P → ∀ c, a ≤ c → c < b → Q c) :=
  ⟨fun h hp c h1 h2 => h c h1 h2 hp, fun h c h1 h2 hp => h hp c h1 h2⟩

private theorem forall_Ico_empty {a : ℕ} {P : ℕ → Prop} :
    (∀ c, a ≤ c → c < a → P c) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (lt_irrefl _)⟩

private theorem forall_Ico_imp_and_lt {a b m : ℕ} (hmb : m ≤ b) {P : ℕ → Prop} :
    (∀ c, a ≤ c → c < b → (a ≤ c ∧ c < m → P c)) ↔ ∀ o < m - a, P (a + o) :=
  ⟨fun h o ho => h (a + o) (by omega) (by omega) ⟨by omega, by omega⟩,
   fun h c h1 _ ⟨_, hcm⟩ => by simpa only [Nat.add_sub_cancel' h1] using h (c - a) (by omega)⟩

private theorem forall_Ico_imp_eq {a b : ℕ} (hab : a < b) {P : Prop} :
    (∀ c, a ≤ c → c < b → (c = a → P)) ↔ P :=
  ⟨fun h => h a le_rfl hab rfl, fun h _ _ _ _ => h⟩

section Gadgets

variable (tbl : LinTable) (n : ℕ)

local notation "vG" => tbl.varIdx n

private theorem andNotCl_eval_iff (σ : ℕ → Bool) (a b o : ℕ) :
    (∀ off < 3, (tbl.andNotCl n a b o off).eval σ = true) ↔ σ o = (σ a && !σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 3 => (tbl.andNotCl n a b o off.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, andNotCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, binCl_eval_iff,
    triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ o <;> decide

private theorem andEqBoolCl_eval_iff (σ : ℕ → Bool) (a b o : ℕ) (target : Bool) :
    (∀ off < 3, (tbl.andEqBoolCl n a b o target off).eval σ = true) ↔
      σ o = (σ a && (σ b == target)) := by
  cases target
  · rw [show (σ b == false) = !σ b by cases σ b <;> rfl]
    simpa only [andEqBoolCl, Bool.false_eq_true, ↓reduceIte] using andNotCl_eval_iff tbl n σ a b o
  · simpa only [andEqBoolCl, ↓reduceIte, beq_true] using tbl.andCl_eval_iff n σ a b o

private theorem headStepCl_taut (σ : ℕ → Bool)
    (p0 p1 incC0 incC1 incS decC0 decC1 decS stF incF decF c : ℕ) (hc : ¬c < 20) :
    (tbl.headStepCl n p0 p1 incC0 incC1 incS decC0 decC1 decS stF incF decF c).eval σ = true := by
  dsimp only [headStepCl]
  split_ifs <;> first | omega | exact tbl.tautCl_eval n σ

private theorem forall_lt_21_headStepCl_iff (σ : ℕ → Bool)
    (p0 p1 incC0 incC1 incS decC0 decC1 decS stF incF decF : ℕ) :
    (∀ c < 21, (tbl.headStepCl n p0 p1 incC0 incC1 incS decC0 decC1 decS
      stF incF decF c).eval σ = true) ↔
    (∀ c < 20, (tbl.headStepCl n p0 p1 incC0 incC1 incS decC0 decC1 decS
      stF incF decF c).eval σ = true) :=
  ⟨fun h c hc => h c (by omega), fun h c hc =>
    if h20 : c < 20 then h c h20 else headStepCl_taut tbl n σ _ _ _ _ _ _ _ _ _ _ _ c h20⟩

private theorem headStepCl_eval_iff (σ : ℕ → Bool)
    (p0 p1 incC0 incC1 incS decC0 decC1 decS stF incF decF : ℕ) :
    (∀ c < 20, (tbl.headStepCl n p0 p1 incC0 incC1 incS decC0 decC1 decS
      stF incF decF c).eval σ = true) ↔
      σ incS = (σ p0 ^^ σ incC0) ∧ σ incC1 = (σ p0 && σ incC0) ∧
      σ decS = (σ p1 ^^ σ decC0) ∧ σ decC1 = (σ p1 && σ decC0) ∧
      (σ stF = true → σ p0 = σ p1) ∧
      (σ incF = true → σ incS = σ p1) ∧
      (σ decF = true → σ decS = σ p0) := by
  simp only [headStepCl, eval_ite_iff, forall_lt_ite_lt, forall_Ico_ite_lt, forall_Ico_empty,
    Nat.reduceLeDiff, le_rfl, Nat.reduceSub, Nat.add_sub_cancel_left, and_true, Bool.not_false,
    tbl.xorCl_eval_iff, tbl.andCl_eval_iff, tbl.guardEqCl_eval_iff]

/-- Completeness of `headStepCl` for bit `b` at any clause index `c`. -/
theorem headStep_clauses_complete (b c : ℕ) (σ : ℕ → Bool)
    (v0 v1 p0 p1 incC0 incC1 incS decC0 decC1 decS stF incF decF : ℕ)
    (hp0 : σ p0 = v0.testBit b) (hp1 : σ p1 = v1.testBit b)
    (hic0 : σ incC0 = incCarry v0 b) (hic1 : σ incC1 = incCarry v0 (b + 1))
    (his : σ incS = (v0.testBit b ^^ incCarry v0 b))
    (hdc0 : σ decC0 = incCarry v1 b) (hdc1 : σ decC1 = incCarry v1 (b + 1))
    (hds : σ decS = (v1.testBit b ^^ incCarry v1 b))
    (hst : σ stF = true → v1 = v0)
    (hinc : σ incF = true → v1 = v0 + 1)
    (hdec : σ decF = true → v1 + 1 = v0) :
    (tbl.headStepCl n p0 p1 incC0 incC1 incS decC0 decC1 decS stF incF decF c).eval σ = true :=
  if hc : c < 20 then
    (headStepCl_eval_iff tbl n σ _ _ _ _ _ _ _ _ _ _ _).2
      ⟨by rw [hp0, hic0, his], by rw [hp0, hic0, hic1, incCarry], by rw [hp1, hdc0, hds],
       by rw [hp1, hdc0, hdc1, incCarry], fun hg => by rw [hp0, hp1, hst hg],
       fun hg => his.trans
         (((incCarry_lt (k := b + v0 + 2) (lt_trans (by omega) Nat.lt_two_pow_self)).2 b
           (by omega)).trans ((congrArg (·.testBit b) (hinc hg)).symm.trans hp1.symm)),
       fun hg => hds.trans
         (((incCarry_lt (k := b + v1 + 2) (lt_trans (by omega) Nat.lt_two_pow_self)).2 b
           (by omega)).trans ((congrArg (·.testBit b) (hdec hg)).trans hp0.symm))⟩ c hc
  else headStepCl_taut tbl n σ _ _ _ _ _ _ _ _ _ _ _ c hc

/-- Soundness of the `k`-bit `headStepCl` chain across all bits `b < k`. -/
theorem headStep_clauses_sound (k : ℕ) (σ : ℕ → Bool)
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
  have hbSpec (b : ℕ) (hb : b < k) :=
    (headStepCl_eval_iff tbl n σ _ _ _ _ _ _ _ _ _ _ _).1 (hcl b hb)
  have hinc_add := halfAdder_val_eq k (fun b => σ (p0 b)) (fun b => σ (incS b))
    (fun b => σ (incC b)) hinc0 (fun b hb => (hbSpec b hb).1) (fun b hb => (hbSpec b hb).2.1)
  have hdec_add := halfAdder_val_eq k (fun b => σ (p1 b)) (fun b => σ (decS b))
    (fun b => σ (decC b)) hdec0 (fun b hb => (hbSpec b hb).2.2.1)
    (fun b hb => (hbSpec b hb).2.2.2.1)
  refine ⟨fun hg => (congrArg Nat.ofBits (funext fun ⟨b, hb⟩ => (hbSpec b hb).2.2.2.2.1 hg)).symm,
    fun hg => by
      simpa only [hnoInc hg, Bool.toNat_false, zero_mul, add_zero,
        congrArg Nat.ofBits (funext fun b : Fin k => (hbSpec b.val b.isLt).2.2.2.2.2.1 hg)] using
        hinc_add,
    fun hg => by
      simpa only [hnoDec hg, Bool.toNat_false, zero_mul, add_zero,
        congrArg Nat.ofBits (funext fun b : Fin k => (hbSpec b.val b.isLt).2.2.2.2.2.2 hg)] using
        hdec_add.symm⟩

/-- Bidirectional specification of the 6 `outV` 1-hot / boundary clauses `blk0OutVCl`. -/
theorem blk0OutVCl_eval_iff (t : ℕ) (σ : ℕ → Bool) :
    (∀ c < 6, (tbl.blk0OutVCl n t c).eval σ = true) ↔
      ∃ v : Fin 3,
        (∀ i < 3, σ (tbl.varIdx n t 2 0 0 i) = decide (i = v.val)) ∧
        (t = 0 → v = 0) ∧ (t + 1 = 2 ^ tbl.m n → v = 1) := by
  rw [← Fin.forall_iff (p := fun c : Fin 6 => (tbl.blk0OutVCl n t c.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, blk0OutVCl, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, Bool.false_and,
    Bool.true_and, ↓reduceIte, eval_ite_iff, triCl_eval_iff, binCl_eval_iff, unitCl_eval_iff,
    tbl.tautCl_eval, ite_true_right, beq_iff_eq, Nat.reduceEqDiff]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have h1hot (f : ℕ → Bool) (v : Fin 3) (h0' : f 0 = decide (0 = v.val))
        (h1' : f 1 = decide (1 = v.val)) (h2' : f 2 = decide (2 = v.val)) :
        ∀ i < 3, f i = decide (i = v.val) := fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption
    obtain ⟨v, hv⟩ : ∃ v : Fin 3, ∀ i < 3, σ (tbl.varIdx n t 2 0 0 i) = decide (i = v.val) := by
      rcases v0 : σ (tbl.varIdx n t 2 0 0 0) with _ | _ <;>
      rcases v1 : σ (tbl.varIdx n t 2 0 0 1) with _ | _ <;>
      rcases v2 : σ (tbl.varIdx n t 2 0 0 2) with _ | _ <;>
      simp_all only [Bool.false_eq_true, Bool.true_eq_false, or_self, or_false, false_or]
      · exact ⟨2, h1hot _ 2 v0 v1 v2⟩
      · exact ⟨1, h1hot _ 1 v0 v1 v2⟩
      · exact ⟨0, h1hot _ 0 v0 v1 v2⟩
    exact ⟨v, hv,
      fun ht0 => Fin.ext (of_decide_eq_true ((hv 0 (by omega)).symm.trans (h4 ht0))).symm,
      fun htl => Fin.ext (of_decide_eq_true ((hv 1 (by omega)).symm.trans (h5 htl))).symm⟩
  · rintro ⟨v, hv, h0, h1⟩
    have hvlt := v.isLt
    simp only [hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), decide_eq_true_eq,
      decide_eq_false_iff_not]
    exact ⟨by omega, by omega, by omega, by omega,
      fun ht => (congrArg Fin.val (h0 ht)).symm, fun ht => (congrArg Fin.val (h1 ht)).symm⟩

/-- Bidirectional specification of the 24 control/carry/overflow clauses `blk1CtrlCl`. -/
theorem blk1CtrlCl_eval_iff (t : ℕ) (σ : ℕ → Bool) :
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
  rw [forall_lt_iff_Ico]
  simp only [blk1CtrlCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, eval_ite_iff,
    forall_Ico_ite_eq, forall_Ico_ite_eq_and, forall_Ico_ite_and_lt, Nat.reduceLT, Nat.reduceAdd,
    Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, Nat.add_sub_cancel_left, false_and,
    ↓reduceIte, unitCl_eval_iff, binCl_imp_iff, Bool.not_false, tbl.andCl_eval_iff,
    tbl.orCl_eval_iff, andNotCl_eval_iff]
  simp only [forall_Ico_shift, Nat.reduceSub, Nat.add_sub_cancel_left, andNotCl_eval_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, htail⟩
    exact ⟨h0, h1, h2, h3, fun ht => by simpa [ht] using h4, fun ht => by simpa [ht] using h5,
      htail⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, htail⟩
    have hand0 := (andNotCl_eval_iff tbl n σ _ _ _).2 htail.2.2.2.2.2 0 (by omega)
    exact ⟨h0, h1, h2, h3, by split_ifs with ht <;> first | exact h4 ht | exact hand0,
      by split_ifs with ht <;> first | exact h5 ht | exact hand0, htail⟩

/-- Bidirectional specification of the 28 per-bit input-head clauses `blk1BitCl`. -/
theorem blk1BitCl_eval_iff (t b : ℕ) (hb : b < tbl.m n + 1) (σ : ℕ → Bool) :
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
  rw [forall_lt_iff_Ico]
  simp only [blk1BitCl, hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    eval_ite_iff, forall_Ico_ite_eq, forall_Ico_ite_and_lt, Nat.reduceLT, Nat.reduceAdd,
    Nat.reduceLeDiff, Nat.reduceSub, Nat.add_sub_cancel_left, tbl.tautCl_eval, ite_true_right,
    unitCl_eval_iff, andNotCl_eval_iff, andEqBoolCl_eval_iff, forall_Ico_imp]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  simp only [forall_Ico_shift, Nat.reduceSub, Nat.add_sub_cancel_left,
    forall_lt_21_headStepCl_iff]

/-- Bidirectional specification of the 4 work-tape carry/overflow clauses `blk2CtrlCl`. -/
theorem blk2CtrlCl_eval_iff (j t : ℕ) (σ : ℕ → Bool) :
    (∀ c < 4, (tbl.blk2CtrlCl n j t c).eval σ = true) ↔
      let m := tbl.m n
      σ (vG t 7 j 0 0) = true ∧ σ (vG t 7 j 2 0) = true ∧
      (t + 1 < 2 ^ m → σ (vG t 6 j 1 2) = true → σ (vG t 7 j 0 (m + 1)) = false) ∧
      (t + 1 < 2 ^ m → σ (vG t 6 j 1 0) = true → σ (vG t 7 j 2 (m + 1)) = false) := by
  rw [← Fin.forall_iff (p := fun c : Fin 4 => (tbl.blk2CtrlCl n j t c.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, blk2CtrlCl, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, Bool.false_and,
    Bool.true_and, ↓reduceIte, eval_ite_iff, unitCl_eval_iff, tbl.tautCl_eval, ite_true_right,
    decide_eq_true_eq, binCl_imp_iff, Bool.not_false]

/-- Bidirectional specification of the 22 per-bit work-head clauses `blk2BitCl`. -/
theorem blk2BitCl_eval_iff (j t b : ℕ) (hb : b < tbl.m n + 1) (σ : ℕ → Bool) :
    (∀ c < 22, (tbl.blk2BitCl n j t b c).eval σ = true) ↔
      let wp0 := vG t 6 j 0 b
      let wp1 := vG (t + 1) 6 j 0 b
      (t = 0 → σ wp0 = (b == tbl.m n)) ∧
      (t + 1 < 2 ^ tbl.m n → ∀ c < 20,
        (tbl.headStepCl n wp0 wp1 (vG t 7 j 0 b) (vG t 7 j 0 (b + 1)) (vG t 7 j 1 b)
          (vG t 7 j 2 b) (vG t 7 j 2 (b + 1)) (vG t 7 j 3 b)
          (vG t 6 j 1 1) (vG t 6 j 1 2) (vG t 6 j 1 0) c).eval σ = true) := by
  rw [forall_lt_iff_Ico]
  simp only [blk2BitCl, hb, ↓reduceIte, beq_iff_eq, eval_ite_iff, forall_Ico_ite_eq,
    Nat.reduceLT, Nat.reduceAdd, tbl.tautCl_eval, ite_true_right, unitCl_eval_iff, forall_Ico_imp]
  refine and_congr_right fun _ => imp_congr_right fun _ => ?_
  simp only [forall_Ico_shift, Nat.reduceSub, Nat.add_sub_cancel_left,
    forall_lt_21_headStepCl_iff]

/-- Bidirectional specification of the 5 per-bit input-tape layer-0 clauses `blk4BitCl`. -/
theorem blk4BitCl_eval_iff (p b : ℕ) (σ : ℕ → Bool) :
    (∀ c < 5, (tbl.blk4BitCl n p b c).eval σ = true) ↔
      let W := 2 ^ tbl.m n
      let L := tbl.m n + 1
      (b < L → σ (vG p 8 tbl.k 0 b) = false) ∧
      σ (vG p 8 tbl.k 0 (L + b)) = (if p < n then p + 1 else 2 ^ L + p).testBit b ∧
      (b < L → σ (vG (W + p) 8 tbl.k 0 b) = (p + 1).testBit b) ∧
      (¬b < L → σ (vG (W + p) 8 tbl.k 0 (L + L)) = false) ∧
      (b < L → σ (vG (W + p) 8 tbl.k 0 (L + b)) = σ (vG p 3 0 0 b)) := by
  rw [forall_lt_iff_Ico]
  simp only [blk4BitCl, beq_iff_eq, eval_ite_iff, forall_Ico_ite_eq, Nat.reduceLT, Nat.reduceAdd,
    tbl.tautCl_eval, ite_true_right, unitCl_eval_iff, forall_Ico_imp]
  simp only [ite_prop_iff_and, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => imp_congr_right fun _ => ?_
  simp only [forall_Ico_shift, Nat.reduceSub, Nat.add_sub_cancel_left, tbl.eqCl_eval_iff]

/-- Bidirectional specification of the 14 input-tape layer-0 symbol clauses `blk4SymCl`. -/
theorem blk4SymCl_eval_iff (p : ℕ) (σ : ℕ → Bool) :
    (∀ c < 14, (tbl.blk4SymCl n p c).eval σ = true) ↔
      let W := 2 ^ tbl.m n
      let L := tbl.m n + 1
      let inS0 := vG p 4 0 0 3
      let inS1 := vG p 4 0 0 4
      σ (vG p 8 tbl.k 0 (2 * L + 1)) = false ∧
      σ (vG p 8 tbl.k 0 (2 * L + 2)) = false ∧
      (n ≤ p → σ (vG p 8 tbl.k 0 (2 * L + 3)) = false ∧ σ (vG p 8 tbl.k 0 (2 * L + 4)) = false) ∧
      σ (vG (W + p) 8 tbl.k 0 (2 * L + 1)) = σ inS0 ∧
      σ (vG (W + p) 8 tbl.k 0 (2 * L + 2)) = σ inS1 ∧
      σ (vG (W + p) 8 tbl.k 0 (2 * L + 3)) = σ inS0 ∧
      σ (vG (W + p) 8 tbl.k 0 (2 * L + 4)) = σ inS1 := by
  rw [forall_lt_iff_Ico]
  simp only [blk4SymCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, eval_ite_iff,
    forall_Ico_ite_eq, forall_Ico_ite_and_lt, forall_Ico_imp_and_lt, Nat.reduceLT, Nat.reduceAdd,
    Nat.reduceLeDiff, Nat.reduceSub, Nat.add_sub_cancel_left, tbl.tautCl_eval, ite_true_right,
    unitCl_eval_iff, tbl.eqCl_eval_iff, imp_and, and_assoc]

/-- Bidirectional specification of the 13 comparator-prefix clauses `sortCmpCl`. -/
theorem sortCmpCl_eval_iff (tape L ℓ i p sub : ℕ) (σ : ℕ → Bool) :
    (∀ c < 13, (tbl.sortCmpCl n tape L ℓ i p sub c).eval σ = true) ↔
      let a := σ (vG p 8 tape ℓ sub)
      let b := σ (vG i 8 tape ℓ sub)
      let eqv := σ (vG i 10 tape ℓ sub)
      let ltS := σ (vG i 11 tape ℓ sub)
      let eqL := σ (vG i 11 tape ℓ (2 * L + 1 + sub))
      let lt0 := σ (vG i 9 tape ℓ sub)
      let lt1 := σ (vG i 9 tape ℓ (sub + 1))
      eqv = (a == b) ∧ ltS = (b && !a) ∧ eqL = (eqv && lt0) ∧ lt1 = (ltS || eqL) := by
  simp only [sortCmpCl, eval_ite_iff, forall_lt_ite_lt, forall_Ico_ite_lt,
    Nat.reduceLeDiff, Nat.reduceSub, Nat.add_sub_cancel_left,
    tbl.xnorCl_eval_iff, andNotCl_eval_iff, tbl.andCl_eval_iff]
  simp only [forall_Ico_shift, Nat.reduceSub, Nat.add_sub_cancel_left, tbl.orCl_eval_iff]

/-- Bidirectional specification of the 8 conditional-swap clauses `sortSwapCl`. -/
theorem sortSwapCl_eval_iff (tape ℓ i p sw sub : ℕ) (σ : ℕ → Bool) :
    (∀ c < 8, (tbl.sortSwapCl n tape ℓ i p sw sub c).eval σ = true) ↔
      σ (vG i 8 tape (ℓ + 1) sub) =
        (if σ sw then σ (vG p 8 tape ℓ sub) else σ (vG i 8 tape ℓ sub)) ∧
      σ (vG p 8 tape (ℓ + 1) sub) =
        (if σ sw then σ (vG i 8 tape ℓ sub) else σ (vG p 8 tape ℓ sub)) := by
  simp only [sortSwapCl, eval_ite_iff, forall_lt_ite_lt, forall_Ico_ite_lt, forall_Ico_empty,
    Nat.reduceLeDiff, le_rfl, Nat.reduceSub, Nat.add_sub_cancel_left, and_true,
    tbl.guardEqCl_eval_iff]
  cases σ sw <;> simp

/-- Bidirectional specification of the 14 sorted-adjacency step clauses `adjStepCl`
(`2 ≤ c < 16`). -/
theorem adjStepCl_eval_iff (tape L u sub : ℕ) (σ : ℕ → Bool) :
    (∀ c, 2 ≤ c → c < 16 → (tbl.adjStepCl n tape L u sub c).eval σ = true) ↔
      let Llast := L * (L + 1) / 2
      let same := σ (vG u 12 tape 1 (L + 1))
      (sub = 0 → σ (vG u 12 tape 1 0) = true) ∧
      σ (vG u 12 tape 0 sub) =
        (σ (vG u 8 tape Llast (L + sub)) == σ (vG (u + 1) 8 tape Llast (L + sub))) ∧
      σ (vG u 12 tape 1 (sub + 1)) = (σ (vG u 12 tape 1 sub) && σ (vG u 12 tape 0 sub)) ∧
      (sub = 0 →
        (same = true →
          σ (vG (u + 1) 8 tape Llast (2 * L + 1)) = σ (vG u 8 tape Llast (2 * L + 3)) ∧
          σ (vG (u + 1) 8 tape Llast (2 * L + 2)) = σ (vG u 8 tape Llast (2 * L + 4))) ∧
        (same = false →
          σ (vG (u + 1) 8 tape Llast (2 * L + 1)) = false ∧
          σ (vG (u + 1) 8 tape Llast (2 * L + 2)) = false)) := by
  simp only [adjStepCl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, eval_ite_iff,
    forall_Ico_ite_eq, forall_Ico_ite_and_lt, Nat.reduceLT, Nat.reduceAdd, Nat.reduceLeDiff,
    Nat.reduceSub, Nat.add_sub_cancel_left, tbl.tautCl_eval, ite_true_right, unitCl_eval_iff,
    tbl.xnorCl_eval_iff, tbl.andCl_eval_iff, forall_Ico_imp]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  simp only [forall_Ico_imp_eq, Nat.reduceLT, Bool.not_false, Bool.not_true, tbl.guardEqCl_eval_iff,
    binCl_imp_iff, imp_and, and_assoc]

end Gadgets

end Cslib.Complexity.TimeSpace.BitonicEquiv
