/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Foundations.Data.BitString.Affine
import CslibFrontier.Foundations.Data.Nat.Bits

/-!
# Affine variation of wire numbers in serialized circuits

In a bank starting at a positive multiple of `2^h`, the low `h` address
bits can vary without changing the number of bits written by `encNat`.
The operation codes, product delimiters and list delimiters preserve
coordinatewise affinity through the full circuit encoding.

## Main results

* `Cslib.Circuits.Boolean.exists_affine_bank_or` constructs De Morgan
  circuits with output equal to the disjunction of all address bits.

## References

* The wire and gate encodings are those of
  `CslibFrontier.Computability.Circuit.Encoding.Basic`. The aligned-bank
  construction is an original argument for this encoding.
-/

namespace Cslib.Circuits

open Cslib.Encoding Cslib.BitString

variable {α : Type} [Add α] {h n : ℕ}

/-- The binary wire number in a positively aligned bank is precisely the
fixed-width low address followed by the unchanged high digits. -/
private theorem encNat_aligned {k : ℕ} (hk : k ≠ 0) (u : BitString h) :
    encNat (2 ^ h * k + (equivFin h u).val) = List.ofFn u ++ encNat k := by
  have e := Cslib.ForMathlib.Nat.bits_foldr_bit_of_ne_zero (List.ofFn u) hk
  rw [Cslib.ForMathlib.Nat.foldr_bit_base, List.length_ofFn, Nat.foldr_bit_ofFn,
    ← val_equivFin_eq_sum] at e
  exact e

private inductive Word (α : Type) [Add α] : (α → List Bool) → Prop
  | nil : Word α (fun _ => [])
  | cons {b : α → Bool} {l : α → List Bool} (hb : IsAffine b) (hl : Word α l) :
      Word α (fun t => b t :: l t)

private theorem Word.const (l : List Bool) : Word α (fun _ => l) := by
  induction l with
  | nil => exact .nil
  | cons b _ ih => exact .cons (isAffine_const (BooleanRing.add_self b)) ih

private theorem Word.append {f g : α → List Bool} (hf : Word α f) (hg : Word α g) :
    Word α (fun t => f t ++ g t) := by
  induction hf with
  | nil => exact hg
  | cons hb _ ih => exact .cons hb ih

private theorem Word.frame {f : α → List Bool} (hf : Word α f) :
    Word α (fun t => delimit (f t)) := by
  induction hf with
  | nil => exact .const [false]
  | cons hb _ ih =>
    exact .cons (isAffine_const (BooleanRing.add_self true)) (.cons hb ih)

private theorem Word.ofFn {f : α → BitString h} (hf : IsAffine f) :
    Word α (fun t => List.ofFn (f t)) := by
  induction h with
  | zero => simp only [List.ofFn_zero]; exact .nil
  | succ h ih =>
    simp only [List.ofFn_succ]
    refine .cons (b := fun t => f t 0) (fun x y z => congrFun (hf x y z) 0) ?_
    exact ih (f := fun t i => f t i.succ) fun x y z =>
      funext fun i => congrFun (hf x y z) i.succ

private theorem Word.pack {f : α → List Bool} (hf : Word α f) :
    ∃ w, ∃ a : α → BitString w, IsAffine a ∧ ∀ t, f t = List.ofFn (a t) := by
  induction hf with
  | nil => exact ⟨0, fun _ => 0, isAffine_const (add_zero _), fun _ => by simp⟩
  | @cons b l hb _ ih =>
    obtain ⟨w, a, ha, ea⟩ := ih
    refine ⟨w + 1, fun t => Fin.cons (b t) (a t), ?_, fun t => ?_⟩
    · intro x y z
      funext i
      cases i using Fin.cases with
      | zero => simpa only [Pi.add_apply, Fin.cons_zero] using hb x y z
      | succ j => simpa only [Pi.add_apply, Fin.cons_succ] using congrFun (ha x y z) j
    · simp [List.ofFn_succ, ea]

namespace Boolean

/-! ### An actual circuit with one bank and a running disjunction -/

private def bank (n pad : ℕ) : (k : ℕ) → Program signature n k
  | 0 => .empty
  | k + 1 => .gate (bank n pad k) ⟨.const (decide (pad < k)), Fin.elim0⟩

private theorem bank_eval (x : BitString n) (pad : ℕ) {k : ℕ} (i : Fin k) :
    (bank n pad k).eval interpretation x i = decide (pad < i.val) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.lastCases with
    | last => rw [bank, Program.eval_gate_last]; rfl
    | cast i => rw [bank, Program.eval_gate_castSucc, ih]; rfl

private def entry (pad j : ℕ) (u : BitString h) : Fin (pad + 2 ^ h + j) :=
  ⟨pad + (equivFin h u).val, by have := (equivFin h u).isLt; omega⟩

private def acc (pad h : ℕ) : (j : ℕ) → Fin (pad + 2 ^ h + j)
  | 0 => entry pad 0 (0 : BitString h)
  | j + 1 => Fin.last (pad + 2 ^ h + j)

private def readLine (n pad j : ℕ) (u : BitString h) :
    Line signature n (pad + 2 ^ h + j) :=
  ⟨.or, fun i => if i.val = 0 then .gate (acc pad h j) else .gate (entry pad j u)⟩

private def run (n pad : ℕ) (u : ℕ → BitString h) :
    (j : ℕ) → Program signature n (pad + 2 ^ h + j)
  | 0 => bank n pad (pad + 2 ^ h)
  | j + 1 => .gate (run n pad u j) (readLine n pad j (u j))

private theorem run_entry (x : BitString n) (pad : ℕ) (u : ℕ → BitString h)
    (v : BitString h) (j : ℕ) :
    (run n pad u j).eval interpretation x (entry pad j v) =
      decide (0 < (equivFin h v).val) := by
  induction j with
  | zero =>
    rw [run]
    exact (bank_eval x pad (entry pad 0 v)).trans (by simp [entry])
  | succ j ih =>
    rw [run, show entry pad (j + 1) v = (entry pad j v).castSucc from rfl,
      Program.eval_gate_castSucc, ih]

private theorem run_acc (x : BitString n) (pad : ℕ) (u : ℕ → BitString h) (j : ℕ) :
    (run n pad u j).eval interpretation x (acc pad h j) = false ↔ ∀ i < j, u i = 0 := by
  have hv (v : BitString h) : (equivFin h v).val = 0 ↔ v = 0 := by
    have he : (equivFin h (0 : BitString h)).val = 0 := val_equivFin_false h
    exact ⟨fun e => (equivFin h).injective (Fin.ext (e.trans he.symm)), fun e => e ▸ he⟩
  induction j with
  | zero => rw [acc, run_entry, (hv 0).mpr rfl]; simp
  | succ j ih =>
    rw [run, acc]
    erw [Program.eval_gate_last]
    change ((run n pad u j).eval interpretation x (acc pad h j) ||
      (run n pad u j).eval interpretation x (entry pad j (u j))) = false ↔ _
    rw [Bool.or_eq_false_iff, Nat.forall_lt_succ_right]
    refine and_congr ih ?_
    rw [run_entry, decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero, hv]

private theorem readLine_word {pad k j : ℕ} (hk : k ≠ 0) (he : n + pad = 2 ^ h * k)
    {f : α → BitString h} (hf : IsAffine f) :
    Word α (fun t => encGate (readLine n pad j (f t)).code) := by
  change Word α (fun t => delimit (encOp .or) ++ encList encNat
    [n + (acc pad h j).val, n + (pad + (equivFin h (f t)).val)])
  simp only [encList_cons, encList_nil, List.append_nil, ← Nat.add_assoc, he,
    encNat_aligned hk]
  exact (Word.const _).append ((Word.const _).append
    ((Word.ofFn hf).append (.const _)).frame)

private theorem run_word {pad k : ℕ} (hk : k ≠ 0) (he : n + pad = 2 ^ h * k)
    (u : α → ℕ → BitString h) (hu : ∀ j, IsAffine fun t => u t j) (j : ℕ) :
    Word α (fun t => encList encGate (run n pad (u t) j).code) := by
  induction j with
  | zero => simp only [run]; exact .const _
  | succ j ih =>
    simp only [run, Program.code_gate, encList_append, encList_cons, encList_nil,
      List.append_nil]
    exact ih.append (readLine_word hk he (hu j)).frame

/-- A family of constant-output De Morgan circuits with an affine full
serialization. A bank of `2^h` gates starts at wire `2^h * k`. Each of
the `r` remaining gates reads an independently addressed entry and ORs
it into the accumulator. The all-zero address tuple is the unique tuple
giving the constant false circuit. -/
public theorem exists_affine_bank_or (n h k r : ℕ) (hk : k ≠ 0) (hn : n ≤ 2 ^ h * k) :
    ∃ c : (Fin r → BitString h) → Circuit signature n 1,
      (∀ t, (c t).size = 2 ^ h * k - n + 2 ^ h + r) ∧
      (∀ t x, (c t).eval interpretation x 0 = false ↔ t = 0) ∧
      ∃ w, ∃ a : (Fin r → BitString h) → BitString w, IsAffine a ∧
        ∀ t, encCircuit 1 ⟨n, c t⟩ = List.ofFn (a t) := by
  let pad := 2 ^ h * k - n
  let u (t : Fin r → BitString h) (j : ℕ) : BitString h :=
    if hj : j < r then t ⟨j, hj⟩ else 0
  have hu (j : ℕ) : IsAffine (fun t => u t j) := by
    intro x y z
    by_cases hj : j < r <;> simp [u, hj]
  let c (t : Fin r → BitString h) : Circuit signature n 1 :=
    ⟨run n pad (u t) r, fun _ => .gate (acc pad h r)⟩
  refine ⟨c, fun _ => rfl, fun t x => ?_, ?_⟩
  · change (run n pad (u t) r).eval interpretation x (acc pad h r) = false ↔ _
    rw [run_acc]
    exact ⟨fun e => funext fun i => by simpa [u, i.isLt] using e i i.isLt,
      fun e i hi => by simp [u, hi, e]⟩
  · apply Word.pack
    simp only [encCircuit_apply, encCode, encProd_apply, Circuit.code, c]
    exact (Word.const _).append
      ((run_word hk (Nat.add_sub_of_le hn) u hu r).frame.append (.const _))

end Boolean
end Cslib.Circuits
