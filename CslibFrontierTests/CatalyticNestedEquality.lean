/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Computability.Catalytic.VertexEqualitySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.InputBit

/-!
# The equality tree over a word in logarithmic space

The inner nodes `1, …, n - 1` of a heap over a word of length `n` test whether the values of their
children `2 k` and `2 k + 1` are equal: the value of the node `k` is `k` if they are and `0`
otherwise. The leaves `n, …, 2 n - 1` hold the bits of the word. Values have `Θ(log n)` bits and
the depth is `Θ(log n)`, so that a recursion which stores a value at every level takes space
`Θ(log² n)`. `Cslib.Catalytic.nestedVertexEq_inSpace` evaluates the root in space `O(log n)`.
-/

namespace CslibFrontierTests.CatalyticNestedEquality

open Turing MultiTapeTM ComputableInSpace Cslib.Catalytic

/-- The value of a node of the equality tree over a word. -/
def value (w : List Bool) (k : ℕ) : ℕ :=
  if _h : 0 < k ∧ k < w.length then
    if value w (2 * k) = value w (2 * k + 1) then k else 0
  else if w.getD (k - w.length) false then 1 else 0
termination_by w.length - k

def leaf (q : ℕ × List Bool) : Option ℕ :=
  if q.1 < q.2.length then none
  else some (if q.2[q.1 - q.2.length]?.getD false then 1 else 0)

def enter (q : (Bool × ℕ) × List Bool) : ℕ := 2 * q.1.2 + if q.1.1 then 1 else 0

def leave (q : (Bool × ℕ) × List Bool) : ℕ := q.1.2 / 2

def branch (q : (Bool × ℕ) × List Bool) : ℕ := if q.1.1 then q.1.2 else 0

/-- The equality tree over a word of length `n` is evaluated in space `O(log n)`. -/
example : ComputableInSpace (fun w => value w 1) encBits encNat
    fun w => Nat.log2 w.length := by
  let S (w : List Bool) : ℕ := Nat.log2 w.length + 3
  have hlog : ComputableInSpace (fun w : List Bool => Nat.log2 w.length + 1) encBits encNat S :=
    budget_natSucc (log2BitsLength.mono_le fun w => by dsimp only [S, encBits_apply]; omega)
  have hctx {ρ : Type} (encR : ρ ↪ List Bool) : CoversContext encR encBits
      fun q : ρ × List Bool => (encR q.1).length + S q.2 :=
    .of_le fun q => by dsimp only [S, encBits_apply]; omega
  have hN : ComputableInSpace (fun q : ℕ × List Bool => q.2.length) (encPair encNat encBits) encNat
      fun q => (encNat q.1).length + S q.2 :=
    budget_inputLength (hctx encNat)
  have hk := budget_registers (hctx encNat)
  have hbit := budget_inputBit (budget_natSub hk hN) (hctx encNat)
  have hregs := budget_registers (hctx (encPair encBool encNat))
  have h := nestedVertexEq_inSpace (encA := encBits) (encK := encNat) (S := S)
    (n := fun w => Nat.log2 w.length + 1)
    (leaf := leaf) (enter := enter) (leave := leave) (branch := branch) (value := value)
    (height := fun w k => (2 * w.length).size - k.size)
    (Valid := fun w k => 0 < k ∧ k < 2 * w.length + 2) (k₀ := fun _ => 1) hlog
    (fun w => by dsimp only [S]; omega)
    (budget_const 1)
    ((budget_ite (budget_natLt hk hN) (budget_const none)
      (budget_optionSome (budget_ite (budget_optionGetD false hbit)
        (budget_const (encB := encNat) 1) (budget_const 0)))).of_enc_eq fun q => by
        by_cases h : q.1 < q.2.length
        · simp [leaf, h]
        · simp only [leaf, h, decide_false, Bool.false_eq_true, ↓reduceIte]
          rfl)
    (budget_natAdd (budget_natMul (budget_const 2) hregs.snd')
      (budget_ite hregs.fst' (budget_const 1) (budget_const 0)))
    (budget_natDiv hregs.snd' (budget_const 2))
    (budget_ite hregs.fst' hregs.snd' (budget_const 0))
    (fun w => by simp)
    (fun w k b hk hl => by
      have hlt : k < w.length := by
        by_contra hge
        simp [leaf, hge] at hl
      have hsize : (2 * k + if b then 1 else 0).size = k.size + 1 := by
        have h := Nat.size_bit (b := b) (n := k) (by
          cases b <;> simp only [Nat.bit, Bool.cond_true, Bool.cond_false] <;> omega)
        rw [← Nat.succ_eq_add_one, ← h]
        congr 1
        cases b <;> simp [Nat.bit]
      have hk' : k.size + 1 ≤ (2 * w.length).size := by
        rw [← hsize]
        exact Nat.size_le_size (by split <;> omega)
      refine ⟨⟨by dsimp only [enter]; omega, by dsimp only [enter]; split <;> omega⟩, ?_, ?_⟩
      · dsimp only [enter]
        rw [hsize]
        omega
      · dsimp only [enter, leave]
        split <;> omega)
    (fun w k hk => by
      rw [length_encNat_eq_size, Nat.size_le]
      have h := Nat.lt_log2_self (n := w.length)
      calc k < 2 * w.length + 2 := hk.2
        _ ≤ 2 ^ (Nat.log2 w.length + 1 + 1) := by rw [pow_succ _ (_ + 1)]; omega
        _ ≤ 2 ^ S w := Nat.pow_le_pow_right (by norm_num) (by dsimp only [S]; omega))
    (fun w k hk => by
      constructor
      · have h := Nat.lt_log2_self (n := w.length)
        have h1 := Nat.one_lt_two_pow (n := Nat.log2 w.length + 1) (by omega)
        rw [value]
        split_ifs <;> omega
      · rw [value]
        by_cases hlt : k < w.length
        · simp [leaf, hlt, hk.1, branch, enter]
        · simp [leaf, hlt, List.getD_eq_getElem?_getD])
  refine h.weaken ⟨9, fun w => ?_⟩
  have : (2 * w.length).size ≤ Nat.log2 w.length + 2 := by
    have h := Nat.lt_log2_self (n := w.length)
    rw [Nat.size_le, pow_succ]
    omega
  dsimp only [S, encBits_apply]
  omega

end CslibFrontierTests.CatalyticNestedEquality
