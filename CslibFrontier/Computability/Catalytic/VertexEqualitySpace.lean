/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.ExcursionRecursion
import CslibFrontier.Computability.Catalytic.VertexEqualityNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Nested catalytic vertex-equality tests in the space of a constant frame per level

A value is computed by a tree of equality tests: the value of an inner node depends on its cursor
and on whether the values of its two endpoints are equal. With the test
`Cslib.Catalytic.nativeVertexProc` at every inner node, a suspended test stores a phase and a bit.
On values of `n` bits and height `h`, the space is that of one cursor and of its moves plus
`O(n + h + log N)` on inputs of length `N` (`Cslib.Catalytic.nestedVertexEq_inSpace`), where a
recursion that stores the values takes `O(n h)`.

## Main results

* `Cslib.Catalytic.nestedVertexEq_inSpace`: nested catalytic vertex-equality tests.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 9.6, Lemma 9.9 (`lem:fp-catalytic`). That lemma works with short keys; the two-stage
  test and the certificate here are original to cslib-frontier.
-/

namespace Cslib.Catalytic

open Turing MultiTapeTM ComputableInSpaceWithOutput

/-- The fields of a pass, in field order. -/
private enc_structure encSweep : Sweep where
  top : encNat, digitTop : encNat, len : encNat, mask : encNat, norm : encNat, dot : encNat

/-- The fields of the state of a pass, in field order. -/
private enc_structure encSweepState : SweepState where
  reg : (encList encNat), acc : encNat, rest : encNat

/-- The fields of the widths, in field order. -/
private enc_structure encVertexWidths : VertexWidths where
  top₁ : encNat, digitTop₁ : encNat, len₁ : encNat, top₂ : encNat, digitTop₂ : encNat,
  len₂ : encNat

/-- The fields of the memory, in field order. -/
private enc_structure encVertexMemory : VertexMemory where
  reg₁ : (encList encNat), acc₁ : encNat, reg₂ : (encList encNat), acc₂ : encNat,
  table : (encList encNat)

private theorem sweep_step_inSpace :
    ComputableInSpaceWithOutput (fun q : (Sweep × SweepState) × ℕ => q.1.1.step q.1.2 q.2)
      (encProd (encProd encSweep encSweepState) encNat) encSweepState
      fun q => (encProd (encProd encSweep encSweepState) encNat q).length := by
  space [Sweep.step]

private theorem sweep_foldl_bounds (w : Sweep) (l : List ℕ) (s : SweepState) :
    (l.foldl w.step s).rest ≤ s.rest ∧
      (l.foldl w.step s).acc ≤ max s.acc w.top ∧
      (encList encNat (l.foldl w.step s).reg).length ≤
        (encList encNat s.reg).length + l.length * (2 * (encNat w.top).length + 1) := by
  induction l generalizing s with
  | nil => simp
  | cons r l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (w.step s r)
    have hmod (x : ℕ) : x % (w.top + 1) ≤ w.top :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    refine ⟨h₁.trans (Nat.div_le_self _ _), h₂.trans ?_, h₃.trans ?_⟩
    · exact max_le ((hmod _).trans (le_max_right _ _)) (le_max_right _ _)
    · have hn := length_encNat_mono (hmod (r + w.mask * (s.rest % (w.digitTop + 1))))
      enc_len [Sweep.step, encList_append, Nat.succ_mul]

private theorem budget_sweep {α : Type} {enc : α ↪ List Bool} {Bs : α → ℕ} {w : α → Sweep}
    {reg : α → List ℕ} {acc v : α → ℕ} (hw : ComputableInSpaceWithOutput w enc encSweep Bs)
    (hreg : ComputableInSpaceWithOutput reg enc (encList encNat) Bs)
    (hacc : ComputableInSpaceWithOutput acc enc encNat Bs)
      (hv : ComputableInSpaceWithOutput v enc encNat Bs)
    (hb : (fun x => (w x).len * ((encNat (w x).top).length + 1)) ≼ Bs) :
    ComputableInSpaceWithOutput (fun x => (w x).run (reg x) (acc x) (v x)) enc encSweepState Bs :=
      by
  have hlist := budget_comp_linear (listTake encNat)
    (budget_prod hreg (encSweep_len_budget hw))
  let B (x : α) : ℕ := 2 * (2 * ((w x).len * ((encNat (w x).top).length + 1))) +
    4 * ((encNat (acc x)).length + (encNat (w x).top).length) + 4 * (encNat (v x)).length + 20
  have hstate (x : α) (i : ℕ) (hi : i ≤ ((reg x).take (w x).len).length) :
      (encSweepState ((((reg x).take (w x).len).take i).foldl (w x).step
        ⟨[], acc x, v x⟩)).length ≤ B x := by
    obtain ⟨h₁, h₂, h₃⟩ := sweep_foldl_bounds (w x) (((reg x).take (w x).len).take i)
      ⟨[], acc x, v x⟩
    have h₄ := length_encNat_mono h₁
    have h₅ := length_encNat_mono h₂
    have h₆ : (encNat (max (acc x) (w x).top)).length ≤
        (encNat (acc x)).length + (encNat (w x).top).length := by
      rcases max_choice (acc x) (w x).top with h | h <;> rw [h] <;> omega
    have h₇ : (((reg x).take (w x).len).take i).length ≤ (w x).len := by simp
    have h₈ := Nat.mul_le_mul_right (2 * (encNat (w x).top).length + 1) h₇
    simp only [encSweepState_apply, encSweepStateFields, length_encProd, B]
    simp only [encList_nil, List.length_nil, zero_add] at h₃
    nlinarith
  have h := foldlWith (init := fun x => ⟨[], acc x, v x⟩) (Si := Bs) hw hlist (by space)
    sweep_step_inSpace (B := B)
    (Q := fun x => 4 * (encSweep (w x)).length + 2 * B x + (encList encNat (reg x)).length + 4)
    (fun x i hi => by
      have h₁ := hstate x i hi.le
      have h₂ := length_le_encList_of_mem encNat (List.getElem_mem hi)
      have h₃ := length_encList_take_le encNat (reg x) (w x).len
      dsimp only at h₂ ⊢
      enc_len)
    (fun x i hi => hstate x i hi)
  have hacc' := hacc.length_le
  have hv' := hv.length_le
  have htop' := (encSweep_top_budget hw).length_le
  have hw' := hw.length_le
  have hreg' := hreg.length_le
  have hlist' := hlist.length_le
  have hB : B ≼ Bs := by
    dsimp only [B]
    bigO
  have hQ : (fun x => 4 * (encSweep (w x)).length + 2 * B x +
      (encList encNat (reg x)).length + 4) ≼ Bs := by bigO
  exact (h.of_enc_eq fun _ => rfl).weaken (by bigO)

/-- The space of the passes of the two stages. -/
private def VertexWidths.size (w : VertexWidths) : ℕ :=
  (encVertexWidths w).length +
    (w.len₁ * ((encNat w.top₁).length + 1) + w.len₂ * ((encNat w.top₂).length + 1))

section Step

variable {α : Type} {enc : α ↪ List Bool} {Bs : α → ℕ} {w : α → VertexWidths} {p : α → Fin 64}
  {m : α → VertexMemory}

private theorem budget_sqDistSweep {top digitTop len : α → ℕ} {neg : Fin 64 → Bool}
    {q : Fin 64 → Fin 4}
    (hp : ComputableInSpaceWithOutput p enc (encFinite (Fin 64)) Bs)
    (ht : ComputableInSpaceWithOutput top enc encNat Bs)
      (hd : ComputableInSpaceWithOutput digitTop enc encNat Bs)
    (hl : ComputableInSpaceWithOutput len enc encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => sqDistSweep (top x) (digitTop x) (len x) (neg (p x)) (q (p x)))
      enc encSweep Bs := by
  space [sqDistSweep]

private theorem budget_keyStep {l : α → ZMod 2}
    (hp : ComputableInSpaceWithOutput p enc (encFinite (Fin 64)) Bs)
    (hm : ComputableInSpaceWithOutput m enc encVertexMemory Bs)
    (hl : ComputableInSpaceWithOutput l enc (encFinite (ZMod 2)) Bs) :
    ComputableInSpaceWithOutput (fun x => VertexMemory.keyStep (p x) (m x, l x)) enc
      (encProd encVertexMemory (encFinite (ZMod 2))) Bs := by
  have := budget_finite (encC := encBool)
    (fun p : Fin 64 => decide ((vertexPhase p).key.val % 2 = 0)) hp
  have hl' := budget_finite (encC := encFinite (ZMod 2))
    (fun r : ZMod 2 × Bool => r.1 + if r.2 then 0 else 1)
    (by space : ComputableInSpaceWithOutput (fun x =>
      (l x, decide ((m x).table.getD (m x).acc₂ 0 % 2 = 0))) enc (encProd (encFinite (ZMod 2))
      encBool) Bs)
  refine (by space : ComputableInSpaceWithOutput (fun x =>
      if (p x).val % 16 = 0 then
        if decide ((vertexPhase (p x)).key.val % 2 = 0) then
          ({ m x with table := (m x).table.set (m x).acc₂ (1 - (m x).table.getD (m x).acc₂ 0) },
            l x)
        else (m x, l x + if decide ((m x).table.getD (m x).acc₂ 0 % 2 = 0) then 0 else 1)
      else (m x, l x)) enc (encProd encVertexMemory (encFinite (ZMod 2))) Bs).of_enc_eq fun x => ?_
  have hcast (k : ℕ) : (if decide (k % 2 = 0) = true then (0 : ZMod 2) else 1) = k := by
    rw [← ZMod.natCast_mod k 2]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  simp only [VertexMemory.keyStep, VertexMemory.key, decide_eq_true_eq] at hcast ⊢
  simp only [hcast]

private theorem budget_innerStep (hp : ComputableInSpaceWithOutput p enc (encFinite (Fin 64)) Bs)
    (hw : ComputableInSpaceWithOutput w enc encVertexWidths Bs)
    (hm : ComputableInSpaceWithOutput m enc encVertexMemory Bs)
    (hsize : (fun x => (w x).size) ≼ Bs) :
    ComputableInSpaceWithOutput (fun x => (m x).innerStep (w x) (p x)) enc encVertexMemory Bs := by
  have := budget_sweep
    (budget_sqDistSweep (neg := fun p => decide ((vertexPhase p).key.val % 2 = 1))
      (q := fun p => (vertexPhase p).inner) hp (encVertexWidths_top₂_budget hw)
      (encVertexWidths_digitTop₂_budget hw) (encVertexWidths_len₂_budget hw))
    (encVertexMemory_reg₂_budget hm) (encVertexMemory_acc₂_budget hm)
    (encVertexMemory_acc₁_budget hm)
    (BigOLe.trans (.of_le fun x => by simp only [sqDistSweep, VertexWidths.size]; omega) hsize)
  space [VertexMemory.innerStep, VertexMemory.inner]

private theorem budget_outerStep {v : α → ℕ}
    (hp : ComputableInSpaceWithOutput p enc (encFinite (Fin 64)) Bs)
    (hv : ComputableInSpaceWithOutput v enc encNat Bs)
    (hw : ComputableInSpaceWithOutput w enc encVertexWidths Bs)
    (hm : ComputableInSpaceWithOutput m enc encVertexMemory Bs)
    (hsize : (fun x => (w x).size) ≼ Bs) :
    ComputableInSpaceWithOutput (fun x => (m x).outer (w x)
      (decide ((vertexPhase (p x)).inner.val % 2 = 1)) (vertexPhase (p x)).outer (v x)) enc
      encVertexMemory Bs := by
  have := budget_sweep
    (budget_sqDistSweep (neg := fun p => decide ((vertexPhase p).inner.val % 2 = 1))
      (q := fun p => (vertexPhase p).outer) hp (encVertexWidths_top₁_budget hw)
      (encVertexWidths_digitTop₁_budget hw) (encVertexWidths_len₁_budget hw))
    (encVertexMemory_reg₁_budget hm) (encVertexMemory_acc₁_budget hm) hv
    (BigOLe.trans (.of_le fun x => by simp only [sqDistSweep, VertexWidths.size]; omega) hsize)
  space [VertexMemory.outer]

private theorem budget_step {v : α → ℕ} {l : α → ZMod 2}
    (hp : ComputableInSpaceWithOutput p enc (encFinite (Fin 64)) Bs)
    (hv : ComputableInSpaceWithOutput v enc encNat Bs)
    (hw : ComputableInSpaceWithOutput w enc encVertexWidths Bs)
    (hm : ComputableInSpaceWithOutput m enc encVertexMemory Bs)
    (hl : ComputableInSpaceWithOutput l enc (encFinite (ZMod 2)) Bs)
    (hsize : (fun x => (w x).size) ≼ Bs) :
    ComputableInSpaceWithOutput (fun x => VertexMemory.step (w x) (p x) (v x) (m x, l x)) enc
      (encProd encVertexMemory (encFinite (ZMod 2))) Bs := by
  have hk := budget_keyStep hp hm hl
  exact budget_prod (budget_outerStep hp hv hw (budget_innerStep hp hw hk.fst' hsize) hsize) hk.snd'

end Step

/-! ### The memory and the widths within their space -/

private theorem length_encList_residues_le {k ℓ : ℕ} (R : Fin ℓ → ZMod (2 ^ k)) :
    (encList encNat (residues R)).length ≤ ℓ * (2 * k + 1) := by
  rw [length_encList]
  refine (List.sum_map_le_length_mul (c := 2 * k + 1) fun x hx => ?_).trans_eq (by simp [residues])
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have := Nat.size_le.2 (ZMod.val_lt (R i))
  rw [length_encNat_eq_size]
  omega

private theorem length_encVertexMemory_le {B n : ℕ} (T : VertexCatState B n) :
    (encVertexMemory (.ofState T)).length ≤ 12 * vertexCatBits B n + 20 := by
  obtain ⟨T₁, T₂, W⟩ := T
  have h₁ := length_encList_residues_le (T₁.1 ())
  have h₂ := length_encList_residues_le (T₂.1 ())
  have h₃ := Nat.size_le.2 (ZMod.val_lt T₁.2)
  have h₄ := Nat.size_le.2 (ZMod.val_lt T₂.2)
  have h₅ := length_encList_residues_le (k := 1) (fun i : Fin (2 ^ innerAccBits B n) => W (i : ℕ))
  have ⟨_, _, hd₁, hd₂, _, _⟩ := le_vertexCatBits B n
  simp only [encVertexMemory_apply, encVertexMemoryFields, length_encProd,
    VertexMemory.ofState, length_encNat_eq_size]
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at h₁ h₂
  simp only [residues] at h₅
  simp only [vertexCatBits, Nat.succ_mul] at hd₁ hd₂ ⊢
  omega

private theorem size_vertexWidths_le (B n : ℕ) :
    (vertexWidths B n).len₁ * ((encNat (vertexWidths B n).top₁).length + 1) +
      (vertexWidths B n).len₂ * ((encNat (vertexWidths B n).top₂).length + 1) ≤
        2 * vertexCatBits B n := by
  have hk₁ : 1 ≤ outerAccBits B n := by simp [outerAccBits]
  have hk₂ : 1 ≤ innerAccBits B n := by simp [innerAccBits]
  have h₁ : (2 ^ outerAccBits B n - 1).size ≤ outerAccBits B n :=
    Nat.size_le.2 (Nat.sub_lt Nat.one_le_two_pow one_pos)
  have h₂ : (2 ^ innerAccBits B n - 1).size ≤ innerAccBits B n :=
    Nat.size_le.2 (Nat.sub_lt Nat.one_le_two_pow one_pos)
  have h₀ := (le_vertexCatBits B n).2.2.2.2.2
  simp only [vertexWidths, length_encNat_eq_size]
  have h₃ := Nat.mul_le_mul_left (outerDigits B n)
    (show (2 ^ outerAccBits B n - 1).size + 1 ≤ 2 * outerAccBits B n by omega)
  have h₄ := Nat.mul_le_mul_left (innerDigits B n)
    (show (2 ^ innerAccBits B n - 1).size + 1 ≤ 2 * innerAccBits B n by omega)
  rw [Nat.mul_left_comm] at h₃ h₄
  omega

section Input

variable {α : Type} {encA : α ↪ List Bool} {S B n : α → ℕ}

private theorem vertexWidths_inSpace (hB : ComputableInSpaceWithOutput B encA encNat S)
    (hn : ComputableInSpaceWithOutput n encA encNat S)
    (hS : (fun a => vertexCatBits (B a) (n a)) ≼ S) :
    ComputableInSpaceWithOutput (fun a => vertexWidths (B a) (n a)) encA encVertexWidths S := by
  have hlog {f : α → ℕ} (hf : ComputableInSpaceWithOutput f encA encNat S) :
      ComputableInSpaceWithOutput (fun a => Nat.log 2 (f a)) encA encNat S :=
    (budget_natPred (budget_comp_linear natSize hf)).of_enc_eq fun a => by
      rcases eq_or_ne (f a) 0 with h | h
      · simp [h]
      · rw [Nat.size_eq_log_two_add_one h, Nat.add_sub_cancel]
  have hq₁ : ComputableInSpaceWithOutput (fun a => outerChunkBits (B a)) encA encNat S :=
    budget_natMax (budget_const 1) (hlog hB)
  have hd₁ : ComputableInSpaceWithOutput (fun a => outerDigits (B a) (n a)) encA encNat S :=
    (by space :
      ComputableInSpaceWithOutput (fun a => (n a + outerChunkBits (B a) - 1) / outerChunkBits (B a))
      encA encNat S).of_enc_eq fun _ => rfl
  have := hlog hd₁
  have hk₁ : ComputableInSpaceWithOutput (fun a => outerAccBits (B a) (n a)) encA encNat S := by
    space [outerAccBits]
  have hq₂ : ComputableInSpaceWithOutput (fun a => innerChunkBits (B a)) encA encNat S :=
    budget_natMax (budget_const 1) (budget_natDiv hq₁ (budget_const 2))
  have hd₂ : ComputableInSpaceWithOutput (fun a => innerDigits (B a) (n a)) encA encNat S :=
    (by space : ComputableInSpaceWithOutput (fun a =>
      (outerAccBits (B a) (n a) + innerChunkBits (B a) - 1) / innerChunkBits (B a))
      encA encNat S).of_enc_eq fun _ => rfl
  have := hlog hd₂
  have hk₂ : ComputableInSpaceWithOutput (fun a => innerAccBits (B a) (n a)) encA encNat S := by
    space [innerAccBits]
  have htop {f : α → ℕ} (hf : ComputableInSpaceWithOutput f encA encNat S)
      (hle : ∀ a, f a ≤ vertexCatBits (B a) (n a)) :
      ComputableInSpaceWithOutput (fun a => 2 ^ f a - 1) encA encNat S :=
    budget_natPred (budget_twoPow hf (BigOLe.trans (.of_le hle) hS))
  have hle₁ (a : α) := (le_vertexCatBits (B a) (n a)).1
  have hle₂ (a : α) := (le_vertexCatBits (B a) (n a)).2.1
  have := htop hk₁ hle₁
  have := htop hq₁ fun a => le_trans (by simp only [outerAccBits]; omega) (hle₁ a)
  have := htop hk₂ hle₂
  have := htop hq₂ fun a => le_trans (by simp only [innerAccBits]; omega) (hle₂ a)
  space [vertexWidths]

/-- The memory of zeros is computable within the space of the widths and of the memory. -/
private theorem zeroMemory_inSpace
    (hw : ComputableInSpaceWithOutput (fun a => vertexWidths (B a) (n a)) encA encVertexWidths S)
    (hS : (fun a => vertexCatBits (B a) (n a)) ≼ S) :
    ComputableInSpaceWithOutput
      (fun a => VertexMemory.ofState (0 : VertexCatState (B a) (n a))) encA
      encVertexMemory S := by
  have hrep {f : α → ℕ} (hf : ComputableInSpaceWithOutput f encA encNat S)
      (hle : ∀ a, f a ≤ vertexCatBits (B a) (n a)) :
      ComputableInSpaceWithOutput (fun a => List.replicate (f a) 0) encA (encList encNat) S := by
    -- `ComputableInSpaceWithOutput.replicate` would charge the product of the count and its binary
    -- length
    have hiter (k : ℕ) : (fun l : List ℕ => 0 :: l)^[k] [] = List.replicate k 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]
    exact (budget_iterate (B := f) hf (budget_const (encB := encList encNat) [])
      (by space :
        ComputableInSpaceWithOutput (fun l : List ℕ => 0 :: l) (encList encNat) (encList encNat) _)
      (fun a k hk => by rw [hiter]; simpa [length_encList] using hk)
      (BigOLe.trans (.of_le hle) hS)).of_enc_eq fun a => by rw [hiter]
  have := hrep (f := fun a => 2 ^ innerAccBits (B a) (n a))
    ((by space :
      ComputableInSpaceWithOutput (fun a => (vertexWidths (B a) (n a)).top₂ + 1) encA encNat S
      ).of_enc_eq fun a => by simp [vertexWidths, Nat.sub_add_cancel Nat.one_le_two_pow])
    fun a => (le_vertexCatBits (B a) (n a)).2.2.2.2.1
  have := hrep (encVertexWidths_len₁_budget hw) fun a => (le_vertexCatBits (B a) (n a)).2.2.1
  have := hrep (encVertexWidths_len₂_budget hw) fun a => (le_vertexCatBits (B a) (n a)).2.2.2.1
  exact
    (by space :
    ComputableInSpaceWithOutput (fun a => (⟨List.replicate (vertexWidths (B a) (n a)).len₁ 0,
    0, List.replicate (vertexWidths (B a) (n a)).len₂ 0, 0,
    List.replicate (2 ^ innerAccBits (B a) (n a)) 0⟩ : VertexMemory)) encA encVertexMemory S
  ).of_enc_eq fun a => by simp [VertexMemory.ofState, vertexWidths, residues, ← List.ofFn_const]

end Input

/-! ### The program -/

section Program

variable {α κ : Type} {encA : α ↪ List Bool} {encK : κ ↪ List Bool} {S n : α → ℕ}
  {leaf : κ × α → Option ℕ} {enter leave : (Bool × κ) × α → κ} {branch : (Bool × κ) × α → ℕ}

/-- The nested vertex tests as a program. -/
private def vertexProgram (n : α → ℕ) (leaf : κ × α → Option ℕ)
    (enter leave : (Bool × κ) × α → κ) (branch : (Bool × κ) × α → ℕ) :
    ExcursionRecursion.Program α κ VertexMemory (ZMod 2) ℕ 63 where
  proc a := nativeVertexProc (vertexWidths (n a) (n a))
  side p := decide (p.val % 2 = 1)
  leaf := leaf
  enter := enter
  leave := leave
  loc := 0
  out q := branch ((decide (q.1.2 = 1), q.1.1), q.2)

/-- **Nested catalytic vertex-equality tests in the space of a constant frame per level.** Let
`value` be given at the leaves and, at an inner node, by a function `branch` of the cursor and of
whether the values of the two endpoints are equal. Let the cursor move to an endpoint and back by
`enter` and `leave`, let the values be below `2 ^ n`, and let these functions be computable within
the space of their registers plus `S`, where `S` bounds the lengths of the cursors and the number
`n` of bits. Then the value of a node of height `h` is computable within space `O(S + h + log N)`
on inputs of length `N`. In the proof a suspended level keeps a phase and a bit, and the values of
the endpoints are recomputed at every visit. -/
public theorem nestedVertexEq_inSpace {value : α → κ → ℕ} {height : α → κ → ℕ}
    {Valid : α → κ → Prop} {k₀ : α → κ}
    (hn : ComputableInSpaceWithOutput n encA encNat S) (hnS : ∀ a, n a ≤ S a)
    (hk₀ : ComputableInSpaceWithOutput k₀ encA encK S)
    (hleaf : ComputableInSpaceWithOutput leaf (encProd encK encA) (encSilentOption encNat)
      fun q => (encK q.1).length + S q.2)
    (henter :
      ComputableInSpaceWithOutput enter (encProd (ExcursionRecursion.encEndpoint encK) encA) encK
      fun q => (ExcursionRecursion.encEndpoint encK q.1).length + S q.2)
    (hleave :
      ComputableInSpaceWithOutput leave (encProd (ExcursionRecursion.encEndpoint encK) encA) encK
      fun q => (ExcursionRecursion.encEndpoint encK q.1).length + S q.2)
    (hbranch :
      ComputableInSpaceWithOutput branch (encProd (ExcursionRecursion.encEndpoint encK) encA) encNat
      fun q => (ExcursionRecursion.encEndpoint encK q.1).length + S q.2)
    (hstart : ∀ a, Valid a (k₀ a))
    (hvalid : ∀ a k b, Valid a k → leaf (k, a) = none → Valid a (enter ((b, k), a)) ∧
      height a (enter ((b, k), a)) < height a k ∧ leave ((b, enter ((b, k), a)), a) = k)
    (hlen : ∀ a k, Valid a k → (encK k).length ≤ S a)
    (hvalue : ∀ a k, Valid a k → value a k < 2 ^ n a ∧ value a k = (leaf (k, a)).getD (branch
      ((decide (value a (enter ((false, k), a)) = value a (enter ((true, k), a))), k), a))) :
    ComputableInSpaceWithOutput (fun a => value a (k₀ a)) encA encNat
      fun a => S a + height a (k₀ a) + Nat.log2 (encA a).length := by
  let S' (a : α) : ℕ := S a + Nat.log2 (encA a).length
  have hSS (a : α) : S a ≤ S' a := Nat.le_add_right _ _
  have hS : (fun a => vertexCatBits (n a) (n a)) ≼ S :=
    BigOLe.trans ⟨vertexCatLinearConst 1, fun a => vertexCatBits_le (by omega)⟩ (.of_le hnS)
  have hw := (vertexWidths_inSpace hn hn hS).mono_le hSS
  have ⟨c, hc⟩ := hS
  let R := vertexProgram n leaf enter leave branch
  have hcomp : R.Computes value height Valid
      (fun a s => ∃ T : VertexCatState (n a) (n a), s = .ofState T) :=
    { side := fun _ => rfl
      leaf := fun {a k v} hk hl => by
        simpa [show leaf (k, a) = some v from hl] using (hvalue a k hk).2
      valid := fun b hk hl => (hvalid _ _ b hk hl).1
      height_lt := fun b hk hl => (hvalid _ _ b hk hl).2.1
      leave := fun b hk hl => (hvalid _ _ b hk hl).2.2
      step := fun {a k _} p l _ ⟨T, hT⟩ =>
        hT ▸ ⟨_, congrArg Prod.fst (nativeVertexProc_step (n a) (n a) p (value a k) (T, l))⟩
      run := fun {a k _} hk hl ⟨T, hT⟩ => by
        subst hT
        refine ⟨_, run_nativeVertexProc (n a) (n a) (hvalue a _ (hvalid a k false hk hl).1).1
          (hvalue a _ (hvalid a k true hk hl).1).1 T 0, ?_⟩
        rw [(hvalue a k hk).2, show leaf (k, a) = none from hl, Option.getD_none, zero_add]
        by_cases h : value a (enter ((false, k), a)) = value a (enter ((true, k), a)) <;>
          simp [R, vertexProgram, h] }
  have hspace : R.InSpace encA encK encVertexMemory encNat S' :=
    { leaf := hleaf.mono_le fun q => Nat.add_le_add_left (hSS q.2) _
      enter := henter.mono_le fun q => Nat.add_le_add_left (hSS q.2) _
      leave := hleave.mono_le fun q => Nat.add_le_add_left (hSS q.2) _
      step := by
        let Bs (q : ((Fin 64 × ℕ) × VertexMemory × ZMod 2) × α) : ℕ :=
          (encProd (encProd (encFinite (Fin 64)) encNat) (encProd encVertexMemory
            (encFinite (ZMod 2))) q.1).length + S' q.2
        have hctx : CoversContext (encProd (encProd (encFinite (Fin 64)) encNat)
            (encProd encVertexMemory (encFinite (ZMod 2)))) encA Bs :=
          .of_le fun q => Nat.add_le_add_left (Nat.le_add_left _ _) _
        have := budget_registers hctx
        have hw' := budget_ofInput hw hctx (.of_le fun q => Nat.le_add_left _ _)
        have := hw'.length_le
        have : (fun q : ((Fin 64 × ℕ) × VertexMemory × ZMod 2) × α =>
            vertexCatBits (n q.2) (n q.2)) ≼ Bs :=
          (hS.comp Prod.snd).trans (.of_le fun q => (hSS q.2).trans (Nat.le_add_left _ _))
        exact budget_step (by space) (by space) hw' (by space) (by space)
          (BigOLe.trans
            (.of_le fun q => Nat.add_le_add_left (size_vertexWidths_le (n q.2) (n q.2)) _)
            (by bigO))
      out := by
        let Bs (q : (κ × ZMod 2) × α) : ℕ := (encProd encK (encFinite (ZMod 2)) q.1).length + S' q.2
        have hctx : CoversContext (encProd encK (encFinite (ZMod 2))) encA Bs :=
          .of_le fun q => Nat.add_le_add_left (Nat.le_add_left _ _) _
        have hreg := budget_registers hctx
        have harg := budget_prod (budget_finite (encC := encBool)
          (fun l : ZMod 2 => decide (l = 1)) hreg.snd') hreg.fst'
        have hout := budget_let harg hbranch hctx
          (.of_le fun q => (hSS q.2).trans (Nat.le_add_left _ _))
        exact hout }
  have hfinal := hcomp.inSpace R hspace (hk₀.mono_le hSS)
    (zeroMemory_inSpace hw (hS.trans_le hSS))
    (G := fun a => (12 * c + 21) * (S a + 1)) hstart (fun a => ⟨0, rfl⟩)
    (fun a k hk => (hlen a k hk).trans (by nlinarith))
    (fun a _ ⟨T, hT⟩ => hT ▸ (length_encVertexMemory_le T).trans (by nlinarith [hc a]))
    (fun a k hk => by
      nlinarith [length_encNat_eq_size (value a k) ▸ Nat.size_le.2 (hvalue a k hk).1, hnS a])
  refine hfinal.weaken ⟨12 * c + 24, fun a => ?_⟩
  dsimp only [S']
  nlinarith [Nat.zero_le (c * height a (k₀ a)), Nat.zero_le (c * Nat.log2 (encA a).length)]

end Program

end Cslib.Catalytic
