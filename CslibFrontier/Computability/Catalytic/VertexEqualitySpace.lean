/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.ExcursionRecursion
public import CslibFrontier.Computability.Catalytic.VertexEqualityNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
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

public section

namespace Cslib.Catalytic

open Turing MultiTapeTM ComputableInSpace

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
    ComputableInSpace (fun q : (Sweep × SweepState) × ℕ => q.1.1.step q.1.2 q.2)
      (encPair (encPair encSweep encSweepState) encNat) encSweepState
      fun q => (encPair (encPair encSweep encSweepState) encNat q).length := by
  have hw := (fst (encPair encSweep encSweepState) encNat).fst'
  have hs := (fst (encPair encSweep encSweepState) encNat).snd'
  have hr := snd (encPair encSweep encSweepState) encNat
  have hb := budget_natSucc (encSweep_digitTop_budget hw)
  have hM := budget_natSucc (encSweep_top_budget hw)
  have hd := budget_natMod (encSweepState_rest_budget hs) hb
  exact encSweepState_mk_budget
    (budget_snoc (encSweepState_reg_budget hs)
      (budget_natMod (budget_natAdd hr (budget_natMul (encSweep_mask_budget hw) hd)) hM))
    (budget_natMod (budget_natAdd (encSweepState_acc_budget hs)
      (budget_natMul (budget_natAdd (budget_natMul (encSweep_norm_budget hw) hd)
        (budget_natMul (encSweep_dot_budget hw) hr)) hd)) hM)
    (budget_natDiv (encSweepState_rest_budget hs) hb)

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
      simp only [Sweep.step, encList_append, List.length_append, encList_cons, encList_nil,
        List.length_cons, length_frame, List.length_nil, Nat.succ_mul]
      omega

private theorem budget_sweep {α : Type} {enc : α ↪ List Bool} {Bs : α → ℕ} {w : α → Sweep}
    {reg : α → List ℕ} {acc v : α → ℕ} (hw : ComputableInSpace w enc encSweep Bs)
    (hreg : ComputableInSpace reg enc (encList encNat) Bs)
    (hacc : ComputableInSpace acc enc encNat Bs) (hv : ComputableInSpace v enc encNat Bs)
    (hb : (fun x => (w x).len * ((encNat (w x).top).length + 1)) ≼ Bs) :
    ComputableInSpace (fun x => (w x).run (reg x) (acc x) (v x)) enc encSweepState Bs := by
  have hlist := budget_comp_linear (listTake encNat)
    (budget_prod hreg (encSweep_len_budget hw))
  have hinit := encSweepState_mk_budget (budget_const (encB := encList encNat) []) hacc hv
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
    simp only [encSweepState_apply, encSweepStateFields, length_encPair, B]
    simp only [encList_nil, List.length_nil, zero_add] at h₃
    nlinarith
  have h := foldlWith hw hlist hinit sweep_step_inSpace
    (Q := fun x => 4 * (encSweep (w x)).length + 2 * B x + (encList encNat (reg x)).length + 4)
    (B := B)
    (fun x i hi => by
      have h₁ := hstate x i hi.le
      have h₂ := length_le_encList_of_mem encNat (List.getElem_mem hi)
      have h₃ := length_encList_take_le encNat (reg x) (w x).len
      dsimp only at h₂ ⊢
      simp only [length_encPair]
      omega)
    (fun x i hi => hstate x i hi)
  have hB : B ≼ Bs := by
    obtain ⟨c₁, h₁⟩ := hb
    obtain ⟨c₂, h₂⟩ := hacc.length_le
    obtain ⟨c₃, h₃⟩ := hv.length_le
    obtain ⟨c₄, h₄⟩ := (encSweep_top_budget hw).length_le
    refine ⟨4 * c₁ + 4 * c₂ + 4 * c₃ + 4 * c₄ + 20, fun x => ?_⟩
    have := h₁ x
    have := h₂ x
    have := h₃ x
    have := h₄ x
    dsimp only [B] at *
    nlinarith
  have hw' := hw.length_le
  have hreg' := hreg.length_le
  have hQ : (fun x => 4 * (encSweep (w x)).length + 2 * B x + (encList encNat (reg x)).length +
      4) ≼ Bs := by
    obtain ⟨c₁, h₁⟩ := hw'
    obtain ⟨c₂, h₂⟩ := hB
    obtain ⟨c₃, h₃⟩ := hreg'
    refine ⟨4 * c₁ + 2 * c₂ + c₃ + 4, fun x => ?_⟩
    have := h₁ x
    have := h₂ x
    have := h₃ x
    dsimp only
    nlinarith
  exact (h.of_enc_eq fun _ => rfl).weaken
    (((((((BigOLe.refl _).add (.refl _)).add (.refl _)).add hQ).add hB).add hw').add
      hlist.length_le)

/-- The space of the passes of the two stages. -/
private def VertexWidths.size (w : VertexWidths) : ℕ :=
  (encVertexWidths w).length + w.len₁ * ((encNat w.top₁).length + 1) +
    w.len₂ * ((encNat w.top₂).length + 1)

section Step

variable {α : Type} {enc : α ↪ List Bool} {Bs : α → ℕ} {w : α → VertexWidths} {p : α → Fin 64}
  {m : α → VertexMemory}

private theorem budget_sqDistSweep {top digitTop len : α → ℕ} {neg : Fin 64 → Bool}
    {q : Fin 64 → Fin 4}
    (hp : ComputableInSpace p enc (encFinite (Fin 64)) Bs)
    (ht : ComputableInSpace top enc encNat Bs) (hd : ComputableInSpace digitTop enc encNat Bs)
    (hl : ComputableInSpace len enc encNat Bs) :
    ComputableInSpace (fun x => sqDistSweep (top x) (digitTop x) (len x) (neg (p x)) (q (p x)))
      enc encSweep Bs := by
  have hc (c : Fin 64 → Bool) : ComputableInSpace (fun x => c (p x)) enc encBool Bs :=
    budget_finite c hp
  have hn (k : ℕ) : ComputableInSpace (fun _ : α => k) enc encNat Bs := budget_const k
  have h2 := budget_natMul ht (hn 2)
  refine (encSweep_mk_budget ht hd hl
    (budget_ite (hc fun p => decide ((q p).val = 0)) (hn 1)
      (budget_ite (hc fun p => decide ((q p).val = 2)) ht (hn 0)))
    (budget_ite (hc fun p => decide ((q p).val < 2)) (budget_ite (hc neg) ht (hn 1)) (hn 0))
    (budget_ite (hc fun p => decide ((q p).val = 1)) (budget_ite (hc neg) (hn 2) h2)
      (budget_ite (hc fun p => decide ((q p).val = 3)) (budget_ite (hc neg) h2 (hn 2))
        (hn 0)))).of_enc_eq fun x => ?_
  simp only [sqDistSweep, decide_eq_true_eq]

private theorem budget_keyStep {l : α → ZMod 2}
    (hp : ComputableInSpace p enc (encFinite (Fin 64)) Bs)
    (hm : ComputableInSpace m enc encVertexMemory Bs)
    (hl : ComputableInSpace l enc (encFinite (ZMod 2)) Bs) :
    ComputableInSpace (fun x => VertexMemory.keyStep (p x) (m x, l x)) enc
      (encPair encVertexMemory (encFinite (ZMod 2))) Bs := by
  have hc (c : Fin 64 → Bool) : ComputableInSpace (fun x => c (p x)) enc encBool Bs :=
    budget_finite c hp
  have hz := encVertexMemory_acc₂_budget hm
  have ht := encVertexMemory_table_budget hm
  have he := budget_getD ht hz
  have hset := budget_set ht hz (budget_natSub (budget_const 1) he)
  have hodd := budget_natMod he (budget_const (encB := encNat) 2)
  have hl' := budget_finite (encC := encFinite (ZMod 2))
    (fun r : ZMod 2 × Bool => r.1 + if r.2 then 0 else 1)
    (budget_prod hl (budget_natIsZero hodd))
  have hm' := encVertexMemory_mk_budget (encVertexMemory_reg₁_budget hm)
    (encVertexMemory_acc₁_budget hm) (encVertexMemory_reg₂_budget hm) hz hset
  refine (budget_ite (hc fun p => decide (p.val % 16 = 0))
    (budget_ite (hc fun p => decide ((vertexPhase p).key.val % 2 = 0)) (budget_prod hm' hl)
      (budget_prod hm hl')) (budget_prod hm hl)).of_enc_eq fun x => ?_
  have hcast (k : ℕ) : (if decide (k % 2 = 0) = true then (0 : ZMod 2) else 1) = k := by
    rw [← ZMod.natCast_mod k 2]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  simp only [VertexMemory.keyStep, VertexMemory.key, decide_eq_true_eq] at hcast ⊢
  simp only [hcast]

private theorem budget_innerStep (hp : ComputableInSpace p enc (encFinite (Fin 64)) Bs)
    (hw : ComputableInSpace w enc encVertexWidths Bs)
    (hm : ComputableInSpace m enc encVertexMemory Bs)
    (hsize : (fun x => (w x).size) ≼ Bs) :
    ComputableInSpace (fun x => (m x).innerStep (w x) (p x)) enc encVertexMemory Bs := by
  have hsweep := budget_sweep
    (budget_sqDistSweep (neg := fun p => decide ((vertexPhase p).key.val % 2 = 1))
      (q := fun p => (vertexPhase p).inner) hp (encVertexWidths_top₂_budget hw)
      (encVertexWidths_digitTop₂_budget hw) (encVertexWidths_len₂_budget hw))
    (encVertexMemory_reg₂_budget hm) (encVertexMemory_acc₂_budget hm)
    (encVertexMemory_acc₁_budget hm)
    (BigOLe.trans (.of_le fun x => by
      simp only [sqDistSweep, VertexWidths.size]; omega) hsize)
  refine (budget_ite (budget_finite (encC := encBool) (fun p : Fin 64 => decide (p.val % 4 = 0)) hp)
    (encVertexMemory_mk_budget (encVertexMemory_reg₁_budget hm) (encVertexMemory_acc₁_budget hm)
      (encSweepState_reg_budget hsweep) (encSweepState_acc_budget hsweep)
      (encVertexMemory_table_budget hm)) hm).of_enc_eq fun x => ?_
  simp only [VertexMemory.innerStep, VertexMemory.inner, decide_eq_true_eq]

private theorem budget_outerStep {v : α → ℕ} (hp : ComputableInSpace p enc (encFinite (Fin 64)) Bs)
    (hv : ComputableInSpace v enc encNat Bs)
    (hw : ComputableInSpace w enc encVertexWidths Bs)
    (hm : ComputableInSpace m enc encVertexMemory Bs)
    (hsize : (fun x => (w x).size) ≼ Bs) :
    ComputableInSpace (fun x => (m x).outer (w x)
      (decide ((vertexPhase (p x)).inner.val % 2 = 1)) (vertexPhase (p x)).outer (v x)) enc
      encVertexMemory Bs := by
  have hsweep := budget_sweep
    (budget_sqDistSweep (neg := fun p => decide ((vertexPhase p).inner.val % 2 = 1))
      (q := fun p => (vertexPhase p).outer) hp (encVertexWidths_top₁_budget hw)
      (encVertexWidths_digitTop₁_budget hw) (encVertexWidths_len₁_budget hw))
    (encVertexMemory_reg₁_budget hm) (encVertexMemory_acc₁_budget hm) hv
    (BigOLe.trans (.of_le fun x => by
      simp only [sqDistSweep, VertexWidths.size]; omega) hsize)
  exact encVertexMemory_mk_budget (encSweepState_reg_budget hsweep)
    (encSweepState_acc_budget hsweep) (encVertexMemory_reg₂_budget hm)
    (encVertexMemory_acc₂_budget hm) (encVertexMemory_table_budget hm)

private theorem budget_step {v : α → ℕ} {l : α → ZMod 2}
    (hp : ComputableInSpace p enc (encFinite (Fin 64)) Bs)
    (hv : ComputableInSpace v enc encNat Bs)
    (hw : ComputableInSpace w enc encVertexWidths Bs)
    (hm : ComputableInSpace m enc encVertexMemory Bs)
    (hl : ComputableInSpace l enc (encFinite (ZMod 2)) Bs)
    (hsize : (fun x => (w x).size) ≼ Bs) :
    ComputableInSpace (fun x => VertexMemory.step (w x) (p x) (v x) (m x, l x)) enc
      (encPair encVertexMemory (encFinite (ZMod 2))) Bs := by
  have hk := budget_keyStep hp hm hl
  exact budget_prod (budget_outerStep hp hv hw (budget_innerStep hp hw hk.fst' hsize) hsize) hk.snd'

end Step

/-! ### The memory and the widths within their space -/

private theorem length_encList_residues_le {k ℓ : ℕ} (R : Fin ℓ → ZMod (2 ^ k)) :
    (encList encNat (residues R)).length ≤ ℓ * (2 * k + 1) := by
  rw [length_encList]
  refine (List.sum_le_length_nsmul _ (2 * k + 1) fun x hx => ?_).trans (by simp [residues])
  simp only [residues, List.mem_map, List.mem_ofFn] at hx
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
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
  have h₅ : (encList encNat (VertexMemory.ofState (B := B) (n := n) (T₁, T₂, W)).table).length ≤
      2 ^ innerAccBits B n * 3 := by
    rw [length_encList]
    refine (List.sum_le_length_nsmul _ 3 fun x hx => ?_).trans (by simp [VertexMemory.ofState])
    simp only [VertexMemory.ofState, List.mem_map, List.mem_ofFn] at hx
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
    have := Nat.size_le.2 ((ZMod.val_lt (W (i : ℕ))).trans_eq (pow_one 2).symm)
    rw [length_encNat_eq_size]
    omega
  have hk₁ : 1 ≤ outerAccBits B n := by simp [outerAccBits]
  have hk₂ : 1 ≤ innerAccBits B n := by simp [innerAccBits]
  have h₆ : outerDigits B n ≤ outerDigits B n * outerAccBits B n := Nat.le_mul_of_pos_right _ hk₁
  have h₇ : innerDigits B n ≤ innerDigits B n * innerAccBits B n := Nat.le_mul_of_pos_right _ hk₂
  have h₈ : vertexCatBits B n = outerDigits B n * outerAccBits B n + outerAccBits B n +
      (innerDigits B n * innerAccBits B n + innerAccBits B n) + 2 ^ innerAccBits B n := by
    simp only [vertexCatBits]; ring
  simp only [encVertexMemory_apply, encVertexMemoryFields, length_encPair]
  simp only [VertexMemory.ofState, length_encNat_eq_size] at h₅ ⊢
  nlinarith

private theorem le_vertexCatBits (B n : ℕ) :
    outerAccBits B n ≤ vertexCatBits B n ∧ innerAccBits B n ≤ vertexCatBits B n ∧
      outerDigits B n ≤ vertexCatBits B n ∧ innerDigits B n ≤ vertexCatBits B n ∧
      2 ^ innerAccBits B n ≤ vertexCatBits B n ∧
      outerDigits B n * outerAccBits B n + innerDigits B n * innerAccBits B n ≤
        vertexCatBits B n := by
  have h₁ := Nat.le_mul_of_pos_right (outerDigits B n)
    (show 0 < outerAccBits B n by simp [outerAccBits])
  have h₂ := Nat.le_mul_of_pos_right (innerDigits B n)
    (show 0 < innerAccBits B n by simp [innerAccBits])
  simp only [vertexCatBits, Nat.succ_mul]
  generalize 2 ^ innerAccBits B n = t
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

private theorem vertexWidths_inSpace (hB : ComputableInSpace B encA encNat S)
    (hn : ComputableInSpace n encA encNat S)
    (hS : (fun a => vertexCatBits (B a) (n a)) ≼ S) :
    ComputableInSpace (fun a => vertexWidths (B a) (n a)) encA encVertexWidths S := by
  have hc (k : ℕ) : ComputableInSpace (fun _ : α => k) encA encNat S := budget_const k
  have hlog {f : α → ℕ} (hf : ComputableInSpace f encA encNat S) :
      ComputableInSpace (fun a => Nat.log 2 (f a)) encA encNat S :=
    (budget_natPred (budget_comp_linear natSize hf)).of_enc_eq fun a => by
      rcases eq_or_ne (f a) 0 with h | h
      · simp [h]
      · rw [Nat.size_eq_log_two_add_one h, Nat.add_sub_cancel]
  have hceil {f g : α → ℕ} (hf : ComputableInSpace f encA encNat S)
      (hg : ComputableInSpace g encA encNat S) :
      ComputableInSpace (fun a => f a ⌈/⌉ g a) encA encNat S :=
    (budget_natDiv (budget_natPred (budget_natAdd hf hg)) hg).of_enc_eq fun a => rfl
  have hmax {f : α → ℕ} (hf : ComputableInSpace f encA encNat S) :
      ComputableInSpace (fun a => max 1 (f a)) encA encNat S :=
    (budget_ite (budget_natIsZero hf) (hc 1) hf).of_enc_eq fun a => by
      by_cases h : f a = 0
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        congr 1
        omega
  have hsum {d q f : α → ℕ} (hq : ComputableInSpace q encA encNat S)
      (hd : ComputableInSpace d encA encNat S) :
      ComputableInSpace (fun a => 2 * q a + Nat.log 2 (d a) + 1) encA encNat S :=
    budget_natSucc (budget_natAdd (budget_natMul (hc 2) hq) (hlog hd))
  have hq₁ : ComputableInSpace (fun a => outerChunkBits (B a)) encA encNat S := hmax (hlog hB)
  have hd₁ : ComputableInSpace (fun a => outerDigits (B a) (n a)) encA encNat S := hceil hn hq₁
  have hk₁ : ComputableInSpace (fun a => outerAccBits (B a) (n a)) encA encNat S :=
    hsum (f := B) hq₁ hd₁
  have hq₂ : ComputableInSpace (fun a => innerChunkBits (B a)) encA encNat S :=
    hmax (budget_natDiv hq₁ (hc 2))
  have hd₂ : ComputableInSpace (fun a => innerDigits (B a) (n a)) encA encNat S := hceil hk₁ hq₂
  have hk₂ : ComputableInSpace (fun a => innerAccBits (B a) (n a)) encA encNat S :=
    hsum (f := B) hq₂ hd₂
  have htop {f : α → ℕ} (hf : ComputableInSpace f encA encNat S)
      (hle : ∀ a, f a ≤ vertexCatBits (B a) (n a)) :
      ComputableInSpace (fun a => 2 ^ f a - 1) encA encNat S :=
    budget_natPred (budget_twoPow hf (BigOLe.trans (.of_le hle) hS))
  have hle₁ (a : α) := (le_vertexCatBits (B a) (n a)).1
  have hle₂ (a : α) := (le_vertexCatBits (B a) (n a)).2.1
  exact encVertexWidths_mk_budget (htop hk₁ hle₁)
    (htop hq₁ fun a => le_trans (by simp only [outerAccBits]; omega) (hle₁ a)) hd₁
    (htop hk₂ hle₂) (htop hq₂ fun a => le_trans (by simp only [innerAccBits]; omega) (hle₂ a)) hd₂

/-- The memory of zeros is computable within the space of the widths and of the memory. -/
private theorem zeroMemory_inSpace (hB : ComputableInSpace B encA encNat S)
    (hn : ComputableInSpace n encA encNat S)
    (hS : (fun a => vertexCatBits (B a) (n a)) ≼ S) :
    ComputableInSpace (fun a => VertexMemory.ofState (0 : VertexCatState (B a) (n a))) encA
      encVertexMemory S := by
  have hw := vertexWidths_inSpace hB hn hS
  have hrep {f : α → ℕ} (hf : ComputableInSpace f encA encNat S)
      (hle : ∀ a, f a ≤ vertexCatBits (B a) (n a)) :
      ComputableInSpace (fun a => List.replicate (f a) 0) encA (encList encNat) S := by
    -- `ComputableInSpace.replicate` would charge the product of the count and its binary length
    have hiter (k : ℕ) : (fun l : List ℕ => 0 :: l)^[k] [] = List.replicate k 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]
    have hid : ComputableInSpace (fun l : List ℕ => l) (encList encNat) (encList encNat)
        fun l => (encList encNat l).length := budget_id (.refl _)
    exact (budget_iterate (B := f) hf (budget_const (encB := encList encNat) [])
      (budget_cons (budget_const 0) hid)
      (fun a k hk => by rw [hiter]; simpa [length_encList] using hk)
      (BigOLe.trans (.of_le hle) hS)).of_enc_eq fun a => by rw [hiter]
  have hz : ComputableInSpace (fun _ : α => 0) encA encNat S := budget_const 0
  have htable := hrep (f := fun a => 2 ^ innerAccBits (B a) (n a))
    ((budget_natSucc (encVertexWidths_top₂_budget hw)).of_enc_eq fun a => by
      simp [vertexWidths, Nat.sub_add_cancel Nat.one_le_two_pow])
    fun a => (le_vertexCatBits (B a) (n a)).2.2.2.2.1
  exact (encVertexMemory_mk_budget
    (hrep (encVertexWidths_len₁_budget hw) fun a => (le_vertexCatBits (B a) (n a)).2.2.1) hz
    (hrep (encVertexWidths_len₂_budget hw) fun a => (le_vertexCatBits (B a) (n a)).2.2.2.1) hz
    htable).of_enc_eq fun a => by
      simp [VertexMemory.ofState, vertexWidths, residues, ← List.ofFn_const]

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
theorem nestedVertexEq_inSpace {value : α → κ → ℕ} {height : α → κ → ℕ}
    {Valid : α → κ → Prop} {k₀ : α → κ}
    (hn : ComputableInSpace n encA encNat S) (hnS : ∀ a, n a ≤ S a)
    (hk₀ : ComputableInSpace k₀ encA encK S)
    (hleaf : ComputableInSpace leaf (encPair encK encA) (encOption encNat)
      fun q => (encK q.1).length + S q.2)
    (henter : ComputableInSpace enter (encPair (ExcursionRecursion.encEndpoint encK) encA) encK
      fun q => (ExcursionRecursion.encEndpoint encK q.1).length + S q.2)
    (hleave : ComputableInSpace leave (encPair (ExcursionRecursion.encEndpoint encK) encA) encK
      fun q => (ExcursionRecursion.encEndpoint encK q.1).length + S q.2)
    (hbranch : ComputableInSpace branch (encPair (ExcursionRecursion.encEndpoint encK) encA) encNat
      fun q => (ExcursionRecursion.encEndpoint encK q.1).length + S q.2)
    (hstart : ∀ a, Valid a (k₀ a))
    (hvalid : ∀ a k b, Valid a k → leaf (k, a) = none → Valid a (enter ((b, k), a)) ∧
      height a (enter ((b, k), a)) < height a k ∧ leave ((b, enter ((b, k), a)), a) = k)
    (hlen : ∀ a k, Valid a k → (encK k).length ≤ S a)
    (hvalue : ∀ a k, Valid a k → value a k < 2 ^ n a ∧ value a k = (leaf (k, a)).getD (branch
      ((decide (value a (enter ((false, k), a)) = value a (enter ((true, k), a))), k), a))) :
    ComputableInSpace (fun a => value a (k₀ a)) encA encNat
      fun a => S a + height a (k₀ a) + Nat.log2 (encA a).length := by
  let S' (a : α) : ℕ := S a + Nat.log2 (encA a).length
  have hSS (a : α) : S a ≤ S' a := Nat.le_add_right _ _
  have hS : (fun a => vertexCatBits (n a) (n a)) ≼ S :=
    BigOLe.trans ⟨vertexCatLinearConst 1, fun a => vertexCatBits_le (by omega)⟩ (.of_le hnS)
  have hw := (vertexWidths_inSpace hn hn hS).mono_le hSS
  obtain ⟨c, hc⟩ := hS
  let R := vertexProgram n leaf enter leave branch
  have hcomp : R.Computes value height Valid
      (fun a s => ∃ T : VertexCatState (n a) (n a), s = .ofState T) := {
    side := fun a => rfl
    leaf := fun {a k v} hk hl => by
      have := (hvalue a k hk).2
      change leaf (k, a) = some v at hl
      simpa [hl] using this
    valid := fun b hk hl => (hvalid _ _ b hk hl).1
    height_lt := fun b hk hl => (hvalid _ _ b hk hl).2.1
    leave := fun b hk hl => (hvalid _ _ b hk hl).2.2
    step := fun {a k s} p l hk hs => by
      obtain ⟨T, rfl⟩ := hs
      exact ⟨_, congrArg Prod.fst (nativeVertexProc_step (n a) (n a) p (value a k) (T, l))⟩
    run := fun {a k s} hk hl hs => by
      obtain ⟨T, rfl⟩ := hs
      change leaf (k, a) = none at hl
      refine ⟨_, run_nativeVertexProc (n a) (n a) (hvalue a _ (hvalid a k false hk hl).1).1
        (hvalue a _ (hvalid a k true hk hl).1).1 T 0, ?_⟩
      rw [(hvalue a k hk).2, hl, Option.getD_none, zero_add]
      change branch ((decide ((if _ then (1 : ZMod 2) else 0) = 1), k), a) = _
      congr 3
      by_cases h : value a (enter ((false, k), a)) = value a (enter ((true, k), a))
      · simp [h]
      · simp [h] }
  have hspace : R.InSpace encA encK encVertexMemory encNat S' := {
    leaf := hleaf.mono_le fun q => by have := hSS q.2; omega
    enter := henter.mono_le fun q => by have := hSS q.2; omega
    leave := hleave.mono_le fun q => by have := hSS q.2; omega
    step := by
      let Bs (q : ((Fin 64 × ℕ) × VertexMemory × ZMod 2) × α) : ℕ :=
        (encPair (encPair (encFinite (Fin 64)) encNat) (encPair encVertexMemory
          (encFinite (ZMod 2))) q.1).length + S' q.2
      have hctx : CoversContext (encPair (encPair (encFinite (Fin 64)) encNat)
          (encPair encVertexMemory (encFinite (ZMod 2)))) encA Bs :=
        .of_le fun q => by dsimp only [Bs, S']; omega
      have hS' : (fun q : ((Fin 64 × ℕ) × VertexMemory × ZMod 2) × α => S' q.2) ≼ Bs :=
        .of_le fun q => by dsimp only [Bs]; omega
      have hreg := budget_registers hctx
      have hw' := budget_ofInput hw hctx hS'
      suffices hsize : (fun q : ((Fin 64 × ℕ) × VertexMemory × ZMod 2) × α =>
          (vertexWidths (n q.2) (n q.2)).size) ≼ Bs from
        budget_step hreg.fst'.fst' hreg.fst'.snd' hw' hreg.snd'.fst' hreg.snd'.snd' hsize
      obtain ⟨c₁, h₁⟩ := hw'.length_le
      refine ⟨c₁ + 2 * c, fun q => ?_⟩
      have h₂ := h₁ q
      have h₃ := hc q.2
      have h₄ := size_vertexWidths_le (n q.2) (n q.2)
      have h₅ : c * (S q.2 + 1) ≤ c * (Bs q + 1) :=
        Nat.mul_le_mul_left c (by dsimp only [Bs, S']; omega)
      dsimp only [VertexWidths.size] at h₂ h₃ ⊢
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    out := by
      let Bs (q : (κ × ZMod 2) × α) : ℕ := (encPair encK (encFinite (ZMod 2)) q.1).length + S' q.2
      have hctx : CoversContext (encPair encK (encFinite (ZMod 2))) encA Bs :=
        .of_le fun q => by dsimp only [Bs, S']; omega
      have hreg := budget_registers hctx
      have harg := budget_prod (budget_finite (encC := encBool)
        (fun l : ZMod 2 => decide (l = 1)) hreg.snd') hreg.fst'
      have hS₁ : (fun q : (κ × ZMod 2) × α => S q.2) ≼ Bs :=
        .of_le fun q => by dsimp only [Bs, S']; omega
      have hout := budget_let harg hbranch hctx hS₁
      exact hout }
  have hfinal := hcomp.inSpace R hspace (hk₀.mono_le hSS)
    (zeroMemory_inSpace (hn.mono_le hSS) (hn.mono_le hSS)
      ⟨c, fun a => (hc a).trans (Nat.mul_le_mul_left c (Nat.succ_le_succ (hSS a)))⟩)
    (G := fun a => (12 * c + 21) * (S a + 1)) hstart (fun a => ⟨0, rfl⟩)
    (fun a k hk => (hlen a k hk).trans (by nlinarith))
    (fun a s hs => by
      obtain ⟨T, rfl⟩ := hs
      have h₁ := length_encVertexMemory_le T
      have h₂ := hc a
      dsimp only at h₂
      nlinarith)
    (fun a k hk => by
      have h₁ := Nat.size_le.2 (hvalue a k hk).1
      have h₂ := hnS a
      rw [← length_encNat_eq_size] at h₁
      nlinarith)
  refine hfinal.weaken ⟨12 * c + 24, fun a => ?_⟩
  dsimp only [S']
  nlinarith [Nat.zero_le (c * height a (k₀ a)), Nat.zero_le (c * Nat.log2 (encA a).length)]

end Program

end Cslib.Catalytic
