/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Compiler.Circuit

import CslibFrontier.Computability.Circuit.Boolean.RevHeap
import CslibFrontier.Tactic.NatLog

/-!
# Depth bound for the 4-stage power-of-2 De Morgan compiler

Defines `blockDepth` and proves
`(compiledCircuit mode C hr hC_sz).depth ≤ blockDepth mode r * C.depth`
(`depth_compiledCircuit_le`) via stage-by-stage wire depth bounds across Stages 0–3.
-/

public section

namespace Cslib.Circuits.Boolean.DLOGTIMEUniformNC

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.UniformTC
open Cslib.Circuits.Boolean.DLOGTIMEUniformNC.Internal

/-! ### Part 1: Block depth factor and wire-level depth helpers -/

/-- Uniform multiplicative depth factor per source gate layer. -/
@[expose] def blockDepth (mode : ExtGateMode) (r : ℕ) : ℕ :=
  match mode with
  | .mod (q' + 2) => 30 * r + (2 * r + 1) * (q' + 6) + 14
  | _ => 38 * r + 18

private abbrev wdAt {n : ℕ} (mode : ExtGateMode) (C : Circuit Unbounded.extSignature n 1)
    (r w : ℕ) : ℕ :=
  (wireDepthsCode n (compileGates mode n r C)).getD w 0

section DepthHelpers

variable {mode : ExtGateMode} {n r g w a b : ℕ} {C : Circuit Unbounded.extSignature n 1}

private theorem wd_const {b0 : Bool} (hr : 3 ≤ r) (hw : n ≤ w)
    (hget : (compileGates mode n r C)[w - n]? = some (.const b0, [])) :
    wdAt mode C r w = 1 :=
  getD_evalCode_compiled (depthInterpretation 1) 0 (init := List.replicate n 0)
    hr List.length_replicate hw hget

private theorem wd_not (hr : 3 ≤ r) (hw : n ≤ w)
    (hget : (compileGates mode n r C)[w - n]? = some (.not, [a])) :
    wdAt mode C r w = wdAt mode C r a + 1 := by
  have h := getD_evalCode_compiled (depthInterpretation 1) 0 (init := List.replicate n 0)
    hr List.length_replicate hw hget
  simp only [depthInterpretation, Pi.one_apply, Fin.foldl_succ_last,
    Fin.foldl_zero, Nat.zero_max] at h
  exact h

private theorem wd_bin {op : Op} (hop : signature.Arity op = 2) (hr : 3 ≤ r) (hw : n ≤ w)
    (hget : (compileGates mode n r C)[w - n]? = some (op, [a, b])) :
    wdAt mode C r w = max (wdAt mode C r a) (wdAt mode C r b) + 1 := by
  have h := getD_evalCode_compiled (depthInterpretation 1) 0 (init := List.replicate n 0)
    hr List.length_replicate hw hget
  cases op with
  | const _ | not => cases hop
  | and | or =>
    simp only [depthInterpretation, Pi.one_apply, Fin.foldl_succ_last,
      Fin.foldl_zero, Nat.zero_max] at h
    exact h

private theorem depth_compiled_falseWire (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r) :
    wdAt mode C r (falseWire (blockBase mode n r g) (2 ^ r)) = 1 :=
  wd_const hr (by dsimp only [falseWire, blockBase]; omega) (getElem?_compiled_falseWire mode C hg)

private theorem depth_compiled_trueWire (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r) :
    wdAt mode C r (trueWire (blockBase mode n r g) (2 ^ r)) = 1 :=
  wd_const hr (by dsimp only [trueWire, falseWire, blockBase]; omega)
    (getElem?_compiled_trueWire mode C hg)

/-! ### Part 2: Per-stage wire-depth bounds -/

private theorem depth_stage3_mod_cell {q' t s u B : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    (ht : t < wordWidth r) (hs : s < q' + 2) (hu : u < q' + 2) :
    wdAt (.mod (q' + 2)) C r (blkModPrev q' n r g t u) ≤ B →
    wdAt (.mod (q' + 2)) C r (blkS2 (.mod (q' + 2)) n r g (wordWidth r - 1 - t) 0 9) ≤ B →
    wdAt (.mod (q' + 2)) C r (blkS3 (.mod (q' + 2)) n r g t 7) ≤ B →
    wdAt (.mod (q' + 2)) C r (if u = 0 then falseWire (blockBase (.mod (q' + 2)) n r g) (2 ^ r)
      else modCell q' n r g t s (u - 1) 3) ≤ B + 3 + u →
    wdAt (.mod (q' + 2)) C r (modCell q' n r g t s u 3) ≤ B + 3 + (u + 1) := by
  intro hpu hbit hnot hprev
  have hsub := getElem?_compiled_stage3_mod_sub (q' := q') C hr hg_lt ht hs hu
  have hle {c u1 u2 : ℕ} {P : Prop} [Decidable P]
      (hg : (compileGates (.mod (q' + 2)) n r C)[modCell q' n r g t s u c - n]? =
        some (if P then (.and, [u1, u2]) else (.const false, [])))
      (ha : wdAt (.mod (q' + 2)) C r u1 ≤ B) (hb : wdAt (.mod (q' + 2)) C r u2 ≤ B) :
      wdAt (.mod (q' + 2)) C r (modCell q' n r g t s u c) ≤ B + 1 := by
    split_ifs at hg
    · have := wd_bin rfl hr (stage3Wire_ge ..) hg
      omega
    · have := wd_const hr (stage3Wire_ge ..) hg
      omega
  have hc0 := hle (by simpa only [modSubGate, ↓reduceIte] using hsub 0 (by decide)) hpu hnot
  simp only [Nat.add_zero] at hc0
  have hc1 := hle
    (by simpa only [modSubGate, Nat.one_ne_zero, ↓reduceIte] using hsub 1 (by decide)) hpu hbit
  have hc2 := wd_bin rfl hr (stage3Wire_ge ..)
    (by simpa only [modSubGate, Nat.reduceEqDiff, ↓reduceIte] using hsub 2 (by decide))
  rw [stage3Wire_add] at hc2
  have hc3 := wd_bin rfl hr (stage3Wire_ge ..)
    (by simpa only [modSubGate, Nat.reduceEqDiff, ↓reduceIte] using hsub 3 (by decide))
  rw [stage3Wire_add] at hc3
  omega

private theorem depth_stage3_mod_ge2 {q' D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    (hsum_d : ∀ j < wordWidth r,
      wdAt (.mod (q' + 2)) C r (blkS2 (.mod (q' + 2)) n r g j 0 9) ≤ D_in + 30 * r + 10) :
    wdAt (.mod (q' + 2)) C r (blkS3 (.mod (q' + 2)) n r g (wordWidth r) 2) ≤
      D_in + 30 * r + 12 + wordWidth r * (q' + 6) + 1 := by
  have hqb := mod_gloc_bound (q' + 2)
  have hfalse_d := depth_compiled_falseWire (.mod (q' + 2)) C hr hg_lt
  have htrue_d := depth_compiled_trueWire (.mod (q' + 2)) C hr hg_lt
  have hdfa_d : ∀ t ≤ wordWidth r, ∀ s < q' + 2,
      wdAt (.mod (q' + 2)) C r (blkModPrev q' n r g t s) ≤
        D_in + 30 * r + 12 + t * (q' + 6) := by
    intro t ht
    induction t with
    | zero =>
      intro s _
      dsimp only [modPrevWire]
      rw [ite_eq_left rfl]
      split_ifs <;> omega
    | succ t iht =>
      intro s hs
      have ht_lt : t < wordWidth r := by omega
      have hs2 := hsum_d (wordWidth r - 1 - t) (by omega)
      have hnot_d := wd_not hr (stage3Wire_ge ..)
        (getElem?_compiled_stage3_body (.mod (q' + 2)) C hr hg_lt ht_lt (gloc := 7) (by omega))
      have hacc : ∀ k ≤ q' + 2,
          wdAt (.mod (q' + 2)) C r
            (if k = 0 then falseWire (blockBase (.mod (q' + 2)) n r g) (2 ^ r)
              else modCell q' n r g t s (k - 1) 3) ≤
          D_in + 30 * r + 12 + t * (q' + 6) + 3 + k := by
        intro k hk
        induction k with
        | zero => simp only [↓reduceIte, Nat.add_zero]; omega
        | succ u ihu =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact depth_stage3_mod_cell C hr hg_lt ht_lt hs (by omega)
            (iht (by omega) u (by omega)) (by omega) (by omega) (ihu (by omega))
      have hfin := hacc (q' + 2) le_rfl
      rw [ite_eq_right (by omega)] at hfin
      dsimp only [modPrevWire]
      rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel, Nat.succ_mul t (q' + 6)]
      omega
  have h0 := hdfa_d (wordWidth r) le_rfl 0 (by omega)
  dsimp only [modPrevWire] at h0
  rw [ite_eq_right (Nat.succ_ne_zero (2 * r)), Nat.zero_mul, Nat.zero_add] at h0
  have hd := wd_not hr (stage3Wire_ge ..)
    (getElem?_compiled_stage3_rowW (.mod (q' + 2)) C hr hg_lt (gloc := 2) (by omega))
  rw [show q' + 1 = q' + 2 - 1 by omega] at hd
  omega

private theorem depth_block_stage0_leaf (mode : ExtGateMode) {D_in side idx : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : C.size ≤ 2 ^ r) (hg : g < C.size)
    (hchild : ∀ i : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      wdAt mode C r (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires i).toNat) ≤ D_in)
    (hside : side < 2) (hidx : idx < 2 ^ (2 * r)) :
    wdAt mode C r (leafWire (blockBase mode n r g) (2 ^ r) side idx) ≤ D_in + 1 := by
  set j := idx / 2 ^ r
  set v := idx % 2 ^ r
  have hv : v < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have hj : j < 2 ^ r :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr (by rwa [← pow_add, ← two_mul])
  have hget := getElem?_compiled_stage0_leaf mode C (by omega : g < 2 ^ r) hside hj hv
  rw [Nat.div_add_mod' idx (2 ^ r)] at hget
  have hw : n ≤ leafWire (blockBase mode n r g) (2 ^ r) side idx := by
    dsimp only [leafWire, blockBase]
    omega
  by_cases he : sourceHasEdge C g j v = true
  · have hv_le : wdAt mode C r (mapWirePow mode n r (2 ^ r) v) ≤ D_in := by
      simp only [sourceHasEdge, hg, ↓reduceDIte] at he
      split_ifs at he with hja
      rw [decide_eq_true_eq] at he
      exact he ▸ hchild ⟨j, hja⟩
    rw [ite_eq_left he] at hget
    split_ifs at hget
    · have := wd_bin rfl hr hw hget
      omega
    · have := wd_not hr hw hget
      omega
  · rw [ite_eq_right he] at hget
    have := wd_const hr hw hget
    omega

private theorem depth_block_stage1_csa (mode : ExtGateMode) {D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : C.size ≤ 2 ^ r) (hg : g < C.size)
    (hchild : ∀ i : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      wdAt mode C r (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires i).toNat) ≤ D_in)
    (side : ℕ) (hside : side < 2) :
    ∀ lvl ≤ 2 * r, ∀ q < 2 ^ (2 * r - lvl), ∀ word < 2, ∀ j < wordWidth r,
      wdAt mode C r (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side
        (revHeapNode (2 * r) lvl q) word j) ≤ D_in + 1 + 12 * lvl := by
  intro lvl hlvl
  have hwfD := isCodeFrom_compileGates mode C hr
  have hg_lt : g < 2 ^ r := by omega
  have hfalse_d := depth_compiled_falseWire mode C hr hg_lt
  induction lvl with
  | zero =>
    intro q hq word _ j _
    have hqP : q < 2 ^ (2 * r) := by simpa only [Nat.sub_zero] using hq
    rw [revHeapNode_zero, csaNodeWire_leaf mode hqP]
    split_ifs
    · exact depth_block_stage0_leaf mode C hr hC_sz hg hchild hside hqP
    · omega
  | succ lvl ih =>
    intro q hq word hword j hj
    set node := revHeapNode (2 * r) (lvl + 1) q
    set k := node - 2 ^ (2 * r)
    have hge : 2 ^ (2 * r) ≤ node := revHeapNode_succ_ge hlvl
    have hk_lt : k < 2 ^ (2 * r) - 1 := revHeapNode_succ_sub_lt hlvl hq
    have hq2 : 2 * q + 1 < 2 ^ (2 * r - lvl) := by nat_log
    have hlay0 (i : ℕ) (hi : i < wordWidth r) :
        wdAt mode C r (blkS1 mode n r g k side i 9) ≤ D_in + 1 + 12 * lvl + 6 ∧
        wdAt mode C r (blkS1 mode n r g k side i 14) ≤ D_in + 1 + 12 * lvl + 3 := by
      have hfa := depth_fullAdderGate hwfD (stage1Wire_ge ..)
        (getElem?_compiled_stage1_fa0 mode C hr hg_lt hk_lt hside hi)
      simp only [stage1Wire_add, Nat.zero_add, k, node, two_mul_revHeapNode_succ_sub hlvl,
        revHeapNode_add_one] at hfa
      have := ih (by omega) (2 * q) (by omega) 0 (by decide) i hi
      have := ih (by omega) (2 * q) (by omega) 1 (by decide) i hi
      have := ih (by omega) (2 * q + 1) hq2 0 (by decide) i hi
      dsimp only [wdAt, k, node] at *
      omega
    have hlay1 (i : ℕ) (hi : i < wordWidth r) :
        wdAt mode C r (blkS1 mode n r g k side i 24) ≤ D_in + 1 + 12 * (lvl + 1) ∧
        wdAt mode C r (blkS1 mode n r g k side i 29) ≤ D_in + 1 + 12 * (lvl + 1) := by
      have hfa := depth_fullAdderGate hwfD (stage1Wire_ge ..)
        (getElem?_compiled_stage1_fa1 mode C hr hg_lt hk_lt hside hi)
      simp only [stage1Wire_add, Nat.reduceAdd, k, node, two_mul_revHeapNode_succ_sub hlvl,
        revHeapNode_add_one] at hfa
      have := (hlay0 i hi).1
      have := ih (by omega) (2 * q + 1) hq2 1 (by decide) i hi
      split_ifs at hfa <;>
        · have := (hlay0 (i - 1) (by omega)).2
          dsimp only [wdAt, k, node] at *
          omega
    rcases (by omega : word = 0 ∨ word = 1) with rfl | rfl
    · rw [csaNodeWire_internal_zero mode hge]
      exact (hlay1 j hj).1
    · rw [csaNodeWire_internal_one mode hge]
      split_ifs
      · omega
      · exact (hlay1 (j - 1) (by omega)).2

private theorem depth_block_stage2_ripple (mode : ExtGateMode) {D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : C.size ≤ 2 ^ r) (hg : g < C.size)
    (hchild : ∀ i : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      wdAt mode C r (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires i).toNat) ≤ D_in)
    (side : ℕ) (hside : side < 2) (j : ℕ) (hj : j < wordWidth r) :
    wdAt mode C r (blkS2 mode n r g j side 9) ≤ D_in + 30 * r + 10 := by
  have hwfD := isCodeFrom_compileGates mode C hr
  have hg_lt : g < 2 ^ r := by omega
  have hfalse_d := depth_compiled_falseWire mode C hr hg_lt
  have htop_ge : 2 ^ (2 * r) ≤ 2 ^ (2 * r) + (2 ^ (2 * r) - 2) := Nat.le_add_right _ _
  have hroot (word : ℕ) (hword : word < 2) (i : ℕ) (hi : i < wordWidth r) :=
    depth_block_stage1_csa mode C hr hC_sz hg hchild side hside
      (2 * r) le_rfl 0 (by simp) word hword i hi
  have hfa_step (k : ℕ) (hk : k < wordWidth r)
      (hC : wdAt mode C r (if k = 0 then falseWire (blockBase mode n r g) (2 ^ r)
          else blkS2 mode n r g (k - 1) side 14) ≤ D_in + 1 + 24 * r + 3 * k) :
      wdAt mode C r (blkS2 mode n r g k side 9) ≤ D_in + 1 + 24 * r + 3 * k + 6 ∧
      wdAt mode C r (blkS2 mode n r g k side 14) ≤ D_in + 1 + 24 * r + 3 * (k + 1) := by
    have hfa := depth_fullAdderGate hwfD (stage2Wire_ge ..)
      (getElem?_compiled_stage2_fa mode C hr hg_lt hside hk)
    rw [stage2Wire_add, stage2Wire_add, Nat.zero_add, Nat.zero_add] at hfa
    have h0 := hroot 0 (by decide) k hk
    rw [revHeapNode_top (by omega), csaNodeWire_internal_zero mode htop_ge,
      Nat.add_sub_cancel_left] at h0
    have h1 := hroot 1 (by decide) k hk
    rw [revHeapNode_top (by omega), csaNodeWire_internal_one mode htop_ge,
      Nat.add_sub_cancel_left] at h1
    dsimp only [wdAt] at *
    omega
  have hrip_c : ∀ k ≤ wordWidth r,
      wdAt mode C r (if k = 0 then falseWire (blockBase mode n r g) (2 ^ r)
          else blkS2 mode n r g (k - 1) side 14) ≤ D_in + 1 + 24 * r + 3 * k := by
    intro k hk
    induction k with
    | zero => simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]; omega
    | succ k ih =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact (hfa_step k (by omega) (ih (by omega))).2
  have := (hfa_step j hj (hrip_c j (by omega))).1
  dsimp only [wordWidth] at hj
  omega

private theorem depth_block_stage3_any_ge (mode : ExtGateMode) {D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    (hsum_d : ∀ side < 2, ∀ j < wordWidth r,
      wdAt mode C r (blkS2 mode n r g j side 9) ≤ D_in + 30 * r + 10) :
    (∀ side < 2, ∀ k ≤ wordWidth r,
      wdAt mode C r (if k = 0 then falseWire (blockBase mode n r g) (2 ^ r)
          else blkS3 mode n r g (k - 1) side) ≤ D_in + 30 * r + 10 + k) ∧
    (∀ k ≤ wordWidth r,
      wdAt mode C r (if k = 0 then trueWire (blockBase mode n r g) (2 ^ r)
          else blkS3 mode n r g (k - 1) 6) ≤ D_in + 30 * r + 12 + 4 * k) := by
  have hq4 := qPad_two_pow_ge_16 mode
  have hfalse_d := depth_compiled_falseWire mode C hr hg_lt
  have htrue_d := depth_compiled_trueWire mode C hr hg_lt
  refine ⟨fun side hside k hk => ?_, fun k hk => ?_⟩
  · induction k with
    | zero => simp only [↓reduceIte, Nat.add_zero]; omega
    | succ k ih =>
      have hget := getElem?_compiled_stage3_body mode C hr hg_lt (by omega : k < wordWidth r)
        (gloc := side) (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have := hsum_d side hside k (by omega)
      have := ih (by omega)
      rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
        · have := wd_bin rfl hr (stage3Wire_ge ..) hget
          omega
  · induction k with
    | zero => simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]; omega
    | succ k ih =>
      have hg3 (gl : ℕ) (hgl : gl < 2 ^ mode.qPad) :=
        getElem?_compiled_stage3_body mode C hr hg_lt (by omega : k < wordWidth r) hgl
      have := wd_not hr (stage3Wire_ge ..) (hg3 2 (by omega))
      have := wd_bin rfl hr (stage3Wire_ge ..) (hg3 3 (by omega))
      have := wd_bin rfl hr (stage3Wire_ge ..) (hg3 4 (by omega))
      have := wd_bin rfl hr (stage3Wire_ge ..) (hg3 5 (by omega))
      have := wd_bin rfl hr (stage3Wire_ge ..) (hg3 6 (by omega))
      have := hsum_d 0 (by decide) k (by omega)
      have := hsum_d 1 (by decide) k (by omega)
      have := ih (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      omega

private theorem depth_block_stage3_rowW_two (mode : ExtGateMode) {D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    (hsum_d : ∀ side < 2, ∀ j < wordWidth r,
      wdAt mode C r (blkS2 mode n r g j side 9) ≤ D_in + 30 * r + 10) :
    wdAt mode C r (blkS3 mode n r g (wordWidth r) 2) + 1 ≤ D_in + blockDepth mode r := by
  have hW_ne : wordWidth r ≠ 0 := Nat.succ_ne_zero (2 * r)
  match mode with
  | .maj =>
    have hge := (depth_block_stage3_any_ge .maj C hr hg_lt hsum_d).2 (wordWidth r) le_rfl
    rw [ite_eq_right hW_ne] at hge
    have h2 := wd_bin rfl hr (stage3Wire_ge ..)
      (getElem?_compiled_stage3_rowW .maj C hr hg_lt (gloc := 2) (by decide))
    dsimp only [blockDepth, wordWidth] at hge h2 ⊢
    omega
  | .mod 0 =>
    have hq4 := qPad_two_pow_ge_16 (.mod 0)
    have hT := (depth_block_stage3_any_ge (.mod 0) C hr hg_lt hsum_d).1 0 (by decide)
      (wordWidth r) le_rfl
    rw [ite_eq_right hW_ne] at hT
    have h2 := wd_bin rfl hr (stage3Wire_ge ..)
      (getElem?_compiled_stage3_rowW (.mod 0) C hr hg_lt (gloc := 2) (by omega))
    dsimp only [blockDepth, wordWidth] at hT h2 ⊢
    omega
  | .mod 1 =>
    have hq4 := qPad_two_pow_ge_16 (.mod 1)
    have := wd_const hr (stage3Wire_ge ..)
      (getElem?_compiled_stage3_rowW (.mod 1) C hr hg_lt (gloc := 2) (by omega))
    dsimp only [blockDepth]
    omega
  | .mod (q' + 2) =>
    have := depth_stage3_mod_ge2 C hr hg_lt (hsum_d 0 (by decide))
    dsimp only [blockDepth, wordWidth] at this ⊢
    omega

private theorem depth_block_le (mode : ExtGateMode) {D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : C.size ≤ 2 ^ r) (hg : g < C.size)
    (hchild : ∀ i : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      wdAt mode C r (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires i).toNat) ≤
        D_in) :
    wdAt mode C r (mapWirePow mode n r (2 ^ r) (n + g)) ≤ D_in + blockDepth mode r := by
  have hg_lt : g < 2 ^ r := by omega
  have hq4 := qPad_two_pow_ge_16 mode
  have hsum_d (side : ℕ) (hside : side < 2) (j : ℕ) (hj : j < wordWidth r) :=
    depth_block_stage2_ripple mode C hr hC_sz hg hchild side hside j hj
  obtain ⟨hany_d, _⟩ := depth_block_stage3_any_ge mode C hr hg_lt hsum_d
  have hW_ne : wordWidth r ≠ 0 := Nat.succ_ne_zero (2 * r)
  have hT_W := hany_d 0 (by decide) (wordWidth r) le_rfl
  rw [ite_eq_right hW_ne] at hT_W
  have hW_not (side : ℕ) (hside : side < 2) :
      wdAt mode C r (blkS3 mode n r g (wordWidth r) side) ≤
        D_in + 30 * r + 10 + wordWidth r + 1 := by
    have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := side) (by omega)
    have h1 := hany_d side hside (wordWidth r) le_rfl
    rw [ite_eq_right hW_ne] at h1
    rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
      · have := wd_not hr (stage3Wire_ge ..) hget
        omega
  have hW_2 := depth_block_stage3_rowW_two mode C hr hg_lt hsum_d
  rw [mapWirePow_gate_eq]
  have hd := wd_bin rfl hr (stage3Wire_ge ..)
    (getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := 3) (by omega))
  rw [max_self] at hd
  have hlo : D_in + 30 * r + 10 + wordWidth r + 2 ≤ D_in + blockDepth mode r := by
    match mode with
    | .maj | .mod 0 | .mod 1 => dsimp only [blockDepth, wordWidth]; omega
    | .mod (q' + 2) =>
      dsimp only [blockDepth, wordWidth]
      have := Nat.le_mul_of_pos_right (2 * r + 1) (by omega : 0 < q' + 6)
      omega
  have := hW_not 0 (by decide)
  have := hW_not 1 (by decide)
  split_ifs at hd <;> omega

end DepthHelpers

/-- **Multiplicative depth bound for `compiledCircuit`**:
`(compiledCircuit mode C hr hC_sz).depth ≤ blockDepth mode r * C.depth`. -/
theorem depth_compiledCircuit_le (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    (compiledCircuit mode C hr hC_sz).depth ≤ blockDepth mode r * C.depth := by
  set D := compiledCircuit mode C hr hC_sz
  rw [← depthCode_code, code_compiledCircuit]
  simp only [depthCode, List.foldl_cons, List.foldl_nil, Nat.zero_max]
  have hwire : ∀ w : Wire n C.size,
      wdAt mode C r (mapWirePow mode n r (2 ^ r) w.toNat) ≤
        blockDepth mode r * C.program.wireDepths w := by
    refine C.program.wire_induction (fun i => ?_) (fun g ih => ?_)
    · rw [Wire.toNat_input, Program.wireDepths_input, Nat.mul_zero]
      dsimp only [wdAt, mapWirePow, wireDepthsCode]
      rw [ite_eq_left i.isLt, getD_evalCode_of_lt _ _ _ _ (by simp [i.isLt])]
      simp
    · rw [Wire.toNat_gate]
      change wdAt mode C r (mapWirePow mode n r (2 ^ r) (n + g.val)) ≤
        blockDepth mode r * C.program.depths g
      have hchild : ∀ i : Fin (C.program.lines g).op.arity,
          wdAt mode C r (mapWirePow mode n r (2 ^ r) ((C.program.lines g).wires i).toNat) ≤
            blockDepth mode r * (C.program.depths g - 1) := fun i =>
        (ih i).trans (Nat.mul_le_mul_left _ (by have := C.program.wireDepths_lines_lt g i; omega))
      exact (depth_block_le mode C hr hC_sz g.isLt hchild).trans_eq
        (by rw [← Nat.mul_add_one, Nat.sub_add_cancel (C.program.depths_pos g)])
  refine (hwire (C.outputs 0)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← Circuit.depthWith_one, Circuit.depthWith_eq_sup]
  simpa only [Program.wireDepthsWith_one] using
    Finset.le_sup (f := fun j => Program.wireDepthsWith 1 C.program (C.outputs j))
      (Finset.mem_univ (0 : Fin 1))

end Cslib.Circuits.Boolean.DLOGTIMEUniformNC
