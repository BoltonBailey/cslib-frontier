/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Compiler.Circuit

import CslibFrontier.Computability.Circuit.Boolean.RevHeap
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import CslibFrontier.Tactic.NatLog

/-!
# Semantic correctness of the 4-stage power-of-2 De Morgan compiler

Proves that `compiledCircuit mode C hr hC_sz` computes the exact same Boolean function as `C` under
`mode.interp` (`eval_compiledCircuit`) via Stage-0 leaf counting, Stage-1 4-to-2 CSA reduction,
Stage-2 ripple-carry resolution, and Stage-3 `anyT`/`anyF`/`F ≤ T`/`MOD_q` readout and selection.
-/

public section

namespace Cslib.Circuits.Boolean.DLOGTIMEUniformNC

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.UniformTC
open Cslib.Circuits.Boolean.DLOGTIMEUniformNC.Internal

/-! ### Part 1: Wire-level trace evaluation helpers -/

private abbrev trAt {n : ℕ} (mode : ExtGateMode) (C : Circuit Unbounded.extSignature n 1)
    (r : ℕ) (x : List Bool) (w : ℕ) : Bool :=
  (evalCode interpretation false x (compileGates mode n r C)).getD w false

private abbrev csaWordVal (mode : ExtGateMode) (tr : List Bool) (base r side nodeIdx word : ℕ) :
    ℕ :=
  traceWordVal tr (wordWidth r) (csaNodeWire mode base (2 ^ r) side nodeIdx word)

section EvalHelpers

variable {mode : ExtGateMode} {n r g w a b : ℕ} {C : Circuit Unbounded.extSignature n 1}
  {x : List Bool}

private theorem ev_const {b0 : Bool} (hr : 3 ≤ r) (hx : x.length = n) (hw : n ≤ w)
    (hget : (compileGates mode n r C)[w - n]? = some (.const b0, [])) :
    trAt mode C r x w = b0 :=
  getD_evalCode_compiled interpretation false hr hx hw hget

private theorem ev_not (hr : 3 ≤ r) (hx : x.length = n) (hw : n ≤ w)
    (hget : (compileGates mode n r C)[w - n]? = some (.not, [a])) :
    trAt mode C r x w = !trAt mode C r x a :=
  getD_evalCode_compiled interpretation false hr hx hw hget

private theorem ev_and (hr : 3 ≤ r) (hx : x.length = n) (hw : n ≤ w)
    (hget : (compileGates mode n r C)[w - n]? = some (.and, [a, b])) :
    trAt mode C r x w = (trAt mode C r x a && trAt mode C r x b) :=
  getD_evalCode_compiled interpretation false hr hx hw hget

private theorem ev_or (hr : 3 ≤ r) (hx : x.length = n) (hw : n ≤ w)
    (hget : (compileGates mode n r C)[w - n]? = some (.or, [a, b])) :
    trAt mode C r x w = (trAt mode C r x a || trAt mode C r x b) :=
  getD_evalCode_compiled interpretation false hr hx hw hget

private theorem eval_compiled_falseWire (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r) (hx : x.length = n) :
    trAt mode C r x (falseWire (blockBase mode n r g) (2 ^ r)) = false :=
  ev_const hr hx (by dsimp only [falseWire, blockBase]; omega)
    (getElem?_compiled_falseWire mode C hg)

private theorem eval_compiled_trueWire (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r) (hx : x.length = n) :
    trAt mode C r x (trueWire (blockBase mode n r g) (2 ^ r)) = true :=
  ev_const hr hx (by dsimp only [trueWire, falseWire, blockBase]; omega)
    (getElem?_compiled_trueWire mode C hg)

private theorem getD_ite_falseWire {tr : List Bool} {f u : ℕ} (hf : tr.getD f false = false)
    (p : Prop) [Decidable p] :
    tr.getD (if p then f else u) false = if p then false else tr.getD u false := by
  split_ifs
  · exact hf
  · rfl

/-! ### Part 2: Stages 0, 1, and 2 (leaf counts, CSA tree, ripple-carry resolution) -/

private theorem isCodeFrom_of_len (mode : ExtGateMode) (C : Circuit Unbounded.extSignature n 1)
    (hr : 3 ≤ r) (hx : x.length = n) :
    Program.IsCodeFrom signature x.length 0 (compileGates mode n r C) :=
  hx ▸ isCodeFrom_compileGates mode C hr

private theorem eval_block_stage1_csa (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hx : x.length = n) (side : ℕ) (hside : side < 2) :
    let tr := evalCode interpretation false x (compileGates mode n r C)
    let base := blockBase mode n r g
    let P := 2 ^ (2 * r)
    (csaWordVal mode tr base r side (P + (P - 2)) 0 +
      csaWordVal mode tr base r side (P + (P - 2)) 1) % 2 ^ wordWidth r =
      (∑ idx ∈ Finset.range P, (tr.getD (leafWire base (2 ^ r) side idx) false).toNat) %
        2 ^ wordWidth r := by
  intro tr base P
  have hwfD := isCodeFrom_of_len mode C hr hx
  have hfalse : tr.getD (falseWire base (2 ^ r)) false = false :=
    eval_compiled_falseWire mode C hr hg hx
  have htree : ∀ lvl ≤ 2 * r, ∀ q < 2 ^ (2 * r - lvl),
      (csaWordVal mode tr base r side (revHeapNode (2 * r) lvl q) 0 +
        csaWordVal mode tr base r side (revHeapNode (2 * r) lvl q) 1) % 2 ^ wordWidth r =
      (∑ idx ∈ Finset.Ico (q * 2 ^ lvl) ((q + 1) * 2 ^ lvl),
        (tr.getD (leafWire base (2 ^ r) side idx) false).toNat) % 2 ^ wordWidth r := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq
      have hqP : q < P := by simpa only [Nat.sub_zero] using hq
      have hlf {w j : ℕ} (h : ¬(w = 0 ∧ j = 0)) :
          tr.getD (csaNodeWire mode base (2 ^ r) side q w j) false = false := by
        rw [csaNodeWire_leaf mode hqP, ite_eq_right h]
        exact hfalse
      rw [revHeapNode_zero, pow_zero, mul_one, mul_one, Nat.Ico_succ_singleton,
        Finset.sum_singleton, csaWordVal, csaWordVal,
        traceWordVal_eq_zero (wire := csaNodeWire mode base (2 ^ r) side q 1)
          fun _ _ => hlf (by omega),
        Nat.add_zero, traceWordVal_bit0 (by dsimp only [wordWidth]; omega)
          fun _ _ h => hlf (by omega),
        csaNodeWire_leaf mode hqP, ite_eq_left ⟨rfl, rfl⟩]
    | succ lvl ih =>
      intro q hq
      set node := revHeapNode (2 * r) (lvl + 1) q
      set k := node - P
      have hge : P ≤ node := revHeapNode_succ_ge hlvl
      have hk_lt : k < P - 1 := revHeapNode_succ_sub_lt hlvl hq
      have hq2 : 2 * q + 1 < 2 ^ (2 * r - lvl) := by nat_log
      rw [csaWordVal, csaWordVal, traceWordVal_csa42_mod (tr := tr) (w := wordWidth r)
          (out0 := csaNodeWire mode base (2 ^ r) side node 0)
          (out1 := csaNodeWire mode base (2 ^ r) side node 1)
          (s1 := fun j => blkS1 mode n r g k side j 9)
          (c1 := fun j => blkS1 mode n r g k side j 14)
          (s2 := fun j => blkS1 mode n r g k side j 24)
          (c2 := fun j => blkS1 mode n r g k side j 29)
          (fun j hj => by
            simpa only [stage1Wire_add, Nat.zero_add] using eval_fullAdderGate hwfD hx
              (stage1Wire_ge ..) (getElem?_compiled_stage1_fa0 mode C hr hg hk_lt hside hj))
          (fun j hj => by
            simpa only [tr, base, stage1Wire_add, getD_ite_falseWire hfalse] using
              eval_fullAdderGate hwfD hx (stage1Wire_ge ..)
                (getElem?_compiled_stage1_fa1 mode C hr hg hk_lt hside hj))
          (fun _ _ => by rw [csaNodeWire_internal_zero mode hge])
          (fun _ _ => by rw [csaNodeWire_internal_one mode hge, getD_ite_falseWire hfalse]),
        Nat.add_mod, two_mul_revHeapNode_succ_sub hlvl, revHeapNode_add_one,
        ih (by omega) (2 * q) (by omega), ih (by omega) (2 * q + 1) hq2, ← Nat.add_mod,
        show q * 2 ^ (lvl + 1) = 2 * q * 2 ^ lvl by
          rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm q 2],
        show (q + 1) * 2 ^ (lvl + 1) = (2 * q + 1 + 1) * 2 ^ lvl by
          rw [pow_succ', ← Nat.mul_assoc, show (q + 1) * 2 = 2 * q + 1 + 1 by omega],
        Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_right _ (by omega))]
  have htop := htree (2 * r) le_rfl 0 (by simp only [Nat.sub_self, pow_zero, Nat.one_pos])
  rwa [revHeapNode_top (by omega), Nat.zero_mul, Nat.zero_add, one_mul,
    Nat.Ico_zero_eq_range] at htop

private theorem eval_block_stage2_ripple (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hx : x.length = n) (side : ℕ) (hside : side < 2) :
    let W := wordWidth r
    let sumBits : BitString W := fun j => trAt mode C r x (blkS2 mode n r g j.val side 9)
    (BitString.equivFin W sumBits : ℕ) =
      ∑ idx ∈ Finset.range (2 ^ (2 * r)),
        (trAt mode C r x (leafWire (blockBase mode n r g) (2 ^ r) side idx)).toNat := by
  intro W sumBits
  have hwfD := isCodeFrom_of_len mode C hr hx
  have hfalse := eval_compiled_falseWire mode C hr hg hx
  set P := 2 ^ (2 * r)
  let A : BitString W := fun j =>
    trAt mode C r x (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (P + (P - 2)) 0 j.val)
  let B : BitString W := fun j =>
    trAt mode C r x (csaNodeWire mode (blockBase mode n r g) (2 ^ r) side (P + (P - 2)) 1 j.val)
  let Cc : BitString W :=
    fun j => if j.val = 0 then false else trAt mode C r x (blkS2 mode n r g (j.val - 1) side 14)
  have hfa (k : ℕ) (hk : k < W) :
      trAt mode C r x (blkS2 mode n r g k side 9) = ((A ⟨k, hk⟩ ^^ B ⟨k, hk⟩) ^^ Cc ⟨k, hk⟩) ∧
      trAt mode C r x (blkS2 mode n r g k side 14) = maj3 (A ⟨k, hk⟩) (B ⟨k, hk⟩) (Cc ⟨k, hk⟩) := by
    have h := eval_fullAdderGate hwfD hx (stage2Wire_ge ..)
      (getElem?_compiled_stage2_fa mode C hr hg hside hk)
    dsimp only [A, B, Cc, trAt, P] at h ⊢
    rw [stage2Wire_add, stage2Wire_add, Nat.zero_add, Nat.zero_add] at h
    simpa only [csaNodeWire_internal_zero mode (Nat.le_add_right _ _),
      csaNodeWire_internal_one mode (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, getD_ite_falseWire hfalse] using h
  have hsum : sumBits = csaSum A B Cc := funext fun j => (hfa j.val j.isLt).1
  have hcar : Cc = csaCarry A B Cc := funext fun j => by
    change (if j.val = 0 then false else trAt mode C r x (blkS2 mode n r g (j.val - 1) side 14)) =
      csaCarry A B Cc j
    dsimp only [csaCarry]
    split_ifs <;> first | omega | rfl | exact (hfa (j.val - 1) (by omega)).2
  have hmod := val_csaSum_add_val_csaCarry_mod A B Cc
  rw [← hsum, ← hcar] at hmod
  have hcancel := Nat.ModEq.add_right_cancel' (BitString.equivFin W Cc : ℕ) hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt (BitString.equivFin W sumBits).isLt] at hcancel
  have hsum_lt : (∑ idx ∈ Finset.range P,
      (trAt mode C r x (leafWire (blockBase mode n r g) (2 ^ r) side idx)).toNat) < 2 ^ W :=
    ((Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans_eq
      (by simp : (∑ _ ∈ Finset.range P, 1) = P)).trans_lt (by
      dsimp only [P, W, wordWidth]
      rw [pow_succ']
      have := Nat.two_pow_pos (2 * r)
      omega)
  have hcsa : ((BitString.equivFin W A : ℕ) + (BitString.equivFin W B : ℕ)) % 2 ^ W =
      (∑ idx ∈ Finset.range P,
        (trAt mode C r x (leafWire (blockBase mode n r g) (2 ^ r) side idx)).toNat) % 2 ^ W :=
    eval_block_stage1_csa mode C hr hg hx side hside
  rw [Nat.mod_eq_of_lt hsum_lt] at hcsa
  exact hcancel.trans hcsa

private theorem eval_block_stage0_counts (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : n + C.size ≤ 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r))
    (hg : g < C.size) (hx : x.length = n) :
    let base := blockBase mode n r g
    let line := C.program.lines ⟨g, hg⟩
    (∑ idx ∈ Finset.range (2 ^ (2 * r)), (trAt mode C r x (leafWire base (2 ^ r) 0 idx)).toNat) =
      (Finset.univ.filter fun i : Fin line.op.arity =>
        trAt mode C r x (mapWirePow mode n r (2 ^ r) (line.wires i).toNat) = true).card ∧
    (∑ idx ∈ Finset.range (2 ^ (2 * r)), (trAt mode C r x (leafWire base (2 ^ r) 1 idx)).toNat) =
      (Finset.univ.filter fun i : Fin line.op.arity =>
        trAt mode C r x (mapWirePow mode n r (2 ^ r) (line.wires i).toNat) = false).card := by
  intro base line
  have hg_lt : g < 2 ^ r := by omega
  have har : line.op.arity ≤ 2 ^ r := Program.fanInAtMost_iff.mp hC_fi ⟨g, hg⟩
  have hleaf (side j v : ℕ) (hside : side < 2) (hj : j < 2 ^ r) (hv : v < 2 ^ r) :
      trAt mode C r x (leafWire base (2 ^ r) side (j * 2 ^ r + v)) =
        if sourceHasEdge C g j v then
          if side = 0 then trAt mode C r x (mapWirePow mode n r (2 ^ r) v)
          else !trAt mode C r x (mapWirePow mode n r (2 ^ r) v)
        else false := by
    have hget := getElem?_compiled_stage0_leaf mode C hg_lt hside hj hv
    have hw : n ≤ leafWire base (2 ^ r) side (j * 2 ^ r + v) := by
      dsimp only [leafWire, base, blockBase]; omega
    split_ifs at hget ⊢
    · simpa only [Bool.and_self] using ev_and hr hx hw hget
    · exact ev_not hr hx hw hget
    · exact ev_const hr hx hw hget
  have hcount (side : ℕ) (hside : side < 2) :
      (∑ idx ∈ Finset.range (2 ^ (2 * r)),
          (trAt mode C r x (leafWire base (2 ^ r) side idx)).toNat) =
        (Finset.univ.filter fun i : Fin line.op.arity =>
          trAt mode C r x (mapWirePow mode n r (2 ^ r) (line.wires i).toNat) =
            decide (side = 0)).card := by
    rw [two_mul, pow_add, Finset.sum_range_mul_blocks,
      ← Finset.sum_subset (Finset.range_mono har) fun j hjR hjnot =>
        Finset.sum_eq_zero fun v _ => by
          rw [hleaf side j v.val hside (Finset.mem_range.mp hjR) v.isLt,
            show sourceHasEdge C g j v.val = false by
              simp only [sourceHasEdge, hg, ↓reduceDIte, line,
                show ¬j < line.op.arity by simpa using hjnot]]
          rfl,
      ← Fin.sum_univ_eq_sum_range, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.val < 2 ^ r := lt_of_lt_of_le j.isLt har
    have hv0 : (line.wires j).toNat < 2 ^ r := (line.wires j).toNat_lt.trans_le hC_sz
    rw [Finset.sum_eq_single ⟨(line.wires j).toNat, hv0⟩]
    · rw [hleaf side j.val _ hside hj_lt hv0,
        ite_eq_left (by simp only [sourceHasEdge, hg, ↓reduceDIte, j.isLt, line, decide_true])]
      by_cases hs0 : side = 0 <;>
        · simp only [hs0, ↓reduceIte, decide_true, decide_false]
          cases trAt mode C r x (mapWirePow mode n r (2 ^ r) (line.wires j).toNat) <;> rfl
    · intro v _ hne
      rw [hleaf side j.val v.val hside hj_lt v.isLt,
        show sourceHasEdge C g j.val v.val = false by
          simp only [sourceHasEdge, hg, ↓reduceDIte, j.isLt, line, decide_eq_false_iff_not]
          exact fun h => hne (Fin.ext h.symm)]
      rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  exact ⟨by simpa using hcount 0 (by decide), by simpa using hcount 1 (by decide)⟩

/-! ### Part 3: Stage 3 (`MOD_q` DFA, `any`, `F ≤ T`, selector) and `eval_compiledCircuit` -/

private def modeTargetBool : ExtGateMode → ℕ → ℕ → Bool
  | .maj, Tval, Fval => decide (Fval ≤ Tval)
  | .mod q, Tval, _ => decide (Tval % q ≠ 0)

private theorem bool_mod_step_iff (p b0 : Bool) (u s q : ℕ) :
    ((if 2 * u % q = s then p && !b0 else false) = true ∨
      (if (2 * u + 1) % q = s then p && b0 else false) = true) ↔
      p = true ∧ (2 * u + b0.toNat) % q = s := by
  cases b0 <;>
    simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, ite_self,
      Bool.false_eq_true, or_false, false_or, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;>
    split_ifs <;> simp_all

private theorem msbModDFA_spec {W q Tval : ℕ} (hq : 0 < q) (hT : Tval < 2 ^ W)
    {P : ℕ → ℕ → Prop} (h0 : ∀ s < q, P 0 s ↔ s = 0)
    (hstep : ∀ t < W, ∀ s < q,
      P (t + 1) s ↔ ∃ u < q, P t u ∧ (2 * u + (Tval.testBit (W - 1 - t)).toNat) % q = s) :
    ∀ t ≤ W, ∀ s < q, P t s ↔ (Tval / 2 ^ (W - t)) % q = s := by
  intro t ht
  induction t with
  | zero =>
    intro s hs
    rw [h0 s hs, Nat.sub_zero, Nat.div_eq_of_lt hT, Nat.zero_mod, eq_comm]
  | succ t iht =>
    intro s hs
    rw [hstep t (by omega) s hs,
      show Tval / 2 ^ (W - (t + 1)) =
          2 * (Tval / 2 ^ (W - t)) + (Tval.testBit (W - 1 - t)).toNat by
        rw [show W - t = (W - (t + 1)) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul,
          show W - 1 - t = W - (t + 1) by omega, Nat.toNat_testBit, Nat.div_add_mod]]
    refine ⟨fun ⟨u, hu, htu, hmod⟩ => ?_, fun hmod =>
      ⟨(Tval / 2 ^ (W - t)) % q, Nat.mod_lt _ hq, (iht (by omega) _ (Nat.mod_lt _ hq)).mpr rfl,
        by rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hmod]⟩⟩
    have hu' := (iht (by omega) u hu).mp htu
    rw [Nat.add_mod, Nat.mul_mod, hu', ← Nat.mod_eq_of_lt hu, ← Nat.mul_mod, ← Nat.add_mod]
    exact hmod

private theorem eval_stage3_mod_cell {q' t s u : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    (ht : t < wordWidth r) (hs : s < q' + 2) (hu : u < q' + 2) (hx : x.length = n) :
    trAt (.mod (q' + 2)) C r x (modCell q' n r g t s u 3) = true ↔
      trAt (.mod (q' + 2)) C r x (if u = 0 then falseWire (blockBase (.mod (q' + 2)) n r g) (2 ^ r)
          else modCell q' n r g t s (u - 1) 3) = true ∨
      (trAt (.mod (q' + 2)) C r x (blkModPrev q' n r g t u) = true ∧
        (2 * u + (trAt (.mod (q' + 2)) C r x
          (blkS2 (.mod (q' + 2)) n r g (wordWidth r - 1 - t) 0 9)).toNat) % (q' + 2) = s) := by
  have hqb := mod_gloc_bound (q' + 2)
  have hnot := ev_not hr hx (stage3Wire_ge ..)
    (getElem?_compiled_stage3_body (.mod (q' + 2)) C hr hg_lt ht (gloc := 7) (by omega))
  have hsub := getElem?_compiled_stage3_mod_sub (q' := q') C hr hg_lt ht hs hu
  have hev_ite {c u1 u2 : ℕ} {P : Prop} [Decidable P]
      (hget : (compileGates (.mod (q' + 2)) n r C)[modCell q' n r g t s u c - n]? =
        some (if P then (.and, [u1, u2]) else (.const false, []))) :
      trAt (.mod (q' + 2)) C r x (modCell q' n r g t s u c) =
        if P then trAt (.mod (q' + 2)) C r x u1 && trAt (.mod (q' + 2)) C r x u2 else false := by
    split_ifs at hget ⊢
    · exact ev_and hr hx (stage3Wire_ge ..) hget
    · exact ev_const hr hx (stage3Wire_ge ..) hget
  have hc0 := hev_ite (by simpa only [modSubGate, ↓reduceIte] using hsub 0 (by decide))
  simp only [Nat.add_zero] at hc0
  rw [hnot] at hc0
  have hc1 := hev_ite
    (by simpa only [modSubGate, Nat.one_ne_zero, ↓reduceIte] using hsub 1 (by decide))
  have hc2 := ev_or hr hx (stage3Wire_ge ..)
    (by simpa only [modSubGate, Nat.reduceEqDiff, ↓reduceIte] using hsub 2 (by decide))
  rw [stage3Wire_add] at hc2
  have hc3 := ev_or hr hx (stage3Wire_ge ..)
    (by simpa only [modSubGate, Nat.reduceEqDiff, ↓reduceIte] using hsub 3 (by decide))
  rw [stage3Wire_add] at hc3
  rw [hc3, Bool.or_eq_true, hc2, Bool.or_eq_true, hc0, hc1, bool_mod_step_iff]

private theorem eval_stage3_mod_ge2 {q' : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r) (hx : x.length = n) :
    let W := wordWidth r
    let Tbits : BitString W :=
      fun j => trAt (.mod (q' + 2)) C r x (blkS2 (.mod (q' + 2)) n r g j.val 0 9)
    trAt (.mod (q' + 2)) C r x (blkS3 (.mod (q' + 2)) n r g W 2) =
      decide ((BitString.equivFin W Tbits : ℕ) % (q' + 2) ≠ 0) := by
  intro W Tbits
  set Tval := (BitString.equivFin W Tbits : ℕ)
  have hqb := mod_gloc_bound (q' + 2)
  have hfalse := eval_compiled_falseWire (.mod (q' + 2)) C hr hg_lt hx
  have htrue := eval_compiled_trueWire (.mod (q' + 2)) C hr hg_lt hx
  have hacc (t : ℕ) (ht : t < W) (s : ℕ) (hs : s < q' + 2) : ∀ k ≤ q' + 2,
      trAt (.mod (q' + 2)) C r x (if k = 0 then falseWire (blockBase (.mod (q' + 2)) n r g) (2 ^ r)
          else modCell q' n r g t s (k - 1) 3) = true ↔
        ∃ u < k, trAt (.mod (q' + 2)) C r x (blkModPrev q' n r g t u) = true ∧
          (2 * u + (Tval.testBit (W - 1 - t)).toNat) % (q' + 2) = s := by
    intro k hk
    induction k with
    | zero =>
      simp only [↓reduceIte, hfalse, Bool.false_eq_true, false_iff, not_exists]
      exact fun _ h => Nat.not_lt_zero _ h.1
    | succ u ihu =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [eval_stage3_mod_cell C hr hg_lt ht hs (by omega) hx, ihu (by omega),
        show trAt (.mod (q' + 2)) C r x (blkS2 (.mod (q' + 2)) n r g (W - 1 - t) 0 9) =
            Tval.testBit (W - 1 - t) from
          (BitString.testBit_equivFin Tbits ⟨W - 1 - t, by omega⟩).symm]
      exact ⟨fun | .inl ⟨u', hu', h⟩ => ⟨u', by omega, h⟩ | .inr h => ⟨u, Nat.lt_succ_self u, h⟩,
        fun ⟨u', hu', h⟩ => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu')).elim
          (fun hlt => .inl ⟨u', hlt, h⟩) (fun heq => .inr (heq ▸ h))⟩
  have hdfa := msbModDFA_spec (W := W) (q := q' + 2) (Tval := Tval)
    (P := fun t s => trAt (.mod (q' + 2)) C r x (blkModPrev q' n r g t s) = true)
    (by omega) (BitString.equivFin W Tbits).isLt
    (fun s _ => by
      dsimp only [modPrevWire]
      rw [ite_eq_left rfl]
      split_ifs with hs0 <;> simp only [htrue, hfalse, hs0, Bool.false_eq_true])
    (fun t ht s hs => by
      have h := hacc t ht s hs (q' + 2) le_rfl
      rw [ite_eq_right (by omega)] at h
      simpa only [modPrevWire, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using h)
  have h0 : trAt (.mod (q' + 2)) C r x (blkS3 (.mod (q' + 2)) n r g (W - 1)
      (8 + 4 * (q' + 1) + 3)) = decide (Tval % (q' + 2) = 0) := by
    have h := hdfa W le_rfl 0 (by omega)
    dsimp only [modPrevWire] at h
    rw [ite_eq_right (Nat.succ_ne_zero (2 * r)), Nat.sub_self, pow_zero, Nat.div_one,
      Nat.zero_mul, Nat.zero_add] at h
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact h
  have hnot := ev_not hr hx (stage3Wire_ge ..)
    (getElem?_compiled_stage3_rowW (.mod (q' + 2)) C hr hg_lt (gloc := 2) (by omega))
  dsimp only [W] at h0 ⊢
  rw [hnot, h0, decide_not]

private theorem eval_block_stage3_any (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    (hx : x.length = n) (side : ℕ) (hside : side < 2) :
    let B : BitString (wordWidth r) := fun j => trAt mode C r x (blkS2 mode n r g j.val side 9)
    ∀ k ≤ wordWidth r,
      trAt mode C r x (if k = 0 then falseWire (blockBase mode n r g) (2 ^ r)
          else blkS3 mode n r g (k - 1) side) =
        decide ((BitString.equivFin (wordWidth r) B : ℕ) % 2 ^ k ≠ 0) := by
  intro B k hk
  have hq4 := qPad_two_pow_ge_16 mode
  have hfalse := eval_compiled_falseWire mode C hr hg_lt hx
  induction k with
  | zero =>
    simp only [↓reduceIte, pow_zero, Nat.mod_one, ne_eq, not_true_eq_false, decide_false, hfalse]
  | succ k ih =>
    have hk_lt : k < wordWidth r := by omega
    have hget := getElem?_compiled_stage3_body mode C hr hg_lt hk_lt (gloc := side) (by omega)
    have hev : trAt mode C r x (blkS3 mode n r g k side) =
        (trAt mode C r x (blkS2 mode n r g k side 9) ||
          trAt mode C r x (if k = 0 then falseWire (blockBase mode n r g) (2 ^ r)
            else blkS3 mode n r g (k - 1) side)) := by
      rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
        exact ev_or hr hx (stage3Wire_ge ..) hget
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hev, ih (by omega),
      show trAt mode C r x (blkS2 mode n r g k side 9) = B ⟨k, hk_lt⟩ from rfl,
      ← BitString.testBit_equivFin B ⟨k, hk_lt⟩, Nat.mod_two_pow_succ_testBit _ k]
    cases (BitString.equivFin (wordWidth r) B : ℕ).testBit k <;> simp

private theorem eval_block_stage3_ge (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r) (hx : x.length = n) :
    let W := wordWidth r
    let Tbits : BitString W := fun j => trAt mode C r x (blkS2 mode n r g j.val 0 9)
    let Fbits : BitString W := fun j => trAt mode C r x (blkS2 mode n r g j.val 1 9)
    ∀ k ≤ W,
      trAt mode C r x (if k = 0 then trueWire (blockBase mode n r g) (2 ^ r)
          else blkS3 mode n r g (k - 1) 6) =
        decide ((BitString.equivFin W Fbits : ℕ) % 2 ^ k ≤
          (BitString.equivFin W Tbits : ℕ) % 2 ^ k) := by
  intro W Tbits Fbits k hk
  set Tval := (BitString.equivFin W Tbits : ℕ)
  set Fval := (BitString.equivFin W Fbits : ℕ)
  have hq4 := qPad_two_pow_ge_16 mode
  have htrue := eval_compiled_trueWire mode C hr hg_lt hx
  induction k with
  | zero => simp only [↓reduceIte, pow_zero, Nat.mod_one, le_refl, decide_true, htrue]
  | succ k ih =>
    have hk_lt : k < W := by omega
    have hg3 (gl : ℕ) (hgl : gl < 2 ^ mode.qPad) :=
      getElem?_compiled_stage3_body mode C hr hg_lt hk_lt hgl
    have hev2 := ev_not hr hx (stage3Wire_ge ..) (hg3 2 (by omega))
    have hev3 := ev_and hr hx (stage3Wire_ge ..) (hg3 3 (by omega))
    have hev4 := ev_or hr hx (stage3Wire_ge ..) (hg3 4 (by omega))
    have hev5 := ev_and hr hx (stage3Wire_ge ..) (hg3 5 (by omega))
    have hev6 := ev_or hr hx (stage3Wire_ge ..) (hg3 6 (by omega))
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hev6, hev3, hev5, hev4, hev2, ih (by omega),
      show trAt mode C r x (blkS2 mode n r g k 0 9) = Tval.testBit k from
        (BitString.testBit_equivFin Tbits ⟨k, hk_lt⟩).symm,
      show trAt mode C r x (blkS2 mode n r g k 1 9) = Fval.testBit k from
        (BitString.testBit_equivFin Fbits ⟨k, hk_lt⟩).symm,
      Nat.mod_two_pow_succ_testBit Fval k, Nat.mod_two_pow_succ_testBit Tval k]
    have hfm := Nat.mod_lt Fval (Nat.two_pow_pos k)
    have htm := Nat.mod_lt Tval (Nat.two_pow_pos k)
    cases Tval.testBit k <;> cases Fval.testBit k <;> simp <;> omega

private theorem eval_block_stage3_rowW_two (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r) (hx : x.length = n) :
    let W := wordWidth r
    let Tbits : BitString W := fun j => trAt mode C r x (blkS2 mode n r g j.val 0 9)
    let Fbits : BitString W := fun j => trAt mode C r x (blkS2 mode n r g j.val 1 9)
    trAt mode C r x (blkS3 mode n r g W 2) =
      modeTargetBool mode (BitString.equivFin W Tbits : ℕ) (BitString.equivFin W Fbits : ℕ) := by
  match mode with
  | .maj =>
    intro W Tbits Fbits
    have h := ev_or hr hx (stage3Wire_ge ..)
      (getElem?_compiled_stage3_rowW .maj C hr hg_lt (gloc := 2) (by decide))
    have hge := eval_block_stage3_ge .maj C hr hg_lt hx W le_rfl
    rw [Bool.or_self] at h
    rw [ite_eq_right (Nat.succ_ne_zero (2 * r)),
      Nat.mod_eq_of_lt (BitString.equivFin W Fbits).isLt,
      Nat.mod_eq_of_lt (BitString.equivFin W Tbits).isLt] at hge
    exact h.trans hge
  | .mod 0 =>
    intro W Tbits Fbits
    have hq4 := qPad_two_pow_ge_16 (.mod 0)
    have h := ev_or hr hx (stage3Wire_ge ..)
      (getElem?_compiled_stage3_rowW (.mod 0) C hr hg_lt (gloc := 2) (by omega))
    have hany := eval_block_stage3_any (.mod 0) C hr hg_lt hx 0 (by decide) W le_rfl
    rw [Bool.or_self] at h
    rw [ite_eq_right (Nat.succ_ne_zero (2 * r)),
      Nat.mod_eq_of_lt (BitString.equivFin W Tbits).isLt] at hany
    simpa only [modeTargetBool, Nat.mod_zero] using h.trans hany
  | .mod 1 =>
    intro W Tbits Fbits
    have hq4 := qPad_two_pow_ge_16 (.mod 1)
    have h := ev_const hr hx (stage3Wire_ge ..)
      (getElem?_compiled_stage3_rowW (.mod 1) C hr hg_lt (gloc := 2) (by omega))
    simpa only [modeTargetBool, Nat.mod_one, ne_eq, not_true_eq_false, decide_false] using h
  | .mod (q' + 2) => exact eval_stage3_mod_ge2 C hr hg_lt hx

private theorem eval_block_stage3_select (mode : ExtGateMode) {Tval Fval : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : n + C.size ≤ 2 ^ r) (hg : g < C.size) (hx : x.length = n) :
    Tval = (Finset.univ.filter fun i : Fin (C.program.lines ⟨g, hg⟩).op.arity =>
        trAt mode C r x (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires i).toNat) =
          true).card →
    Fval = (Finset.univ.filter fun i : Fin (C.program.lines ⟨g, hg⟩).op.arity =>
        trAt mode C r x (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires i).toNat) =
          false).card →
    trAt mode C r x (blkS3 mode n r g (wordWidth r - 1) 0) = decide (Tval ≠ 0) →
    trAt mode C r x (blkS3 mode n r g (wordWidth r) 0) = !decide (Tval ≠ 0) →
    trAt mode C r x (blkS3 mode n r g (wordWidth r) 1) = !decide (Fval ≠ 0) →
    trAt mode C r x (blkS3 mode n r g (wordWidth r) 2) = modeTargetBool mode Tval Fval →
    trAt mode C r x (blkS3 mode n r g (wordWidth r) 3) =
      mode.interp (C.program.lines ⟨g, hg⟩).op fun i =>
        trAt mode C r x
          (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires i).toNat) := by
  intro hT_eq hF_eq hanyT_W hW_0 hW_1 hW_2
  have hq4 := qPad_two_pow_ge_16 mode
  have hev := ev_and hr hx (stage3Wire_ge ..)
    (getElem?_compiled_stage3_rowW mode C hr (by omega : g < 2 ^ r) (gloc := 3) (by omega))
  rw [Bool.and_self] at hev
  rw [hev]
  simp only [sourceKind, hg, ↓reduceDIte]
  revert hT_eq hF_eq
  generalize C.program.lines ⟨g, hg⟩ = ln
  rcases ln with ⟨op, wires⟩
  intro hT_eq hF_eq
  have hTF_sum : Tval + Fval = op.arity := by
    rw [hT_eq, hF_eq]
    simpa only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin op.arity)))
        (p := fun i => trAt mode C r x (mapWirePow mode n r (2 ^ r) (wires i).toNat) = true)
  cases op with
  | ac op =>
    cases op with
    | not =>
      simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, ↓reduceIte, hW_0, ExtGateMode.interp,
        Unbounded.extInterpretation, Unbounded.interpretation]
      rw [hT_eq, Finset.card_filter, Fin.sum_univ_one]
      cases trAt mode C r x (mapWirePow mode n r (2 ^ r) (wires 0).toNat) <;> rfl
    | and m =>
      simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, Nat.one_ne_zero, ↓reduceIte, hW_1,
        ExtGateMode.interp, Unbounded.extInterpretation, Unbounded.interpretation_and, hF_eq]
      rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_not, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, decide_eq_true_iff]
      simp only [Finset.mem_univ, forall_true_left, Bool.eq_false_iff, not_not]
    | or m =>
      simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, Nat.reduceEqDiff, ↓reduceIte, hanyT_W,
        ExtGateMode.interp, Unbounded.extInterpretation, Unbounded.interpretation_or, hT_eq]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Finset.card_ne_zero, Finset.Nonempty,
        decide_eq_true_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  | gate m =>
    simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, Nat.reduceEqDiff, ↓reduceIte, hW_2,
      ExtGateMode.interp, Unbounded.extInterpretation]
    cases mode with
    | maj =>
      rw [modeTargetBool.eq_1, ExtGateMode.gateFn.eq_1, Bool.eq_iff_iff, decide_eq_true_iff,
        majority, threshold, decide_eq_true_iff, BitString.weight, ← hT_eq]
      dsimp only [Unbounded.ExtOp.arity] at hTF_sum
      omega
    | mod q =>
      rw [modeTargetBool.eq_2, ExtGateMode.gateFn.eq_2, Bool.eq_iff_iff, decide_eq_true_iff,
        modGate, decide_eq_true_iff, ← hT_eq]

private theorem eval_block_stage3 (mode : ExtGateMode)
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : n + C.size ≤ 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r))
    (hg : g < C.size) (hx : x.length = n) :
    let line := C.program.lines ⟨g, hg⟩
    trAt mode C r x (mapWirePow mode n r (2 ^ r) (n + g)) =
      mode.interp line.op fun i =>
        trAt mode C r x (mapWirePow mode n r (2 ^ r) (line.wires i).toNat) := by
  intro line
  set W := wordWidth r
  have hg_lt : g < 2 ^ r := by omega
  have hq4 := qPad_two_pow_ge_16 mode
  let bits (side : ℕ) : BitString W := fun j => trAt mode C r x (blkS2 mode n r g j.val side 9)
  obtain ⟨hcntT, hcntF⟩ := eval_block_stage0_counts mode C hr hC_sz hC_fi hg hx
  have hT_eq := (eval_block_stage2_ripple mode C hr hg_lt hx 0 (by decide)).trans hcntT
  have hF_eq := (eval_block_stage2_ripple mode C hr hg_lt hx 1 (by decide)).trans hcntF
  have hanyW (side : ℕ) (hside : side < 2) :
      trAt mode C r x (blkS3 mode n r g (W - 1) side) =
        decide ((BitString.equivFin W (bits side) : ℕ) ≠ 0) := by
    have h := eval_block_stage3_any mode C hr hg_lt hx side hside W le_rfl
    rwa [ite_eq_right (Nat.succ_ne_zero (2 * r)),
      Nat.mod_eq_of_lt (BitString.equivFin W (bits side)).isLt] at h
  have hW_not (side : ℕ) (hside : side < 2) :
      trAt mode C r x (blkS3 mode n r g W side) =
        !decide ((BitString.equivFin W (bits side) : ℕ) ≠ 0) := by
    have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := side) (by omega)
    rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
      exact (ev_not hr hx (stage3Wire_ge ..) hget).trans (congrArg Bool.not (hanyW _ hside))
  rw [mapWirePow_gate_eq]
  exact eval_block_stage3_select mode C hr hC_sz hg hx hT_eq hF_eq (hanyW 0 (by decide))
    (hW_not 0 (by decide)) (hW_not 1 (by decide)) (eval_block_stage3_rowW_two mode C hr hg_lt hx)

end EvalHelpers

/-- **Exact semantic correctness of `compiledCircuit`**: for any `Unbounded.extSignature` circuit
`C` with `3 ≤ r`, `n + C.size ≤ 2 ^ r`, and `C.FanInAtMost (2 ^ r)`, `compiledCircuit` computes
the exact same Boolean function as `C` under `mode.interp`. -/
theorem eval_compiledCircuit (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 3 ≤ r) (hC_sz : n + C.size ≤ 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r))
    (x : BitString n) :
    (compiledCircuit mode C hr (by omega)).eval interpretation x = C.eval mode.interp x := by
  set D := compiledCircuit mode C hr (by omega)
  have hcode := code_compiledCircuit mode C hr (by omega)
  have hgs : D.code.1 = compileGates mode n r C := congrArg Prod.fst hcode
  have hout : (D.outputs 0).toNat = mapWirePow mode n r (2 ^ r) (C.outputs 0).toNat := by
    have h := congrArg Prod.snd hcode
    simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
      and_true] at h
    exact h
  have htr : ∀ w : Wire n C.size,
      trAt mode C r (List.ofFn x) (mapWirePow mode n r (2 ^ r) w.toNat) =
        C.program.trace mode.interp x w := by
    refine C.program.wire_induction (fun i => ?_) (fun g ih => ?_)
    · rw [Wire.toNat_input]
      dsimp only [trAt, mapWirePow]
      rw [ite_eq_left i.isLt, getD_evalCode_of_lt _ _ _ _ (by simp)]
      simp [Program.trace]
    · rw [Wire.toNat_gate, eval_block_stage3 mode C hr hC_sz hC_fi g.isLt
        (List.length_ofFn (f := x)), C.program.trace_gate]
      congr 1 with i : 1
      exact ih i
  funext j
  rw [Subsingleton.elim j 0, Circuit.eval_eq_getD D interpretation false x 0, hgs, hout]
  exact (htr (C.outputs 0))

end Cslib.Circuits.Boolean.DLOGTIMEUniformNC
