/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.Basic
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal.Cone
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal.GaussF2
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal.QuadLock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Unconditional polynomial-time Range Avoidance for 2-local circuits (`NC⁰₂-Avoid ∈ FP`)

This module formalizes the unconditional, oracle-free polynomial-time algorithm for Range Avoidance
on 2-local Boolean circuits (`NC⁰₂-Avoid ∈ FP`) due to Guruswami, Lyu, and Wang
[GuruswamiLyuWang2022], combining:

1. **Syntactic backward-cone soundness (`TwoLocal.Cone`,
   `RangeAvoidanceInstance.dependsOn_of_isKLocal`):** every wire whose capped backward cone
   `coneInputsCap (t + 1) n gates` has length at most `t` semantically depends only on those `≤ t`
   input variables.
2. **Exact 2-variable `𝔽₂` ANF extraction and iterative quadratic variable locking
   (`TwoLocal.QuadLock`):** extracting `c ⊕ a x_u ⊕ b x_v ⊕ d x_u x_v` and fixing unfixed quadratic
   outputs with zero encoding growth until all remaining `m_rem > n_rem` outputs are affine.
3. **Augmented `𝔽₂` Gaussian elimination (`TwoLocal.GaussF2`):** row reduction finding a nonzero
   linear dependence `λ` (`λᵀ A = 0`) with zero encoding growth, yielding an avoided output string.
4. **Native multi-tape polynomial-time theorem (`exists_twoLocal_avoid_computableInPolyTime`):**
   `solveTwoLocal` is `ComputableInPolyTime` from `encRangeAvoidanceData` to `encBits` (no `NP`
   oracle) and solves every admitted `IsKLocal 2` `RangeAvoidanceInstance`.

## Main definitions

* `Cslib.Complexity.solveTwoLocal`: deterministic polynomial-time `NC⁰₂-Avoid` solver.

## Main results

* `Cslib.Complexity.RangeAvoidanceInstance.dependsOn_of_isKLocal`: semantic `t`-locality from
  syntactic `IsKLocal t` (re-exported from `TwoLocal.Cone`).
* `Cslib.Complexity.solveTwoLocal_rangeAvoidance`: correctness on all admitted `IsKLocal 2`
  instances.
* `Cslib.Complexity.computableInPolyTime_solveTwoLocal`: native multi-tape polynomial-time
  certificate.
* `Cslib.Complexity.exists_twoLocal_avoid_computableInPolyTime`: **`NC⁰₂-Avoid ∈ FP`**
  [GuruswamiLyuWang2022].

## References

* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Full GLW22 deterministic solver (`solveTwoLocal`) -/

/-- Build the `m_rem × n_rem` linear matrix `A` for the unfixed outputs `J` and unfixed variables
`I` from the post-locking affine equations `eqs`. -/
private def buildAffineMatrix (eqs : List QuadEq) (I J : List ℕ) : List (List Bool) :=
  J.map fun j =>
    let q := eqs.getD j ⟨0, 0, false, false, false, false⟩
    I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v))

/-- Initial quadratic equations extracted for all outputs of `d`. -/
private def initQuadEqs (d : RangeAvoidanceData) : List QuadEq :=
  let cones := coneInputs d.inputLen d.code.1
  (List.range d.outputLen).map fun j =>
    let o := d.code.2.getD j 0
    extractQuadEq d.inputLen d.code.1 (cones.getD o []) o

/-- Post-locking state after `d.inputLen` iterations of `lockStep`. -/
private def lockFinalState (d : RangeAvoidanceData) : LockState :=
  lockStep^[d.inputLen]
    ⟨List.replicate d.inputLen false, List.replicate d.inputLen false,
      List.replicate d.outputLen false, List.replicate d.outputLen false,
      initQuadEqs d⟩

/-- **Deterministic polynomial-time `NC⁰₂-Avoid` solver** [GuruswamiLyuWang2022]:
extracts 2-variable `𝔽₂` ANFs from backward cones, runs `inputLen` quadratic-locking steps, finds
a nonzero linear dependence over the remaining affine equations via augmented `𝔽₂` Gaussian
elimination, and constructs an output string outside the circuit's range. -/
def solveTwoLocal (d : RangeAvoidanceData) : List Bool :=
  let n := d.inputLen
  let m := d.outputLen
  let st := lockFinalState d
  let unfixedVars := (List.range n).filter fun i => !st.isFixed.getD i true
  let unfixedOuts := (List.range m).filter fun j => !st.isTarget.getD j true
  let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
  let cVec := unfixedOuts.map fun j =>
    (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
  let lam := findLinDep unfixedVars.length unfixedOuts.length A
  let parityC := xorDot lam cVec
  let rStar := lam.findIdx id
  let jStar := unfixedOuts.getD rStar m
  (List.range m).map fun j =>
    if st.isTarget.getD j false then st.targetVal.getD j false
    else if j == jStar then !parityC
    else false

/-- `solveTwoLocal d` outputs a bitstring of length `d.outputLen`. -/
@[simp] theorem length_solveTwoLocal (d : RangeAvoidanceData) :
    (solveTwoLocal d).length = d.outputLen := by
  simp [solveTwoLocal]

private theorem count_false_eq_length_filter {l : List Bool} :
    ((List.range l.length).filter fun i => !l.getD i true).length + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.count_cons]
    cases b <;> simp_all [Function.comp_def] <;> omega

private theorem affine_row_dot_eq {q : QuadEq} (hd : q.d = false) {I : List ℕ} (hnd : I.Nodup)
    (hu : q.a = true → q.u ∈ I) (hv : q.b = true → q.v ∈ I) (x : List Bool) :
    xor q.c (xorDot (I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v)))
      (I.map fun i => x.getD i false)) = q.eval x := by
  have hsingle (c : Bool) (w : ℕ) (hc : c = true → w ∈ I) :
      xorDot (I.map fun i => c && decide (i = w)) (I.map fun i => x.getD i false) =
        (c && x.getD w false) := by
    cases c
    · simpa using xorDot_eq_of_all_false (by simp) _
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hc rfl)
      rw [xorDot_eq_of_single_nonzero (k := k) (by simp) (by simp [hk])]
      · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getD_eq_getElem _ _ (by simp [hk])]
        simp
      · intro r hr hne
        have hrI : r < I.length := by simpa using hr
        rw [List.getD_eq_getElem _ _ hr, List.getElem_map]
        simp [hnd.getElem_inj_iff.ne.mpr hne]
  have hsplit : (I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v))) =
      (I.map fun i => q.a && decide (i = q.u)).zipWith Bool.xor
        (I.map fun i => q.b && decide (i = q.v)) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hsplit, xorDot_xor_left (by simp), hsingle q.a q.u hu, hsingle q.b q.v hv]
  grind [QuadEq.eval]

private theorem initQuadEqs_spec (a : RangeAvoidanceInstance) (h2 : a.val.IsKLocal 2)
    (j : ℕ) (hj : j < a.val.outputLen) :
    let o := a.val.code.2.getD j 0
    let q := (initQuadEqs a.val).getD j ⟨0, 0, false, false, false, false⟩
    (∀ x : List Bool, x.length = a.val.inputLen → q.eval x = evalOutput x a.val.code.1 o) ∧
    (q.a = true → q.u < a.val.inputLen) ∧ (q.b = true → q.v < a.val.inputLen) ∧
    (q.d = true → q.u < a.val.inputLen ∧ q.v < a.val.inputLen ∧ q.u ≠ q.v) := by
  obtain ⟨hcode, hout_len, hout_lt⟩ := Circuit.isSome_ofCode_iff.mp a.property.2
  have ho_mem : a.val.code.2.getD j 0 ∈ a.val.code.2 := List.getD_mem 0 (hout_len.symm ▸ hj)
  simpa only [initQuadEqs, List.getD_map_range _ _ hj] using
    extractQuadEq_spec hcode (hout_lt _ ho_mem) (h2 _ ho_mem)

private theorem lockInv_init (a : RangeAvoidanceInstance) (h2 : a.val.IsKLocal 2) :
    LockInv a.val.inputLen a.val.outputLen (initQuadEqs a.val)
      ⟨List.replicate a.val.inputLen false, List.replicate a.val.inputLen false,
        List.replicate a.val.outputLen false, List.replicate a.val.outputLen false,
        initQuadEqs a.val⟩ :=
  { len_isFixed := List.length_replicate
    len_fixedVal := List.length_replicate
    len_isTarget := List.length_replicate
    len_targetVal := List.length_replicate
    len_eqs := by simp [initQuadEqs]
    sound := fun _ _ _ i hi hf => by simp at hf
    agree := fun _ _ _ _ _ => rfl
    clean := fun j hj => by
      obtain ⟨-, ha, hb, hd⟩ := initQuadEqs_spec a h2 j hj
      grind [List.getD_replicate]
    gap := by simp [List.count_replicate, a.property.1] }

private theorem solveTwoLocal_yRem_eq_affine (a : RangeAvoidanceInstance) (h2 : a.val.IsKLocal 2)
    (hinv : LockInv a.val.inputLen a.val.outputLen (initQuadEqs a.val) (lockFinalState a.val))
    (hno_quad : ∀ j < a.val.outputLen, (lockFinalState a.val).isTarget.getD j false = false →
      ((lockFinalState a.val).eqs.getD j ⟨0, 0, false, false, false, false⟩).d = false)
    {x : BitString a.val.inputLen}
    (hout_val : ∀ j < a.val.outputLen,
      evalOutput (List.ofFn x) a.val.code.1 (a.val.code.2.getD j 0) =
        (solveTwoLocal a.val).getD j false)
    (hx_fixed : ∀ i < a.val.inputLen, (lockFinalState a.val).isFixed.getD i false = true →
      (List.ofFn x).getD i false = (lockFinalState a.val).fixedVal.getD i false) :
    let st := lockFinalState a.val
    let unfixedVars := (List.range a.val.inputLen).filter fun i => !st.isFixed.getD i true
    let unfixedOuts := (List.range a.val.outputLen).filter fun j => !st.isTarget.getD j true
    let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
    let cVec := unfixedOuts.map fun j => (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
    let xRem := unfixedVars.map fun i => (List.ofFn x).getD i false
    unfixedOuts.map (fun j => (solveTwoLocal a.val).getD j false) =
      cVec.zipWith Bool.xor (A.map fun row => xorDot row xRem) := by
  intro st unfixedVars unfixedOuts A cVec xRem
  refine List.ext_getElem (by simp [cVec, A, buildAffineMatrix]) fun r hr1 _ => ?_
  have hr_u : r < unfixedOuts.length := by simpa using hr1
  obtain ⟨hj_m, hj_u⟩ := List.mem_filter.mp (List.getElem_mem hr_u)
  rw [List.mem_range] at hj_m
  have hqd := hno_quad _ hj_m
    ((List.getD_congr_default (hinv.len_isTarget.symm ▸ hj_m) false true).trans
      (by simpa using hj_u))
  obtain ⟨hca, hcb, -⟩ := hinv.clean _ hj_m
  have hmem (w : ℕ) (hw : w < a.val.inputLen) (hf : st.isFixed.getD w false = false) :
      w ∈ unfixedVars := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hw, ?_⟩
    rw [List.getD_congr_default (hinv.len_isFixed.symm ▸ hw) true false, hf]
    rfl
  have haff := affine_row_dot_eq hqd ((List.nodup_range).filter _)
    (fun ha => hmem _ (hca ha).1 (hca ha).2) (fun hb => hmem _ (hcb hb).1 (hcb hb).2) (List.ofFn x)
  simp only [cVec, A, buildAffineMatrix, List.getElem_map, List.getElem_zipWith]
  rw [haff, hinv.agree _ List.length_ofFn hx_fixed _ hj_m,
    (initQuadEqs_spec a h2 _ hj_m).1 _ List.length_ofFn, hout_val _ hj_m]

/-- **Correctness of `solveTwoLocal`**: for every admitted 2-local `RangeAvoidanceInstance`,
`solveTwoLocal a.val` solves `RangeAvoidance a`. -/
theorem solveTwoLocal_rangeAvoidance (a : RangeAvoidanceInstance) (h2 : a.val.IsKLocal 2) :
    RangeAvoidance a (solveTwoLocal a.val) := by
  rw [RangeAvoidance_iff_evalCircuitOutputs]
  obtain ⟨-, hout_len, -⟩ := Circuit.isSome_ofCode_iff.mp a.property.2
  set st := lockFinalState a.val
  have hlock : LockInv a.val.inputLen a.val.outputLen (initQuadEqs a.val) st ∧
      ∀ j < a.val.outputLen, st.isTarget.getD j false = false →
        (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = false :=
    lockLoop_no_quad (lockInv_init a h2)
  obtain ⟨hinv, hno_quad⟩ := hlock
  set unfixedVars := (List.range a.val.inputLen).filter fun i => !st.isFixed.getD i true
  set unfixedOuts := (List.range a.val.outputLen).filter fun j => !st.isTarget.getD j true
  set A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
  set cVec := unfixedOuts.map fun j => (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
  have hrem_lt : unfixedVars.length < unfixedOuts.length := by
    have h1 := count_false_eq_length_filter (l := st.isFixed)
    have h2 := count_false_eq_length_filter (l := st.isTarget)
    simp only [hinv.len_isFixed, hinv.len_isTarget] at h1 h2
    grind [hinv.gap]
  obtain ⟨hlam_len, ⟨r0, hr0_lt, hr0_true⟩, hlam_null⟩ := findLinDep_spec (A := A) hrem_lt
    (by simp [A, buildAffineMatrix]) (by grind [buildAffineMatrix])
  set lam := findLinDep unfixedVars.length unfixedOuts.length A
  set rStar := lam.findIdx id
  have hrStar_lt : rStar < lam.length :=
    List.findIdx_lt_length.mpr ⟨true, hr0_true ▸ List.getD_mem false (by omega), rfl⟩
  have hsolve (j : ℕ) (hj : j < a.val.outputLen) : (solveTwoLocal a.val).getD j false =
      if st.isTarget.getD j false then st.targetVal.getD j false
      else if j == unfixedOuts.getD rStar a.val.outputLen then !xorDot lam cVec else false :=
    List.getD_map_range _ false hj
  refine ⟨length_solveTwoLocal a.val, fun x hx => ?_⟩
  have hout_val (j : ℕ) (hj : j < a.val.outputLen) :
      evalOutput (List.ofFn x) a.val.code.1 (a.val.code.2.getD j 0) =
        (solveTwoLocal a.val).getD j false :=
    hx ▸ (List.getD_map_of_lt _ _ 0 false (hout_len.symm ▸ hj)).symm
  have hx_fixed := hinv.sound (List.ofFn x) List.length_ofFn fun j hj ht => by
    rw [(initQuadEqs_spec a h2 j hj).1 _ List.length_ofFn, hout_val j hj, hsolve j hj, ht]
    rfl
  set yRem := unfixedOuts.map fun j => (solveTwoLocal a.val).getD j false
  have hyRem_get (r : ℕ) (hr : r < unfixedOuts.length) :
      yRem.getD r false = if r = rStar then !xorDot lam cVec else false := by
    obtain ⟨hj_m, hj_u⟩ := by
      simpa only [unfixedOuts, List.mem_filter, List.mem_range, Bool.not_eq_true'] using
        List.getElem_mem hr
    rw [List.getD_map_of_lt _ _ 0 false hr, List.getD_eq_getElem _ _ hr, hsolve _ hj_m,
      (List.getD_congr_default (hinv.len_isTarget.symm ▸ hj_m) false true).trans hj_u]
    grind [((List.nodup_range).filter (fun j => !st.isTarget.getD j true)).getElem_inj_iff
        (hi := hr) (hj := hlam_len ▸ hrStar_lt),
      List.getD_eq_getElem unfixedOuts a.val.outputLen (hlam_len ▸ hrStar_lt)]
  have hrhs : xorDot lam yRem = xorDot lam cVec := by
    rw [show yRem = _ from solveTwoLocal_yRem_eq_affine a h2 hinv hno_quad hout_val hx_fixed,
      xorDot_comm lam, xorDot_xor_left (by simp [buildAffineMatrix]),
      xorDot_comm _ lam, xorDot_comm _ lam, hlam_null _ (by simp [unfixedVars, st]), Bool.xor_false]
  rw [xorDot_comm lam yRem,
    xorDot_eq_of_single_nonzero (k := rStar) (by simp [yRem, lam, hlam_len])
      (by simp [yRem, hlam_len ▸ hrStar_lt]),
    hyRem_get rStar (hlam_len ▸ hrStar_lt), List.getD_eq_getElem _ _ hrStar_lt] at hrhs
  · grind [List.findIdx_getElem (p := id) (xs := lam) (w := hrStar_lt)]
  · intro r hr hne
    rw [hyRem_get r (by simpa [yRem] using hr)]
    simp [hne]

/-! ### Native multi-tape `ComputableInPolyTime` certificate for `solveTwoLocal` -/

section PolyTime

open ComputableInPolyTime

@[local fun_prop]
private theorem nat_eq_unary_binary {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  decide_eq' (unary_to_binary.comp hf) hg

@[local fun_prop]
private theorem bitsHead?_pt {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List Bool}
    (hl : ComputableInPolyTime l encIn encBits) (d : Bool) :
    ComputableInPolyTime (fun x => (l x).head?.getD d) encIn encBool :=
  (bitsGetDWithInput hl (const 0) d).of_enc_eq fun x => by cases l x <;> rfl

@[local fun_prop]
private theorem bitsFindIdx_pt {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List Bool} {p : γ → Bool → Bool}
    (hl : ComputableInPolyTime l encIn encBits)
    (hp : ComputableInPolyTime (fun q : γ × Bool => p q.1 q.2) (encProd encIn encBool) encBool) :
    ComputableInPolyTime (fun x => (l x).findIdx (p x)) encIn encUnary :=
  findIdxWithInput (bitsToList.comp hl) hp

@[local fun_prop]
private theorem listGetElem?_unary_dyn {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List ℕ} {idx fallback : γ → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encUnary))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hfb : ComputableInPolyTime fallback encIn encUnary) :
    ComputableInPolyTime (fun x => (xs x)[idx x]?.getD (fallback x)) encIn encUnary :=
  (ComputableInPolyTime.getElem? hxs hidx).optionGetDWithInput hfb

private theorem computableInPolyTime_insertCap3 :
    ComputableInPolyTime (fun p : List ℕ × ℕ => insertCap3 p.1 p.2)
      (encProd (encList encNat) encNat) (encList encNat) := by
  unfold insertCap3 insertCap
  fun_prop

private theorem length_encList_unionCap3_le (a b : List ℕ) :
    (encList encNat (unionCap3 a b)).length ≤
      (encList encNat a).length + (encList encNat b).length := by
  unfold unionCap3 unionCap
  induction b generalizing a with
  | nil => simp
  | cons y ys ih =>
    have h1 : (encList encNat (insertCap 3 a y)).length ≤
        (encList encNat a).length + (2 * (encNat y).length + 1) := by
      unfold insertCap
      split_ifs <;> first | omega | enc_len [encList_append, List.append_nil]
    have h2 := ih (insertCap 3 a y)
    enc_len [encList_cons, List.foldl_cons] at *

@[local fun_prop]
private theorem computableInPolyTime_unionCap3 :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => unionCap3 p.1 p.2)
      (encProd (encList encNat) (encList encNat)) (encList encNat) := by
  unfold unionCap3 unionCap
  refine foldl' (encA := encNat) (encB := encList encNat) (encL := encList encNat)
    (snd _ _) (fst _ _) computableInPolyTime_insertCap3
    (B := fun p => (encProd (encList encNat) (encList encNat) p).length)
    (PolyBounded.of_forall_le 1 1 fun p => by simp)
    fun p i _ => ?_
  have h1 := length_encList_unionCap3_le p.1 (p.2.take i)
  have h2 : (encList encNat (p.2.take i)).length ≤ (encList encNat p.2).length := by
    conv_rhs => rw [← List.take_append_drop i p.2]
    enc_len [encList_append]
  unfold unionCap3 unionCap at h1
  enc_len at *

@[local fun_prop]
private theorem computableInPolyTime_coneStep :
    ComputableInPolyTime
      (fun p : List (List ℕ) × (Boolean.Op × List ℕ) =>
        p.2.2.foldl (fun acc w => unionCap3 acc (p.1.getD w [])) [])
      (encProd (encList (encList encNat)) encGate) (encList encNat) := by
  refine foldlWith (par := Prod.fst) (encP := encList (encList encNat))
    (encA := encNat) (encB := encList encNat) (encL := encList encNat)
    (step := fun tbl acc w => unionCap3 acc (tbl.getD w []))
    (by polytime) (by polytime) (by polytime) (by polytime)
    (B := fun p => (p.2.2.length + 1) * (encList (encList encNat) p.1).length)
    (PolyBounded.of_forall_le 1 2 fun ⟨tbl, ⟨op, ws⟩⟩ => by
      have h1 := length_le_encProd_left (encList (encList encNat)) encGate (tbl, (op, ws))
      have h2 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) ws
      have h3 : (encList encNat ws).length ≤
          (encProd (encList (encList encNat)) encGate (tbl, (op, ws))).length := by
        enc_len [encGate]
      nlinarith)
    fun ⟨tbl, ⟨op, ws⟩⟩ i _ => ?_
  have hfold_le (us acc : List ℕ) :
      (encList encNat (us.foldl (fun a w => unionCap3 a (tbl.getD w [])) acc)).length ≤
        (encList encNat acc).length + us.length * (encList (encList encNat) tbl).length := by
    induction us generalizing acc with
    | nil => simp
    | cons w us ih =>
      have hle_elem : (encList encNat (tbl.getD w [])).length ≤
          (encList (encList encNat) tbl).length :=
        (List.getD_mem_or tbl w []).elim
          (SizedListEncoding.length_elem_le (encA := encList encNat)
            (encL := encList (encList encNat)) tbl _)
          fun heq => by
            rw [heq]
            simp
      have h1 := length_encList_unionCap3_le acc (tbl.getD w [])
      have h2 := ih (unionCap3 acc (tbl.getD w []))
      simp only [List.foldl_cons, List.length_cons]
      nlinarith
  have hres := hfold_le (ws.take i) []
  have htake : (ws.take i).length ≤ ws.length := by simp
  simp only [encList_nil, List.length_nil, zero_add] at hres
  nlinarith

private theorem computableInPolyTime_coneInputs :
    ComputableInPolyTime (fun d : RangeAvoidanceData => coneInputs d.inputLen d.code.1)
      encRangeAvoidanceData (encList (encList encNat)) := by
  refine foldl' (encA := encGate) (encB := encList (encList encNat)) (encL := encList encGate)
    (by polytime) (by polytime) (by polytime)
    (B := fun d => (2 * (encRangeAvoidanceData d).length + 1) *
      (2 * (3 * (2 * (encRangeAvoidanceData d).length + 1)) + 1))
    (PolyBounded.of_forall_le 24 2 fun d => by nlinarith)
    fun d i _ => ?_
  change (encList (encList encNat) (coneInputs d.inputLen (d.code.1.take i))).length ≤ _
  obtain ⟨hlen_c, hprops_c⟩ := coneInputs_basic d.inputLen (d.code.1.take i)
  have hL_n := d.inputLen_le_length_enc
  have hL_g := d.gates_length_le_length_enc
  have htot := length_encList_le (encList encNat) (coneInputs d.inputLen (d.code.1.take i))
    (b := 3 * (2 * (encRangeAvoidanceData d).length + 1)) fun c hc => by
      obtain ⟨-, hclen, hclt⟩ := hprops_c c hc
      have := length_encList_le encNat c (b := (encRangeAvoidanceData d).length) fun u hu =>
        (length_encNat_le_self u).trans ((hclt u hu).le.trans hL_n)
      nlinarith
  have htake := List.length_take_le i d.code.1
  exact htot.trans (Nat.mul_le_mul_right _ (by omega))

@[local fun_prop]
private theorem computableInPolyTime_mkTwoAssign {α : Type} {enc : α ↪ List Bool}
    {n u v : α → ℕ} {bu bv : α → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat)
    (hbu : ComputableInPolyTime bu enc encBool)
    (hbv : ComputableInPolyTime bv enc encBool) :
    ComputableInPolyTime (fun a => mkTwoAssign (n a) (u a) (v a) (bu a) (bv a)) enc encBits := by
  polytime [mkTwoAssign]

@[local fun_prop]
private theorem computableInPolyTime_extractQuadEq {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {gates : α → List (Boolean.Op × List ℕ)} {cone : α → List ℕ} {outWire : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hgates : ComputableInPolyTime gates enc (encList encGate))
    (hcone : ComputableInPolyTime cone enc (encList encNat))
    (ho : ComputableInPolyTime outWire enc encNat) :
    ComputableInPolyTime
      (fun a => extractQuadEq (n a) (gates a) (cone a) (outWire a)) enc encQuadEq := by
  polytime [extractQuadEq]

@[local fun_prop]
private theorem computableInPolyTime_quadSubst {α : Type} {enc : α ↪ List Bool}
    {idx : α → ℕ} {val : α → Bool} {q : α → QuadEq}
    (hidx : ComputableInPolyTime idx enc encNat)
    (hval : ComputableInPolyTime val enc encBool)
    (hq : ComputableInPolyTime q enc encQuadEq) :
    ComputableInPolyTime (fun a => (q a).substVar (idx a) (val a)) enc encQuadEq := by
  polytime [QuadEq.substVar]

@[local fun_prop]
private theorem computableInPolyTime_findQuadOut :
    ComputableInPolyTime findQuadOut encLockState encUnary := by
  polytime [findQuadOut]

private theorem computableInPolyTime_lockStep :
    ComputableInPolyTime lockStep encLockState encLockState := by
  polytime [lockStep]

@[local fun_prop]
private theorem computableInPolyTime_augClear :
    ComputableInPolyTime (fun p : AugRow × AugRow => augClear p.1 p.2)
      (encProd encAugRow encAugRow) encAugRow := by
  unfold augClear
  fun_prop

private theorem computableInPolyTime_augStep :
    ComputableInPolyTime augStep (encList encAugRow) (encList encAugRow) := by
  have hpIdx : ComputableInPolyTime
      (fun R : List AugRow => R.findIdx fun e => (!e.used) && e.coeffs.headD false)
      (encList encAugRow) encUnary := by polytime
  unfold augStep
  exact ite_decide (unary_lt.comp (hpIdx.prod (length_list encAugRow))) (by polytime) (by polytime)

@[local fun_prop]
private theorem computableInPolyTime_xorDot {α : Type} {enc : α ↪ List Bool}
    {u v : α → List Bool} (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc (encList encBool)) :
    ComputableInPolyTime (fun a => xorDot (u a) (v a)) enc encBool := by
  have heq (v w : List Bool) (init : Bool) :
      (v.zipWith (· && ·) w).foldl xor init = xor init (xorDot v w) := by
    induction v generalizing w init with
    | nil => simp [xorDot]
    | cons a as ih =>
      cases w with
      | nil => simp [xorDot]
      | cons b bs => simp [xorDot, ih]
  exact (bitsFoldlWithInput xor (by polytime : ComputableInPolyTime
      (fun a => (u a).zipWith (· && ·) (v a)) enc encBits) (const false)).of_enc_eq fun a =>
    congrArg encBool (by simpa using (heq (u a) (v a) false).symm)

@[local fun_prop]
private theorem computableInPolyTime_buildAffineMatrix {α : Type} {enc : α ↪ List Bool}
    {eqs : α → List QuadEq} {vars outs : α → List ℕ}
    (heqs : ComputableInPolyTime eqs enc (encList encQuadEq))
    (hvars : ComputableInPolyTime vars enc (encList encUnary))
    (houts : ComputableInPolyTime outs enc (encList encUnary)) :
    ComputableInPolyTime (fun a => buildAffineMatrix (eqs a) (vars a) (outs a))
      enc (encList encBits) := by
  polytime [buildAffineMatrix]

@[local fun_prop]
private theorem computableInPolyTime_lockFinalState :
    ComputableInPolyTime lockFinalState encRangeAvoidanceData encLockState := by
  have heqs0 : ComputableInPolyTime initQuadEqs encRangeAvoidanceData (encList encQuadEq) := by
    have : ComputableInPolyTime
        (fun p : RangeAvoidanceData × ℕ => coneInputs p.1.inputLen p.1.code.1)
        (encProd encRangeAvoidanceData encUnary) (encList (encList encNat)) :=
      computableInPolyTime_coneInputs.comp' (by polytime)
    polytime [initQuadEqs]
  exact iterate_of_bounded_growth (by polytime) (by polytime) computableInPolyTime_lockStep
    (growth := 0) fun st => by simpa using (length_encLockState_lockStep st).le

@[local fun_prop]
private theorem computableInPolyTime_findLinDep {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {A : α → List (List Bool)}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc (encList encBits)) :
    ComputableInPolyTime (fun a => findLinDep (m a) (n a) (A a)) enc encBits := by
  have hfinal : ComputableInPolyTime
      (fun a => augStep^[m a] (initAugRows (n a) (A a))) enc (encList encAugRow) :=
    iterate_of_bounded_growth hm (by polytime [initAugRows]) computableInPolyTime_augStep
      (growth := 0) fun R => by simpa using length_encList_encAugRow_step_le R
  polytime [findLinDep]

/-- `solveTwoLocal` is computable in polynomial time on native multi-tape Turing machines without
any oracle. -/
theorem computableInPolyTime_solveTwoLocal :
    ComputableInPolyTime solveTwoLocal encRangeAvoidanceData encBits := by
  unfold solveTwoLocal
  exact listToBits.comp (by polytime)

end PolyTime

/-- **Guruswami–Lyu–Wang (`NC⁰₂-Avoid ∈ FP`)** [GuruswamiLyuWang2022]: there is a deterministic
polynomial-time algorithm (no oracle) solving Range Avoidance on every admitted 2-local
`RangeAvoidanceInstance`. -/
theorem exists_twoLocal_avoid_computableInPolyTime :
    ∃ f : RangeAvoidanceInstance → List Bool,
      ComputableInPolyTime f encRangeAvoidance encBits ∧
      ∀ a : RangeAvoidanceInstance, a.val.IsKLocal 2 → RangeAvoidance a (f a) :=
  ⟨fun a => solveTwoLocal a.val,
    computableInPolyTime_solveTwoLocal.comp computableInPolyTime_RangeAvoidanceInstance_val,
    fun a h2 => solveTwoLocal_rangeAvoidance a h2⟩

end Cslib.Complexity
