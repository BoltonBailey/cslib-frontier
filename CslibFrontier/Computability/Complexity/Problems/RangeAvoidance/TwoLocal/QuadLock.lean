/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal.Cone
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Exact 2-Variable `𝔽₂` ANF Extraction and Iterative Quadratic Variable Locking

Formalizes the algebraic normal form `QuadEq` for 2-local Boolean outputs, truth-table extraction
(`extractQuadEq`), and the zero-growth iterative quadratic-locking loop (`lockStep`, `LockInv`,
`lockLoop_no_quad`) for the Guruswami–Lyu–Wang `NC⁰₂-Avoid` solver [GuruswamiLyuWang2022].

## Main definitions

* `Cslib.Complexity.QuadEq`, `encQuadEq`: 2-variable `𝔽₂` ANF representation and structure encoding.
* `Cslib.Complexity.mkTwoAssign`, `extractQuadEq`: 2-variable truth-table probe and ANF extractor.
* `Cslib.Complexity.LockState`, `encQuadEqList`, `encLockState`, `findQuadOut`, `lockStep`,
  `LockInv`: zero-growth quadratic variable-locking state, step function, and loop invariant.

## Main results

* `Cslib.Complexity.extractQuadEq_spec`: extracted `QuadEq` agrees with `evalOutput` on every
  `n`-bit input.
* `Cslib.Complexity.length_encLockState_lockStep`: `lockStep` preserves encoded length
  (`growth = 0`).
* `Cslib.Complexity.lockLoop_no_quad`: after `n` iterations, `LockInv` holds and no unfixed
  quadratic output remains.

## References

* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Exact 2-variable `𝔽₂` ANF representation and extraction -/

/-- Algebraic normal form `c ⊕ a x_u ⊕ b x_v ⊕ d x_u x_v` over `𝔽₂` on two variable indices. -/
@[ext] structure QuadEq where
  /-- First variable index. -/
  u : ℕ
  /-- Second variable index. -/
  v : ℕ
  /-- Constant term. -/
  c : Bool
  /-- Linear coefficient on `x_u`. -/
  a : Bool
  /-- Linear coefficient on `x_v`. -/
  b : Bool
  /-- Quadratic coefficient on `x_u x_v`. -/
  d : Bool
  deriving DecidableEq, Repr

/-- Binary encoding of `QuadEq`: `u, v` via `encNat`, followed by `c, a, b, d` via `encBool`. -/
enc_structure encQuadEq : QuadEq where
  u : encNat, v : encNat, c : encBool, a : encBool, b : encBool, d : encBool

/-- Evaluate a `QuadEq` on an assignment word `x`. -/
@[expose] def QuadEq.eval (q : QuadEq) (x : List Bool) : Bool :=
  let xu := x.getD q.u false
  let xv := x.getD q.v false
  xor (xor (xor q.c (q.a && xu)) (q.b && xv)) (q.d && xu && xv)

/-- Substitute `x_idx := val` into `q`, leaving `u` and `v` unchanged (zero encoding growth). -/
@[expose] def QuadEq.substVar (idx : ℕ) (val : Bool) (q : QuadEq) : QuadEq :=
  let q1 : QuadEq :=
    if q.u == idx then
      ⟨q.u, q.v, xor q.c (q.a && val), false, xor q.b (q.d && val), false⟩
    else q
  if q1.v == idx then
    ⟨q1.u, q1.v, xor q1.c (q1.b && val), xor q1.a (q1.d && val), false, false⟩
  else q1

/-- `QuadEq.substVar` preserves encoded length. -/
private theorem QuadEq.length_enc_substVar (idx : ℕ) (val : Bool) (q : QuadEq) :
    (encQuadEq (q.substVar idx val)).length = (encQuadEq q).length := by
  unfold QuadEq.substVar
  cases hu : (q.u == idx) <;> cases hv : (q.v == idx) <;>
    simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> enc_len [encQuadEq_apply]

private theorem QuadEq.eval_substVar {idx : ℕ} {val : Bool} {q : QuadEq} {x : List Bool}
    (hx : x.getD idx false = val) :
    (q.substVar idx val).eval x = q.eval x := by
  rcases q with ⟨u, v, c, a, b, d⟩
  by_cases hu : u = idx <;> by_cases hv : v = idx <;> subst_vars <;>
    grind [QuadEq.substVar, QuadEq.eval]

/-- **Quadratic locking identity**: when `q.d = true`, hitting `!(q.c ⊕ (q.a && q.b))` forces
both `x[q.u] = !q.b` and `x[q.v] = !q.a`. -/
private theorem QuadEq.lock_forces {q : QuadEq} (hd : q.d = true) {x : List Bool}
    (heq : q.eval x = !(xor q.c (q.a && q.b))) :
    x.getD q.u false = !q.b ∧ x.getD q.v false = !q.a := by
  grind [QuadEq.eval]

/-- Construct an `n`-bit word with bit `u` set to `bu`, bit `v` set to `bv`, and all others
`false`. -/
@[expose] def mkTwoAssign (n u v : ℕ) (bu bv : Bool) : List Bool :=
  (List.range n).map fun i => (decide (i = u) && bu) || (decide (i = v) && bv)

/-- Extract the exact `QuadEq` for output wire `o` given its capped backward cone `cone`. -/
@[expose] def extractQuadEq (n : ℕ) (gates : List (Boolean.Op × List ℕ)) (cone : List ℕ)
    (o : ℕ) : QuadEq :=
  if cone.length == 0 then
    ⟨0, 0, evalOutput (List.replicate n false) gates o, false, false, false⟩
  else if cone.length == 1 then
    let u := cone.getD 0 0
    let f0 := evalOutput (List.replicate n false) gates o
    let f1 := evalOutput (mkTwoAssign n u u true true) gates o
    ⟨u, u, f0, xor f0 f1, false, false⟩
  else
    let u := cone.getD 0 0
    let v := cone.getD 1 0
    let f00 := evalOutput (mkTwoAssign n u v false false) gates o
    let f10 := evalOutput (mkTwoAssign n u v true false) gates o
    let f01 := evalOutput (mkTwoAssign n u v false true) gates o
    let f11 := evalOutput (mkTwoAssign n u v true true) gates o
    ⟨u, v, f00, xor f00 f10, xor f00 f01, xor (xor (xor f00 f10) f01) f11⟩

/-- Soundness and variable-index bounds for `extractQuadEq` on a 2-local output wire. -/
theorem extractQuadEq_spec {n : ℕ} {gates : List (Boolean.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Boolean.signature n 0 gates)
    {o : ℕ} (ho : o < n + gates.length)
    (hcone_len : ((coneInputs n gates).getD o []).length ≤ 2) :
    let cone := (coneInputs n gates).getD o []
    let q := extractQuadEq n gates cone o
    (∀ x : List Bool, x.length = n → q.eval x = evalOutput x gates o) ∧
    (q.a = true → q.u < n) ∧ (q.b = true → q.v < n) ∧
    (q.d = true → q.u < n ∧ q.v < n ∧ q.u ≠ q.v) := by
  obtain ⟨hlen_tbl, hprops_tbl⟩ := coneInputs_basic n gates
  have hc_props := hprops_tbl _ (List.getD_mem [] (by omega : o < (coneInputs n gates).length))
  dsimp only
  rcases hcone : (coneInputs n gates).getD o [] with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;>
    rw [hcone] at hc_props
  · refine ⟨fun x hx => ?_,
      by simp [extractQuadEq], by simp [extractQuadEq], by simp [extractQuadEq]⟩
    simpa [extractQuadEq, QuadEq.eval] using
      evalOutput_eq_of_coneInputs hcode List.length_replicate hx ho hcone_len fun i hi => by
        rw [hcone] at hi
        cases hi
  · have hu_lt : u < n := hc_props.2.2 u (by simp)
    refine ⟨fun x hx => ?_, fun _ => hu_lt, by simp [extractQuadEq], by simp [extractQuadEq]⟩
    have heq (x' : List Bool) (hx' : x'.length = n) (hu : x'.getD u false = x.getD u false) :
        evalOutput x' gates o = evalOutput x gates o :=
      evalOutput_eq_of_coneInputs hcode hx' hx ho hcone_len fun i hi => by
        rw [hcone] at hi
        obtain rfl : i = u := by simpa using hi
        exact hu
    cases hxu : x.getD u false
    · have h0 := heq (List.replicate n false) List.length_replicate
        (by rw [hxu, List.getD_replicate _ hu_lt])
      grind [extractQuadEq, QuadEq.eval]
    · have h1 := heq (mkTwoAssign n u u true true) (by simp [mkTwoAssign]) (by
        rw [hxu, mkTwoAssign, List.getD_map_range _ _ hu_lt]
        simp)
      simp only [extractQuadEq, QuadEq.eval, List.length_cons, List.length_nil, Nat.zero_add,
        List.getD_cons_zero, ← h1]
      grind
  · have hu_lt : u < n := hc_props.2.2 u (by simp)
    have hv_lt : v < n := hc_props.2.2 v (by simp)
    have huv : u ≠ v := by
      have := hc_props.1
      simp_all
    refine ⟨fun x hx => ?_, fun _ => hu_lt, fun _ => hv_lt, fun _ => ⟨hu_lt, hv_lt, huv⟩⟩
    have hnow : evalOutput (mkTwoAssign n u v (x.getD u false) (x.getD v false)) gates o =
        evalOutput x gates o :=
      evalOutput_eq_of_coneInputs hcode (by simp [mkTwoAssign]) hx ho hcone_len fun i hi => by
        rw [hcone] at hi
        rcases (by simpa using hi : i = u ∨ i = v) with rfl | rfl
        · rw [mkTwoAssign, List.getD_map_range _ _ hu_lt]
          simp [huv]
        · rw [mkTwoAssign, List.getD_map_range _ _ hv_lt]
          simp [huv.symm]
    simp only [extractQuadEq, QuadEq.eval, List.length_cons, List.length_nil, Nat.zero_add,
      show (2 == 0) = false by decide, show (2 == 1) = false by decide, Bool.false_eq_true,
      ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
    cases hxu : x.getD u false <;> cases hxv : x.getD v false <;>
      rw [hxu, hxv] at hnow <;> rw [← hnow] <;> grind
  · rw [hcone] at hcone_len
    simp at hcone_len

/-! ### Iterative quadratic variable locking (`growth = 0`) -/

/-- State of the iterative quadratic-locking loop. Fixed-length bit vectors ensure exact
zero encoding growth across iterations (`length_encLockState_lockStep`). -/
@[ext] structure LockState where
  /-- `isFixed[i] = true` iff input variable `i` has been forced to `fixedVal[i]`. -/
  isFixed : List Bool
  /-- Forced values for input variables. -/
  fixedVal : List Bool
  /-- `isTarget[j] = true` iff output `j` has been fixed to `targetVal[j]`. -/
  isTarget : List Bool
  /-- Target bits for fixed outputs. -/
  targetVal : List Bool
  /-- Current residual 2-local `𝔽₂` polynomials after substituting all fixed variables. -/
  eqs : List QuadEq
  deriving DecidableEq

/-- Framed list encoding of `QuadEq`. -/
abbrev encQuadEqList : List QuadEq ↪ List Bool := encList encQuadEq

/-- Binary encoding of `LockState`: four bit vectors via `encBits` and `eqs` via `encQuadEqList`. -/
enc_structure encLockState : LockState where
  isFixed : encBits, fixedVal : encBits, isTarget : encBits, targetVal : encBits,
  eqs : encQuadEqList

/-- Find the first unfixed quadratic output index, or `eqs.length` if none remains. -/
@[expose] def findQuadOut (st : LockState) : ℕ :=
  (st.eqs.zipIdx).findIdx fun p => (!st.isTarget.getD p.2 true) && p.1.d

/-- One quadratic-locking step: if an unfixed quadratic output `j` exists, fix output `j` to
`!(c ⊕ (a && b))`, lock variables `u := !b` and `v := !a`, and substitute both into all `eqs`. -/
@[expose] def lockStep (st : LockState) : LockState :=
  let j := findQuadOut st
  if j < st.eqs.length then
    let q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    let yj := !(xor q.c (q.a && q.b))
    let valU := !q.b
    let valV := !q.a
    let isFixed' := (st.isFixed.set q.u true).set q.v true
    let fixedVal' := (st.fixedVal.set q.u valU).set q.v valV
    let isTarget' := st.isTarget.set j true
    let targetVal' := st.targetVal.set j yj
    let eqs' := st.eqs.map fun r => (r.substVar q.u valU).substVar q.v valV
    ⟨isFixed', fixedVal', isTarget', targetVal', eqs'⟩
  else st

private theorem length_encList_encQuadEq_map_subst (u v : ℕ) (vu vv : Bool) (eqs : List QuadEq) :
    (encList encQuadEq (eqs.map fun r => (r.substVar u vu).substVar v vv)).length =
      (encList encQuadEq eqs).length := by
  induction eqs with
  | nil => rfl
  | cons q qs ih =>
    enc_len [List.map_cons, encList_cons, QuadEq.length_enc_substVar]

/-- `lockStep` preserves the exact encoded length of `LockState` (`growth = 0`). -/
theorem length_encLockState_lockStep (st : LockState) :
    (encLockState (lockStep st)).length = (encLockState st).length := by
  unfold lockStep
  dsimp only
  split_ifs
  · enc_len [encLockState_apply, encQuadEqList, List.length_set, length_encList_encQuadEq_map_subst]
  · rfl

/-- Loop invariant for `lockStep` on a circuit with `n` inputs and `m` outputs. -/
structure LockInv (n m : ℕ) (orig : List QuadEq) (st : LockState) : Prop where
  /-- Length of `isFixed` equals `n`. -/
  len_isFixed : st.isFixed.length = n
  /-- Length of `fixedVal` equals `n`. -/
  len_fixedVal : st.fixedVal.length = n
  /-- Length of `isTarget` equals `m`. -/
  len_isTarget : st.isTarget.length = m
  /-- Length of `targetVal` equals `m`. -/
  len_targetVal : st.targetVal.length = m
  /-- Length of `eqs` equals `m`. -/
  len_eqs : st.eqs.length = m
  /-- Any input matching all fixed target outputs must agree with all forced input variables. -/
  sound : ∀ x : List Bool, x.length = n →
    (∀ j < m, st.isTarget.getD j false = true →
      (orig.getD j ⟨0, 0, false, false, false, false⟩).eval x = st.targetVal.getD j false) →
    ∀ i < n, st.isFixed.getD i false = true → x.getD i false = st.fixedVal.getD i false
  /-- Residual equations agree with original equations on inputs matching all forced variables. -/
  agree : ∀ x : List Bool, x.length = n →
    (∀ i < n, st.isFixed.getD i false = true → x.getD i false = st.fixedVal.getD i false) →
    ∀ j < m, (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).eval x =
      (orig.getD j ⟨0, 0, false, false, false, false⟩).eval x
  /-- Active variables in every residual equation are in-range and unfixed (with distinct `u ≠ v`
  for quadratic terms). -/
  clean : ∀ j < m,
    let q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    (q.a = true → q.u < n ∧ st.isFixed.getD q.u false = false) ∧
    (q.b = true → q.v < n ∧ st.isFixed.getD q.v false = false) ∧
    (q.d = true → q.u < n ∧ q.v < n ∧ q.u ≠ q.v ∧
      st.isFixed.getD q.u false = false ∧ st.isFixed.getD q.v false = false)
  /-- Strictly more unfixed outputs than unfixed variables (`m_rem > n_rem`). -/
  gap : n + st.isTarget.count true < m + st.isFixed.count true

private theorem lockInv_step {n m : ℕ} {orig : List QuadEq} {st : LockState}
    (hinv : LockInv n m orig st) :
    LockInv n m orig (lockStep st) ∧
      (findQuadOut st < m → (lockStep st).isFixed.count true = st.isFixed.count true + 2) := by
  unfold lockStep
  by_cases hlt : findQuadOut st < st.eqs.length
  · simp only [hlt, ↓reduceIte]
    have hlen_f := hinv.len_isFixed
    have hlen_fv := hinv.len_fixedVal
    have hlen_t := hinv.len_isTarget
    have hlen_tv := hinv.len_targetVal
    set j := findQuadOut st
    have hj_m : j < m := hinv.len_eqs ▸ hlt
    have hj_sat :
        ((!st.isTarget.getD ((st.eqs.zipIdx)[j]'(List.length_zipIdx.symm ▸ hlt)).2 true) &&
        ((st.eqs.zipIdx)[j]'(List.length_zipIdx.symm ▸ hlt)).1.d) = true :=
      List.findIdx_getElem (p := fun p : QuadEq × ℕ => (!st.isTarget.getD p.2 true) && p.1.d)
        (xs := st.eqs.zipIdx) (w := List.length_zipIdx.symm ▸ hlt)
    simp only [List.getElem_zipIdx, Nat.zero_add, Bool.and_eq_true, Bool.not_eq_true'] at hj_sat
    have hj_unfixed : st.isTarget.getD j false = false :=
      (List.getD_congr_default (hlen_t.symm ▸ hj_m) false true).trans hj_sat.1
    set q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    have hqd : q.d = true := by simpa only [q, List.getD_eq_getElem _ _ hlt] using hj_sat.2
    obtain ⟨hu_lt, hv_lt, huv, hu_unfixed, hv_unfixed⟩ :
        q.u < n ∧ q.v < n ∧ q.u ≠ q.v ∧
          st.isFixed.getD q.u false = false ∧ st.isFixed.getD q.v false = false :=
      (hinv.clean j hj_m).2.2 hqd
    have hcount_f2 : ((st.isFixed.set q.u true).set q.v true).count true =
        st.isFixed.count true + 2 := by
      rw [List.count_set (by simp; omega), List.count_set (by omega), List.getElem_set_ne huv]
      grind [List.getD_eq_getElem]
    refine ⟨{
      len_isFixed := by simp [hlen_f]
      len_fixedVal := by simp [hlen_fv]
      len_isTarget := by simp [hlen_t]
      len_targetVal := by simp [hlen_tv]
      len_eqs := by simp [hinv.len_eqs]
      sound := fun x hx hmatch => by
        have hx_old := hinv.sound x hx fun k hk htk => by
          grind [getD_set_ne, hmatch k hk]
        have hj_hit : q.eval x = !(xor q.c (q.a && q.b)) := by
          rw [hinv.agree x hx hx_old j hj_m]
          grind [getD_set_self, hmatch j hj_m]
        obtain ⟨hxu, hxv⟩ := QuadEq.lock_forces hqd hj_hit
        intro i hi hfix'
        grind [getD_set_self, getD_set_ne, hx_old i hi]
      agree := fun x hx hfix' k hk => by
        have hxu : x.getD q.u false = !q.b := by
          grind [getD_set_self, getD_set_ne, hfix' q.u hu_lt]
        have hxv : x.getD q.v false = !q.a := by
          grind [getD_set_self, hfix' q.v hv_lt]
        rw [List.getD_map_of_lt _ _ ⟨0, 0, false, false, false, false⟩ _ (hinv.len_eqs.symm ▸ hk),
          QuadEq.eval_substVar hxv, QuadEq.eval_substVar hxu]
        exact hinv.agree x hx (fun i hi hfi => by grind [getD_set_ne, hfix' i hi]) k hk
      clean := fun k hk => by
        rw [List.getD_map_of_lt _ _ ⟨0, 0, false, false, false, false⟩ _ (hinv.len_eqs.symm ▸ hk)]
        grind [hinv.clean k hk, QuadEq.substVar, getD_set_ne]
      gap := by
        rw [List.count_set (by omega), hcount_f2]
        grind [hinv.gap, List.getD_eq_getElem]
    }, fun _ => hcount_f2⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨hinv, fun h => absurd (hinv.len_eqs.symm ▸ h) hlt⟩

/-- After `n` iterations of `lockStep`, `LockInv` is preserved and no unfixed quadratic output
remains. -/
theorem lockLoop_no_quad {n m : ℕ} {orig : List QuadEq} {st₀ : LockState}
    (hinv₀ : LockInv n m orig st₀) :
    let st := lockStep^[n] st₀
    LockInv n m orig st ∧
      ∀ j < m, st.isTarget.getD j false = false →
        (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = false := by
  have hiter (k : ℕ) : LockInv n m orig (lockStep^[k] st₀) ∧
      (findQuadOut (lockStep^[k] st₀) < m → 2 * k ≤ (lockStep^[k] st₀).isFixed.count true) := by
    induction k with
    | zero => exact ⟨hinv₀, fun _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨hinv_k, hcnt_k⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv_s, hstep_cnt⟩ := lockInv_step hinv_k
      exact ⟨hinv_s, fun hlt_s => by grind [lockStep, hinv_k.len_eqs]⟩
  obtain ⟨hinv_n, hcnt_n⟩ := hiter n
  refine ⟨hinv_n, fun j hj htarget => ?_⟩
  by_contra hd_ne
  have hd : ((lockStep^[n] st₀).eqs.getD j ⟨0, 0, false, false, false, false⟩).d = true := by grind
  have hj_eqs : j < (lockStep^[n] st₀).eqs.length := hinv_n.len_eqs.symm ▸ hj
  have hlt_n : findQuadOut (lockStep^[n] st₀) < m := by
    rw [← hinv_n.len_eqs, ← List.length_zipIdx, findQuadOut, List.findIdx_lt_length]
    refine ⟨((lockStep^[n] st₀).eqs[j]'hj_eqs, j), ?_, ?_⟩
    · have hmem := List.getElem_mem (l := (lockStep^[n] st₀).eqs.zipIdx) (n := j)
        (by simpa using hj_eqs)
      rwa [List.getElem_zipIdx, Nat.zero_add] at hmem
    · rw [List.getD_congr_default (hinv_n.len_isTarget.symm ▸ hj) true false, htarget,
        ← List.getD_eq_getElem _ _ hj_eqs, hd]
      rfl
  have := hcnt_n hlt_n
  have := (List.count_le_length (a := true) (l := (lockStep^[n] st₀).isFixed)).trans
    hinv_n.len_isFixed.le
  obtain ⟨hu_lt, -⟩ := (hinv_n.clean j hj).2.2 hd
  omega

end Cslib.Complexity
