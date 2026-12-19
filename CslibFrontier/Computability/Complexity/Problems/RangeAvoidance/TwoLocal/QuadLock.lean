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
  unfold QuadEq.substVar QuadEq.eval
  dsimp only
  by_cases hu : u = idx <;> by_cases hv : v = idx
  · subst hu
    subst hv
    simp only [beq_self_eq_true, ↓reduceIte, hx]
    cases c <;> cases a <;> cases b <;> cases d <;> cases val <;> decide
  · subst hu
    have hv' : (v == u) = false := beq_false_of_ne hv
    simp only [beq_self_eq_true, ↓reduceIte, hv', Bool.false_eq_true, hx]
    generalize x.getD v false = xv
    cases c <;> cases a <;> cases b <;> cases d <;> cases val <;> cases xv <;> decide
  · subst hv
    have hu' : (u == v) = false := beq_false_of_ne hu
    simp only [hu', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hx]
    generalize x.getD u false = xu
    cases c <;> cases a <;> cases b <;> cases d <;> cases val <;> cases xu <;> decide
  · have hu' : (u == idx) = false := beq_false_of_ne hu
    have hv' : (v == idx) = false := beq_false_of_ne hv
    simp only [hu', hv', Bool.false_eq_true, ↓reduceIte]

private theorem QuadEq.substVar_clears {idx : ℕ} {val : Bool} {q : QuadEq} :
    (q.substVar idx val).u = q.u ∧ (q.substVar idx val).v = q.v ∧
    ((q.substVar idx val).a = true → q.u ≠ idx ∧ (q.a = true ∨ q.d = true)) ∧
    ((q.substVar idx val).b = true → q.v ≠ idx ∧ (q.b = true ∨ q.d = true)) ∧
    ((q.substVar idx val).d = true → q.u ≠ idx ∧ q.v ≠ idx ∧ q.d = true) := by
  rcases q with ⟨u, v, c, a, b, d⟩
  unfold QuadEq.substVar
  dsimp only
  by_cases hu : u = idx <;> by_cases hv : v = idx
  · subst hu
    subst hv
    simp
  · subst hu
    have hv' : (v == u) = false := beq_false_of_ne hv
    simp only [beq_self_eq_true, ↓reduceIte, hv', Bool.false_eq_true]
    refine ⟨trivial, trivial, by simp, fun hb => ⟨hv, ?_⟩, by simp⟩
    cases b <;> cases d <;> cases val <;> simp_all
  · subst hv
    have hu' : (u == v) = false := beq_false_of_ne hu
    simp only [hu', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    refine ⟨trivial, trivial, fun ha => ⟨hu, ?_⟩, by simp, by simp⟩
    cases a <;> cases d <;> cases val <;> simp_all
  · have hu' : (u == idx) = false := beq_false_of_ne hu
    have hv' : (v == idx) = false := beq_false_of_ne hv
    simp only [hu', hv', Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, fun ha => ⟨hu, Or.inl ha⟩, fun hb => ⟨hv, Or.inl hb⟩,
      fun hd => ⟨hu, hv, hd⟩⟩

/-- **Quadratic locking identity**: when `q.d = true`, hitting `!(q.c ⊕ (q.a && q.b))` forces
both `x[q.u] = !q.b` and `x[q.v] = !q.a`. -/
private theorem QuadEq.lock_forces {q : QuadEq} (hd : q.d = true) {x : List Bool}
    (heq : q.eval x = !(xor q.c (q.a && q.b))) :
    x.getD q.u false = !q.b ∧ x.getD q.v false = !q.a := by
  rcases q with ⟨u, v, c, a, b, d⟩
  dsimp only at hd heq ⊢
  subst hd
  unfold QuadEq.eval at heq
  dsimp only at heq
  generalize hx_u : x.getD u false = xu
  generalize hx_v : x.getD v false = xv
  rw [hx_u, hx_v] at heq
  cases c <;> cases a <;> cases b <;> cases xu <;> cases xv <;> simp_all

/-- Construct an `n`-bit word with bit `u` set to `bu`, bit `v` set to `bv`, and all others
`false`. -/
@[expose] def mkTwoAssign (n u v : ℕ) (bu bv : Bool) : List Bool :=
  (List.range n).map fun i => (decide (i = u) && bu) || (decide (i = v) && bv)

private theorem length_mkTwoAssign (n u v : ℕ) (bu bv : Bool) :
    (mkTwoAssign n u v bu bv).length = n := by
  simp [mkTwoAssign]

private theorem getD_mkTwoAssign {n u v i : ℕ} (hi : i < n) (bu bv : Bool) :
    (mkTwoAssign n u v bu bv).getD i false =
      ((decide (i = u) && bu) || (decide (i = v) && bv)) :=
  List.getD_map_range _ false hi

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

private theorem bool_anf_two (f00 f10 f01 f11 bu bv : Bool) :
    xor (xor (xor f00 (xor f00 f10 && bu)) (xor f00 f01 && bv))
        (xor (xor (xor f00 f10) f01) f11 && bu && bv) =
      match bu, bv with
      | false, false => f00
      | true, false => f10
      | false, true => f01
      | true, true => f11 := by
  cases f00 <;> cases f10 <;> cases f01 <;> cases f11 <;> cases bu <;> cases bv <;> decide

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
  set cone := (coneInputs n gates).getD o []
  have hc_props : cone.Nodup ∧ cone.length ≤ 3 ∧ ∀ i ∈ cone, i < n := by
    have hlt : o < (coneInputs n gates).length := by omega
    have hmem : cone ∈ coneInputs n gates := by
      dsimp only [cone]
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    exact hprops_tbl cone hmem
  rcases hcone : cone with _ | ⟨u, rest⟩
  · simp only [extractQuadEq, List.length_nil, beq_self_eq_true, ↓reduceIte, QuadEq.eval,
      Bool.false_and, Bool.xor_false, Bool.false_eq_true, IsEmpty.forall_iff, and_self, and_true]
    intro x hx
    refine evalOutput_eq_of_coneInputs hcode List.length_replicate hx ho hcone_len fun i hi => ?_
    change i ∈ cone at hi
    rw [hcone] at hi
    cases hi
  · rcases rest with _ | ⟨v, rest'⟩
    · have hu_lt : u < n := hc_props.2.2 u (hcone.symm ▸ List.mem_cons_self)
      simp only [extractQuadEq, List.length_cons, List.length_nil, Nat.zero_add,
        beq_self_eq_true, ↓reduceIte, List.getD_cons_zero,
        show (1 == 0) = false by decide, Bool.false_eq_true]
      refine ⟨fun x hx => ?_, fun _ => hu_lt, by simp, by simp⟩
      unfold QuadEq.eval
      simp only [Bool.false_and, Bool.xor_false]
      cases hxu : x.getD u false
      · simp only [Bool.and_false, Bool.xor_false]
        exact evalOutput_eq_of_coneInputs hcode List.length_replicate hx ho hcone_len fun i hi => by
          change i ∈ cone at hi
          rw [hcone, List.mem_singleton] at hi
          subst hi
          rw [hxu, List.getD_eq_getElem _ _ (by simp [hu_lt]), List.getElem_replicate]
      · simp only [Bool.and_true]
        have hxor : ∀ p q : Bool, xor p (xor p q) = q := by decide
        rw [hxor]
        exact evalOutput_eq_of_coneInputs hcode (length_mkTwoAssign n u u true true) hx ho
          hcone_len fun i hi => by
            change i ∈ cone at hi
            rw [hcone, List.mem_singleton] at hi
            subst hi
            rw [hxu, getD_mkTwoAssign hu_lt]
            simp
    · have hrest' : rest' = [] := by
        rw [hcone] at hcone_len
        simp only [List.length_cons] at hcone_len
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest'
      have hu_lt : u < n := hc_props.2.2 u (hcone.symm ▸ List.mem_cons_self)
      have hv_lt : v < n :=
        hc_props.2.2 v (hcone.symm ▸ List.mem_cons_of_mem u List.mem_cons_self)
      have huv : u ≠ v := by
        have hnd := hc_props.1
        rw [hcone, List.nodup_cons] at hnd
        intro h
        exact hnd.1 (by simp [h])
      simp only [extractQuadEq, List.length_cons, List.length_nil,
        show (2 == 0) = false by decide, show (2 == 1) = false by decide,
        Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨fun x hx => ?_, fun _ => hu_lt, fun _ => hv_lt, fun _ => ⟨hu_lt, hv_lt, huv⟩⟩
      unfold QuadEq.eval
      dsimp only
      have hmatch (bu bv : Bool) (h1 : x.getD u false = bu) (h2 : x.getD v false = bv) :
          evalOutput (mkTwoAssign n u v bu bv) gates o = evalOutput x gates o := by
        refine evalOutput_eq_of_coneInputs hcode (length_mkTwoAssign n u v bu bv) hx ho
          hcone_len fun i hi => ?_
        change i ∈ cone at hi
        rw [hcone] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · rw [getD_mkTwoAssign hu_lt, h1]
          simp [huv]
        · rw [getD_mkTwoAssign hv_lt, h2]
          simp [huv.symm]
      rw [bool_anf_two]
      cases hxu : x.getD u false <;> cases hxv : x.getD v false
      · exact hmatch false false hxu hxv
      · exact hmatch false true hxu hxv
      · exact hmatch true false hxu hxv
      · exact hmatch true true hxu hxv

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

private theorem count_true_set_of_false {l : List Bool} {i : ℕ} (hi : i < l.length)
    (hf : l.getD i false = false) :
    (l.set i true).count true = l.count true + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hf
      subst hf
      simp
    | succ i =>
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ] at hf
      simp only [List.set, List.count_cons, ih (by omega) hf]
      omega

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

private theorem lockStep_sound {n m : ℕ} {orig : List QuadEq} {st : LockState}
    (hinv : LockInv n m orig st) {j : ℕ} (hj_m : j < m)
    (hj_unfixed : st.isTarget.getD j false = false)
    (hqd : (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = true)
    (x : List Bool) (hx : x.length = n)
    (hmatch : ∀ k < m, (st.isTarget.set j true).getD k false = true →
      (orig.getD k ⟨0, 0, false, false, false, false⟩).eval x =
        (st.targetVal.set j
          (!(xor (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
            ((st.eqs.getD j ⟨0, 0, false, false, false, false⟩).a &&
              (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).b)))).getD k false) :
    let q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    ∀ i < n, ((st.isFixed.set q.u true).set q.v true).getD i false = true →
      x.getD i false = ((st.fixedVal.set q.u (!q.b)).set q.v (!q.a)).getD i false := by
  dsimp only
  set q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
  set yj := !(xor q.c (q.a && q.b))
  have hmatch_old : ∀ k < m, st.isTarget.getD k false = true →
      (orig.getD k ⟨0, 0, false, false, false, false⟩).eval x = st.targetVal.getD k false := by
    intro k hk htk
    have hkj : j ≠ k := fun h => by
      subst h
      rw [hj_unfixed] at htk
      cases htk
    have htk' : (st.isTarget.set j true).getD k false = true := by
      rw [getD_set_ne hkj]
      exact htk
    have hm := hmatch k hk htk'
    rwa [getD_set_ne hkj] at hm
  have hx_old := hinv.sound x hx hmatch_old
  have hj_hit : q.eval x = yj := by
    rw [hinv.agree x hx hx_old j hj_m]
    have hm := hmatch j hj_m (getD_set_self (hinv.len_isTarget.symm ▸ hj_m))
    rwa [getD_set_self (hinv.len_targetVal.symm ▸ hj_m)] at hm
  obtain ⟨hxu, hxv⟩ := QuadEq.lock_forces hqd hj_hit
  intro i hi hfix'
  have hi_fv : i < st.fixedVal.length := hinv.len_fixedVal.symm ▸ hi
  by_cases hiv : i = q.v
  · subst hiv
    rw [getD_set_self (List.length_set.symm ▸ hi_fv)]
    exact hxv
  · by_cases hiu : i = q.u
    · subst hiu
      rw [getD_set_ne (Ne.symm hiv), getD_set_self hi_fv]
      exact hxu
    · rw [getD_set_ne (Ne.symm hiv), getD_set_ne (Ne.symm hiu)] at hfix' ⊢
      exact hx_old i hi hfix'

private theorem lockStep_agree {n m : ℕ} {orig : List QuadEq} {st : LockState}
    (hinv : LockInv n m orig st) {j : ℕ} (hj_m : j < m)
    (hqd : (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = true)
    (x : List Bool) (hx : x.length = n)
    (hfix' : let q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
      ∀ i < n, ((st.isFixed.set q.u true).set q.v true).getD i false = true →
        x.getD i false = ((st.fixedVal.set q.u (!q.b)).set q.v (!q.a)).getD i false) :
    let q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    ∀ k < m, ((st.eqs.map fun (r : QuadEq) => (r.substVar q.u (!q.b)).substVar q.v (!q.a)).getD k
        ⟨0, 0, false, false, false, false⟩).eval x =
      (orig.getD k ⟨0, 0, false, false, false, false⟩).eval x := by
  dsimp only
  set q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
  obtain ⟨hu_lt, hv_lt, huv, hu_unfixed, hv_unfixed⟩ := (hinv.clean j hj_m).2.2 hqd
  have hxu : x.getD q.u false = !q.b := by
    have hf : ((st.isFixed.set q.u true).set q.v true).getD q.u false = true := by
      rw [getD_set_ne huv.symm, getD_set_self (hinv.len_isFixed.symm ▸ hu_lt)]
    have hm := hfix' q.u hu_lt hf
    rwa [getD_set_ne huv.symm, getD_set_self (hinv.len_fixedVal.symm ▸ hu_lt)] at hm
  have hxv : x.getD q.v false = !q.a := by
    have hf : ((st.isFixed.set q.u true).set q.v true).getD q.v false = true :=
      getD_set_self (List.length_set.symm ▸ hinv.len_isFixed.symm ▸ hv_lt)
    have hm := hfix' q.v hv_lt hf
    rwa [getD_set_self (List.length_set.symm ▸ hinv.len_fixedVal.symm ▸ hv_lt)] at hm
  have hx_old : ∀ i < n, st.isFixed.getD i false = true →
      x.getD i false = st.fixedVal.getD i false := by
    intro i hi hfi
    have hiu : q.u ≠ i := fun h => by
      subst h
      rw [hu_unfixed] at hfi
      cases hfi
    have hiv : q.v ≠ i := fun h => by
      subst h
      rw [hv_unfixed] at hfi
      cases hfi
    have hfi' : ((st.isFixed.set q.u true).set q.v true).getD i false = true := by
      rw [getD_set_ne hiv, getD_set_ne hiu]
      exact hfi
    have hm := hfix' i hi hfi'
    rwa [getD_set_ne hiv, getD_set_ne hiu] at hm
  intro k hk
  have hk_len : k < st.eqs.length := hinv.len_eqs.symm ▸ hk
  rw [List.getD_eq_getElem _ _ (by simp [hk_len]), List.getElem_map,
    QuadEq.eval_substVar hxv, QuadEq.eval_substVar hxu,
    ← List.getD_eq_getElem _ _ hk_len]
  exact hinv.agree x hx hx_old k hk

private theorem lockStep_clean {n m : ℕ} {orig : List QuadEq} {st : LockState}
    (hinv : LockInv n m orig st) (u v : ℕ) (valU valV : Bool) (k : ℕ) (hk : k < m) :
    let q := (st.eqs.map fun r => (r.substVar u valU).substVar v valV).getD k
      ⟨0, 0, false, false, false, false⟩
    let isF := (st.isFixed.set u true).set v true
    (q.a = true → q.u < n ∧ isF.getD q.u false = false) ∧
    (q.b = true → q.v < n ∧ isF.getD q.v false = false) ∧
    (q.d = true → q.u < n ∧ q.v < n ∧ q.u ≠ q.v ∧
      isF.getD q.u false = false ∧ isF.getD q.v false = false) := by
  have hk_len : k < st.eqs.length := hinv.len_eqs.symm ▸ hk
  set r := st.eqs.getD k ⟨0, 0, false, false, false, false⟩
  have hr_eq : (st.eqs.map fun r => (r.substVar u valU).substVar v valV).getD k
      ⟨0, 0, false, false, false, false⟩ = (r.substVar u valU).substVar v valV := by
    rw [List.getD_eq_getElem _ _ (by simp [hk_len]), List.getElem_map,
      ← List.getD_eq_getElem _ _ hk_len]
  dsimp only
  rw [hr_eq]
  obtain ⟨hu1, hv1, ha1, hb1, hd1⟩ := QuadEq.substVar_clears (idx := u) (val := valU) (q := r)
  obtain ⟨hu2, hv2, ha2, hb2, hd2⟩ :=
    QuadEq.substVar_clears (idx := v) (val := valV) (q := r.substVar u valU)
  obtain ⟨hca, hcb, hcd⟩ := hinv.clean k hk
  have hget_unfix {w : ℕ} (hwu : w ≠ u) (hwv : w ≠ v)
      (hf : st.isFixed.getD w false = false) :
      ((st.isFixed.set u true).set v true).getD w false = false := by
    rw [getD_set_ne hwv.symm, getD_set_ne hwu.symm]
    exact hf
  refine ⟨fun ha => ?_, fun hb => ?_, fun hd => ?_⟩
  · obtain ⟨hnev, hcase⟩ := ha2 ha
    rw [hu2, hu1]
    rw [hu1] at hnev
    rcases hcase with ha1' | hd1'
    · obtain ⟨hneu, hcase'⟩ := ha1 ha1'
      rcases hcase' with hra | hrd
      · obtain ⟨hltu, hfu⟩ := hca hra
        exact ⟨hltu, hget_unfix hneu hnev hfu⟩
      · obtain ⟨hltu, -, -, hfu, -⟩ := hcd hrd
        exact ⟨hltu, hget_unfix hneu hnev hfu⟩
    · obtain ⟨hneu, -, hrd⟩ := hd1 hd1'
      obtain ⟨hltu, -, -, hfu, -⟩ := hcd hrd
      exact ⟨hltu, hget_unfix hneu hnev hfu⟩
  · obtain ⟨hnev, hcase⟩ := hb2 hb
    rw [hv2, hv1]
    rw [hv1] at hnev
    rcases hcase with hb1' | hd1'
    · obtain ⟨hneu, hcase'⟩ := hb1 hb1'
      rcases hcase' with hrb | hrd
      · obtain ⟨hltv, hfv⟩ := hcb hrb
        exact ⟨hltv, hget_unfix hneu hnev hfv⟩
      · obtain ⟨-, hltv, -, -, hfv⟩ := hcd hrd
        exact ⟨hltv, hget_unfix hneu hnev hfv⟩
    · obtain ⟨-, hneu, hrd⟩ := hd1 hd1'
      obtain ⟨-, hltv, -, -, hfv⟩ := hcd hrd
      exact ⟨hltv, hget_unfix hneu hnev hfv⟩
  · obtain ⟨hneu2, hnev2, hd1'⟩ := hd2 hd
    obtain ⟨hneu1, hnev1, hrd⟩ := hd1 hd1'
    rw [hu2, hu1, hv2, hv1]
    rw [hu1] at hneu2
    rw [hv1] at hnev2
    obtain ⟨hltu, hltv, hneuv, hfu, hfv⟩ := hcd hrd
    exact ⟨hltu, hltv, hneuv, hget_unfix hneu1 hneu2 hfu, hget_unfix hnev1 hnev2 hfv⟩

private theorem lockInv_step {n m : ℕ} {orig : List QuadEq} {st : LockState}
    (hinv : LockInv n m orig st) :
    LockInv n m orig (lockStep st) ∧
      (findQuadOut st < m → (lockStep st).isFixed.count true = st.isFixed.count true + 2) := by
  unfold lockStep
  by_cases hlt : findQuadOut st < st.eqs.length
  · simp only [hlt, ↓reduceIte]
    set j := findQuadOut st
    have hj_m : j < m := hinv.len_eqs ▸ hlt
    have hj_pred : (!st.isTarget.getD j true) &&
        (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = true := by
      have hj_zip : j < (st.eqs.zipIdx).length := by simpa only [List.length_zipIdx] using hlt
      have hsat : ((!st.isTarget.getD ((st.eqs.zipIdx)[j]'hj_zip).2 true) &&
          ((st.eqs.zipIdx)[j]'hj_zip).1.d) = true :=
        List.findIdx_getElem (p := fun p : QuadEq × ℕ => (!st.isTarget.getD p.2 true) && p.1.d)
          (xs := st.eqs.zipIdx) (w := hj_zip)
      have hget : (st.eqs.zipIdx)[j]'hj_zip = (st.eqs[j]'hlt, j) := by
        simp [List.getElem_zipIdx]
      rw [hget] at hsat
      rwa [List.getD_eq_getElem _ _ hlt]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj_pred
    obtain ⟨hj_unfixed, hqd⟩ := hj_pred
    have hj_unfixed' : st.isTarget.getD j false = false :=
      (List.getD_congr_default (hinv.len_isTarget.symm ▸ hj_m) false true).trans hj_unfixed
    set q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    obtain ⟨hu_lt, hv_lt, huv, hu_unfixed, hv_unfixed⟩ := (hinv.clean j hj_m).2.2 hqd
    have hlen_f := hinv.len_isFixed
    have hlen_t := hinv.len_isTarget
    have hqu_lt : q.u < st.isFixed.length := hlen_f.symm ▸ hu_lt
    have hqv_lt : q.v < st.isFixed.length := hlen_f.symm ▸ hv_lt
    have hcount_f1 : (st.isFixed.set q.u true).count true = st.isFixed.count true + 1 :=
      count_true_set_of_false hqu_lt hu_unfixed
    have hv_unfixed1 : (st.isFixed.set q.u true).getD q.v false = false := by
      rw [getD_set_ne huv]
      exact hv_unfixed
    have hcount_f2 : ((st.isFixed.set q.u true).set q.v true).count true =
        st.isFixed.count true + 2 := by
      rw [count_true_set_of_false (List.length_set.symm ▸ hqv_lt) hv_unfixed1, hcount_f1]
    have hcount_t : (st.isTarget.set j true).count true = st.isTarget.count true + 1 :=
      count_true_set_of_false (hlen_t.symm ▸ hj_m) hj_unfixed'
    refine ⟨?_, fun _ => hcount_f2⟩
    exact
      { len_isFixed := by simp [hlen_f]
        len_fixedVal := by simp [hinv.len_fixedVal]
        len_isTarget := by simp [hlen_t]
        len_targetVal := by simp [hinv.len_targetVal]
        len_eqs := by simp [hinv.len_eqs]
        sound := lockStep_sound hinv hj_m hj_unfixed' hqd
        agree := lockStep_agree hinv hj_m hqd
        clean := lockStep_clean hinv q.u q.v (!q.b) (!q.a)
        gap := by
          dsimp only
          rw [hcount_t, hcount_f2]
          have := hinv.gap
          omega }
  · simp only [hlt, ↓reduceIte]
    exact ⟨hinv, fun h => absurd (hinv.len_eqs.symm ▸ h) hlt⟩

private theorem lockStep_eq_self {st : LockState} (h : ¬ findQuadOut st < st.eqs.length) :
    lockStep st = st := by
  unfold lockStep
  dsimp only
  exact ite_eq_right h

/-- After `n` iterations of `lockStep`, `LockInv` is preserved and no unfixed quadratic output
remains. -/
theorem lockLoop_no_quad {n m : ℕ} {orig : List QuadEq} {st₀ : LockState}
    (hinv₀ : LockInv n m orig st₀) :
    let st := lockStep^[n] st₀
    LockInv n m orig st ∧
      ∀ j < m, st.isTarget.getD j false = false →
        (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = false := by
  have hiter : ∀ k : ℕ, LockInv n m orig (lockStep^[k] st₀) ∧
      (findQuadOut (lockStep^[k] st₀) < m → 2 * k ≤ (lockStep^[k] st₀).isFixed.count true) := by
    intro k
    induction k with
    | zero => exact ⟨hinv₀, fun _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨hinv_k, hcnt_k⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv_s, hstep_cnt⟩ := lockInv_step hinv_k
      refine ⟨hinv_s, fun hlt_s => ?_⟩
      by_cases hlt_k : findQuadOut (lockStep^[k] st₀) < m
      · have h2 := hstep_cnt hlt_k
        have h1 := hcnt_k hlt_k
        omega
      · exfalso
        have hfix : lockStep (lockStep^[k] st₀) = lockStep^[k] st₀ :=
          lockStep_eq_self (hinv_k.len_eqs.symm ▸ hlt_k)
        rw [hfix] at hlt_s
        exact hlt_k hlt_s
  obtain ⟨hinv_n, hcnt_n⟩ := hiter n
  refine ⟨hinv_n, fun j hj htarget => ?_⟩
  by_contra hd_ne
  have hd : ((lockStep^[n] st₀).eqs.getD j ⟨0, 0, false, false, false, false⟩).d = true :=
    Bool.eq_true_of_not_eq_false hd_ne
  have hlt_n : findQuadOut (lockStep^[n] st₀) < m := by
    have hzip : findQuadOut (lockStep^[n] st₀) < ((lockStep^[n] st₀).eqs.zipIdx).length := by
      rw [findQuadOut, List.findIdx_lt_length]
      have hj_eqs : j < (lockStep^[n] st₀).eqs.length := hinv_n.len_eqs.symm ▸ hj
      refine ⟨((lockStep^[n] st₀).eqs[j]'hj_eqs, j), ?_, ?_⟩
      · have hget : ((lockStep^[n] st₀).eqs.zipIdx)[j]'(by simpa using hj_eqs) =
            ((lockStep^[n] st₀).eqs[j]'hj_eqs, j) := by simp [List.getElem_zipIdx]
        rw [← hget]
        exact List.getElem_mem _
      · have htarget' : (lockStep^[n] st₀).isTarget.getD j true = false :=
          (List.getD_congr_default (hinv_n.len_isTarget.symm ▸ hj) true false).trans htarget
        rw [List.getD_eq_getElem _ _ hj_eqs] at hd
        dsimp only
        rw [htarget', hd]
        rfl
    simpa [List.length_zipIdx, hinv_n.len_eqs] using hzip
  have h2n := hcnt_n hlt_n
  have hle_n : (lockStep^[n] st₀).isFixed.count true ≤ n :=
    (List.count_le_length ..).trans hinv_n.len_isFixed.le
  obtain ⟨hu_lt, -⟩ := (hinv_n.clean j hj).2.2 hd
  omega

end Cslib.Complexity
