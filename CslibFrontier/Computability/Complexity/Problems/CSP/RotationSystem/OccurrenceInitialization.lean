/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.CrossInsertion
public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.AtomProgram
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.AtomBoundary
import Mathlib.Data.List.GetD

/-!
# Initializing distinct constraint occurrences

The row fold emits one fresh name per indexed argument position and preserves the relation
symbols, row order and scope order. It appends the shared atom boundary certificates. The
fresh name is the index of that argument position in `CSP.vars`.

Assignments project through `CSP.vars`. A projected assignment recovers a source valuation
when fresh names for equal original variables agree. The recovered valuation sets unused
original names to false.
-/

public section

namespace Cslib.Complexity.CSP.CrossInsertion

open Cslib.Logic.PL Cslib.Logic.PL.CSP OrderedBoundary Graph

variable {Rel : Type}

/-- Initialize distinct occurrence names in original row/argument order. Actual list
lengths fund every range and table; original binary variable VALUES are only metadata. -/
@[expose] def initializeOccurrences (F : CSP Rel ℕ) : State Rel :=
  F.foldl (fun I c =>
    let m := I.ports.length
    let n := c.scope.length
    ⟨I.body ++ [⟨c.rel, List.range' m n⟩], I.ports ++ List.range' m n,
      appendRawCertificate I.body.occurrences.length I.ports.length n n I.rotation
        (atomBoundaryCertificate n)⟩) ⟨[], [], ⟨[]⟩⟩

private def rowsFrom (m : ℕ) : CSP Rel ℕ → CSP Rel ℕ
  | [] => []
  | c::F => ⟨c.rel, List.range' m c.scope.length⟩::rowsFrom (m + c.scope.length) F

private theorem rowsFrom_append (m : ℕ) (F H : CSP Rel ℕ) :
    rowsFrom m (F ++ H) = rowsFrom m F ++ rowsFrom (m + F.vars.length) H := by
  induction F generalizing m with
  | nil => simp [rowsFrom, CSP.vars]
  | cons c F ih => simp [rowsFrom, ih, CSP.vars, Nat.add_assoc]

private theorem rowsFrom_vars (m : ℕ) (F : CSP Rel ℕ) :
    (rowsFrom m F).vars = List.range' m F.vars.length := by
  induction F generalizing m with
  | nil => simp [rowsFrom, CSP.vars]
  | cons c F ih =>
    change List.range' m c.scope.length ++ (rowsFrom (m + c.scope.length) F).vars =
      List.range' m (c.scope ++ CSP.vars F).length
    rw [ih, List.length_append]
    exact List.range'_append_1

private theorem row_accepted (r : Rel) (m n : ℕ) :
    (⟨[⟨r, List.range' m n⟩], List.range' m n,
      atomBoundaryCertificate n⟩ : State Rel).Accepted := by
  let w := Witness.atom (fun _ : Rel => n) (fun _ _ => true) r
  let f := fun v : Fin n ⊕ Fin 0 => m + (finSumFinEquiv v).val
  have hinj : Function.Injective f := by
    intro x y h
    apply finSumFinEquiv.injective
    apply Fin.ext
    dsimp only [f] at h
    omega
  have hports : (List.ofFn (Sum.inl : Fin n → Fin n ⊕ Fin 0)).map f = List.range' m n := by
    rw [List.range'_eq_map_range, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
      List.map_map, List.map_map]
    rfl
  let v := w.relabel f (fun _ _ _ _ he => hinj he)
  have hv := v.accepted
  have hc : v.certificate = atomBoundaryCertificate n := by
    dsimp only [v]
    erw [Witness.relabel_certificate]
    rfl
  refine ⟨List.nodup_range', ?_⟩
  rw [hc] at hv
  simpa only [w, CSP.PPGadget.atom, CSP.relabel, Constraint.relabel, List.map_cons, List.map_nil,
    hports] using hv

private theorem initialize_append (F : CSP Rel ℕ) (c : Constraint Rel ℕ) :
    initializeOccurrences (F ++ [c]) =
      let I := initializeOccurrences F
      let m := I.ports.length
      let n := c.scope.length
      ⟨I.body ++ [⟨c.rel, List.range' m n⟩], I.ports ++ List.range' m n,
        appendRawCertificate I.body.occurrences.length I.ports.length n n I.rotation
          (atomBoundaryCertificate n)⟩ := by
  simp only [initializeOccurrences, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem init_fields (F : CSP Rel ℕ) :
    let I := initializeOccurrences F
    I.body = rowsFrom 0 F ∧ I.ports = List.range F.vars.length ∧ I.Accepted ∧
      I.rotation.successor.length = 4 * F.vars.length ∧
      ∀ v ∈ I.rotation.successor, v < 4 * F.vars.length := by
  induction F using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, rfl, ?_, rfl, by simp [initializeOccurrences]⟩
    exact ⟨List.nodup_nil, rfl⟩
  | append_singleton F c ih =>
    let I := initializeOccurrences F
    let n := c.scope.length
    let m := (CSP.vars F).length
    obtain ⟨hrows, hprefix, haccepted, _, hentries⟩ := ih
    have hv : I.body.vars = List.range m := by
      rw [hrows, rowsFrom_vars]
      exact List.range_eq_range'.symm
    have hm : I.body.occurrences.length = m := by
      rw [← CSP.vars_length_eq_occurrences, hv, List.length_range]
    have hp : I.ports.length = m := by rw [hprefix, List.length_range]
    let J : State Rel :=
      ⟨[⟨c.rel, List.range' m n⟩], List.range' m n, atomBoundaryCertificate n⟩
    have hj := row_accepted c.rel m n
    have hJM : J.body.occurrences.length = n := by simp [J, CSP.length_occurrences]
    have hJP : J.ports.length = n := by simp only [J, List.length_range']
    have hd : List.Disjoint (I.body.vars ++ I.ports) (J.body.vars ++ J.ports) := by
      rw [hv, hprefix]
      apply List.disjoint_left.mpr
      intro z hz hzz
      have h1 : z < m := by simpa only [List.mem_append, List.mem_range, m, or_self] using hz
      have h2 : m ≤ z := by
        have h : z ∈ List.range' m n := by simpa [J, CSP.vars] using hzz
        exact (List.mem_range'_1.mp h).1
      omega
    have hports : I.ports ++ J.ports = List.range (m + n) := by
      rw [hprefix, List.range_add, ← List.range'_eq_map_range]
    have hnodup : (I.ports ++ J.ports).Nodup := by rw [hports]; exact List.nodup_range
    let wi : Witness I.body I.ports := ⟨I.rotation, haccepted.2⟩
    let wj : Witness J.body J.ports := ⟨J.rotation, hj.2⟩
    let table := appendRawCertificate m m n n I.rotation J.rotation
    have hcheck : verify (I.body ++ J.body) (I.ports ++ J.ports) table = true := by
      simpa only [Witness.appendComputed, Witness.ofProbe, wi, wj, hm, hp, hJM, hJP, table]
        using (wi.appendComputed wj hd hnodup).accepted
    have hstate : initializeOccurrences (F ++ [c]) =
        ⟨I.body ++ J.body, I.ports ++ J.ports, table⟩ := by
      rw [initialize_append]
      change (⟨I.body ++ [⟨c.rel, List.range' I.ports.length n⟩],
        I.ports ++ List.range' I.ports.length n,
        appendRawCertificate I.body.occurrences.length I.ports.length n n I.rotation J.rotation⟩ :
        State Rel) = _
      rw [hm, hp]
    have hsize : (CSP.vars (F ++ [c])).length = m + n := by
      simp only [CSP.vars, List.flatMap_append, List.flatMap_singleton, List.length_append, m, n]
    have hlen : table.successor.length = 4 * (m + n) := by
      change (appendRawCertificate m m n n I.rotation J.rotation).successor.length = _
      rw [length_appendRawCertificate]
      omega
    have hleft (a : ℕ) (ha : a ∈ I.rotation.successor) : a < 2 * (m + m) := by
      have h : a < 4 * m := hentries a ha
      omega
    have hright (a : ℕ) (ha : a ∈ J.rotation.successor) : a < 2 * (n + n) := by
      have h := entries_atomBoundaryCertificate_lt n a ha
      omega
    rw [hstate]
    change I.body ++ J.body = rowsFrom 0 (F ++ [c]) ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ⟨hnodup, hcheck⟩, ?_, ?_⟩
    · rw [hrows, rowsFrom_append]
      simp only [J, m, n, rowsFrom, Nat.zero_add]
    · rw [hsize]
      exact hports
    · rw [hsize]
      exact hlen
    · intro v hv'
      rw [hsize]
      have h := entries_appendRawCertificate_lt m m n n I.rotation J.rotation hleft hright v hv'
      omega

private theorem rowsFrom_length (m : ℕ) (F : CSP Rel ℕ) : (rowsFrom m F).length = F.length := by
  induction F generalizing m with
  | nil => rfl
  | cons c F ih => simp only [rowsFrom, List.length_cons, ih]

private theorem rowsFrom_get (m : ℕ) (F : CSP Rel ℕ) (i : ℕ) (hi : i < F.length) :
    (rowsFrom m F)[i]'(by rw [rowsFrom_length]; exact hi) =
      ⟨F[i].rel, List.range' (m + (CSP.vars (F.take i)).length) F[i].scope.length⟩ := by
  induction F generalizing m i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons c F ih =>
    cases i with
    | zero => simp [rowsFrom, CSP.vars]
    | succ i =>
      simpa only [rowsFrom, List.getElem_cons_succ, List.take_succ_cons, CSP.vars,
        List.flatMap_cons, List.length_append, Nat.add_assoc]
        using ih (m + c.scope.length) i (by simpa using hi)

/-- The executed fold retains indexed rows/scope lengths, emits the full occurrence range,
and supplies the complete checker and all table bounds internally, including zero scopes. -/
theorem fields_initializeOccurrences (F : CSP Rel ℕ) :
    let I := initializeOccurrences F
    I.body.length = F.length ∧ I.ports = List.range F.vars.length ∧ I.body.vars = I.ports ∧
      I.body.occurrences.length = F.occurrences.length ∧ I.Accepted ∧
      I.rotation.successor.length = 4 * F.vars.length ∧
      (∀ v ∈ I.rotation.successor, v < 4 * F.vars.length) ∧
      ∀ i : Fin F.length, I.body[i.val]'(by rw [(init_fields F).1, rowsFrom_length]; exact i.isLt) =
        ⟨F[i.val].rel, List.range' (CSP.vars (F.take i.val)).length F[i.val].scope.length⟩ := by
  obtain ⟨hrows, hports, haccepted, hlength, hentries⟩ := init_fields F
  have hv : (initializeOccurrences F).body.vars = List.range F.vars.length := by
    rw [hrows, rowsFrom_vars, ← List.range_eq_range']
  refine ⟨by rw [hrows, rowsFrom_length], hports, hv.trans hports.symm, ?_,
    haccepted, hlength, hentries, ?_⟩
  · rw [← CSP.vars_length_eq_occurrences, hv, List.length_range, CSP.vars_length_eq_occurrences]
  · intro i
    rw [List.getElem_of_eq hrows]
    simpa only [Nat.zero_add] using rowsFrom_get 0 F i.val i.isLt

/-- Initialization preserves well-formedness for any relation arity function. -/
theorem wellFormed_initializeOccurrences_iff (ar : Rel → ℕ) (F : CSP Rel ℕ) :
    (initializeOccurrences F).body.WellFormed ar ↔ F.WellFormed ar := by
  obtain ⟨hlength, _, _, _, _, _, _, hrow⟩ := fields_initializeOccurrences F
  simp only [CSP.WellFormed]
  constructor <;> intro hw c hc
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hm := hw _ (List.getElem_mem (l := (initializeOccurrences F).body) (n := i)
      (by rw [hlength]; exact hi))
    rw [hrow ⟨i, hi⟩] at hm
    simpa only [List.length_range'] using hm
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < F.length := by rwa [hlength] at hi
    rw [hrow ⟨i, hi'⟩]
    simpa only [List.length_range'] using hw F[i] (List.getElem_mem _)

/-- Each initialized row evaluates with the values at its original argument positions. -/
theorem eval_initializeOccurrences_of_projection (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) (η σ : ℕ → Bool)
    (he : ∀ k < F.vars.length, η k = σ (F.vars.getD k 0)) :
    (initializeOccurrences F).body.eval sem η = F.eval sem σ := by
  obtain ⟨hlength, _, _, _, _, _, _, hindexed⟩ := fields_initializeOccurrences F
  have hrow (i : ℕ) (hi : i < F.length) :
      ((initializeOccurrences F).body[i]'(by rw [hlength]; exact hi)).eval sem η =
        F[i].eval sem σ := by
    rw [hindexed ⟨i, hi⟩]
    unfold Constraint.eval
    apply congrArg (sem F[i].rel)
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hj0 : j < F[i].scope.length := by simpa using hj'
    have hp := List.flatMap_prefix_add_lt F Constraint.scope hi hj0
    have hv := List.getElem_flatMap_prefix_add F Constraint.scope hi hj0
    change (CSP.vars (F.take i)).length + j < F.vars.length at hp
    change F.vars[(CSP.vars (F.take i)).length + j] = _ at hv
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [he _ hp, List.getD_eq_getElem _ _ hp]
    exact congrArg σ hv
  apply Bool.eq_iff_iff.mpr
  simp only [CSP.eval, List.all_eq_true]
  constructor <;> intro hall c hc
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hb := hall _ (List.getElem_mem (l := (initializeOccurrences F).body) (n := i)
      (by rw [hlength]; exact hi))
    rw [hrow i hi] at hb
    exact hb
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < F.length := by rwa [hlength] at hi
    rw [hrow i hi']
    exact hall F[i] (List.getElem_mem _)

/-- A satisfying source assignment transfers to the occurrence indices, with false outside
the fresh range. -/
theorem forward_initializeOccurrences (sem : Rel → List Bool → Bool) (F : CSP Rel ℕ)
    (σ : ℕ → Bool) (hs : F.eval sem σ = true) :
    (initializeOccurrences F).body.eval sem
      (fun k => if k < F.vars.length then σ (F.vars.getD k 0) else false) = true := by
  rw [eval_initializeOccurrences_of_projection sem F _ σ (fun k hk => ite_eq_left hk)]
  exact hs

/-- A satisfying occurrence assignment that agrees on repeated source variables induces a
satisfying source assignment. Each source variable takes the value of its first occurrence,
with false for unused variables. -/
theorem recover_initializeOccurrences (sem : Rel → List Bool → Bool) (F : CSP Rel ℕ)
    (η : ℕ → Bool) (ht : (initializeOccurrences F).body.eval sem η = true)
    (he : ∀ i j, i < F.vars.length → j < F.vars.length →
      F.vars.getD i 0 = F.vars.getD j 0 → η i = η j) :
    F.eval sem (fun v => if v ∈ F.vars then η (F.vars.idxOf v) else false) = true := by
  let σ := fun v => if v ∈ F.vars then η (F.vars.idxOf v) else false
  have hp : ∀ k < F.vars.length, η k = σ (F.vars.getD k 0) := by
    intro k hk
    let v := F.vars.getD k 0
    have hv : v ∈ F.vars := by
      dsimp only [v]
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem _
    have hi := List.idxOf_lt_length_of_mem hv
    have hread : F.vars.getD (F.vars.idxOf v) 0 = v := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]
    dsimp only [σ]
    rw [ite_eq_left hv]
    exact he k (F.vars.idxOf v) hk hi hread.symm
  rw [eval_initializeOccurrences_of_projection sem F η σ hp] at ht
  exact ht

end Cslib.Complexity.CSP.CrossInsertion
