/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.EqualityContraction
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.Gadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Polymorphism
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.OrderOfElement

/-!
# Polymorphism Reductions and Constant Expansion for Finite-Domain CSPs

This module establishes two foundational polynomial-time many-one reductions for finite-domain
exact-arity CSPs (`Cslib.Complexity.ExactCSPSAT`) in native `Cslib.Complexity.PolyTimeReducible`,
combining `FiniteDomain.InvPol`, `FiniteDomain.EqualityContraction`, and shared gadget replacement
(`CSP.replaceGadgets`):

## Source mapping

1. **Primitive-positive gadget and polymorphism inclusion reductions
   (`polyTimeReducible_of_ppDefEq`, `polyTimeReducible_of_polymorphisms`,
   `polyTimeReducible_of_polymorphisms_all_arities`):**
   Formalize [Chen2006CSP], Proposition 3.9 and Theorem 3.15 (arXiv v1, pp. 8 and 11), and
   [Bodirsky2026], Lemma 17.2 (Section 15.3) and Corollary 22.6 (Section 21.2), arXiv v3 HTML:
   * **Domain and alphabets:** `[Finite Src]` and `[Nonempty Rel]` (plus `[Finite D]` for the
     polymorphism reductions). When `D` is empty both decision problems are `∅` and the constant
     map `fun _ ↦ []` reduces them directly. `[Nonempty Rel]` supplies a fixed malformed target
     instance `CSP.malformedReject` for the exact-arity guard
     `ExactCSPSAT.polyTimeReducible_of_guard` (when `Rel` is empty and `D` is nonempty,
     `CSP Rel ℕ` contains only the satisfiable empty conjunction `[]`, so no reject target exists).
   * **Empty source relations:** `polyTimeReducible_of_polymorphisms` assumes positive-arity
     polymorphism inclusion (`0 < k`) and `hne : ∀ r : Src, (CSP.relation ... r).Nonempty`,
     matching `PPDefEq` without `⊥`. `polyTimeReducible_of_polymorphisms_all_arities` drops `hne`
     by also assuming inclusion of nullary (`k = 0`) polymorphisms, which forces the target
     language to lack any constant tuple satisfying all relations and yields a fixed well-formed
     unsatisfiable target instance.
   * **Resource model:** proves native multi-tape Turing machine `PolyTimeReducible` under
     `encCSP encSrc encNat` → `encCSP encRel encNat` (framed lists/pairs, binary variable names),
     rather than the linear-time bound of [Bodirsky2026], Corollary 22.6 and Lemma 17.2 or
     logspace remark of [Chen2006CSP], p. 8.

2. **Constant expansion of finite cores (`exists_ppDefEq_automorphismOrbit`,
   `polyTimeReducible_core_with_constants`):**
   Formalizes [Bodirsky2026], Section 17.1, Proposition 17.4 and the non-trivial reduction
   direction `CSP(Γ, ({d})_{d ∈ D}) ≤_p CSP(Γ)` of Corollary 17.5 (via the constant-expansion
   case of Lemma 17.3, arXiv v3 HTML):
   * **Hypotheses:** `[Finite D]`, `[DecidableEq D]`, `[Finite Rel]`, `[Nonempty Rel]` (for the
     exact-arity reject target), and `IsCore arity sem`.
   * **Construction:** defines the automorphism orbit of a fixed enumeration `Fin |D| ≃ D` by a
     `PPDefEq` gadget (`exists_ppDefEq_automorphismOrbit`, Proposition 17.4), identifies every
     constant-constrained variable with the corresponding anchor port via `eqRepTable` (Lemma 17.3),
     and recovers a satisfying assignment using the inverse automorphism (a positive iterate of
     the bijective endomorphism on finite `D`).

## Main definitions

* `Cslib.Complexity.FinCSP.arityWithConsts`, `Cslib.Complexity.FinCSP.semWithConsts`: constant
  expansion of a finite-domain constraint language by all unary singletons `{(d)}`.

## Main results

* `Cslib.Complexity.FinCSP.polyTimeReducible_of_ppDefEq`: fixed equality-allowing
  primitive-positive gadgets imply native polynomial-time reduction.
* `Cslib.Complexity.FinCSP.polyTimeReducible_of_polymorphisms`: positive-arity polymorphism
  inclusion implies native polynomial-time reduction for nonempty source relations.
* `Cslib.Complexity.FinCSP.polyTimeReducible_of_polymorphisms_all_arities`: all-arities
  polymorphism reduction allowing empty source relations.
* `Cslib.Complexity.FinCSP.exists_ppDefEq_automorphismOrbit`: automorphism orbits of tuples of a
  finite core are primitive-positive definable with equality.
* `Cslib.Complexity.FinCSP.polyTimeReducible_core_with_constants`: native polynomial-time reduction
  from the constant expansion of a finite core to the core itself.
-/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private theorem getD_idxOf_of_mem {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    l.getD (l.idxOf v) 0 = v := by
  have hlt := List.idxOf_lt_length_iff.mpr hv
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

private theorem mem_distinctVars_of_mem {Rel : Type} {F : CSP Rel ℕ} {c : Constraint Rel ℕ}
    (hcF : c ∈ F) {v : ℕ} (hv : v ∈ c.scope) : v ∈ F.distinctVars :=
  CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c, hcF, hv⟩)

private theorem eqRepTable_getD_eq_of_mem {m : ℕ} {edges : List (ℕ × ℕ)} {u w : ℕ}
    (hu : u < m) (hw : w < m) (hmem : (u, w) ∈ edges) :
    (eqRepTable m edges).getD u 0 = (eqRepTable m edges).getD w 0 :=
  (eqRepTable_getD_eq_iff m edges hu hw).mpr (Relation.EqvGen.rel _ _ ⟨hu, hw, Or.inl hmem⟩)

private theorem polyTimeReducible_of_not_nonempty {D : Type*} (hD : ¬ Nonempty D)
    {Src Rel : Type} (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List D → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT D srcArity srcSem) (ExactCSPSAT D arity sem) := by
  refine ⟨fun _ ↦ [], .const [], fun F ↦ ?_⟩
  simp only [ExactCSPSAT.mem_iff]
  exact ⟨fun ⟨_, σ, _⟩ ↦ (hD ⟨σ 0⟩).elim, fun ⟨_, σ, _⟩ ↦ (hD ⟨σ 0⟩).elim⟩

/-- Any well-formed instance containing a constraint whose relation is empty is unsatisfiable. -/
private theorem not_satisfiable_of_empty_rel {D Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List D → Bool} {F : CSP Rel ℕ} (hwf : F.WellFormed arity)
    {c : Constraint Rel ℕ} (hc : c ∈ F) (hemp : ¬ (CSP.relation arity sem c.rel).Nonempty) :
    ¬ F.Satisfiable sem := by
  rintro ⟨σ, hσ⟩
  have hlen := hwf c hc
  have hev := (List.all_eq_true.mp hσ) c hc
  refine hemp ⟨fun i : Fin (arity c.rel) ↦ σ (c.scope.getD i.val 0), ?_⟩
  rw [CSP.mem_relation_iff, List.ofFn_getD_eq_map_of_length σ 0 hlen]
  exact hev

/-- On a finite domain `D`, the inverse of a bijective unary polymorphism is a positive iterate of
it, hence also a unary polymorphism of the same constraint language. -/
private theorem hasPolymorphism_symm_of_bijective {D Rel : Type*} [Finite D]
    {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {π : D → D} (hπPol : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ π (x 0)))
    (hπBij : Function.Bijective π) :
    CSP.HasPolymorphism arity sem
      (fun x : Fin 1 → D ↦ (Equiv.ofBijective π hπBij).symm (x 0)) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let eπ : Equiv.Perm D := Equiv.ofBijective π hπBij
  have hsymmEq : ∀ d : D, eπ.symm d = π^[orderOf eπ - 1] d := by
    have hinv : eπ.symm = eπ ^ (orderOf eπ - 1) :=
      (eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos eπ), pow_orderOf_eq_one])).symm
    intro d
    simpa [hinv, eπ] using congrFun (Equiv.Perm.iterate_eq_pow eπ (orderOf eπ - 1)).symm d
  have hiterPol : ∀ t : ℕ, CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ π^[t] (x 0)) := by
    intro t
    induction t with
    | zero => exact fun _ ↦ isPolymorphism_projection (0 : Fin 1) _
    | succ t iht =>
      exact fun r ↦ by simpa [Function.iterate_succ_apply'] using (hπPol r).comp (fun _ ↦ iht r)
  intro r a ha
  simpa [eπ, hsymmEq] using hiterPol (orderOf eπ - 1) r a ha

/-! ### Primitive-positive gadget and polymorphism reductions -/

private def ppTemplate {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {n : ℕ} {R : Set (Fin n → D)} (g : PPDefEq arity sem R) : CSP Rel (Bool × ℕ) :=
  g.body.relabel (Sum.elim (fun i ↦ (false, i.val)) (fun j ↦ (true, j.val)))

private theorem wellFormed_ppTemplate {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {n : ℕ} {R : Set (Fin n → D)} (g : PPDefEq arity sem R) :
    (ppTemplate g).WellFormed arity := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using g.wellFormed d hd

private def optNumAux {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {n : ℕ} {R : Set (Fin n → D)} : Option (PPDefEq arity sem R) → ℕ
  | some g => g.numAux
  | none => 0

private def optBody {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {n : ℕ} {R : Set (Fin n → D)} :
    (g : Option (PPDefEq arity sem R)) → CSP Rel (Fin n ⊕ Fin (optNumAux g))
  | some g => g.body
  | none => []

private def optEqPairNats {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {n : ℕ} {R : Set (Fin n → D)} : Option (PPDefEq arity sem R) → List (ℕ × ℕ)
  | some g => g.eqPairs.map fun p ↦ (p.1.val, p.2.val)
  | none => []

private def optTemplate {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {n : ℕ} {R : Set (Fin n → D)} (g : Option (PPDefEq arity sem R)) : CSP Rel (Bool × ℕ) :=
  (optBody g).relabel (Sum.elim (fun i ↦ (false, i.val)) (fun j ↦ (true, j.val)))

private theorem wellFormed_optTemplate {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {n : ℕ} {R : Set (Fin n → D)} :
    ∀ g : Option (PPDefEq arity sem R), (optTemplate g).WellFormed arity
  | none => fun _ hc ↦ by simp [optTemplate, optBody, CSP.relabel] at hc
  | some g => wellFormed_ppTemplate g

private theorem exists_optBody_eval_iff {D Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List D → Bool} {n : ℕ} {R : Set (Fin n → D)}
    {o : Option (PPDefEq arity sem R)} {g : PPDefEq arity sem R} (ho : o = some g)
    (a : Fin n → D) :
    (∃ b : Fin (optNumAux o) → D, (optBody o).eval sem (Sum.elim a b) = true) ↔
      ∃ b : Fin g.numAux → D, g.body.eval sem (Sum.elim a b) = true := by
  subst ho; rfl

private def ppExtractEdges {Src : Type} (eqPairNats : Src → List (ℕ × ℕ))
    (F : CSP Src ℕ) : List (ℕ × ℕ) :=
  let vs := F.distinctVars
  F.flatMap fun c ↦
    (eqPairNats c.rel).map fun p ↦
      (vs.idxOf (c.scope.getD p.1 0), vs.idxOf (c.scope.getD p.2 0))

private def ppCompile {Src Rel : Type} (B : ℕ) (eqPairNats : Src → List (ℕ × ℕ))
    (templates : Src → CSP Rel (Bool × ℕ)) (F : CSP Src ℕ) : CSP Rel ℕ :=
  let vs := F.distinctVars
  let rep := eqRepTable vs.length (ppExtractEdges eqPairNats F)
  CSP.replaceGadgets B templates (F.relabel fun v ↦ rep.getD (vs.idxOf v) 0)

private theorem computableInPolyTime_ppCompile {Src Rel : Type} [Finite Src]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (B : ℕ) (eqPairNats : Src → List (ℕ × ℕ)) (templates : Src → CSP Rel (Bool × ℕ)) :
    ComputableInPolyTime (ppCompile B eqPairNats templates)
      (encCSP encSrc encNat) (encCSP encRel encNat) := by
  have heqF : ComputableInPolyTime eqPairNats encSrc (encList (encProd encUnary encUnary)) :=
    .of_finite _
  have hedges : ComputableInPolyTime (ppExtractEdges eqPairNats)
      (encCSP encSrc encNat) (encList (encProd encUnary encUnary)) := by
    unfold ppExtractEdges
    fun_prop
  have hcontract : ComputableInPolyTime
      (fun F : CSP Src ℕ ↦
        let vs := F.distinctVars
        let rep := eqRepTable vs.length (ppExtractEdges eqPairNats F)
        F.relabel fun v ↦ rep.getD (vs.idxOf v) 0)
      (encCSP encSrc encNat) (encCSP encSrc encUnary) := by
    unfold CSP.relabel Constraint.relabel
    fun_prop
  exact (CSP.computableInPolyTime_replaceGadgets encSrc encRel B templates).comp
    ((CSP.computableInPolyTime_unary_to_binary encSrc).comp hcontract)

private theorem ppCompile_mem_exactCSPSAT_iff {D : Type*} [Nonempty D] {Src Rel : Type}
    {srcArity : Src → ℕ} {srcSem : Src → List D → Bool}
    {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    (gadgets : ∀ r : Src, Option (PPDefEq arity sem (CSP.relation srcArity srcSem r)))
    (B : ℕ) (hB : ∀ r, optNumAux (gadgets r) ≤ B)
    {F : CSP Src ℕ} (hwf : F.WellFormed srcArity)
    (hdef : ∀ c ∈ F, (gadgets c.rel).isSome) :
    F.Satisfiable srcSem ↔
      ppCompile B (fun r ↦ optEqPairNats (gadgets r)) (fun r ↦ optTemplate (gadgets r)) F ∈
        ExactCSPSAT D arity sem := by
  let vs := F.distinctVars
  let m := vs.length
  let edges := ppExtractEdges (fun r ↦ optEqPairNats (gadgets r)) F
  let rep := eqRepTable m edges
  rw [ExactCSPSAT.mem_iff, ppCompile,
    and_iff_right (CSP.wellFormed_replaceGadgets B _ (fun r ↦ wellFormed_optTemplate _) _)]
  simp only [optTemplate]
  rw [CSP.satisfiable_replaceGadgets_exists_iff (fun r ↦ optNumAux (gadgets r))
    (fun r ↦ optBody (gadgets r)) B hB _]
  have hscopeMem {c : Constraint Src ℕ} (hcF : c ∈ F) (j : Fin (srcArity c.rel)) :
      c.scope.getD j.val 0 ∈ vs := by
    rw [List.getD_eq_getElem _ _ ((hwf c hcF).symm ▸ j.isLt)]
    exact mem_distinctVars_of_mem hcF (List.getElem_mem _)
  have hrelScope {c : Constraint Src ℕ} (hcF : c ∈ F) (j : Fin (srcArity c.rel)) :
      (c.scope.map fun v ↦ rep.getD (vs.idxOf v) 0).getD j.val 0 =
        rep.getD (vs.idxOf (c.scope.getD j.val 0)) 0 := by
    have hj : j.val < c.scope.length := (hwf c hcF).symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getD_eq_getElem _ _ hj]
  have hsatRel {σ : ℕ → D} (hσ : F.eval srcSem σ = true) {c : Constraint Src ℕ} (hcF : c ∈ F) :
      (fun j : Fin (srcArity c.rel) ↦ σ (c.scope.getD j.val 0)) ∈
        CSP.relation srcArity srcSem c.rel := by
    rw [CSP.mem_relation_iff, List.ofFn_getD_eq_map_of_length σ 0 (hwf c hcF)]
    exact (List.all_eq_true.mp hσ) c hcF
  constructor
  · rintro ⟨σ, hσ⟩
    have hσEdge : ∀ u w : ℕ, EdgeAdj m edges u w → σ (vs.getD u 0) = σ (vs.getD w 0) := by
      have hpair : ∀ a b : ℕ, (a, b) ∈ edges → σ (vs.getD a 0) = σ (vs.getD b 0) := by
        intro a b hmem
        obtain ⟨c, hcF, hp⟩ := List.mem_flatMap.mp hmem
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (hdef c hcF)
        simp only [hg, optEqPairNats, List.mem_map] at hp
        obtain ⟨_, ⟨q, hqMem, rfl⟩, hpeq⟩ := hp
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpeq
        rw [getD_idxOf_of_mem (hscopeMem hcF q.1), getD_idxOf_of_mem (hscopeMem hcF q.2)]
        exact ((g.correct _).mp (hsatRel hσ hcF)).1 q hqMem
      intro u w ⟨_, _, hadj⟩
      exact hadj.elim (hpair u w) fun h ↦ (hpair w u h).symm
    refine ⟨fun u ↦ σ (vs.getD u 0), fun c' hc' ↦ ?_⟩
    obtain ⟨c, hcF, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (hdef c hcF)
    dsimp only [Constraint.relabel]
    rw [exists_optBody_eval_iff hg]
    have hfree (j : Fin (srcArity c.rel)) :
        σ (vs.getD ((c.scope.map fun v ↦ rep.getD (vs.idxOf v) 0).getD j.val 0) 0) =
          σ (c.scope.getD j.val 0) := by
      rw [hrelScope hcF j]
      have hvMem := hscopeMem hcF j
      have hsame := edgeAdj_eqvGen_congr (fun k ↦ σ (vs.getD k 0)) hσEdge
        (eqRepTable_getD_eqvGen m edges (List.idxOf_lt_length_iff.mpr hvMem))
      rw [← hsame, getD_idxOf_of_mem hvMem]
    simpa only [vs, m, edges, rep, hfree] using ((g.correct _).mp (hsatRel hσ hcF)).2
  · rintro ⟨σ', hσ'⟩
    let σ : ℕ → D := fun v ↦ σ' (rep.getD (vs.idxOf v) 0)
    refine ⟨σ, List.all_eq_true.mpr fun c hcF ↦ ?_⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (hdef c hcF)
    have hsat : (fun j : Fin (srcArity c.rel) ↦ σ (c.scope.getD j.val 0)) ∈
        CSP.relation srcArity srcSem c.rel := by
      rw [g.correct]
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · have heMem : (vs.idxOf (c.scope.getD p.1.val 0),
            vs.idxOf (c.scope.getD p.2.val 0)) ∈ edges :=
          List.mem_flatMap.mpr ⟨c, hcF, List.mem_map.mpr
            ⟨(p.1.val, p.2.val), by dsimp only; rw [hg]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩⟩
        dsimp only [σ]
        rw [eqRepTable_getD_eq_of_mem (List.idxOf_lt_length_iff.mpr (hscopeMem hcF p.1))
          (List.idxOf_lt_length_iff.mpr (hscopeMem hcF p.2)) heMem]
      · have hex := (exists_optBody_eval_iff hg _).mp
          (hσ' (c.relabel fun v ↦ rep.getD (vs.idxOf v) 0) (List.mem_map.mpr ⟨c, hcF, rfl⟩))
        simpa only [Constraint.relabel, hrelScope hcF, σ] using hex
    have hsat' := CSP.mem_relation_iff.mp hsat
    rwa [List.ofFn_getD_eq_map_of_length σ 0 (hwf c hcF)] at hsat'

/-- **Primitive-positive gadget reduction** ([Chen2006CSP], Proposition 3.9, arXiv v1, p. 8;
[Bodirsky2026], Lemma 17.2, arXiv v3 HTML, Section 15.3): if every relation of a finite source
language `(srcArity, srcSem)` admits an equality-allowing primitive-positive definition `PPDefEq`
over a target language `(arity, sem)` with nonempty alphabet `[Nonempty Rel]`, then
`ExactCSPSAT D srcArity srcSem` is native polynomial-time many-one reducible to
`ExactCSPSAT D arity sem`. -/
theorem polyTimeReducible_of_ppDefEq {D : Type*}
    {Src Rel : Type} [Finite Src] [Nonempty Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List D → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (gadgets : ∀ r : Src, PPDefEq arity sem (CSP.relation srcArity srcSem r)) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT D srcArity srcSem) (ExactCSPSAT D arity sem) := by
  classical
  by_cases hD : Nonempty D
  · let _ : Fintype Src := Fintype.ofFinite Src
    let optG := fun r : Src ↦ some (gadgets r)
    let B : ℕ := Finset.univ.sup fun r : Src ↦ optNumAux (optG r)
    let r₀ : Rel := Classical.arbitrary Rel
    exact ExactCSPSAT.polyTimeReducible_of_guard encSrc srcArity srcSem
      (CSP.malformedReject arity r₀)
      (computableInPolyTime_ppCompile encSrc encRel B _ _)
      (fun F hwf ↦ ppCompile_mem_exactCSPSAT_iff optG B
        (fun r ↦ Finset.le_sup (f := fun r ↦ optNumAux (optG r)) (Finset.mem_univ r))
        hwf (fun _ _ ↦ rfl))
      (fun h ↦ CSP.not_wellFormed_malformedReject arity r₀ h.1)
  · exact polyTimeReducible_of_not_nonempty hD encSrc encRel srcArity srcSem arity sem

/-- **Polymorphism reduction (positive arities, nonempty source relations):**
For constraint languages `Γ` (finite, nonempty relations) and `Δ` (nonempty alphabet) over a
finite domain `D`, if every positive-arity (`0 < k`) polymorphism of `Δ` preserves `Γ`, then
`ExactCSPSAT D srcArity srcSem` is native polynomial-time many-one reducible to
`ExactCSPSAT D arity sem`.

Formalizes [Chen2006CSP], Theorem 3.15 and Proposition 3.9 (arXiv v1, pp. 8 and 11), and
[Bodirsky2026], Corollary 22.6 (Section 21.2) and Lemma 17.2 (Section 15.3), arXiv v3 HTML, in
native `PolyTimeReducible` with explicit exact-arity rejection (`[Nonempty Rel]`). -/
theorem polyTimeReducible_of_polymorphisms {D : Type*} [Finite D]
    {Src Rel : Type} [Finite Src] [Nonempty Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List D → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hne : ∀ r : Src, (CSP.relation srcArity srcSem r).Nonempty)
    (hpol : ∀ (k : ℕ), 0 < k → ∀ f : (Fin k → D) → D,
      CSP.HasPolymorphism arity sem f → CSP.HasPolymorphism srcArity srcSem f) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT D srcArity srcSem) (ExactCSPSAT D arity sem) :=
  polyTimeReducible_of_ppDefEq encSrc encRel srcArity srcSem arity sem fun r ↦
    Classical.choice (exists_ppDefEq_of_polymorphisms arity sem _ (hne r)
      fun k hk f hf ↦ hpol k hk f hf r)

/-- If no nullary constant operation is a polymorphism of `(arity, sem)` over a finite domain `D`,
then `(arity, sem)` admits an unsatisfiable CSP instance (on variable `0`). -/
private theorem exists_unsat_of_no_nullary_polymorphism {D Rel : Type*} [Finite D]
    {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    (hnoNull : ∀ d : D, ¬ CSP.HasPolymorphism arity sem (fun _ : Fin 0 → D ↦ d)) :
    ∃ inst : CSP Rel ℕ, ¬ inst.Satisfiable sem := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  have hnoConst : ∀ d : D, ∃ r : Rel, (fun _ : Fin (arity r) ↦ d) ∉ CSP.relation arity sem r := by
    intro d
    by_contra hAll
    push Not at hAll
    exact hnoNull d fun r _ _ ↦ hAll r
  choose witRel hwitRel using hnoConst
  let inst : CSP Rel ℕ := (Finset.univ : Finset D).toList.map fun d ↦
    ⟨witRel d, List.replicate (arity (witRel d)) 0⟩
  refine ⟨inst, fun ⟨σ, hσ⟩ ↦ ?_⟩
  have hc : (⟨witRel (σ 0), List.replicate (arity (witRel (σ 0))) 0⟩ : Constraint Rel ℕ) ∈ inst :=
    List.mem_map.mpr ⟨σ 0, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have hev := (List.all_eq_true.mp hσ) _ hc
  have hlist : (List.replicate (arity (witRel (σ 0))) 0).map σ =
      List.ofFn (fun _ : Fin (arity (witRel (σ 0))) ↦ σ 0) := by
    simp [List.map_replicate, List.ofFn_const]
  rw [Constraint.eval, hlist] at hev
  exact hwitRel (σ 0) (CSP.mem_relation_iff.mpr hev)

/-- **All-arities polymorphism reduction (allowing empty source relations):**
When polymorphism inclusion `Pol(Δ) ⊆ Pol(Γ)` also includes nullary (`k = 0`) operations, empty
relations in `Γ` are permitted without extra nonemptiness assumptions: if `Γ` contains an empty
relation, nullary inclusion implies no constant tuple satisfies every relation of `Δ`, yielding a
fixed well-formed unsatisfiable target instance.

Extends `polyTimeReducible_of_polymorphisms` ([Chen2006CSP], Theorem 3.15, arXiv v1, p. 11;
[Bodirsky2026], Corollary 22.6, arXiv v3 HTML, Section 21.2) to handle empty source relations
without introducing a falsity constant `⊥`. -/
theorem polyTimeReducible_of_polymorphisms_all_arities {D : Type*} [Finite D]
    {Src Rel : Type} [Finite Src] [Nonempty Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List D → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hpol : ∀ (k : ℕ) (f : (Fin k → D) → D),
      CSP.HasPolymorphism arity sem f → CSP.HasPolymorphism srcArity srcSem f) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT D srcArity srcSem) (ExactCSPSAT D arity sem) := by
  classical
  by_cases hD : Nonempty D
  · by_cases hne : ∀ r : Src, (CSP.relation srcArity srcSem r).Nonempty
    · exact polyTimeReducible_of_polymorphisms encSrc encRel srcArity srcSem arity sem hne
        fun k _ f hf ↦ hpol k f hf
    · let _ : Fintype Src := Fintype.ofFinite Src
      push Not at hne
      obtain ⟨rEmpty, hrEmpty⟩ := hne
      obtain ⟨unsatInst, hunsat⟩ := exists_unsat_of_no_nullary_polymorphism (arity := arity)
        (sem := sem) fun d hd ↦
          Set.notMem_empty _ (hrEmpty ▸ hpol 0 _ hd rEmpty (fun j ↦ j.elim0) (fun j ↦ j.elim0))
      let gadgets : ∀ r : Src, Option (PPDefEq arity sem (CSP.relation srcArity srcSem r)) :=
        fun r ↦ if h : (CSP.relation srcArity srcSem r).Nonempty then
          some (Classical.choice (exists_ppDefEq_of_polymorphisms arity sem _ h
            fun k _ f hf ↦ hpol k f hf r))
        else none
      let B : ℕ := Finset.univ.sup fun r : Src ↦ optNumAux (gadgets r)
      let hasEmpty : CSP Src ℕ → Bool :=
        fun F ↦ F.any fun c ↦ decide (¬ (CSP.relation srcArity srcSem c.rel).Nonempty)
      have hhasEmpty : ComputableInPolyTime hasEmpty (encCSP encSrc encNat) encBool := by
        have hrel : ComputableInPolyTime
            (fun r : Src ↦ decide (¬ (CSP.relation srcArity srcSem r).Nonempty)) encSrc encBool :=
          .of_finite _
        exact ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
          (hrel.comp (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _)))
      let r₀ : Rel := Classical.arbitrary Rel
      refine ExactCSPSAT.polyTimeReducible_of_guard encSrc srcArity srcSem
        (CSP.malformedReject arity r₀)
        (hhasEmpty.ite' (.const unsatInst) (computableInPolyTime_ppCompile encSrc encRel B
          (fun r ↦ optEqPairNats (gadgets r)) (fun r ↦ optTemplate (gadgets r))))
        (fun F hwf ↦ ?_) (fun h ↦ CSP.not_wellFormed_malformedReject arity r₀ h.1)
      split_ifs with hemp
      · obtain ⟨c, hcF, hcEmpty⟩ := by simpa [hasEmpty] using hemp
        exact ⟨fun h ↦ absurd h (not_satisfiable_of_empty_rel hwf hcF hcEmpty),
          fun h ↦ absurd h.2 hunsat⟩
      · refine ppCompile_mem_exactCSPSAT_iff gadgets B
          (fun r ↦ Finset.le_sup (f := fun r ↦ optNumAux (gadgets r)) (Finset.mem_univ r))
          hwf fun c hcF ↦ ?_
        have hcNE : (CSP.relation srcArity srcSem c.rel).Nonempty := by
          by_contra hnot
          exact hemp (List.any_eq_true.mpr ⟨c, hcF, decide_eq_true hnot⟩)
        simp [gadgets, hcNE]
  · exact polyTimeReducible_of_not_nonempty hD encSrc encRel srcArity srcSem arity sem

/-! ### Constant expansion of finite cores -/

/-- Arities for the constant-expanded language `Rel ⊕ D` adding all unary singletons `{(d)}`. -/
@[expose] def arityWithConsts {D Rel : Type*} (arity : Rel → ℕ) : Rel ⊕ D → ℕ
  | Sum.inl r => arity r
  | Sum.inr _ => 1

/-- Semantics for the constant-expanded language `Rel ⊕ D` adding all unary singletons `{(d)}`. -/
@[expose] def semWithConsts {D Rel : Type*} [DecidableEq D] (sem : Rel → List D → Bool) :
    Rel ⊕ D → List D → Bool
  | Sum.inl r, l => sem r l
  | Sum.inr d, [x] => decide (x = d)
  | Sum.inr _, _ => false

/-- **Automorphism orbits of a finite core are pp-definable** ([Bodirsky2026], Section 17.1,
Proposition 17.4, arXiv v3 HTML): for any tuple `t : Fin m → D` over a finite core `(arity, sem)`,
its orbit under bijective unary polymorphisms (automorphisms on finite `D`) admits an
equality-allowing primitive-positive definition `PPDefEq`. -/
theorem exists_ppDefEq_automorphismOrbit {D Rel : Type*} [Finite D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hcore : IsCore arity sem) {m : ℕ} (t : Fin m → D) :
    Nonempty (PPDefEq arity sem
      {a : Fin m → D | ∃ π : D → D,
        (CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ π (x 0)) ∧ Function.Bijective π) ∧
        ∀ i : Fin m, a i = π (t i)}) := by
  refine exists_ppDefEq_of_polymorphisms arity sem _
    ⟨t, id, ⟨fun _ ↦ isPolymorphism_projection (0 : Fin 1) _, Function.bijective_id⟩,
      fun _ ↦ rfl⟩ ?_
  intro k _ f hf mat hmat
  choose πs hπAuto hπEq using hmat
  let h : D → D := fun d ↦ f (fun j ↦ πs j d)
  have hhPol : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ h (x 0)) := fun r ↦
    (hf r).comp fun j ↦ (hπAuto j).1 r
  exact ⟨h, ⟨hhPol, hcore h hhPol⟩, fun i ↦ congrArg f (funext fun j ↦ hπEq j i)⟩

private def coreConstEdges {Rel D : Type} (m : ℕ) (gadEqPairs : List (ℕ × ℕ)) (dIdx : D → ℕ)
    (F : CSP (Rel ⊕ D) ℕ) : List (ℕ × ℕ) :=
  let vs := F.distinctVars
  gadEqPairs ++ F.flatMap fun c ↦
    c.rel.elim (fun _ ↦ []) fun d ↦ [(m + vs.idxOf (c.scope.getD 0 0), dIdx d)]

private def coreConstCompile {Rel D : Type} (m : ℕ) (gadEqPairs : List (ℕ × ℕ))
    (gadBody : CSP Rel (Bool × ℕ)) (dIdx : D → ℕ) (F : CSP (Rel ⊕ D) ℕ) : CSP Rel ℕ :=
  let vs := F.distinctVars
  let rep := eqRepTable (m + vs.length) (coreConstEdges m gadEqPairs dIdx F)
  let anchorCSP : CSP Rel ℕ :=
    gadBody.relabel fun p ↦ if p.1 then 2 * p.2 + 1 else 2 * rep.getD p.2 0
  let bodyCSP : CSP Rel ℕ :=
    F.flatMap fun c ↦
      c.rel.elim
        (fun r ↦ [⟨r, c.scope.map fun v ↦ 2 * rep.getD (m + vs.idxOf v) 0⟩])
        (fun _ ↦ [])
  anchorCSP ++ bodyCSP

private theorem coreConstCompile_wellFormed {Rel D : Type} {arity : Rel → ℕ}
    {m : ℕ} {gadEqPairs : List (ℕ × ℕ)} {gadBody : CSP Rel (Bool × ℕ)} {dIdx : D → ℕ}
    (hgad : gadBody.WellFormed arity) {F : CSP (Rel ⊕ D) ℕ}
    (hwf : F.WellFormed (arityWithConsts arity)) :
    (coreConstCompile m gadEqPairs gadBody dIdx F).WellFormed arity := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1
    simpa [Constraint.relabel] using hgad d hd
  · obtain ⟨d, hd, hcMem⟩ := List.mem_flatMap.mp h2
    cases hrel : d.rel with
    | inl r =>
      simp only [hrel, Sum.elim_inl, List.mem_singleton] at hcMem
      subst hcMem; simpa [arityWithConsts, hrel] using hwf d hd
    | inr _ => simp [hrel] at hcMem

private theorem eval_coreConstCompile_iff {D Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List D → Bool} {m : ℕ} {R : Set (Fin m → D)} (gad : PPDefEq arity sem R)
    (dIdx : D → ℕ) (F : CSP (Rel ⊕ D) ℕ) (τ : ℕ → D) :
    let vs := F.distinctVars
    let rep := eqRepTable (m + vs.length)
      (coreConstEdges m (gad.eqPairs.map fun p ↦ (p.1.val, p.2.val)) dIdx F)
    (coreConstCompile m (gad.eqPairs.map fun p ↦ (p.1.val, p.2.val))
      (ppTemplate gad) dIdx F).eval sem τ = true ↔
      gad.body.eval sem
        (Sum.elim (fun i : Fin m ↦ τ (2 * rep.getD i.val 0))
          (fun j : Fin gad.numAux ↦ τ (2 * j.val + 1))) = true ∧
      ∀ c ∈ F, ∀ r : Rel, c.rel = Sum.inl r →
        sem r (c.scope.map fun v ↦ τ (2 * rep.getD (m + vs.idxOf v) 0)) = true := by
  dsimp only [coreConstCompile]
  rw [CSP.eval, List.all_append, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · change ((ppTemplate gad).relabel _).eval sem τ = true ↔ _
    rw [ppTemplate, CSP.eval_relabel, CSP.eval_relabel]
    refine Eq.congr_left (congrArg (gad.body.eval sem) ?_)
    funext x; cases x <;> rfl
  · rw [List.all_flatMap, List.all_eq_true]
    constructor
    · intro h c hc r hrel
      simpa [hrel, Sum.elim_inl, Constraint.eval, List.map_map, Function.comp_def] using h c hc
    · intro h c hc
      cases hrel : c.rel with
      | inr _ => simp
      | inl r => simpa [Constraint.eval, List.map_map, Function.comp_def] using h c hc r hrel

private theorem computableInPolyTime_coreConstEdges {Rel D : Type} [Finite D]
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (m : ℕ) (gadEqPairs : List (ℕ × ℕ)) (dIdx : D → ℕ) :
    ComputableInPolyTime (coreConstEdges (Rel := Rel) m gadEqPairs dIdx)
      (encCSP (encSum encRel encD) encNat) (encList (encProd encUnary encUnary)) := by
  have hdIdx : ComputableInPolyTime dIdx encD encUnary := .of_finite _
  unfold coreConstEdges
  fun_prop

private theorem computableInPolyTime_coreConstCompile {Rel D : Type} [Finite D]
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (m : ℕ) (gadEqPairs : List (ℕ × ℕ)) (gadBody : CSP Rel (Bool × ℕ))
    (dIdx : D → ℕ) :
    ComputableInPolyTime (coreConstCompile m gadEqPairs gadBody dIdx)
      (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat) := by
  have hedges := computableInPolyTime_coreConstEdges encRel encD m gadEqPairs dIdx
  have hanchor : ComputableInPolyTime
      (fun F : CSP (Rel ⊕ D) ℕ ↦
        gadBody.relabel fun p ↦ if p.1 then 2 * p.2 + 1
          else 2 * (eqRepTable (m + F.distinctVars.length)
            (coreConstEdges m gadEqPairs dIdx F)).getD p.2 0)
      (encCSP (encSum encRel encD) encNat) (encCSP encRel encUnary) := by
    refine ComputableInPolyTime.mapConst gadBody fun c _ ↦
      encConstraint_mk_polyTime (.const c.rel) (ComputableInPolyTime.mapConst c.scope fun p _ ↦ ?_)
    by_cases hp : p.1 <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] <;> fun_prop
  have hbody : ComputableInPolyTime
      (fun F : CSP (Rel ⊕ D) ℕ ↦ F.flatMap fun c ↦
        c.rel.elim
          (fun r ↦ [⟨r, c.scope.map fun v ↦
            2 * (eqRepTable (m + F.distinctVars.length)
              (coreConstEdges m gadEqPairs dIdx F)).getD (m + F.distinctVars.idxOf v) 0⟩])
          (fun _ ↦ []))
      (encCSP (encSum encRel encD) encNat) (encCSP encRel encUnary) := by
    fun_prop
  exact (CSP.computableInPolyTime_unary_to_binary encRel).comp
    (ComputableInPolyTime.listAppend' hanchor hbody)

/-- Constant-expansion reduction given a `PPDefEq` gadget for the automorphism orbit of a finite
domain enumeration `eD : Fin m ≃ D` (the constant-expansion specialization of [Bodirsky2026],
Section 17.1, Lemma 17.3, arXiv v3 HTML). -/
private theorem polyTimeReducible_with_constants_of_orbit {D : Type} [Finite D] [Nonempty D]
    [DecidableEq D] {Rel : Type} [Finite Rel] [Nonempty Rel]
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {m : ℕ} (eD : Fin m ≃ D)
    (gad : PPDefEq arity sem
      {a : Fin m → D | ∃ π : D → D,
        (CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ π (x 0)) ∧ Function.Bijective π) ∧
        ∀ i : Fin m, a i = π (eD i)}) :
    PolyTimeReducible (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat)
      (ExactCSPSAT D (arityWithConsts arity) (semWithConsts sem))
      (ExactCSPSAT D arity sem) := by
  classical
  let gadEqPairs : List (ℕ × ℕ) := gad.eqPairs.map fun p ↦ (p.1.val, p.2.val)
  let dIdx : D → ℕ := fun d ↦ (eD.symm d).val
  obtain ⟨r₀⟩ := ‹Nonempty Rel›
  refine ExactCSPSAT.polyTimeReducible_of_guard (encSum encRel encD)
    (arityWithConsts arity) (semWithConsts sem) (CSP.malformedReject arity r₀)
    (computableInPolyTime_coreConstCompile encRel encD m gadEqPairs (ppTemplate gad) dIdx)
    (fun F hwf ↦ ?_) (fun h ↦ CSP.not_wellFormed_malformedReject arity r₀ h.1)
  rw [ExactCSPSAT.mem_iff,
    and_iff_right (coreConstCompile_wellFormed (wellFormed_ppTemplate gad) hwf)]
  let vs := F.distinctVars
  let tot := m + vs.length
  let edges := coreConstEdges m gadEqPairs dIdx F
  let rep := eqRepTable tot edges
  have hconstVar {c : Constraint (Rel ⊕ D) ℕ} (hcF : c ∈ F) {d : D} (hrel : c.rel = Sum.inr d) :
      ∃ v : ℕ, c.scope = [v] ∧ v ∈ vs := by
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp (by simpa [arityWithConsts, hrel] using hwf c hcF)
    exact ⟨v, hv, mem_distinctVars_of_mem hcF (by simp [hv])⟩
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hgadEq, bAux, hbAux⟩ := (gad.correct eD).mp
      ⟨id, ⟨fun _ ↦ isPolymorphism_projection (0 : Fin 1) _, Function.bijective_id⟩, fun _ ↦ rfl⟩
    let valAt : ℕ → D := fun k ↦ if hk : k < m then eD ⟨k, hk⟩ else σ (vs.getD (k - m) 0)
    have hvalAt_var {v : ℕ} (hv : v ∈ vs) : valAt (m + vs.idxOf v) = σ v := by
      simp only [valAt, show ¬ m + vs.idxOf v < m by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [getD_idxOf_of_mem hv]
    have hvalEdge : ∀ u w : ℕ, EdgeAdj tot edges u w → valAt u = valAt w := by
      have hpair : ∀ a b : ℕ, (a, b) ∈ edges → valAt a = valAt b := by
        intro a b hab
        rcases List.mem_append.mp hab with h1 | h2
        · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h1
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpeq.symm
          simpa [valAt, p.1.isLt, p.2.isLt] using hgadEq p hp
        · obtain ⟨c, hcF, hcmem⟩ := List.mem_flatMap.mp h2
          cases hrel : c.rel with
          | inl _ => simp [hrel] at hcmem
          | inr d =>
            simp only [hrel, Sum.elim_inr, List.mem_singleton, Prod.mk.injEq] at hcmem
            obtain ⟨rfl, rfl⟩ := hcmem
            obtain ⟨v, hv, hvMem⟩ := hconstVar hcF hrel
            rw [hv, List.getD_cons_zero, hvalAt_var hvMem]
            simpa [valAt, dIdx, (eD.symm d).isLt, Constraint.eval, hrel, semWithConsts, hv] using
              (List.all_eq_true.mp hσ) c hcF
      intro u w ⟨_, _, h⟩
      exact h.elim (hpair u w) fun h' ↦ (hpair w u h').symm
    let τ : ℕ → D := fun x ↦
      if x % 2 = 0 then valAt (x / 2)
      else if hj : x / 2 < gad.numAux then bAux ⟨x / 2, hj⟩ else Classical.arbitrary D
    have hrepVal {k : ℕ} (hk : k < tot) : τ (2 * rep.getD k 0) = valAt k := by
      simpa [τ, Nat.mul_mod_right] using
        (edgeAdj_eqvGen_congr valAt hvalEdge (eqRepTable_getD_eqvGen tot edges hk)).symm
    refine ⟨τ, (eval_coreConstCompile_iff gad dIdx F τ).mpr ⟨?_, fun c hcF r hrel ↦ ?_⟩⟩
    · refine Eq.trans (congrArg (gad.body.eval sem) ?_) hbAux
      funext x
      cases x with
      | inl i =>
        rw [Sum.elim_inl, Sum.elim_inl, hrepVal (by omega : i.val < tot)]
        simp [valAt, i.isLt]
      | inr j => simp [τ, show (2 * j.val + 1) / 2 = j.val by omega, j.isLt]
    · rw [List.map_congr_left fun v hv ↦
        (hrepVal (Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr
          (mem_distinctVars_of_mem hcF hv)) m)).trans
          (hvalAt_var (mem_distinctVars_of_mem hcF hv))]
      simpa [Constraint.eval, semWithConsts, hrel] using (List.all_eq_true.mp hσ) c hcF
  · rintro ⟨τ, hτ⟩
    obtain ⟨hanc, hbod⟩ := (eval_coreConstCompile_iff gad dIdx F τ).mp hτ
    let aAnc : Fin m → D := fun i ↦ τ (2 * rep.getD i.val 0)
    obtain ⟨π, ⟨hπPol, hπBij⟩, hπEq⟩ := (gad.correct aAnc).mpr
      ⟨fun p hp ↦ by
        dsimp only [aAnc, rep]
        rw [eqRepTable_getD_eq_of_mem (m := tot) (edges := edges) (by omega) (by omega)
          (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))],
       fun j ↦ τ (2 * j.val + 1), hanc⟩
    let eπ : D ≃ D := Equiv.ofBijective π hπBij
    let σ : ℕ → D := fun v ↦ eπ.symm (τ (2 * rep.getD (m + vs.idxOf v) 0))
    refine ⟨σ, List.all_eq_true.mpr fun c hcF ↦ ?_⟩
    cases hrel : c.rel with
    | inl r =>
      have hGev := (hasPolymorphism_symm_of_bijective hπPol hπBij).eval [⟨r, c.scope⟩]
        (by intro d hd; simpa [List.mem_singleton.mp hd, arityWithConsts, hrel] using hwf c hcF)
        (fun _ : Fin 1 ↦ fun v ↦ τ (2 * rep.getD (m + vs.idxOf v) 0))
        (fun _ ↦ by simpa [CSP.eval, Constraint.eval] using hbod c hcF r hrel)
      simpa [CSP.eval, Constraint.eval, semWithConsts, hrel, σ] using hGev
    | inr d =>
      obtain ⟨v, hv, hvMem⟩ := hconstVar hcF hrel
      have hrepEq := eqRepTable_getD_eq_of_mem (m := tot) (edges := edges)
        (u := m + vs.idxOf v) (w := (eD.symm d).val)
        (Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr hvMem) m)
        ((eD.symm d).isLt.trans_le (Nat.le_add_right _ _))
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hcF, by simp [hrel, hv, vs, dIdx]⟩))
      have hτEq : τ (2 * rep.getD (m + vs.idxOf v) 0) = π d := by
        rw [hrepEq]; simpa [aAnc] using hπEq (eD.symm d)
      simp only [Constraint.eval, hrel, hv, semWithConsts, List.map_cons, List.map_nil,
        decide_eq_true_eq, σ, hτEq]
      exact eπ.symm_apply_apply d

/-- **Constant expansion of a finite core (`CSP(Γ, ({d})_{d ∈ D}) ≤_p CSP(Γ)`):**
Expanding a finite core constraint language over a finite domain `D` by all unary constant
singleton relations `{(d)}` yields an exact-arity CSP native polynomial-time reducible to the
original core CSP under `encCSP (encSum encRel encD) encNat` → `encCSP encRel encNat`.

Formalizes the non-trivial reduction direction of [Bodirsky2026], Section 17.1, Corollary 17.5
(via Lemma 17.3 and Proposition 17.4, arXiv v3 HTML), with `[Nonempty Rel]` supplying the fixed
malformed reject target for `ExactCSPSAT.polyTimeReducible_of_guard`. -/
theorem polyTimeReducible_core_with_constants {D : Type} [Finite D] [DecidableEq D]
    {Rel : Type} [Finite Rel] [Nonempty Rel]
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hcore : IsCore arity sem) :
    PolyTimeReducible (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat)
      (ExactCSPSAT D (arityWithConsts arity) (semWithConsts sem))
      (ExactCSPSAT D arity sem) := by
  classical
  by_cases hD : Nonempty D
  · let _ : Fintype D := Fintype.ofFinite D
    let eD : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
    obtain ⟨gad⟩ := exists_ppDefEq_automorphismOrbit arity sem hcore eD
    exact polyTimeReducible_with_constants_of_orbit encRel encD arity sem eD gad
  · exact polyTimeReducible_of_not_nonempty hD (encSum encRel encD) encRel
      (arityWithConsts arity) (semWithConsts sem) arity sem

end Cslib.Complexity.FinCSP
