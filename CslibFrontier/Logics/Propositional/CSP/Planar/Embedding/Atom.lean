/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Relabel
public import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Composition
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Star
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Foundations.Data.List.IdxOfInjective

/-!
# Literal original-language atoms of arbitrary arity

The incidence graph of a single constraint on distinct indexed free labels is the ordered
star, with its full argument rotation. The indexing proofs below concern the actual CSP list
and positional occurrence table, including the nullary constraint center.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Cslib.Logic.PL Cslib.Logic.PL.CSP Graph.RotationSystem

variable {Rel : Type}

private abbrev finBody (r : Rel) (n : ℕ) : CSP Rel (Fin n) := [⟨r, List.finRange n⟩]

private theorem occurrences_finBody (r : Rel) (n : ℕ) :
    (finBody r n).occurrences = (List.finRange n).map (fun i => ⟨0, i.val, i⟩) := by
  simp only [finBody, CSP.occurrences, CSP.varCNF, Cslib.Logic.PL.occurrences, List.map_cons,
    List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.zipIdx_map, List.map_map, Function.comp_def]
  exact List.ext_getElem (by simp) (by simp)

private theorem incidenceGraph_finBody (r : Rel) (n : ℕ) :
    incidenceGraph (finBody r n) = starGraph n := by
  have hd : (finBody r n).distinctVars = List.finRange n := by
    rw [CSP.distinctVars, selectDistinct_replicate_eq_eraseDups]
    simp [finBody, CSP.vars, List.eraseDups_eq_self.mpr (List.nodup_finRange n)]
  have hn : (finBody r n).numVars = n := by rw [← length_distinctVars, hd, List.length_finRange]
  exact Graph.ext (by simp [incidenceGraph_vertices, hn, finBody, starGraph])
    (by simp [incidenceGraph_edges, occurrences_finBody, hd, hn, starGraph])

/-- Finite table for the actual atom's body, supplied by the unbounded ordered-star rotation. -/
@[expose] def atomBodyCertificate (n : ℕ) : Graph.RotationCertificate :=
  Graph.RotationCertificate.ofRotation (starRotation n)

/-- The actual original-language PP atom has precisely the unbounded ordered-star graph. -/
theorem incidenceGraph_atom (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (r : Rel) :
    incidenceGraph (PPGadget.atom (arity := arity) (sem := sem) r).body = starGraph (arity r) := by
  rw [show (PPGadget.atom (arity := arity) (sem := sem) r).body =
      (finBody r (arity r)).relabel Sum.inl by
    simp [PPGadget.atom, finBody, CSP.relabel, Constraint.relabel, List.ofFn_eq_map]]
  exact (incidenceGraph_relabel_of_injOn _ _ fun _ _ _ _ h => Sum.inl.inj h).trans
    (incidenceGraph_finBody r (arity r))

/-- A single original constraint on distinct scope names has this supplied ordered numerical
table. The relation label and truth value play no role in the graph check. -/
theorem singleScopeCertificate_accepted {V : Type} [DecidableEq V]
    (r : Rel) (scope : List V) (hn : scope.Nodup) :
    verifyRotationCertificate [⟨r, scope⟩] (atomBodyCertificate scope.length) = true := by
  rw [show ([⟨r, scope⟩] : CSP Rel V) = (finBody r scope.length).relabel scope.get by
      simp [finBody, CSP.relabel, Constraint.relabel, List.map_get_finRange],
    verifyRotationCertificate_relabel_of_injOn (finBody r scope.length) scope.get
      (fun _ _ _ _ h => Fin.ext (hn.getElem_inj.mp h)),
    verifyRotationCertificate, incidenceGraph_finBody, atomBodyCertificate, Bool.and_eq_true]
  refine ⟨(Graph.RotationCertificate.verifyGenusZero_eq_true_iff _ _).mpr
    ⟨Graph.RotationCertificate.verifyRotation_ofRotation _ (starGraph_endpoints_declared _),
      (Graph.RotationCertificate.decode_ofRotation _ (starGraph_endpoints_declared _)).symm ▸
        numericalGenusZero_starRotation _⟩, ?_⟩
  simp only [verifyArgumentOrder, occurrences_finBody, List.zipIdx_map, List.all_map,
    List.all_eq_true, Function.comp_apply, decide_eq_true_eq]
  rintro ⟨i, k⟩ hik
  obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hik)
  obtain rfl : k = i.val := by simpa using congrArg Fin.val he
  have hget : (Graph.RotationCertificate.ofRotation (starRotation scope.length)).successor.getD
      (2 * i.val + 1) 0 = 2 * (finRotate scope.length i).val + 1 := by
    simpa [Graph.Dart.index, starRotation, starRotor, starDartEquiv] using
      Graph.RotationCertificate.getD_ofRotation (starRotation _) (starDartEquiv _ (i, true))
  have hnext : (if i.val + 1 < scope.length then i.val + 1 else 0) = (finRotate _ i).val := by
    rw [val_finRotate]
    split_ifs <;> omega
  simp only [Prod.map_apply, id_eq, hget, argumentNextIndex, argumentPositions,
    occurrences_finBody, List.map_map, Function.comp_def, scopeLength, finBody, List.map_cons,
    List.map_nil, List.length_finRange, List.getD_cons_zero, hnext]
  rw [List.idxOf_map_injOn (List.finRange scope.length) (fun j => (0, j.val))
    (fun _ _ _ _ h => Fin.ext (Prod.mk.inj h).2) (List.mem_finRange _), List.idxOf_finRange]

/-- The supplied table passes the actual atom's ordered numerical checker at every arity,
including zero and one. No planarity or rotation provider is a premise. -/
theorem atomBodyCertificate_accepted (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (r : Rel) : verifyRotationCertificate (PPGadget.atom (arity := arity) (sem := sem) r).body
      (atomBodyCertificate (arity r)) = true := by
  change verifyRotationCertificate ([⟨r, List.ofFn Sum.inl⟩] : CSP Rel (Fin (arity r) ⊕ Fin 0)) _ =
    true
  simpa only [List.length_ofFn] using
    singleScopeCertificate_accepted r (List.ofFn (Sum.inl : Fin (arity r) → Fin (arity r) ⊕ Fin 0))
      (List.nodup_ofFn.mpr Sum.inl_injective)

/-- Every literal original-language atom internally supplies an ordered numerical realization
of its actual body. An outer free-port boundary additionally needs its probe rotation. -/
theorem atomBody_realization (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (r : Rel) :
    ∃ rot : Graph.RotationSystem
      (incidenceGraph (PPGadget.atom (arity := arity) (sem := sem) r).body),
      rot.NumericalGenusZero ∧ RespectsArgumentOrder rot := by
  obtain ⟨h, hg, ho⟩ := (verifyRotationCertificate_eq_true_iff _ _).mp
    (atomBodyCertificate_accepted arity sem r)
  exact ⟨Graph.RotationCertificate.decode _ _ h, hg, ho⟩

/-- An empty body with distinct boundary labels has a fully supplied ordered boundary of
any arity. All its ports are unused; the structural probe supplies their actual corners. -/
def Witness.empty {V : Type} [DecidableEq V] (ports : List V) (hn : ports.Nodup) :
    Witness ([] : CSP Rel V) ports where
  certificate := atomBodyCertificate ports.length
  accepted := (verify_eq_true_iff _ _ _).mpr ⟨rfl, by
    simpa only [probeBody, List.map_nil, List.nil_append, List.length_reverse] using
      singleScopeCertificate_accepted (none : Option Rel) ports.reverse
        (List.nodup_reverse.mpr hn)⟩

end Cslib.Complexity.CSP.OrderedBoundary
