/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.AtomProgram
public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Atom
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DoubleStar
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Restriction
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Foundations.Data.List.IdxOfInjective
import Mathlib.Data.List.Enum
import CslibFrontier.Tactic.FinIndex

/-!
# The full ordered free-port boundary of an arbitrary-arity atom

The structural probe has the literal reversed free scope. Its actual incidence graph is
the two-center ordered star, including two isolated centers in the nullary case. The
supplied table and its executable body restriction use no rotation search.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Cslib.Logic.PL Cslib.Logic.PL.CSP Graph.RotationSystem Graph.RotationCertificate

variable {Rel : Type}

private abbrev finBoundary (r : Rel) (n : ℕ) : CSP (Option Rel) (Fin n) :=
  probeBody [⟨r, List.finRange n⟩] (List.finRange n)

private theorem getD_atomBoundaryCertificate_even (n : ℕ) (b : Bool) (i : Fin n) :
    (atomBoundaryCertificate n).successor.getD (2 * (if b then n + i.rev.val else i.val)) 0 =
      2 * (if b then i.val else n + i.rev.val) := by
  have hi := i.isLt
  have hri := i.rev.isLt
  rw [getD_atomBoundaryCertificate, ite_eq_left (by cases b <;> simp <;> omega)]
  cases b <;> simp only [atomBoundaryEntry, Fin.val_rev, Bool.false_eq_true, ↓reduceIte,
    Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)] <;> omega

private theorem getD_atomBoundaryCertificate_odd (n : ℕ) (b : Bool) (i : Fin n) :
    (atomBoundaryCertificate n).successor.getD (2 * ((if b then n else 0) + i.val) + 1) 0 =
      2 * ((if b then n else 0) + (finRotate n i).val) + 1 := by
  have := i.isLt
  rw [getD_atomBoundaryCertificate, ite_eq_left (by cases b <;> simp <;> omega), val_finRotate]
  cases b <;> simp only [atomBoundaryEntry, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;>
    split_ifs <;> omega

private theorem atomBoundaryCertificate_eq_ofRotation (n : ℕ) :
    ofRotation (doubleStarRotation n) = atomBoundaryCertificate n := by
  refine (ofRotation_eq_iff _ _).mpr ⟨by
    simp [length_atomBoundaryCertificate, doubleStarGraph, ← Nat.two_mul, ← Nat.mul_assoc],
    fun d => ?_⟩
  obtain ⟨⟨⟨i, b⟩, _ | _⟩, rfl⟩ := (doubleStarDartEquiv n).surjective d
  · simpa [Graph.Dart.index, doubleStarRotation, doubleStarRotor, doubleStarDartEquiv,
      val_doubleStarEdgeEquiv, apply_ite] using getD_atomBoundaryCertificate_even n b i
  · cases b
    · simpa [Graph.Dart.index, doubleStarRotation, doubleStarRotor, doubleStarDartEquiv,
        val_doubleStarEdgeEquiv] using getD_atomBoundaryCertificate_odd n false i
    · have h := getD_atomBoundaryCertificate_odd n true i.rev
      rw [show (finRotate n i.rev).val = ((finRotate n).symm i).rev.val by
        fin_index [val_finRotate_symm, val_finRotate]] at h
      simpa [Graph.Dart.index, doubleStarRotation, doubleStarRotor, doubleStarDartEquiv,
        val_doubleStarEdgeEquiv] using h

private theorem verifyRotationCertificate_finBoundary (r : Rel) (n : ℕ) :
    verifyRotationCertificate (finBoundary r n) (atomBoundaryCertificate n) = true := by
  set F := finBoundary r n
  have hoccur : F.occurrences = (List.finRange n).map (fun i => ⟨0, i.val, i⟩) ++
      (List.finRange n).map (fun i => ⟨1, i.val, i.rev⟩) := by
    simpa [F, probeBody, CSP.occurrences, CSP.varCNF, Cslib.Logic.PL.occurrences,
      ← List.map_reverse, List.zipIdx_map, List.map_map, Function.comp_def] using
      congrArg₂ (· ++ ·) (List.ext_getElem (by simp) (by simp))
        (List.ext_getElem (by simp) fun _ _ _ => by simp [Fin.rev, Nat.sub_sub, Nat.add_comm])
  have hd : F.distinctVars = List.finRange n := by
    rw [CSP.distinctVars, selectDistinct_replicate_eq_eraseDups]
    simp [F, probeBody, CSP.vars, List.eraseDups_append,
      List.eraseDups_eq_self.mpr (List.nodup_finRange n), List.removeAll]
  have hn : F.numVars = n := by rw [← length_distinctVars, hd, List.length_finRange]
  rw [verifyRotationCertificate, show incidenceGraph F = doubleStarGraph n from
      Graph.ext ((incidenceGraph_vertices _).trans (congrArg (fun k => List.range (k + 2)) hn))
        (by simp [incidenceGraph_edges, hoccur, hd, hn, doubleStarGraph, Function.comp_def]),
    Bool.and_eq_true]
  refine ⟨atomBoundaryCertificate_eq_ofRotation n ▸ (verifyGenusZero_eq_true_iff _ _).mpr
    ⟨verifyRotation_ofRotation _ (doubleStarGraph_endpoints_declared n),
      (decode_ofRotation _ (doubleStarGraph_endpoints_declared n)).symm ▸
        numericalGenusZero_doubleStarRotation _⟩, ?_⟩
  have hstep (b : Bool) (i : Fin n) :
      (atomBoundaryCertificate n).successor.getD (2 * ((if b then n else 0) + i.val) + 1) 0 =
        2 * argumentNextIndex F (if b then 1 else 0) i.val + 1 := by
    let L (c : ℕ) := (List.finRange n).map fun j => (c, j.val)
    have hidx (c : ℕ) : (L c).idxOf (c, (finRotate n i).val) = (finRotate n i).val := by
      rw [List.idxOf_map_injOn _ _ (fun _ _ _ _ h => Fin.ext (Prod.mk.inj h).2)
        (List.mem_finRange _), List.idxOf_finRange]
    rw [getD_atomBoundaryCertificate_odd n b i, argumentNextIndex,
      show scopeLength F (if b then 1 else 0) = n by cases b <;> simp [F, scopeLength, probeBody],
      show (if i.val + 1 < n then i.val + 1 else 0) = (finRotate n i).val by
        fin_index [val_finRotate],
      show argumentPositions F = L 0 ++ L 1 by
        simp [L, argumentPositions, hoccur, Function.comp_def]]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · rw [List.idxOf_append_of_mem (by simp [L] : (0, _) ∈ L 0), hidx 0]
    · rw [List.idxOf_append_of_notMem (by simp [L]), List.length_map, List.length_finRange, hidx 1]
  simp only [verifyArgumentOrder, hoccur, List.zipIdx_append, List.zipIdx_map, List.length_map,
    List.length_finRange, Nat.zero_add, List.all_append, List.all_map, Bool.and_eq_true,
    List.all_eq_true, List.forall_mem_zipIdx, List.getElem_finRange, Prod.map_apply, id_eq,
    Function.comp_apply, decide_eq_true_eq]
  exact ⟨fun j h => by simpa using hstep false ⟨j, h⟩, fun j h => by simpa using hstep true ⟨j, h⟩⟩

/-- The list-funded deletion of the actual probe darts gives exactly the ordered-star body
table. Variable corners take two steps; constraint corners take one. -/
theorem restrictPrefix_atomBoundaryCertificate (n : ℕ) :
    restrictPrefix (2 * n) (atomBoundaryCertificate n) = atomBodyCertificate n := by
  symm
  refine (ofRotation_eq_iff (starRotation n) _).mpr ⟨by
    simp [length_restrictPrefix, starGraph], fun d => ?_⟩
  obtain ⟨⟨i, b⟩, rfl⟩ := (starDartEquiv n).surjective d
  have hi := i.isLt
  have hlen : 2 ≤ (atomBoundaryCertificate n).successor.length := by
    rw [length_atomBoundaryCertificate]
    omega
  cases b
  · have h₁ := getD_atomBoundaryCertificate_even n false i
    have h₂ := getD_atomBoundaryCertificate_even n true i
    simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    rw [← h₁] at h₂
    rw [show (starDartEquiv n (i, false)).index = 2 * i.val from rfl,
      getD_restrictPrefix_two _ _ _ (by omega) hlen (by omega) (by omega), h₂]
    simp [Graph.Dart.index, starRotation, starRotor, starDartEquiv]
  · have h₁ := getD_atomBoundaryCertificate_odd n false i
    have hrot := (finRotate n i).isLt
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h₁
    rw [show (starDartEquiv n (i, true)).index = 2 * i.val + 1 from rfl,
      getD_restrictPrefix_one _ _ _ (by omega) (by omega) (by omega), h₁]
    simp [Graph.Dart.index, starRotation, starRotor, starDartEquiv]

private def finAtomWitness (r : Rel) (n : ℕ) :
    Witness [⟨r, List.finRange n⟩] (List.finRange n) where
  certificate := atomBoundaryCertificate n
  accepted := (verify_eq_true_iff _ _ _).mpr ⟨by
    have hlen : (CSP.occurrences ([⟨r, List.finRange n⟩] : CSP Rel (Fin n))).length = n := by
      rw [CSP.length_occurrences]
      simp
    rw [bodyCertificate, hlen, restrictPrefix_atomBoundaryCertificate]
    simpa only [List.length_finRange] using
      singleScopeCertificate_accepted r (List.finRange n) (List.nodup_finRange n),
    verifyRotationCertificate_finBoundary r n⟩

/-- Every literal original-language atom internally supplies the full ordered free-port
boundary, at arbitrary arity. The actual PP body, original relation symbol and argument order
are retained. At arity zero both nullary centers use the separate point convention. -/
@[expose] def Witness.atom (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (r : Rel) :
    GadgetWitness (PPGadget.atom (arity := arity) (sem := sem) r) where
  certificate := atomBoundaryCertificate (arity r)
  accepted := by
    let w := (finAtomWitness r (arity r)).relabel
      (Sum.inl : Fin (arity r) → Fin (arity r) ⊕ Fin 0) (fun _ _ _ _ h => Sum.inl.inj h)
    have h := w.accepted
    have hc : w.certificate = atomBoundaryCertificate (arity r) :=
      (finAtomWitness r (arity r)).relabel_certificate _ _
    rw [hc] at h
    change verify ([⟨r, List.ofFn Sum.inl⟩] : CSP Rel (Fin (arity r) ⊕ Fin 0))
      (List.ofFn Sum.inl) (atomBoundaryCertificate (arity r)) = true
    simpa only [CSP.relabel, Constraint.relabel, List.map_cons, List.map_nil,
      List.ofFn_eq_map] using h

/-- The explicit arbitrary-arity atom/probe table passes both actual checks. There is no
template-planarity, normalization, pp-definability or rotation-provider premise. -/
theorem atomBoundaryCertificate_accepted (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (r : Rel) : verify (PPGadget.atom (arity := arity) (sem := sem) r).body
      (List.ofFn Sum.inl) (atomBoundaryCertificate (arity r)) = true :=
  (Witness.atom arity sem r).accepted

end Cslib.Complexity.CSP.OrderedBoundary
