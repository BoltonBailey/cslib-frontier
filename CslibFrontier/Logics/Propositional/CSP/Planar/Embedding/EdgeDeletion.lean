/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Boundary
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletion
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Restriction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionGenus

/-!
# Executable boundary restriction across one actual edge deletion

The boundary's list-funded first-return program gives exactly the certificate of the
generic directed last-edge deletion. Permutation injectivity bounds each retained first
return by three steps, including loops, cutvertices and empty retained dart sets. Thus the
numerical genus theorem applies to this literal computed table, not an assumed embedding.
This original program-correctness lemma is a prerequisite for actual-body port projection.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Graph Graph.RotationSystem Equiv

/-- The bounded boundary scan reads the exact directed successor after deleting the last
two actual edge ends. A retained dart needs at most three list-funded successor steps. -/
theorem getD_restrictPrefix_deleteLastEdge {G : Graph} {u v : ℕ}
    (r : RotationSystem (lastEdgeGraph G u v)) (d : Dart G) :
    (restrictPrefix (2 * G.edges.length)
      (RotationCertificate.ofRotation r)).successor.getD d.index 0 =
      (r.deleteLastEdge.rotate d).index := by
  let c := RotationCertificate.ofRotation r
  let e := lastEdgeDartEquiv G u v
  let f := e.permCongr r.rotate
  have hi : d.index < 2 * G.edges.length := (Dart.indexEquiv G d).isLt
  have hb : ((removeNone f).removeNone d).index < 2 * G.edges.length := (Dart.indexEquiv G _).isLt
  have hc : 3 ≤ c.successor.length := by
    have := d.1.isLt
    rw [RotationCertificate.length_ofRotation]
    simp [lastEdgeGraph]
    omega
  have hold (a : Dart G) : (e.symm (some (some a))).index = a.index := rfl
  have hdel : 2 * G.edges.length ≤ (e.symm none).index ∧
      2 * G.edges.length ≤ (e.symm (some none)).index := ⟨Nat.le_succ _, Nat.le_add_right _ 0⟩
  have hstep (z) : c.successor.getD (e.symm z).index 0 = (e.symm (f z)).index :=
    (RotationCertificate.getD_ofRotation r _).trans (by simp [f])
  have s₁ : c.successor.getD d.index 0 = _ := hstep (some (some d))
  have s₂ := s₁ ▸ hstep (f (some (some d)))
  have s₃ := s₂ ▸ hstep (f (f (some (some d))))
  change _ = ((removeNone f).removeNone d).index
  rcases Perm.removeNone_removeNone_paths f d with h | ⟨h, k⟩ | ⟨h, k⟩ |
    ⟨h, k, l⟩ | ⟨h, k, l⟩
  · rw [getD_restrictPrefix_one c _ _ hi (by omega) (by simpa only [s₁, h, hold] using hb),
      s₁, h, hold]
  · rw [getD_restrictPrefix_two c _ _ hi (by omega) (by simpa only [s₁, h] using hdel.1)
      (by simpa only [s₂, h, k, hold] using hb), s₂, h, k, hold]
  · rw [getD_restrictPrefix_two c _ _ hi (by omega) (by simpa only [s₁, h] using hdel.2)
      (by simpa only [s₂, h, k, hold] using hb), s₂, h, k, hold]
  · rw [getD_restrictPrefix_three c _ _ hi hc (by simpa only [s₁, h] using hdel.1)
      (by simpa only [s₂, h, k] using hdel.2) (by simpa only [s₃, h, k, l, hold] using hb),
      s₃, h, k, l, hold]
  · rw [getD_restrictPrefix_three c _ _ hi hc (by simpa only [s₁, h] using hdel.2)
      (by simpa only [s₂, h, k] using hdel.1) (by simpa only [s₃, h, k, l, hold] using hb),
      s₃, h, k, l, hold]

/-- Exact generated certificates agree, including the empty retained table. The scan's
clock is the original certificate length, independent of binary labels and table values. -/
theorem restrictPrefix_ofRotation_deleteLastEdge {G : Graph} {u v : ℕ}
    (r : RotationSystem (lastEdgeGraph G u v)) :
    restrictPrefix (2 * G.edges.length) (RotationCertificate.ofRotation r) =
      RotationCertificate.ofRotation r.deleteLastEdge :=
  ((RotationCertificate.ofRotation_eq_iff r.deleteLastEdge _).mpr
    ⟨length_restrictPrefix _ _, getD_restrictPrefix_deleteLastEdge r⟩).symm

/-- The actual computed restriction passes the full numerical rotation checker. Source
endpoint declaration and numerical genus suffice, including bridge splits and points. -/
theorem verifyGenusZero_restrictPrefix_deleteLastEdge {G : Graph} {u v : ℕ}
    (r : RotationSystem (lastEdgeGraph G u v))
    (hH : ∀ w ∈ (lastEdgeGraph G u v).incidenceVertices, w ∈ (lastEdgeGraph G u v).vertices)
    (hr : r.NumericalGenusZero) :
    RotationCertificate.verifyGenusZero G
      (restrictPrefix (2 * G.edges.length) (RotationCertificate.ofRotation r)) = true := by
  rw [restrictPrefix_ofRotation_deleteLastEdge, RotationCertificate.verifyGenusZero_eq_true_iff]
  refine ⟨RotationCertificate.verifyRotation_ofRotation _
    (endpoints_declared_deleteLastEdge hH), ?_⟩
  rw [RotationCertificate.decode_ofRotation _ (endpoints_declared_deleteLastEdge hH)]
  exact r.numericalGenusZero_deleteLastEdge hH hr

end Cslib.Complexity.CSP.OrderedBoundary
