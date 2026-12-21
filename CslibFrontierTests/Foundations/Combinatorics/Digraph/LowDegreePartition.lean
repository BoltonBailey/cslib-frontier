/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
module
-- upstream: local-only (tests)

-- Uses `import all` to verify the private cable-subdivision construction (`MultiSubVertex`,
-- `cableSubdivision`, `cablePartition`, `cableLayeredDigraph`) on `skipDAG` and `laneDAG`.
import all CslibFrontier.Foundations.Combinatorics.Digraph.LowDegreePartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for low-degree layered DAG partitioning

Kernel-checked witnesses exercising
`CslibFrontier.Foundations.Combinatorics.Digraph.LowDegreePartition`:

* `skipDAG` (`s = 6, d = 2, d' = 2, b = 2`): a long edge `(0, 5)` produces four intermediate cable
  subdivision vertices, explicit cable blocks across layers `1..4`, a length-5 path in
  `cableLayeredDigraph`, tight quotient in-degree `2`, and a non-vacuity instance of
  `Cslib.ForMathlib.Digraph.exists_lowDegree_dag_partition_two`.
* `laneDAG` (`s = 6, d = 2, d' = 3, b = 2`): four long edges into block `B_2 = {4, 5}` populate
  both parallel cable lanes `ℓ = 0` and `ℓ = 1`, each at capacity `b = 2`.
* `cableNumLayers` rounding boundary (`s = 3, d = 2, d' = 2, b = 3`, inside `b ≤ s`) showing the
  strict gap between `cableNumLayers` and `(d / (d' - 1)) * (s / b)` alongside `cableNumLayers_le`.
-/

set_option linter.privateModule false

namespace Cslib.Tests.LowDegreePartition

open Digraph Cslib.ForMathlib.Digraph

/-! ### 1. Cable with intermediate vertices (`d = 2, d' = 2, b = 2`) -/

/-- Six-vertex topologically ordered DAG with spine `0 → 1 → 2 → 3 → 4 → 5` and long edges
`0 → 3`, `0 → 5`, `1 → 4`. Maximum in-degree is `2`. -/
private abbrev skipDAG : Digraph (Fin 6) where
  Adj u v :=
    (u.val + 1 = v.val) ∨
    (u = 0 ∧ v = 3) ∨
    (u = 0 ∧ v = 5) ∨
    (u = 1 ∧ v = 4)

private instance : DecidableRel skipDAG.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem skipDAG_top : ∀ u v : Fin 6, skipDAG.Adj u v → u < v := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all

private theorem skipDAG_acyclic : Relation.Acyclic skipDAG.Adj :=
  Cslib.ForMathlib.Relation.acyclic_of_rank (f := Fin.val) fun u v h ↦ skipDAG_top u v h

private theorem skipDAG_inDegree_le : ∀ v : Fin 6, skipDAG.inDegree v ≤ 2 := by
  intro v
  rw [← Digraph.card_inNeighbors]
  fin_cases v
  · have h : skipDAG.inNeighbors 0 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 1 = {0} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 2 = {1} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 3 = {0, 2} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 4 = {1, 3} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 5 = {0, 4} := by ext u; fin_cases u <;> simp
    simp [h]

private theorem skipDAG_adj_0_5 : skipDAG.Adj 0 5 := by
  simp

private theorem skipDAG_cableLen_0_5 : cableLen skipDAG 1 0 5 = 4 := by
  simp [cableLen]

/-- The four intermediate vertices on the subdivided edge `(0, 5)` in `cableSubdivision skipDAG 1`
form a length-5 directed chain `orig 0 → sub 4 → sub 3 → sub 2 → sub 1 → orig 5` mapped into
strictly increasing layers `0, 1, 2, 3, 4, 5` of `cableLayeredDigraph`. -/
example :
    let G' := cableSubdivision skipDAG (initBlockSize 2 2 2)
    let P := cablePartition skipDAG 2 2 2 (by decide) skipDAG_inDegree_le (by decide)
    let L := cableLayeredDigraph skipDAG 2 2 2 (by decide) skipDAG_top skipDAG_inDegree_le
      (by decide)
    ∃ (p : L.Path (.init ⟨0, by decide⟩) (.init ⟨5, by decide⟩)),
      p.length = 5 ∧
      (∀ B, (Finset.univ.filter fun x ↦ P x = B).card ≤ 2) ∧
      (quotientDigraph G' P).inDegree (.init ⟨5, by decide⟩) = 2 := by
  let b₀ := initBlockSize 2 2 2
  let G' := cableSubdivision skipDAG b₀
  let P := cablePartition skipDAG 2 2 2 (by decide) skipDAG_inDegree_le (by decide)
  let L := cableLayeredDigraph skipDAG 2 2 2 (by decide) skipDAG_top skipDAG_inDegree_le (by decide)
  have hlen : cableLen skipDAG b₀ 0 5 = 4 := skipDAG_cableLen_0_5
  have hr05 : inEdgeRank skipDAG 0 5 = 0 := by simp [inEdgeRank]
  let mkSub (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 4) : MultiSubVertex skipDAG (cableLen skipDAG b₀) :=
    .sub 0 5 skipDAG_adj_0_5 k hk1 (hlen ▸ hk2)
  have hPsub (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 4) (hk6 : k < 6) :
      P (mkSub k hk1 hk2) = .cable ⟨5, by decide⟩ ⟨k, hk6⟩ ⟨0, by decide⟩ := by
    simp [P, mkSub, cablePartition, initBlockSize, hr05]
  have he04 : L.Adj (.init ⟨0, by decide⟩) (.cable ⟨5, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩) :=
    ⟨by simp, .orig 0, mkSub 4 (by decide) le_rfl, rfl,
      hPsub 4 (by decide) le_rfl (by decide), ⟨rfl, hlen.symm⟩⟩
  have hstep (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ 4) (hk6 : k < 6) (hk6' : k + 1 < 6) :
      L.Adj (.cable ⟨5, by decide⟩ ⟨k + 1, hk6'⟩ ⟨0, by decide⟩)
        (.cable ⟨5, by decide⟩ ⟨k, hk6⟩ ⟨0, by decide⟩) :=
    ⟨by simp [Fin.ext_iff], mkSub (k + 1) (by omega) hk2, mkSub k hk1 (by omega),
      hPsub (k + 1) (by omega) hk2 hk6', hPsub k hk1 (by omega) hk6, ⟨rfl, rfl, rfl⟩⟩
  have he15 : L.Adj (.cable ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩) (.init ⟨5, by decide⟩) :=
    ⟨by simp, mkSub 1 le_rfl (by decide), .orig 5,
      hPsub 1 le_rfl (by decide) (by decide), rfl, ⟨rfl, rfl⟩⟩
  let p : L.Path (.init ⟨0, by decide⟩) (.init ⟨5, by decide⟩) :=
    ((((Cslib.LayeredDigraph.Path.ofAdj he04).comp (.ofAdj (hstep 3 (by decide) le_rfl (by decide)
      (by decide)))).comp (.ofAdj (hstep 2 (by decide) (by decide) (by decide) (by decide)))).comp
      (.ofAdj (hstep 1 le_rfl (by decide) (by decide) (by decide)))).comp (.ofAdj he15)
  have hlen_p : p.length = 5 := by
    simpa [L, cableLayeredDigraph, cableBlockLayer] using p.layer_end.symm
  have hindeg_le : (quotientDigraph G' P).inDegree (.init ⟨5, by decide⟩) ≤ 2 :=
    inDegree_cableQuotient_le skipDAG (by decide) skipDAG_top skipDAG_inDegree_le (by decide) _
  have he45 : (quotientDigraph G' P).Adj (.init ⟨4, by decide⟩) (.init ⟨5, by decide⟩) :=
    ⟨by simp, .orig 4, .orig 5, rfl, rfl, ⟨by simp, by simp [cableLen, b₀, initBlockSize]⟩⟩
  have hpair_sub :
      ({.init ⟨4, by decide⟩, .cable ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩} :
        Finset (CableBlock (cableNumLayers 6 2 2 2) 2)) ⊆
        (quotientDigraph G' P).inNeighbors (.init ⟨5, by decide⟩) := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact Digraph.mem_inNeighbors.mpr he45
    · rw [Finset.mem_singleton.mp hA]
      exact Digraph.mem_inNeighbors.mpr he15
  have hindeg_ge : 2 ≤ (quotientDigraph G' P).inDegree (.init ⟨5, by decide⟩) := by
    rw [← Digraph.card_inNeighbors]
    exact (Finset.card_pair (by simp)).symm.le.trans (Finset.card_le_card hpair_sub)
  exact ⟨p, hlen_p,
    card_cablePartition_fiber_le skipDAG (by decide) skipDAG_inDegree_le (by decide) (by decide),
    le_antisymm hindeg_le hindeg_ge⟩

/-- Non-vacuity witness exercising `exists_lowDegree_dag_partition_two` directly on `skipDAG`. -/
example :
    ∃ (V' Q : Type) (_ : Fintype V') (_ : Fintype Q) (_ : DecidableEq Q)
      (G' : Digraph V') (_ : DecidableRel G'.Adj) (ι : Fin 6 ↪ V') (P : V' → Q)
      (L : Cslib.LayeredDigraph Q),
      IsSubdivision skipDAG G' ι ∧
      L.toDigraph = quotientDigraph G' P ∧
      (∀ q : Q, (Finset.univ.filter fun x : V' ↦ P x = q).card ≤ 2) ∧
      (∀ q : Q, (quotientDigraph G' P).inDegree q ≤ 2) ∧
      (∀ (a c : Q) (p : L.Path a c), p.length < 6) :=
  exists_lowDegree_dag_partition_two skipDAG skipDAG_acyclic (d := 2) (b := 2)
    (by decide) skipDAG_inDegree_le (by decide)

/-! ### 2. Multi-lane cable splitting (`d = 2, d' = 3, b = 2`) -/

/-- Six-vertex DAG with four long edges from `B_0 = {0, 1}` into `B_2 = {4, 5}`, skipping
`B_1 = {2, 3}`. With `d = 2, d' = 3, b = 2`, we have `b₀ = 2` and `d' - 1 = 2` cable lanes. -/
private abbrev laneDAG : Digraph (Fin 6) where
  Adj u v := (u = 0 ∨ u = 1) ∧ (v = 4 ∨ v = 5)

private instance : DecidableRel laneDAG.Adj := fun _ _ ↦
  inferInstanceAs (Decidable ((_ ∨ _) ∧ (_ ∨ _)))

private theorem laneDAG_inDegree_le : ∀ v : Fin 6, laneDAG.inDegree v ≤ 2 := by
  intro v
  rw [← Digraph.card_inNeighbors]
  fin_cases v
  · have h : laneDAG.inNeighbors 0 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 1 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 2 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 3 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 4 = {0, 1} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 5 = {0, 1} := by ext u; fin_cases u <;> simp
    simp [h]

/-- All four subdivided edges `(0, 4), (1, 4), (0, 5), (1, 5)` occupy both cable lanes `ℓ = 0`
and `ℓ = 1` of `B_{2, 1}^ℓ`, with exact cardinality `2 = b` in each lane. -/
example :
    let P := cablePartition laneDAG 2 3 2 (by decide) laneDAG_inDegree_le (by decide)
    (Finset.univ.filter fun x ↦
      P x = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩).card = 2 ∧
    (Finset.univ.filter fun x ↦
      P x = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩).card = 2 := by
  let b₀ := initBlockSize 2 3 2
  let P := cablePartition laneDAG 2 3 2 (by decide) laneDAG_inDegree_le (by decide)
  have hlen {u v : Fin 6} (hu : u = 0 ∨ u = 1) (hv : v = 4 ∨ v = 5) :
      cableLen laneDAG b₀ u v = 1 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [cableLen, b₀, initBlockSize]
  let mkSub (u v : Fin 6) (hu : u = 0 ∨ u = 1) (hv : v = 4 ∨ v = 5) :
      MultiSubVertex laneDAG (cableLen laneDAG b₀) :=
    .sub u v ⟨hu, hv⟩ 1 le_rfl (by rw [hlen hu hv])
  have hr0 (v : Fin 6) : inEdgeRank laneDAG 0 v = 0 := by simp [inEdgeRank]
  have hr1 {v : Fin 6} (hv : v = 4 ∨ v = 5) : inEdgeRank laneDAG 1 v = 1 := by
    change ((laneDAG.inNeighbors v).filter fun w ↦ w < 1).card = 1
    have hsing : (laneDAG.inNeighbors v).filter (fun w ↦ w < 1) = {0} := by
      rcases hv with rfl | rfl <;> (ext w; fin_cases w <;> simp)
    simp [hsing]
  have hle := card_cablePartition_fiber_le laneDAG (by decide) laneDAG_inDegree_le
    (d' := 3) (b := 2) (by decide) (by decide)
  have hcard2 {a b : MultiSubVertex laneDAG (cableLen laneDAG b₀)} {B}
      (ha : P a = B) (hb : P b = B) (hne : a ≠ b) :
      (Finset.univ.filter fun x ↦ P x = B).card = 2 := by
    have hsub : ({a, b} : Finset _) ⊆ Finset.univ.filter fun x ↦ P x = B := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_singleton.mp hx) ▸ hb⟩
    exact le_antisymm (hle B) ((Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub))
  have hsub_ne {v : Fin 6} (hv : v = 4 ∨ v = 5) :
      mkSub 0 v (Or.inl rfl) hv ≠ mkSub 1 v (Or.inr rfl) hv := by
    intro h
    exact absurd ((MultiSubVertex.sub.injEq ..).mp h).1 (by decide)
  refine ⟨hcard2 ?_ ?_ (hsub_ne (Or.inl rfl)), hcard2 ?_ ?_ (hsub_ne (Or.inr rfl))⟩
  · simp [P, mkSub, cablePartition, initBlockSize, hr0]
  · simp [P, mkSub, cablePartition, initBlockSize, hr1 (Or.inl rfl)]
  · simp [P, mkSub, cablePartition, initBlockSize, hr0]
  · simp [P, mkSub, cablePartition, initBlockSize, hr1 (Or.inr rfl)]

/-! ### 3. Layer-count rounding boundary -/

/-- Non-divisible rounding boundary inside Shalunov's `b ≤ s` range (`s = 3, d = 2, d' = 2, b = 3`):
`b₀ = ⌊3 / 2⌋ = 1`, so `cableNumLayers 3 2 2 3 = 3` exceeds the unrounded rational
`(d / (d' - 1)) * (s / b) = 2`, while satisfying the unconditional upper bound
`≤ 2 * d * s / ((d' - 1) * b) + 1 = 5` from `cableNumLayers_le`. -/
example :
    cableNumLayers 3 2 2 3 = 3 ∧
    ((2 : ℚ) / (2 - 1 : ℚ)) * ((3 : ℚ) / (3 : ℚ)) < (cableNumLayers 3 2 2 3 : ℚ) ∧
    cableNumLayers 3 2 2 3 ≤ 2 * 2 * 3 / ((2 - 1) * 3) + 1 := by
  refine ⟨rfl, ?_, cableNumLayers_le (s := 3) (d := 2) (d' := 2) (b := 3) (by decide) (by decide)⟩
  change ((2 : ℚ) / (2 - 1 : ℚ)) * ((3 : ℚ) / (3 : ℚ)) < (3 : ℚ)
  norm_num

end Cslib.Tests.LowDegreePartition
