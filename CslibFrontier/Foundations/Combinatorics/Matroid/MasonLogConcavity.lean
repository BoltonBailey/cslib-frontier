/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Matroid.Graphic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2

import CslibFrontier.Foundations.Combinatorics.Matroid.MatroidAtlas
import Mathlib.Tactic.Ring

/-!
# Mason's Second Conjecture and Spanning-Forest Log-Concavity

Proves **Mason's second conjecture** (ultra-log-concavity of independent-set counts) for all finite
matroids `M : Matroid α` (`[M.Finite]`) via the elementary rational combinatorial-atlas method of
[ChanPak2022] (Section 4), derives independent-set log-concavity ([AdiprasitoHuhKatz2018],
Theorem 9.9(3)), and applies the graphic (cycle) matroid `Cslib.ForMathlib.SimpleGraph.cycleMatroid`
from `CslibFrontier.Foundations.Combinatorics.Matroid.Graphic` to deduce ultra-log-concavity and
log-concavity for spanning-forest counts of all finite simple graphs.

The matroid headline `Cslib.ForMathlib.Matroid.mason_ultra_log_concave` establishes **Mason's
second conjecture** `(k + 1) * I_{k+1}(M) * I_{k-1}(M) ≤ k * I_k(M)^2` ([HuhSchroterWang2022],
Corollary 9; [ChanPak2022], Theorem 4.1), not Mason's third/strongest conjecture with the
additional `(n - k + 1) / (n - k)` factor. For a simple graph `G`,
`Cslib.ForMathlib.SimpleGraph.spanningForestCount G k` counts all acyclic `k`-edge spanning
subgraphs `H ≤ G` (distinguishing it from maximal spanning forests in
`CslibFrontier.Algorithms.Lean.Kruskal.Basic`).

## Main definitions

* `Cslib.ForMathlib.Matroid.indepCount`: number `I_k(M)` of `k`-element independent subsets of a
  finite matroid `M`.
* `Cslib.ForMathlib.SimpleGraph.spanningForestCount`: number `τ_k(G)` of `k`-edge acyclic spanning
  subgraphs of a finite simple graph `G`.

## Main results

* `Cslib.ForMathlib.Matroid.mason_ultra_log_concave`: for every finite matroid `M` and `1 ≤ k`,
  `(k + 1) * indepCount M (k + 1) * indepCount M (k - 1) ≤ k * (indepCount M k) ^ 2`.
* `Cslib.ForMathlib.Matroid.indepCount_log_concave`: for every finite matroid `M` and `1 ≤ k`,
  `indepCount M (k + 1) * indepCount M (k - 1) ≤ (indepCount M k) ^ 2`.
* `Cslib.ForMathlib.SimpleGraph.spanningForestCount_ultra_log_concave`: for every finite simple
  graph `G` and `1 ≤ k`,
  `(k + 1) * spanningForestCount G (k + 1) * spanningForestCount G (k - 1) ≤
  k * (spanningForestCount G k) ^ 2`.
* `Cslib.ForMathlib.SimpleGraph.spanningForestCount_log_concave`: for every finite simple graph `G`
  and `1 ≤ k`, `spanningForestCount G (k + 1) * spanningForestCount G (k - 1) ≤
  (spanningForestCount G k) ^ 2`.

## References

* [K. Adiprasito, J. Huh, and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), no. 2, 381–452][AdiprasitoHuhKatz2018] (arXiv:1511.02888, Section 9, Theorem 9.9(3)).
* [S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, Expo. Math. 40 (2022),
  no. 4, 1014–1048][ChanPak2022] (arXiv:2203.01533, Section 4.1, Theorem 4.1 and Sections 3–4.4).
* [J. Huh, B. Schröter, and B. Wang, *Correlation bounds for fields and matroids*, J. Eur. Math.
  Soc. 24 (2022), no. 4, 1335–1351][HuhSchroterWang2022] (arXiv:1806.02675, Section 1,
  Conjecture 8(2) and Corollary 9).
* [J. H. Mason, *Matroids: unimodal conjectures and Motzkin's theorem*, Combinatorics (Oxford,
  1972), Inst. Math. Appl., 1972, pp. 207–220][Mason1972] (source of the three conjectures recorded
  as Conjecture 8(1)–(3) in [HuhSchroterWang2022]).
-/

public section

/-! ### 1. Independent-Set Counts and Mason's Second Conjecture on `Matroid` -/

open Matroid

namespace Cslib.ForMathlib.Matroid

/-- The number `I_k(M)` of `k`-element independent subsets of a finite matroid `M`. The `[M.Finite]`
guard ensures that `Set.ncard` counts a finite family rather than returning `0` on an infinite
family of independent sets. -/
-- Finiteness restricts the public domain; `ncard` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def indepCount {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) : ℕ :=
  {I : Set α | M.Indep I ∧ I.encard = k}.ncard

/-- Every finite matroid has exactly one `0`-element independent set (the empty set). -/
@[simp] theorem indepCount_zero {α : Type*} (M : Matroid α) [M.Finite] : indepCount M 0 = 1 := by
  have hset : {I : Set α | M.Indep I ∧ I.encard = (0 : ℕ)} = {∅} := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, Set.encard_eq_zero]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ M.empty_indep, h⟩⟩
  rw [indepCount, hset, Set.ncard_singleton]

/-- On a finite ground type, `indepCount M k` equals the number of `k`-element `Finset`s
independent in `M`. -/
theorem indepCount_eq_card_finset {α : Type*} [Fintype α] (M : Matroid α)
    (k : ℕ) [DecidablePred fun S : Finset α => M.Indep (S : Set α) ∧ S.card = k] :
    indepCount M k =
      (Finset.univ.filter fun S : Finset α => M.Indep (S : Set α) ∧ S.card = k).card := by
  classical
  rw [indepCount, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun (S : Finset α) _ => (S : Set α))
    (fun S hS => by
      have ⟨hSI, hScard⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
      exact ⟨hSI, by rw [Set.encard_coe_eq_coe_finsetCard, hScard]⟩)
    (fun _ _ _ _ h => Finset.coe_injective h)
    (fun I hI => by
      have hfin : I.Finite := Set.toFinite I
      refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa only [Set.Finite.coe_toFinset] using hI.1
      · have hcard := hI.2
        rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hcard
        exact Nat.cast_injective hcard)

/-- **Mason's second conjecture** (ultra-log-concavity of independent-set counts;
[HuhSchroterWang2022], Corollary 9; [ChanPak2022], Theorem 4.1; conjectured by [Mason1972]):
for every finite matroid `M` and `1 ≤ k`,
`(k + 1) * indepCount M (k + 1) * indepCount M (k - 1) ≤ k * (indepCount M k) ^ 2`.

This establishes Mason's second conjecture (`I_k^2 ≥ ((k + 1) / k) I_{k-1} I_{k+1}`), not Mason's
third/strongest conjecture with the additional `(n - k + 1) / (n - k)` factor. -/
theorem mason_ultra_log_concave {α : Type*} (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * indepCount M (k + 1) * indepCount M (k - 1) ≤ k * (indepCount M k) ^ 2 := by
  classical
  let : Fintype M.E := M.ground_finite.fintype
  let M' : Cslib.Combinatorics.Matroid.FinMatroid M.E :=
    { Indep := { S : Finset M.E | M.Indep (Subtype.val '' (S : Set M.E)) }
      indep_empty := by simp
      indep_subset := fun _ _ hsub hJ => hJ.subset (Set.image_mono (Finset.coe_subset.mpr hsub))
      indep_aug := fun I J hI hJ hlt => by
        have hcard : (Subtype.val '' (I : Set M.E)).encard <
            (Subtype.val '' (J : Set M.E)).encard := by
          rw [Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
            Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
          exact Nat.cast_lt.mpr hlt
        obtain ⟨e, ⟨heJ, heI⟩, hIe⟩ := hI.exists_insert_of_encard_lt hJ hcard
        obtain ⟨x, hxJ, rfl⟩ := heJ
        have hxI : x ∉ I := fun h => heI ⟨x, h, rfl⟩
        refine ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩, ?_⟩
        change M.Indep (Subtype.val '' ((insert x I : Finset M.E) : Set M.E))
        rw [Finset.coe_insert, Set.image_insert_eq]
        exact hIe }
  have hcount : ∀ r : ℕ, indepCount M r = M'.indepCount r := fun r => by
    symm
    refine Set.ncard_congr (fun (S : Finset M.E) _ => Subtype.val '' (S : Set M.E))
      (fun S hS => by
        refine ⟨hS.1, ?_⟩
        rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hS.2])
      (fun S₁ _ S₂ _ h =>
        Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective h))
      (fun I hI => by
        let S : Finset M.E := Finset.univ.filter fun x : M.E => x.val ∈ I
        have himg : Subtype.val '' (S : Set M.E) = I := by
          ext a
          simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨fun ⟨x, hx, hxa⟩ => hxa ▸ hx, fun ha => ⟨⟨a, hI.1.subset_ground ha⟩, ha, rfl⟩⟩
        refine ⟨S, ⟨?_, ?_⟩, himg⟩
        · change M.Indep (Subtype.val '' (S : Set M.E))
          rw [himg]; exact hI.1
        · have henc := hI.2
          rw [← himg, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard] at henc
          exact Nat.cast_injective henc)
  rw [hcount (k + 1), hcount (k - 1), hcount k]
  exact M'.mason_ultra_log_concave hk

/-- **Log-concavity of matroid independent-set counts** ([AdiprasitoHuhKatz2018], Theorem 9.9(3);
conjectured by [Mason1972]): for every finite matroid `M` and `1 ≤ k`,
`indepCount M (k + 1) * indepCount M (k - 1) ≤ (indepCount M k) ^ 2`. -/
theorem indepCount_log_concave {α : Type*} (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 1 ≤ k) :
    indepCount M (k + 1) * indepCount M (k - 1) ≤ (indepCount M k) ^ 2 := by
  have h := mason_ultra_log_concave M hk
  have hle : k * (indepCount M (k + 1) * indepCount M (k - 1)) ≤ k * (indepCount M k) ^ 2 :=
    calc k * (indepCount M (k + 1) * indepCount M (k - 1))
        ≤ (k + 1) * (indepCount M (k + 1) * indepCount M (k - 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_succ k)
      _ = (k + 1) * indepCount M (k + 1) * indepCount M (k - 1) := by ring
      _ ≤ k * (indepCount M k) ^ 2 := h
  exact Nat.le_of_mul_le_mul_left hle (by omega)

end Cslib.ForMathlib.Matroid

/-! ### 2. Spanning-Forest Log-Concavity -/

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

open Cslib.ForMathlib.Matroid (indepCount indepCount_eq_card_finset mason_ultra_log_concave
  indepCount_log_concave)

/-- The number `τ_k(G)` of `k`-edge acyclic spanning subgraphs (spanning forests with `k` edges)
of a finite simple graph `G`. Unlike maximal spanning forests
(`Maximal (fun H => H ≤ G ∧ H.IsAcyclic)` as in Kruskal's algorithm), this counts all acyclic
spanning subgraphs `H ≤ G` with `k` edges. The `[Finite V]` guard ensures that `Set.ncard` counts a
finite family rather than returning `0` on an infinite family. -/
-- Finiteness restricts the public domain; `ncard` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def spanningForestCount {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  {H : SimpleGraph V | H ≤ G ∧ H.IsAcyclic ∧ H.edgeSet.encard = k}.ncard

/-- The number of `k`-edge acyclic spanning subgraphs of `G` equals the number of `k`-element
independent sets of `cycleMatroid G`. -/
theorem spanningForestCount_eq_indepCount_cycleMatroid {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    spanningForestCount G k = indepCount (cycleMatroid G) k := by
  rw [spanningForestCount, indepCount]
  refine Set.ncard_congr (fun (H : SimpleGraph V) _ => H.edgeSet)
    (fun H ⟨hHG, hHacyc, hHcard⟩ =>
      ⟨(cycleMatroid_indep_iff G).mpr
        ⟨SimpleGraph.edgeSet_mono hHG, by rwa [SimpleGraph.fromEdgeSet_edgeSet]⟩, hHcard⟩)
    (fun _ _ _ _ h => SimpleGraph.edgeSet_inj.mp h)
    (fun I ⟨hIind, hIcard⟩ => by
      have ⟨hIsub, hIacyc⟩ := (cycleMatroid_indep_iff G).mp hIind
      have hedge : (SimpleGraph.fromEdgeSet I).edgeSet = I := by
        rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
        intro e heI heD
        exact G.not_isDiag_of_mem_edgeSet (hIsub heI) heD
      refine ⟨SimpleGraph.fromEdgeSet I, ⟨?_, hIacyc, by rwa [hedge]⟩, hedge⟩
      rw [← G.fromEdgeSet_edgeSet]
      exact SimpleGraph.fromEdgeSet_mono hIsub)

/-- On a finite vertex type, `spanningForestCount G k` equals the number of `k`-element acyclic
subsets of `G.edgeSet`. -/
theorem spanningForestCount_eq_card_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    [DecidablePred fun I : Finset (Sym2 V) =>
      (I : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic ∧ I.card = k] :
    spanningForestCount G k =
      (Finset.univ.filter fun I : Finset (Sym2 V) =>
        (I : Set (Sym2 V)) ⊆ G.edgeSet ∧
          (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic ∧ I.card = k).card := by
  classical
  rw [spanningForestCount_eq_indepCount_cycleMatroid G, indepCount_eq_card_finset (cycleMatroid G)]
  congr 1; ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleMatroid_indep_iff]
  tauto

/-- **Ultra-log-concavity of spanning-forest counts** (Mason's second conjecture for graphic
matroids; [HuhSchroterWang2022], Corollary 9; [ChanPak2022], Theorem 4.1): for every finite simple
graph `G` and `1 ≤ k`,
`(k + 1) * spanningForestCount G (k + 1) * spanningForestCount G (k - 1) ≤
  k * (spanningForestCount G k) ^ 2`. -/
theorem spanningForestCount_ultra_log_concave {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * spanningForestCount G (k + 1) * spanningForestCount G (k - 1) ≤
      k * (spanningForestCount G k) ^ 2 := by
  simp_rw [spanningForestCount_eq_indepCount_cycleMatroid G]
  exact mason_ultra_log_concave (cycleMatroid G) hk

/-- **Log-concavity of spanning-forest counts** ([AdiprasitoHuhKatz2018], Theorem 9.9(3)):
for every finite simple graph `G` and `1 ≤ k`,
`spanningForestCount G (k + 1) * spanningForestCount G (k - 1) ≤
  (spanningForestCount G k) ^ 2`. -/
theorem spanningForestCount_log_concave {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    spanningForestCount G (k + 1) * spanningForestCount G (k - 1) ≤
      (spanningForestCount G k) ^ 2 := by
  simp_rw [spanningForestCount_eq_indepCount_cycleMatroid G]
  exact indepCount_log_concave (cycleMatroid G) hk

end Cslib.ForMathlib.SimpleGraph
