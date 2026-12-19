/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.MemoryHard.Pebbling
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Depth-robust graphs and cumulative memory complexity lower bounds

A directed graph `G` is `(e, d)`-**depth-robust** (`IsDepthRobust G e d`) if removing any set `S`
of at most `e` vertices leaves a directed path of at least `d` vertices in `G \ S`
([AlwenBlocki2016]; [AlwenBlockiPietrzak2017], background provenance; internal theorem/page
locators not verified).

This module proves the fundamental connection between depth-robustness and cumulative memory
complexity (CMC): on any `(e, d)`-depth-robust DAG `G`, every valid parallel pebbling that visits
every vertex of `G` (in particular, every valid parallel pebbling of `sinks G`, or of any target
set reachable from all vertices) has cumulative memory complexity at least `(e + 1) * d` (and
hence at least `e * d`).

The proof partitions the pebbling rounds into the `d` residue classes modulo `d`, selects by
averaging a residue class whose total pebble count is at most `e`, deletes the union `S` of
configurations in that residue class, and applies the path-delay lemma (`path_delay_le`) to the
surviving `d`-vertex directed path in `G \ S`.

We discharge non-vacuity with the transitive tournament / complete DAG `completeDAG n`, proving it
is `(e, d)`-depth-robust for all `e + d ≤ n` and therefore has quadratic CMC `Θ(n²)` (between
`(n + 1)² / 4` and `n * (n + 1) / 2 + 1`), in contrast with empty-edge and star digraphs, which
fail depth-robustness at `d ≥ 2` and have linear CMC.

## Main definitions

* `Cslib.Crypto.MemoryHard.IsDepthRobust`: `(e, d)`-depth-robustness (vertex-count convention).
* `Cslib.Crypto.MemoryHard.IsSink`, `Cslib.Crypto.MemoryHard.sinks`: sink vertices of a digraph.
* `Cslib.Crypto.MemoryHard.ReachesTarget`: every vertex has a directed path to some target in `T`.
* `Cslib.Crypto.MemoryHard.completeDAG`: the complete DAG (transitive tournament) on `Fin n`.

## Main results

* `Cslib.Crypto.MemoryHard.IsDepthRobust.add_le_card`: parameter feasibility bound `e + d ≤ |V|`
  on finite DAGs.
* `Cslib.Crypto.MemoryHard.isDepthRobust_one_of_directedPath`: any `d`-vertex directed path in an
  acyclic digraph witnesses `(1, d / 2)`-depth-robustness.
* `Cslib.Crypto.MemoryHard.reachesTarget_sinks_of_wellFounded`: on any finite DAG, every vertex
  reaches a sink.
* `Cslib.Crypto.MemoryHard.card_le_pebblingCMC_of_reaches`: every valid parallel pebbling visiting
  a target set reachable from all vertices has CMC at least `|V|`.
* `Cslib.Crypto.MemoryHard.pebblingCMC_ge_of_depthRobust`,
  `Cslib.Crypto.MemoryHard.graphCMC_ge_of_depthRobust`,
  `Cslib.Crypto.MemoryHard.graphCMC_sinks_ge_of_depthRobust`: every valid parallel pebbling of an
  `(e, d)`-depth-robust DAG has CMC at least `(e + 1) * d`.
* `Cslib.Crypto.MemoryHard.isDepthRobust_completeDAG`,
  `Cslib.Crypto.MemoryHard.graphCMC_completeDAG_ge_sq_div_four`,
  `Cslib.Crypto.MemoryHard.graphCMC_completeDAG_le`: explicit quadratic `Θ(n²)` CMC bounds on
  `completeDAG`.
* `Cslib.Crypto.MemoryHard.not_isDepthRobust_bot`,
  `Cslib.Crypto.MemoryHard.not_isDepthRobust_starDigraph`: non-depth-robustness of empty-edge and
  star digraphs.

## References

* [J. Alwen and V. Serbinenko, *High Parallel Complexity Graphs and Memory-Hard
  Functions*][AlwenSerbinenko2015] (background provenance; internal locators not verified).
* [J. Alwen and J. Blocki, *Efficiently Computing Data-Independent Memory-Hard
  Functions*][AlwenBlocki2016] (background provenance; internal locators not verified).
* [J. Alwen, J. Blocki, and K. Pietrzak, *Depth-Robust Graphs and Their Cumulative Memory
  Complexity*][AlwenBlockiPietrzak2017] (background provenance; internal locators not verified).
-/

public section

namespace Cslib.Crypto.MemoryHard

/-! ## Depth-robustness -/

section DepthRobust

variable {V : Type*}

/-- A digraph `G` is `(e, d)`-depth-robust if removing any subset `S` of at most `e` vertices
leaves a `d`-vertex directed walk (`IsDirectedPath`, which is a simple directed path on acyclic
digraphs) disjoint from `S`. -/
@[expose] def IsDepthRobust (G : Digraph V) (e d : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ e → ∃ p : Fin d → V, IsDirectedPath G p ∧ ∀ i : Fin d, p i ∉ S

/-- On a finite acyclic DAG, `(e, d)`-depth-robustness with `1 ≤ d` forces `e + d ≤ |V|`. -/
theorem IsDepthRobust.add_le_card [Fintype V] {G : Digraph V} (hG : WellFounded G.Adj)
    {e d : ℕ} (hd : 1 ≤ d) (h : IsDepthRobust G e d) : e + d ≤ Fintype.card V := by
  classical
  by_cases he : e ≤ Fintype.card V
  · obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) he
    obtain ⟨p, hp, hnot⟩ := h S hScard.le
    have hinj := hp.injective_of_wellFounded hG
    let img : Finset V := Finset.univ.image p
    have himg_card : img.card = d := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hdisj : Disjoint S img := by
      rw [Finset.disjoint_right]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
      exact hnot i
    calc e + d
        = S.card + img.card := by rw [hScard, himg_card]
      _ = (S ∪ img).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  · obtain ⟨p, -, hnot⟩ := h Finset.univ (by rw [Finset.card_univ]; omega)
    exact absurd (Finset.mem_univ (p ⟨0, by omega⟩)) (hnot ⟨0, by omega⟩)

/-- Any `d`-vertex directed path in an acyclic digraph `G` witnesses `(1, d / 2)`-depth-robustness:
deleting at most one vertex leaves either a prefix or a suffix of length at least `d / 2`. -/
theorem isDepthRobust_one_of_directedPath {G : Digraph V} (hG : WellFounded G.Adj)
    {d : ℕ} {p : Fin d → V} (hp : IsDirectedPath G p) :
    IsDepthRobust G 1 (d / 2) := by
  intro S hS
  have hinj := hp.injective_of_wellFounded hG
  by_cases hex : ∃ i : Fin d, p i ∈ S
  · obtain ⟨k, hkS⟩ := hex
    have hSeq : S = {p k} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hkS)
        (by simpa using hS)).symm
    by_cases hleft : d / 2 ≤ k.val
    · refine ⟨fun i => p ⟨i.val, by omega⟩, fun i hi => hp i (by omega), fun i hi => ?_⟩
      rw [hSeq, Finset.mem_singleton] at hi
      have hval := congrArg Fin.val (hinj hi)
      dsimp only at hval
      omega
    · refine ⟨fun i => p ⟨k.val + 1 + i.val, by omega⟩, fun i hi => ?_, fun i hi => ?_⟩
      · simpa only [Nat.add_assoc] using hp (k.val + 1 + i) (by omega)
      · rw [hSeq, Finset.mem_singleton] at hi
        have hval := congrArg Fin.val (hinj hi)
        dsimp only at hval
        omega
  · exact ⟨fun i => p ⟨i.val, by omega⟩, fun i hi => hp i (by omega),
      fun i hi => hex ⟨⟨i.val, by omega⟩, hi⟩⟩

end DepthRobust

/-! ## Sinks, reachability, and full-graph coverage -/

section Sinks

variable {V : Type*}

/-- A vertex `v` is a sink of `G` when it has no outgoing edges. -/
@[expose] def IsSink (G : Digraph V) (v : V) : Prop :=
  ∀ u, ¬ G.Adj v u

/-- The finset of all sink vertices of a finite decidable digraph `G`. -/
@[expose] def sinks [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => ∀ u, ¬ G.Adj v u

@[simp] theorem mem_sinks [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ sinks G ↔ IsSink G v := by
  simp [sinks, IsSink]

/-- Every vertex of `G` has a directed path (possibly of length 0) to some vertex in `T`. -/
@[expose] def ReachesTarget (G : Digraph V) (T : Finset V) : Prop :=
  ∀ v : V, ∃ w ∈ T, Relation.ReflTransGen G.Adj v w

/-- On a finite acyclic digraph (`WellFounded G.Adj`), the reversed adjacency relation
`flip G.Adj` is also well-founded (there are no infinite forward paths). -/
private theorem wellFounded_flip_of_wellFounded [Finite V] {G : Digraph V}
    (hG : WellFounded G.Adj) : WellFounded (flip G.Adj) := by
  have : IsTrans V (flip (Relation.TransGen G.Adj)) :=
    ⟨fun _ _ _ h1 h2 => Relation.TransGen.trans h2 h1⟩
  have : Std.Irrefl (flip (Relation.TransGen G.Adj)) :=
    ⟨fun v => by
      induction v using hG.transGen.induction with
      | _ v ih => exact fun hv => ih v hv hv⟩
  have hwf : WellFounded (flip (Relation.TransGen G.Adj)) :=
    Finite.wellFounded_of_trans_of_irrefl (flip (Relation.TransGen G.Adj))
  exact Subrelation.wf (r := flip (Relation.TransGen G.Adj))
    (fun {_ _} h => Relation.TransGen.single h) hwf

/-- On any finite DAG, every vertex reaches some sink. -/
theorem reachesTarget_sinks_of_wellFounded [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : WellFounded G.Adj) : ReachesTarget G (sinks G) := by
  intro v
  induction v using (wellFounded_flip_of_wellFounded hG).induction with
  | _ v ih =>
    by_cases h : ∃ u, G.Adj v u
    · obtain ⟨u, huv⟩ := h
      obtain ⟨w, hw, huw⟩ := ih u huv
      exact ⟨w, hw, Relation.ReflTransGen.head huv huw⟩
    · refine ⟨v, ?_, .refl⟩
      rw [mem_sinks]
      exact fun u huv => h ⟨u, huv⟩

/-- If a valid parallel pebbling pebbles `w` at some round `1 ≤ t ≤ P.length`, and `u` reaches
`w` along a directed path in `G`, then `u` is also pebbled at some round `1 ≤ t' ≤ t`. -/
private theorem exists_pebbled_of_reflTransGen {G : Digraph V} {P : ParallelPebbleSeq V}
    (hP : IsValidParallelPebbling G P) {u w : V} (hreach : Relation.ReflTransGen G.Adj u w)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ P.length) (hw : w ∈ pebbleConfig P t) :
    ∃ t', 1 ≤ t' ∧ t' ≤ t ∧ u ∈ pebbleConfig P t' := by
  induction hreach generalizing t with
  | refl => exact ⟨t, ht1, le_rfl, hw⟩
  | @tail b c _ hbc ih =>
    obtain ⟨s, -, hst, hnot_s, hmem_s⟩ := Nat.exists_not_and_succ
      (P := fun k => c ∈ pebbleConfig P k) (Nat.zero_le t) (Finset.notMem_empty c) hw
    have hbs : b ∈ pebbleConfig P s :=
      (hP s (by omega)).pred_mem_of_notMem hmem_s hnot_s hbc
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0, pebbleConfig_zero] at hbs
      exact Finset.notMem_empty b hbs
    obtain ⟨t', ht'1, ht'2, hu⟩ := ih hs_pos (by omega) hbs
    exact ⟨t', ht'1, by omega, hu⟩

/-- Any valid parallel pebbling visiting a target set `T` reachable from all vertices must pebble
every vertex of `G` at some round. -/
private theorem covers_all_of_reachesTarget {G : Digraph V} {T : Finset V}
    {P : ParallelPebbleSeq V} (hP : VisitsTargets G T P) (hreach : ReachesTarget G T) :
    ∀ v : V, ∃ t, 1 ≤ t ∧ t ≤ P.length ∧ v ∈ pebbleConfig P t := by
  intro v
  obtain ⟨w, hwT, hvw⟩ := hreach v
  obtain ⟨t, ht1, ht2, hwt⟩ := hP.2 w hwT
  obtain ⟨t', ht'1, ht'2, hvt'⟩ := exists_pebbled_of_reflTransGen hP.1 hvw ht1 ht2 hwt
  exact ⟨t', ht'1, ht'2.trans ht2, hvt'⟩

/-- Every valid parallel pebbling visiting a target set `T` reachable from all vertices of a finite
graph `G` has cumulative memory complexity at least `Fintype.card V`. -/
theorem card_le_pebblingCMC_of_reaches [Fintype V] {G : Digraph V} {T : Finset V}
    (hreach : ReachesTarget G T) {P : ParallelPebbleSeq V} (hP : VisitsTargets G T P) :
    Fintype.card V ≤ pebblingCMC P := by
  classical
  rw [pebblingCMC_eq_sum_Icc]
  have hsub : (Finset.univ : Finset V) ⊆ (Finset.Icc 1 P.length).biUnion (pebbleConfig P) := by
    intro v _
    obtain ⟨t, ht1, ht2, hvt⟩ := covers_all_of_reachesTarget hP hreach v
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht2⟩, hvt⟩
  calc Fintype.card V
      = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ ((Finset.Icc 1 P.length).biUnion (pebbleConfig P)).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.Icc 1 P.length, (pebbleConfig P t).card := Finset.card_biUnion_le

end Sinks

/-! ## Depth-robustness implies cumulative memory complexity lower bounds -/

section CMCLowerBound

variable {V : Type*}

/-- **Alwen–Blocki Depth-Robustness → CMC Lower Bound**: every valid parallel pebbling `P` of an
`(e, d)`-depth-robust graph `G` that visits every vertex of a target set `T` reachable from all
vertices has cumulative memory complexity at least `(e + 1) * d`.

Proof: partition the rounds `{1, …, P.length}` by residue modulo `d`; if `pebblingCMC P` is less
than `(e + 1) * d`, some residue class has total pebble count at most `e`, so deleting the union
`S` of its configurations leaves a `d`-vertex path `p` in `G \ S`. Pebbling the endpoint of `p` at
round `t` must occur strictly fewer than `d` rounds after the preceding checkpoint in `S` (or
round `0`), contradicting `path_delay_le`. -/
theorem pebblingCMC_ge_of_depthRobust {G : Digraph V} {T : Finset V} {e d : ℕ}
    (hdr : IsDepthRobust G e d) (hreach : ReachesTarget G T) {P : ParallelPebbleSeq V}
    (hP : VisitsTargets G T P) : (e + 1) * d ≤ pebblingCMC P := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  by_contra hlt
  have hlt' : pebblingCMC P < (e + 1) * d := Nat.lt_of_not_ge hlt
  let rounds : Finset ℕ := Finset.Icc 1 P.length
  let residue : ℕ → Fin d := fun t => ⟨t % d, Nat.mod_lt t hd⟩
  have hpart :
      ∑ r : Fin d, ∑ t ∈ rounds.filter (fun t => residue t = r), (pebbleConfig P t).card =
        pebblingCMC P := by
    rw [pebblingCMC_eq_sum_Icc]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hsum_lt :
      ∑ r : Fin d, ∑ t ∈ rounds.filter (fun t => residue t = r), (pebbleConfig P t).card <
        ∑ _ : Fin d, (e + 1) := by
    rw [hpart, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]
    exact hlt'
  obtain ⟨r, -, hr_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  let I : Finset ℕ := rounds.filter fun t => residue t = r
  let S : Finset V := I.biUnion (pebbleConfig P)
  have hS_card : S.card ≤ e := by
    have h1 : S.card ≤ ∑ t ∈ I, (pebbleConfig P t).card := Finset.card_biUnion_le
    change ∑ t ∈ I, (pebbleConfig P t).card < e + 1 at hr_lt
    omega
  obtain ⟨p, hp, hnotS⟩ := hdr S hS_card
  obtain ⟨t, ht1, ht2, hmem_t⟩ := covers_all_of_reachesTarget hP hreach (p ⟨d - 1, by omega⟩)
  have hmod_ne : t % d ≠ r.val := fun hmod =>
    hnotS ⟨d - 1, by omega⟩ (Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, Fin.ext hmod⟩, hmem_t⟩)
  have hrlt : r.val < d := r.isLt
  have ht_mod : t % d < d := Nat.mod_lt t hd
  have ht_div : d * (t / d) + t % d = t := Nat.div_add_mod t d
  have hcheckpoint : ∃ a : ℕ, a ≤ t ∧ t < a + d ∧ pebbleConfig P a ⊆ S := by
    by_cases htr : t < r.val
    · exact ⟨0, Nat.zero_le t, by omega, by simp⟩
    · let q := if r.val < t % d then t / d else t / d - 1
      let a := d * q + r.val
      have ha_bounds : a ≤ t ∧ t < a + d := by
        dsimp only [a, q]
        split_ifs with hgt
        · omega
        · have hq1 : 1 ≤ t / d := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, Nat.mul_zero, zero_add] at ht_div
            omega
          have hmul : d * (t / d - 1) + d = d * (t / d) := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
          omega
      by_cases ha0 : a = 0
      · exact ⟨a, ha_bounds.1, ha_bounds.2, by simp [ha0]⟩
      · have ha_mod : a % d = r.val := by
          rw [show a = d * q + r.val from rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
        have haI : a ∈ I :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext ha_mod⟩
        exact ⟨a, ha_bounds.1, ha_bounds.2, Finset.subset_biUnion_of_mem (pebbleConfig P) haI⟩
  obtain ⟨a, hat, ht_lt, ha_sub⟩ := hcheckpoint
  have hnot_a : ∀ i : Fin d, p i ∉ pebbleConfig P a := fun i hi => hnotS i (ha_sub hi)
  obtain ⟨hdelay, -⟩ := path_delay_le hP.1 (by omega) p hp hat ht2 hnot_a hmem_t
  omega

/-- **Alwen–Blocki Depth-Robustness → `graphCMC` Lower Bound**: on any `(e, d)`-depth-robust
digraph `G`, pebbling a target set `T` reachable from all vertices requires
`graphCMC G T ≥ ((e + 1) * d : ℕ)` in `ℕ∞`. -/
theorem graphCMC_ge_of_depthRobust {G : Digraph V} {T : Finset V} {e d : ℕ}
    (hdr : IsDepthRobust G e d) (hreach : ReachesTarget G T) :
    (((e + 1) * d : ℕ) : ℕ∞) ≤ graphCMC G T :=
  le_graphCMC_iff.mpr fun _ hP =>
    ENat.natCast_le_natCast.mpr (pebblingCMC_ge_of_depthRobust hdr hreach hP.visitsTargets)

/-- On any finite acyclic `(e, d)`-depth-robust DAG `G`, pebbling all sinks of `G` requires
`graphCMC G (sinks G) ≥ ((e + 1) * d : ℕ)` in `ℕ∞`. -/
theorem graphCMC_sinks_ge_of_depthRobust [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : WellFounded G.Adj) {e d : ℕ} (hdr : IsDepthRobust G e d) :
    (((e + 1) * d : ℕ) : ℕ∞) ≤ graphCMC G (sinks G) :=
  graphCMC_ge_of_depthRobust hdr (reachesTarget_sinks_of_wellFounded hG)

end CMCLowerBound

/-! ## Explicit checked instances: complete DAG `K_n^→` vs non-depth-robust graphs -/

section CompleteDAG

/-- The complete DAG (transitive tournament) `K_n^→` on `Fin n`, with a directed edge `u → v`
whenever `u < v`. -/
@[expose] def completeDAG (n : ℕ) : Digraph (Fin n) where
  Adj u v := u < v

instance (n : ℕ) : DecidableRel (completeDAG n).Adj :=
  fun u v => inferInstanceAs (Decidable (u < v))

@[simp] theorem completeDAG_adj {n : ℕ} {u v : Fin n} :
    (completeDAG n).Adj u v ↔ u < v := Iff.rfl

/-- `completeDAG n` is acyclic (`WellFounded`). -/
theorem wellFounded_completeDAG (n : ℕ) : WellFounded (completeDAG n).Adj :=
  Subrelation.wf (r := InvImage (· < ·) Fin.val) (fun h => h) (InvImage.wf _ wellFounded_lt)

/-- The unique sink of `completeDAG (n + 1)` is `Fin.last n`. -/
theorem sinks_completeDAG (n : ℕ) : sinks (completeDAG (n + 1)) = {Fin.last n} := by
  ext v
  simp only [mem_sinks, IsSink, completeDAG_adj, Finset.mem_singleton]
  constructor
  · intro hv
    exact le_antisymm (Fin.le_last v) (not_lt.mp (hv (Fin.last n)))
  · rintro rfl u hu
    exact not_lt_of_ge (Fin.le_last u) hu

/-- Every vertex of `completeDAG (n + 1)` reaches `Fin.last n`. -/
theorem reachesTarget_completeDAG_last (n : ℕ) :
    ReachesTarget (completeDAG (n + 1)) {Fin.last n} := by
  rw [← sinks_completeDAG n]
  exact reachesTarget_sinks_of_wellFounded (wellFounded_completeDAG (n + 1))

/-- The complete DAG `K_n^→` is `(e, d)`-depth-robust whenever `e + d ≤ n`: after deleting at most
`e` vertices, the remaining `≥ d` vertices in increasing order form a directed path. -/
theorem isDepthRobust_completeDAG {n e d : ℕ} (h : e + d ≤ n) :
    IsDepthRobust (completeDAG n) e d := by
  intro S hS
  let rem : Finset (Fin n) := Finset.univ \ S
  have hrem_card : d ≤ rem.card := by
    have hcard : rem.card = n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  let emb : Fin rem.card ↪o Fin n := rem.orderEmbOfFin rfl
  refine ⟨fun i => emb ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i hi
    simp only [completeDAG_adj]
    exact emb.strictMono (Fin.lt_def.mpr (by simp))
  · intro i
    have hmem : emb ⟨i.val, by omega⟩ ∈ rem := Finset.orderEmbOfFin_mem rem rfl _
    exact (Finset.mem_sdiff.mp hmem).2

/-- Explicit quadratic CMC lower bound on `completeDAG (n + 1)`:
`((n + 1) ^ 2 / 4 : ℕ) ≤ graphCMC (completeDAG (n + 1)) {Fin.last n}`. -/
theorem graphCMC_completeDAG_ge_sq_div_four (n : ℕ) :
    (((n + 1) ^ 2 / 4 : ℕ) : ℕ∞) ≤ graphCMC (completeDAG (n + 1)) {Fin.last n} := by
  have hsharp :
      ((((n + 1) / 2 + 1) * ((n + 1) - (n + 1) / 2) : ℕ) : ℕ∞) ≤
        graphCMC (completeDAG (n + 1)) {Fin.last n} :=
    graphCMC_ge_of_depthRobust
      (isDepthRobust_completeDAG (by omega)) (reachesTarget_completeDAG_last n)
  refine le_trans (ENat.natCast_le_natCast.mpr ?_) hsharp
  set m := n + 1
  set k := m / 2
  have hq : m = 2 * k + m % 2 := (Nat.div_add_mod m 2).symm
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have hm : m = 2 * k := by omega
    have hhalf : m - k = k := by omega
    rw [hhalf, sq, hm, show 2 * k * (2 * k) = 4 * (k * k) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · have hm : m = 2 * k + 1 := by omega
    have hhalf : m - k = k + 1 := by omega
    rw [hhalf, sq, hm, show (2 * k + 1) * (2 * k + 1) = 4 * ((k + 1) * k) + 1 by ring,
      show (4 * ((k + 1) * k) + 1) / 4 = (k + 1) * k by omega]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Standard parallel pebbling of `completeDAG (n + 1)`: accumulate `{0}`, `{0, 1}`, …,
`{0, …, n - 1}`, then place `{Fin.last n}` and drop the predecessors. -/
private def completeDAGPebbling (n : ℕ) : ParallelPebbleSeq (Fin (n + 1)) :=
  ((List.finRange n).map fun k => Finset.Iic k.castSucc) ++ [{Fin.last n}]

/-- `completeDAGPebbling n` is a valid parallel pebbling of `{Fin.last n}` on
`completeDAG (n + 1)`. -/
private theorem validParallelPebbling_completeDAGPebbling (n : ℕ) :
    ValidParallelPebbling (completeDAG (n + 1)) {Fin.last n} (completeDAGPebbling n) := by
  let prefixSeq : ParallelPebbleSeq (Fin (n + 1)) :=
    (List.finRange n).map fun k => Finset.Iic k.castSucc
  have hget : ∀ t (ht : t < n),
      pebbleConfig prefixSeq (t + 1) = Finset.Iic (⟨t, by omega⟩ : Fin (n + 1)) := fun t ht => by
    rw [pebbleConfig_succ_eq_getElem _ (by simp [prefixSeq, ht])]
    simp [prefixSeq, Fin.castSucc]
  have hpref : IsValidParallelPebbling (completeDAG (n + 1)) prefixSeq := by
    intro t ht
    rw [List.length_map, List.length_finRange] at ht
    rw [hget t ht]
    intro v hv
    simp only [Finset.mem_Iic, Fin.le_def] at hv
    right
    intro u hu
    rw [completeDAG_adj, Fin.lt_def] at hu
    cases t with
    | zero => omega
    | succ k =>
      rw [hget k (by omega)]
      simp only [Finset.mem_Iic, Fin.le_def]
      omega
  have hlast : ParallelPebbleStep (completeDAG (n + 1)) (finalConfig prefixSeq) {Fin.last n} := by
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    right
    intro u hu
    rw [completeDAG_adj, Fin.lt_def, Fin.val_last] at hu
    cases n with
    | zero => omega
    | succ m =>
      rw [finalConfig, show prefixSeq.length = m + 1 by simp [prefixSeq], hget m (by omega)]
      simp only [Finset.mem_Iic, Fin.le_def]
      omega
  exact ⟨hpref.concat hlast, by simp [completeDAGPebbling, finalConfig]⟩

/-- The cumulative memory complexity of `completeDAGPebbling n` is `n * (n + 1) / 2 + 1`. -/
private theorem pebblingCMC_completeDAGPebbling (n : ℕ) :
    pebblingCMC (completeDAGPebbling n) = n * (n + 1) / 2 + 1 := by
  rw [completeDAGPebbling, pebblingCMC_append]
  have hpref : pebblingCMC ((List.finRange n).map fun k : Fin n => Finset.Iic k.castSucc) =
      n * (n + 1) / 2 := by
    calc pebblingCMC ((List.finRange n).map fun k : Fin n => Finset.Iic k.castSucc)
        = ∑ k : Fin n, (Finset.Iic k.castSucc).card := by
            simp only [pebblingCMC, List.map_map, Function.comp_def]
            exact (Fin.sum_univ_def _).symm
      _ = ∑ k ∈ Finset.range n, (k + 1) := by
            simp only [Fin.card_Iic, Fin.val_castSucc]
            exact Fin.sum_univ_eq_sum_range (fun k => k + 1) n
      _ = ∑ k ∈ Finset.range (n + 1), k := by rw [Finset.sum_range_succ', add_zero]
      _ = n * (n + 1) / 2 := by rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  simp [hpref]

/-- Matching quadratic upper bound
`graphCMC (completeDAG (n + 1)) {Fin.last n} ≤ (n * (n + 1) / 2 + 1 : ℕ)`. -/
theorem graphCMC_completeDAG_le (n : ℕ) :
    graphCMC (completeDAG (n + 1)) {Fin.last n} ≤ ((n * (n + 1) / 2 + 1 : ℕ) : ℕ∞) :=
  (graphCMC_le (validParallelPebbling_completeDAGPebbling n)).trans_eq
    (congrArg Nat.cast (pebblingCMC_completeDAGPebbling n))

/-! ## Failing instances: non-depth-robust graphs -/

/-- The empty-edge digraph `⊥` is never `(e, d)`-depth-robust for `d ≥ 2`. -/
theorem not_isDepthRobust_bot {V : Type*} {e d : ℕ} (hd : 2 ≤ d) :
    ¬ IsDepthRobust (⊥ : Digraph V) e d := by
  intro hdr
  obtain ⟨p, hp, -⟩ := hdr ∅ (by simp)
  exact hp 0 (by omega)

/-- The star digraph `starDigraph n` is never `(e, d)`-depth-robust for `e ≥ 1` and `d ≥ 2`:
deleting the single center vertex `{0}` removes all edges. -/
theorem not_isDepthRobust_starDigraph {n e d : ℕ} (he : 1 ≤ e) (hd : 2 ≤ d) :
    ¬ IsDepthRobust (starDigraph n) e d := by
  intro hdr
  obtain ⟨p, hp, hnot⟩ := hdr {0} (by simpa using he)
  have hadj := hp 0 (by omega)
  have hp0 : p ⟨0, by omega⟩ = 0 := hadj.1
  exact hnot ⟨0, by omega⟩ (Finset.mem_singleton.mpr hp0)

end CompleteDAG

end Cslib.Crypto.MemoryHard
