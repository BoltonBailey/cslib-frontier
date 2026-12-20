/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalAC0
public import CslibFrontier.Foundations.Data.BitString.Graph
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.SmallThreshold
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# `k`-Vertex-Cover in a local AC⁰ class

This module proves the \[OS18\] `k`-Vertex-Cover bullet of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63], the circuit behind the
magnification theorem of [Oliveira and Santhanam, Theorem 33][OliveiraSanthanam2018]: for
`k = (log n) ^ C`, `k`-Vertex-Cover on `n`-vertex graphs, given by their `m = n.choose 2` edge
bits, is in `[1, (log n) ^ (4 C), 1]–AC⁰_d[m ^ (1 + ε_d)]` with `ε_d → 0`. Here one depth
`d = 48 C + 21` serves every `ε`: the number of gates is at most `m ^ (1 + ε)` for all large `m`.

For `C ≥ 1` and `n ≥ 8` the circuit computes Buss's kernel with
target `κ = min ((log₂ n) ^ C) n`, in three layers: the vertices of degree greater than `κ`, the
remaining non-isolated vertices, and for each such vertex its rank among them, all by
`Cslib.Circuits.Boolean.Unbounded.smallThreshold`. It then rejects if there are more than `κ`
vertices of high degree or more than `κ (κ + 1)` remaining ones, and otherwise asks a single oracle
gate about the kernel on `κ (κ + 1)` vertices and the remaining target in unary. The oracle answers
whether such a kernel has a vertex cover of the target size. Smaller graphs are decided by brute
force without oracle gates. At `C = 0`, where `k = 1` and the bullet's locality bound is one, the
circuit has no oracle gate: it tests whether some vertex lies on every edge. Lengths that are not
of the form `n.choose 2` are rejected.

Compared with the source: the logarithm is `Nat.log 2`; the locality bound at length
`m = n.choose 2` is `(log₂ n) ^ (4 C)`, where `n` is recovered from `m` as `√(2 m) + 1`; and the
depth counts every gate, negations included. The size is the number of gates, the measure of
[Oliveira and Santhanam, Section 2][OliveiraSanthanam2018]; no bound on the number of wires is
claimed, and the hash family used here is too large for a near-linear one. The circuits are
nonuniform, and no complexity bound on the oracle is claimed.

Source locators: ECCC TR19-168, Appendix A.2, Proposition 63, fourth bullet (p. 52); ECCC
TR18-139, Section 4.1, Theorem 33 and its proof (pp. 23–25).

## Main definitions

* `Cslib.Complexity.VertexCover.edgeWords`: `k`-Vertex-Cover on edge words.

## Main results

* `Cslib.Complexity.VertexCover.ofFn_mem_edgeWords_iff`: membership of an edge word.
* `Cslib.Complexity.VertexCover.localAC0Class_edgeWords`: `(log₂ n) ^ C`-Vertex-Cover is in
  `[1, (log₂ n) ^ (4 C), 1]–AC⁰_{48 C + 21}[m ^ (1 + o(1))]`.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural
  Problems*][OliveiraSanthanam2018]
-/

public section

namespace Cslib.Complexity.VertexCover

open Filter Finset Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
  Cslib.BitString.Graph

/-- **`k`-Vertex-Cover on edge words** [Oliveira and Santhanam, Definition 32]
[OliveiraSanthanam2018]: the words listing the edge bits of a graph on some number `n` of vertices
(`Cslib.BitString.Graph.graph`) that has a vertex cover of at most `k n` vertices. -/
def edgeWords (k : ℕ → ℕ) : Language Bool :=
  ({w | ∃ (n : ℕ) (x : BitString (edgeCount n)), List.ofFn x = w ∧
    ∃ S : Finset (Fin n), S.card ≤ k n ∧ (BitString.Graph.graph x).IsVertexCover S} :
      Set (List Bool))

/-- The number of vertices is recovered from the number of edge bits. -/
private theorem sqrt_two_mul_edgeCount_add_one {n : ℕ} (hn : n ≠ 0) :
    Nat.sqrt (2 * edgeCount n) + 1 = n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : 2 * edgeCount (j + 1) = j * j + j := by
    rw [edgeCount_eq_choose, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (j + 1)).two_dvd, Nat.add_sub_cancel]
    ring
  rw [Nat.succ_eq_add_one, h, Nat.sqrt_add_eq j (by omega)]

private theorem two_mul_edgeCount_le (s : ℕ) : 2 * edgeCount s ≤ s ^ 2 := by
  rw [edgeCount_eq_choose, Nat.choose_two_right, sq]
  grw [Nat.mul_div_le, Nat.sub_le]

private theorem isVertexCover_empty_of_le_one {n : ℕ} (hn : n ≤ 1) (G : SimpleGraph (Fin n)) :
    G.IsVertexCover (∅ : Finset (Fin n)) :=
  have := Fin.subsingleton_iff_le_one.2 hn
  fun u v h => absurd (Subsingleton.elim u v) h.ne

/-- The word of a graph on `n` vertices is in `k`-Vertex-Cover exactly when the graph has a vertex
cover of at most `k n` vertices. -/
theorem ofFn_mem_edgeWords_iff (k : ℕ → ℕ) {n : ℕ} (x : BitString (edgeCount n)) :
    List.ofFn x ∈ edgeWords k ↔
      ∃ S : Finset (Fin n), S.card ≤ k n ∧ (BitString.Graph.graph x).IsVertexCover S := by
  refine ⟨fun ⟨m, y, h, S, hS, hc⟩ => ?_, fun h => ⟨n, x, rfl, h⟩⟩
  have hlen : edgeCount m = edgeCount n := by simpa using congrArg List.length h
  by_cases hn : n ≤ 1
  · exact ⟨∅, Nat.zero_le _, isVertexCover_empty_of_le_one hn _⟩
  · have hm : m ≠ 0 := by
      rintro rfl
      rw [edgeCount_eq_choose, edgeCount_eq_choose] at hlen
      exact absurd hlen (Nat.choose_pos (by omega)).ne
    obtain rfl : m = n := by
      rw [← sqrt_two_mul_edgeCount_add_one hm, hlen, sqrt_two_mul_edgeCount_add_one (by omega)]
    obtain rfl := List.ofFn_injective h
    exact ⟨S, hS, hc⟩

/-! ### The kernel in a simple graph -/

section Kernel

variable {n : ℕ} (G : SimpleGraph (Fin n)) (κ : ℕ)

open scoped Classical in
/-- The vertices of degree greater than `κ`. -/
private noncomputable def highSet : Finset (Fin n) := {v | κ < #{u | G.Adj v u}}

open scoped Classical in
/-- The vertices of degree at most `κ` with a neighbour of degree at most `κ`. -/
private noncomputable def activeSet : Finset (Fin n) :=
  {v | v ∉ highSet G κ ∧ ∃ u, u ∉ highSet G κ ∧ G.Adj u v}

/-- The number of active vertices before `v`. -/
private noncomputable def rank (v : Fin n) : ℕ := #{u ∈ activeSet G κ | u < v}

/-- Positions `i` and `j` of the kernel are joined when the active vertices of ranks `i` and `j`
are. -/
private def kernelRel (s : ℕ) (i j : Fin s) : Prop :=
  ∃ a ∈ activeSet G κ, ∃ b ∈ activeSet G κ, rank G κ a = i ∧ rank G κ b = j ∧ G.Adj a b

private theorem kernelRel_comm {s : ℕ} (i j : Fin s) : kernelRel G κ s i j ↔ kernelRel G κ s j i :=
  ⟨fun ⟨a, ha, b, hb, hi, hj, h⟩ => ⟨b, hb, a, ha, hj, hi, h.symm⟩,
    fun ⟨a, ha, b, hb, hj, hi, h⟩ => ⟨b, hb, a, ha, hi, hj, h.symm⟩⟩

/-- The kernel graph on `s` vertices. -/
private def kernelGraph (s : ℕ) : SimpleGraph (Fin s) := SimpleGraph.fromRel (kernelRel G κ s)

private theorem kernelGraph_adj {s : ℕ} {i j : Fin s} :
    (kernelGraph G κ s).Adj i j ↔ i ≠ j ∧ kernelRel G κ s i j := by
  rw [kernelGraph, SimpleGraph.fromRel_adj, kernelRel_comm G κ j i, or_self]

private theorem rank_lt {a : Fin n} (ha : a ∈ activeSet G κ) : rank G κ a < #(activeSet G κ) :=
  card_lt_card (filter_ssubset.2 ⟨a, ha, lt_irrefl a⟩)

/-- Buss's reduction in the graph: a cover of at most `κ` vertices exists exactly when few
vertices have high degree, few remaining ones are non-isolated, and the kernel has a cover of the
remaining target. -/
private theorem exists_isVertexCover_iff_kernel :
    (∃ S : Finset (Fin n), S.card ≤ κ ∧ G.IsVertexCover S) ↔
      #(highSet G κ) ≤ κ ∧ #(activeSet G κ) ≤ κ * (κ + 1) ∧
        ∃ S : Finset (Fin (κ * (κ + 1))),
          S.card ≤ κ - #(highSet G κ) ∧ (kernelGraph G κ (κ * (κ + 1))).IsVertexCover S := by
  classical
  have hinj : Set.InjOn (rank G κ) (activeSet G κ) :=
    StrictMonoOn.injOn fun a ha _ _ hab => card_lt_card <|
      (ssubset_iff_of_subset fun _ hu =>
        mem_filter.2 ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2.trans hab⟩).2
        ⟨a, mem_filter.2 ⟨ha, hab⟩, by simp⟩
  constructor
  · rintro ⟨S, hS, hc⟩
    have hHS : highSet G κ ⊆ S := fun v hv => by_contra fun hvS => by
      have := (card_le_card (s := {u | G.Adj v u}) (t := S) fun u hu =>
        (hc (by simpa using hu)).resolve_left hvS).trans hS
      simp only [highSet, mem_filter, mem_univ, true_and] at hv
      omega
    set T := S \ highSet G κ
    have hTs : #T + #(highSet G κ) = #S := card_sdiff_add_card_eq_card hHS
    have hH : #(highSet G κ) ≤ κ := (card_le_card hHS).trans hS
    have hsub : activeSet G κ ⊆ T ∪ T.biUnion fun u => {w | G.Adj u w} := fun v hv => by
      obtain ⟨hvH, u, huH, huv⟩ := (mem_filter.1 hv).2
      rcases hc huv with huS | hvS
      · exact mem_union_right _ (mem_biUnion.2 ⟨u, mem_sdiff.2 ⟨huS, huH⟩, by simp [huv]⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨hvS, hvH⟩)
    have hA : #(activeSet G κ) ≤ κ * (κ + 1) := by
      have h1 : #(activeSet G κ) ≤ #T + ∑ u ∈ T, #{w | G.Adj u w} := by
        grw [hsub, card_union_le, card_biUnion_le]
      have h2 : ∑ u ∈ T, #{w | G.Adj u w} ≤ #T * κ :=
        (sum_le_card_nsmul _ _ κ fun u hu => by
          simpa [highSet, not_lt] using (mem_sdiff.1 hu).2).trans_eq (smul_eq_mul _ _)
      nlinarith
    set S' : Finset (Fin (κ * (κ + 1))) := (T ∩ activeSet G κ).attach.image fun a =>
      ⟨rank G κ a.val, (rank_lt G κ (mem_inter.1 a.property).2).trans_le hA⟩
    refine ⟨hH, hA, S', ?_, fun i j hij => ?_⟩
    · have : #S' ≤ #T := card_image_le.trans (card_attach.trans_le (card_le_card inter_subset_left))
      omega
    · obtain ⟨-, a, ha, b, hb, hi, hj, hab⟩ := (kernelGraph_adj G κ).1 hij
      have hmem {u} (hu : u ∈ activeSet G κ) (huS : u ∈ S) {k : Fin (κ * (κ + 1))}
          (hk : rank G κ u = k) : k ∈ S' :=
        mem_image.2 ⟨⟨u, mem_inter.2 ⟨mem_sdiff.2 ⟨huS, (mem_filter.1 hu).2.1⟩, hu⟩⟩,
          mem_attach _ _, Fin.ext hk⟩
      exact (hc hab).imp (hmem ha · hi) (hmem hb · hj)
  · rintro ⟨hH, hA, S', hS', hc'⟩
    set T := {a ∈ activeSet G κ | ∃ i ∈ S', rank G κ a = i.val}
    have hT : #T ≤ #S' :=
      (card_le_card_of_injOn (t := S'.image Fin.val) (rank G κ)
        (fun _ ha => (mem_filter.1 ha).2.elim fun _ ⟨hi, heq⟩ => heq ▸ mem_image_of_mem Fin.val hi)
        (hinj.mono (filter_subset _ _))).trans card_image_le
    refine ⟨highSet G κ ∪ T, (card_union_le _ _).trans (by omega), fun a b hab => ?_⟩
    by_cases haH : a ∈ highSet G κ
    · exact Or.inl (mem_union_left _ haH)
    by_cases hbH : b ∈ highSet G κ
    · exact Or.inr (mem_union_left _ hbH)
    have ha : a ∈ activeSet G κ := mem_filter.2 ⟨mem_univ _, haH, b, hbH, hab.symm⟩
    have hb : b ∈ activeSet G κ := mem_filter.2 ⟨mem_univ _, hbH, a, haH, hab⟩
    exact (hc' ((kernelGraph_adj G κ).2
      ⟨fun h => hab.ne (hinj ha hb (congrArg Fin.val h)), a, ha, b, hb, rfl, rfl, hab⟩)).imp
      (fun hi => mem_union_right _ (mem_filter.2 ⟨ha, ⟨rank G κ a, (rank_lt G κ ha).trans_le hA⟩,
        hi, rfl⟩))
      (fun hj => mem_union_right _ (mem_filter.2 ⟨hb, ⟨rank G κ b, (rank_lt G κ hb).trans_le hA⟩,
        hj, rfl⟩))

end Kernel

/-! ### The oracle -/

/-- The number `k ≤ κ` in unary on `κ` bits. -/
private def unaryBits (κ k : ℕ) : List Bool := List.ofFn fun r : Fin κ => decide (r.val < k)

/-- The oracle: the edge bits of a graph on `κ (κ + 1)` vertices followed by a target `k ≤ κ` in
unary on `κ` bits, for the graphs with a vertex cover of at most `k` vertices. -/
private def kernelOracle : Language Bool :=
  ({w | ∃ (κ k : ℕ) (y : BitString (edgeCount (κ * (κ + 1)))), k ≤ κ ∧
    w = List.ofFn y ++ unaryBits κ k ∧
      ∃ S : Finset (Fin (κ * (κ + 1))), S.card ≤ k ∧ (BitString.Graph.graph y).IsVertexCover S} :
    Set (List Bool))

private theorem mem_kernelOracle_iff {κ k : ℕ} (hk : k ≤ κ)
    (y : BitString (edgeCount (κ * (κ + 1)))) :
    List.ofFn y ++ unaryBits κ k ∈ kernelOracle ↔
      ∃ S : Finset (Fin (κ * (κ + 1))), S.card ≤ k ∧ (BitString.Graph.graph y).IsVertexCover S := by
  refine ⟨fun ⟨κ', k', y', hk', h, hS⟩ => ?_, fun h => ⟨κ, k, y, hk, rfl, h⟩⟩
  have hmono : StrictMono fun κ => edgeCount (κ * (κ + 1)) + κ := fun a b hab => by
    have : edgeCount (a * (a + 1)) ≤ edgeCount (b * (b + 1)) := by
      rw [edgeCount_eq_choose, edgeCount_eq_choose]
      exact Nat.choose_le_choose 2 (by gcongr)
    dsimp only
    omega
  obtain rfl : κ = κ' := hmono.injective (by simpa [unaryBits] using congrArg List.length h)
  obtain ⟨hy, hu⟩ := List.append_inj h (by simp)
  obtain rfl := List.ofFn_injective hy
  obtain rfl : k = k' := by
    by_contra hne
    have : min k k' < k ↔ min k k' < k' :=
      decide_eq_decide.1 (congrFun (List.ofFn_injective hu) ⟨min k k', by omega⟩)
    omega
  exact hS

/-! ### The circuit -/

/-- The input carrying the edge between two distinct vertices. -/
private noncomputable def edgeWire {n : ℕ} {u v : Fin n} (h : u ≠ v) : Fin (edgeCount n) :=
  edgeEquiv n (BitString.Graph.edge h)

private theorem adj_iff_edgeWire {n : ℕ} (x : BitString (edgeCount n)) {u v : Fin n} (h : u ≠ v) :
    (BitString.Graph.graph x).Adj u v ↔ x (edgeWire h) = true :=
  graph_adj h

section Formulas

variable {n N : ℕ} (κ g L : ℕ) (e : ∀ u v : Fin n, u ≠ v → Fin N) (α γ : Fin n → Fin N)

/-- Whether `v` has degree greater than `κ`. -/
private noncomputable def highF (v : Fin n) : Formula Unbounded.signature N :=
  smallThreshold (κ + 1) g L fun u : {u : Fin n // u ≠ v} => e v u.val u.property.symm

/-- Whether `v` has degree at most `κ` and a neighbour of degree at most `κ`. -/
private noncomputable def activeF (v : Fin n) : Formula Unbounded.signature N :=
  .gate (.and 2) ![.gate .not ![.input (α v)],
    orOver univ fun u : {u : Fin n // u ≠ v} =>
      .gate (.and 2) ![.gate .not ![.input (α u.val)], .input (e u.val v u.property)]]

/-- Whether `v` is active with exactly `i` active vertices before it. -/
private noncomputable def selF (v : Fin n) (i : ℕ) : Formula Unbounded.signature N :=
  .gate (.and 3) ![.input (γ v), smallThreshold i g L fun u : {u : Fin n // u < v} => γ u.val,
    .gate .not ![smallThreshold (i + 1) g L fun u : {u : Fin n // u < v} => γ u.val]]

/-- Whether the active vertices of ranks `p.fst` and `p.snd` are joined. -/
private noncomputable def bitF {s : ℕ} (sel : Fin n → Fin s → Fin N) (p : Fin s × Fin s) :
    Formula Unbounded.signature N :=
  orOver univ fun q : {q : Fin n × Fin n // q.fst ≠ q.snd} => .gate (.and 3)
    ![.input (sel q.val.fst p.fst), .input (sel q.val.snd p.snd),
      .input (e q.val.fst q.val.snd q.property)]

/-- Whether the remaining target `κ - #high` exceeds `r`. -/
private noncomputable def paramF (r : ℕ) : Formula Unbounded.signature N :=
  .gate .not ![smallThreshold (κ - r) g L α]

/-- The output: the two rejection tests and one oracle gate on the kernel and its target. -/
private noncomputable def outputF (sel : Fin n → Fin (κ * (κ + 1)) → Fin N) :
    Formula Unbounded.extSignature N :=
  .gate (.ac (.and 3)) ![
    .gate (.ac .not) ![(smallThreshold (κ + 1) g L α).mapOp toExt],
    .gate (.ac .not) ![(smallThreshold (κ * (κ + 1) + 1) g L γ).mapOp toExt],
    .gate (.gate (edgeCount (κ * (κ + 1)) + κ)) (Fin.append
      (fun i => (bitF e sel (Quot.out ((edgeEquiv _).symm i).val)).mapOp toExt)
      fun r : Fin κ => (paramF κ g L α r.val).mapOp toExt)]

end Formulas

/-- The inputs followed by the values of the formulas `f`. -/
private noncomputable def layer {m p : ℕ} (f : Fin p → Formula Unbounded.signature m) :
    Circuit Unbounded.signature m (m + p) :=
  (Circuit.wiring _ id).append (Circuit.pi fun j => (f j).toCircuit)

/-- The three layers: high degrees, active vertices, and ranks. -/
private noncomputable def prefixCircuit (n κ g L : ℕ) : Circuit Unbounded.signature (edgeCount n)
    (edgeCount n + n + n + n * (κ * (κ + 1))) :=
  (layer fun k : Fin (n * (κ * (κ + 1))) => selF g L (Fin.natAdd (edgeCount n + n))
      (finProdFinEquiv.symm k).fst (finProdFinEquiv.symm k).snd.val).comp
    ((layer fun v => activeF (fun _ _ h => Fin.castAdd n (edgeWire h))
        (Fin.natAdd (edgeCount n)) v).comp
      (layer fun v => highF κ g L (fun _ _ h => edgeWire h) v))

/-- The kernelization circuit with its single oracle gate. -/
private noncomputable def kernelCircuit (n κ g L : ℕ) :
    Circuit Unbounded.extSignature (edgeCount n) 1 :=
  (outputF κ g L (fun _ _ h => Fin.castAdd _ (Fin.castAdd n (Fin.castAdd n (edgeWire h))))
    (fun v => Fin.castAdd _ (Fin.castAdd n (Fin.natAdd (edgeCount n) v)))
    (fun v => Fin.castAdd _ (Fin.natAdd (edgeCount n + n) v))
    fun v i => Fin.natAdd (edgeCount n + n + n) (finProdFinEquiv (v, i))).toCircuit.comp
    ((prefixCircuit n κ g L).mapOp toExt)

/-! ### What the circuit computes -/

section Semantics

variable {n N κ g L : ℕ} {x : BitString (edgeCount n)} {y : Fin N → Bool}
  {e : ∀ u v : Fin n, u ≠ v → Fin N} {α γ : Fin n → Fin N}

private theorem eval_highF (hg : 2 * (κ + 1) ^ 2 + 2 ≤ g ^ L)
    (he : ∀ u v h, y (e u v h) = x (edgeWire h)) (v : Fin n) :
    (highF κ g L e v).eval Unbounded.interpretation y = true ↔
      v ∈ highSet (BitString.Graph.graph x) κ := by
  classical
  rw [highF, eval_smallThreshold_eq_true_iff hg, highSet, mem_filter, and_iff_right (mem_univ _),
    ← Nat.succ_le_iff, ← card_map (Function.Embedding.subtype _)]
  refine Eq.to_iff (congrArg (κ + 1 ≤ #·) (Finset.ext fun u => ?_))
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, he]
  exact ⟨fun ⟨⟨_, hu⟩, h, rfl⟩ => (adj_iff_edgeWire x hu.symm).2 h,
    fun h => ⟨⟨u, h.ne'⟩, (adj_iff_edgeWire x h.ne).1 h, rfl⟩⟩

private theorem eval_activeF (he : ∀ u v h, y (e u v h) = x (edgeWire h))
    (hα : ∀ v, y (α v) = true ↔ v ∈ highSet (BitString.Graph.graph x) κ) (v : Fin n) :
    (activeF e α v).eval Unbounded.interpretation y = true ↔
      v ∈ activeSet (BitString.Graph.graph x) κ := by
  classical
  simp only [activeF, Formula.eval_gate, interpretation_and, interpretation_not, decide_eq_true_eq,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Formula.eval_input,
    Bool.not_eq_true', ← Bool.not_eq_true, hα, eval_orOver_eq_true_iff, mem_univ, true_and,
    activeSet, mem_filter]
  refine and_congr_right fun _ =>
    ⟨fun ⟨⟨u, hu⟩, h, hx⟩ => ⟨u, h, (adj_iff_edgeWire x hu).2 (he u v hu ▸ hx)⟩,
     fun ⟨u, h, hadj⟩ =>
       ⟨⟨u, hadj.ne⟩, h, (he u v hadj.ne).trans ((adj_iff_edgeWire x hadj.ne).1 hadj)⟩⟩

private theorem eval_selF {i : ℕ} (hg : 2 * (i + 1) ^ 2 + 2 ≤ g ^ L)
    (hγ : ∀ v, y (γ v) = true ↔ v ∈ activeSet (BitString.Graph.graph x) κ) (v : Fin n) :
    (selF g L γ v i).eval Unbounded.interpretation y = true ↔
      v ∈ activeSet (BitString.Graph.graph x) κ ∧ rank (BitString.Graph.graph x) κ v = i := by
  have hcount : #{u : {u : Fin n // u < v} | y (γ u.val) = true} =
      rank (BitString.Graph.graph x) κ v := by
    rw [rank, ← card_map (Function.Embedding.subtype _)]
    congr 1
    ext u
    simp [hγ, and_comm]
  simp only [selF, Formula.eval_gate, interpretation_and, interpretation_not, decide_eq_true_eq,
    Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Formula.eval_input,
    IsEmpty.forall_iff, and_true, Bool.not_eq_true', ← Bool.not_eq_true,
    eval_smallThreshold_eq_true_iff (t := i)
      (by nlinarith [show (i + 1) ^ 2 = i ^ 2 + 2 * i + 1 by ring]),
    eval_smallThreshold_eq_true_iff hg, hcount]
  rw [hγ]
  exact and_congr_right fun _ => by omega

private theorem eval_bitF {s : ℕ} {sel : Fin n → Fin s → Fin N}
    (he : ∀ u v h, y (e u v h) = x (edgeWire h))
    (hsel : ∀ v i, y (sel v i) = true ↔ v ∈ activeSet (BitString.Graph.graph x) κ ∧
      rank (BitString.Graph.graph x) κ v = i.val) (p : Fin s × Fin s) :
    (bitF e sel p).eval Unbounded.interpretation y = true ↔
      kernelRel (BitString.Graph.graph x) κ s p.fst p.snd := by
  simp only [bitF, eval_orOver_eq_true_iff, mem_univ, true_and, Formula.eval_gate,
    interpretation_and, decide_eq_true_eq, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Formula.eval_input, IsEmpty.forall_iff, and_true, hsel, he]
  exact ⟨fun ⟨⟨⟨a, b⟩, h⟩, ⟨ha, hi⟩, ⟨hb, hj⟩, hx⟩ =>
      ⟨a, ha, b, hb, hi, hj, (adj_iff_edgeWire x h).2 hx⟩,
    fun ⟨a, ha, b, hb, hi, hj, hab⟩ =>
      ⟨⟨(a, b), hab.ne⟩, ⟨ha, hi⟩, ⟨hb, hj⟩, (adj_iff_edgeWire x hab.ne).1 hab⟩⟩

private theorem graph_eq_kernelGraph {s : ℕ} (K : BitString (edgeCount s))
    (hK : ∀ i, K i = true ↔ kernelRel (BitString.Graph.graph x) κ s
      (Quot.out ((edgeEquiv s).symm i).val).fst (Quot.out ((edgeEquiv s).symm i).val).snd) :
    BitString.Graph.graph K = kernelGraph (BitString.Graph.graph x) κ s := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp
  rw [graph_adj h, hK, kernelGraph_adj, and_iff_right h, Equiv.symm_apply_apply]
  have hout : s((Quot.out (BitString.Graph.edge h).val).fst,
      (Quot.out (BitString.Graph.edge h).val).snd) = s(i, j) :=
    Quot.out_eq (BitString.Graph.edge h).val
  rcases Sym2.eq_iff.1 hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, kernelRel_comm]

/-- The three layers hold the edge bits, the high degrees, the active vertices and their
ranks. -/
private theorem eval_prefixCircuit (hthr : ∀ t ≤ κ * (κ + 1) + 1, 2 * t ^ 2 + 2 ≤ g ^ L) :
    let y := (prefixCircuit n κ g L).eval Unbounded.interpretation x
    (∀ (u v : Fin n) (h : u ≠ v),
      y (Fin.castAdd _ (Fin.castAdd n (Fin.castAdd n (edgeWire h)))) = x (edgeWire h)) ∧
    (∀ v, y (Fin.castAdd _ (Fin.castAdd n (Fin.natAdd (edgeCount n) v))) = true ↔
      v ∈ highSet (BitString.Graph.graph x) κ) ∧
    (∀ v, y (Fin.castAdd _ (Fin.natAdd (edgeCount n + n) v)) = true ↔
      v ∈ activeSet (BitString.Graph.graph x) κ) ∧
    ∀ (v : Fin n) (i : Fin (κ * (κ + 1))),
      y (Fin.natAdd (edgeCount n + n + n) (finProdFinEquiv (v, i))) = true ↔
        v ∈ activeSet (BitString.Graph.graph x) κ ∧
          rank (BitString.Graph.graph x) κ v = i.val := by
  have hα₁ (v : Fin n) : ((layer fun v => highF κ g L (fun _ _ h => edgeWire h) v).eval
      Unbounded.interpretation x) (Fin.natAdd (edgeCount n) v) = true ↔
      v ∈ highSet (BitString.Graph.graph x) κ := by
    simpa only [layer, circuit_simps] using eval_highF (hthr _ (by nlinarith)) (fun _ _ _ => rfl) v
  have hγ₂ (v : Fin n) : (((layer fun v => activeF (fun _ _ h => Fin.castAdd n (edgeWire h))
      (Fin.natAdd (edgeCount n)) v).comp
      (layer fun v => highF κ g L (fun _ _ h => edgeWire h) v)).eval
      Unbounded.interpretation x) (Fin.natAdd (edgeCount n + n) v) = true ↔
      v ∈ activeSet (BitString.Graph.graph x) κ := by
    simpa only [layer, circuit_simps] using
      eval_activeF (fun _ _ _ => by simp only [layer, circuit_simps, id_eq]) hα₁ v
  exact ⟨fun _ _ _ => by simp only [prefixCircuit, layer, circuit_simps, id_eq],
    fun v => by simpa only [prefixCircuit, layer, circuit_simps, id_eq] using hα₁ v,
    fun v => by simpa only [prefixCircuit, layer, circuit_simps, id_eq] using hγ₂ v,
    fun v i => by
      simpa only [prefixCircuit, layer, circuit_simps, Equiv.symm_apply_apply] using
        eval_selF (hthr (i.val + 1) (by omega)) hγ₂ v⟩

private theorem eval_kernelCircuit (hg : 2 * (κ * (κ + 1) + 1) ^ 2 + 2 ≤ g ^ L) :
    (kernelCircuit n κ g L).eval (extInterpretation kernelOracle.slice) x 0 = true ↔
      ∃ S : Finset (Fin n), S.card ≤ κ ∧ (BitString.Graph.graph x).IsVertexCover S := by
  have hthr (t : ℕ) (ht : t ≤ κ * (κ + 1) + 1) : 2 * t ^ 2 + 2 ≤ g ^ L :=
    le_trans (by gcongr) hg
  rw [kernelCircuit, Circuit.eval_comp, Formula.eval_toCircuit,
    Circuit.eval_mapOp (I := Unbounded.interpretation)
      (J := extInterpretation kernelOracle.slice), exists_isVertexCover_iff_kernel]
  obtain ⟨he, hα, hγ, hsel⟩ := eval_prefixCircuit (x := x) hthr
  set y := (prefixCircuit n κ g L).eval Unbounded.interpretation x
  have hnot {W : Fin n → Fin (edgeCount n + n + n + n * (κ * (κ + 1)))} {A : Finset (Fin n)}
      (h : ∀ v, y (W v) = true ↔ v ∈ A) {t : ℕ} (ht : t ≤ κ * (κ + 1) + 1) :
      (!(smallThreshold t g L W).eval Unbounded.interpretation y) = true ↔ #A < t := by
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, eval_smallThreshold_eq_true_iff (hthr t ht),
      not_le, h, filter_mem_eq_inter, univ_inter]
  simp only [outputF, Formula.eval_gate, extInterpretation_ac, extInterpretation_gate,
    interpretation_and, interpretation_not, decide_eq_true_eq, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true,
    Formula.eval_mapOp (I := Unbounded.interpretation) (J := extInterpretation kernelOracle.slice),
    hnot hα (show κ + 1 ≤ κ * (κ + 1) + 1 by nlinarith), hnot hγ le_rfl, Nat.lt_succ_iff,
    Language.slice_eq_true_iff]
  refine and_congr_right fun hh => and_congr_right fun _ => ?_
  have hword {a : ℕ} (u : Fin a → Formula Unbounded.signature _) :
      (List.ofFn fun i => (Fin.append (fun j => (u j).mapOp toExt)
        (fun r : Fin κ => (paramF κ g L
          (fun v => Fin.castAdd _ (Fin.castAdd n (Fin.natAdd (edgeCount n) v))) r.val).mapOp toExt)
        i).eval (extInterpretation kernelOracle.slice) y) =
      List.ofFn (fun j => (u j).eval Unbounded.interpretation y) ++
        unaryBits κ (κ - #(highSet (BitString.Graph.graph x) κ)) := by
    rw [unaryBits, ← List.ofFn_fin_append]
    refine congrArg List.ofFn (funext (Fin.addCases
      (fun _ => by simp only [Fin.append_left, Formula.eval_mapOp (I := Unbounded.interpretation)])
      (fun r => ?_)))
    simp only [Fin.append_right, Formula.eval_mapOp (I := Unbounded.interpretation), paramF,
      Formula.eval_gate, interpretation_not, Matrix.cons_val_zero]
    rw [Bool.eq_iff_iff, hnot hα ((Nat.sub_le _ _).trans (by nlinarith)), decide_eq_true_eq]
    omega
  rw [hword, mem_kernelOracle_iff (Nat.sub_le _ _),
    graph_eq_kernelGraph _ fun i => eval_bitF he hsel _]

end Semantics

/-! ### The resources of the circuit -/

attribute [local circuit_bound] depth_smallThreshold_le depth_orOver_le depth_andOver_le

private theorem sup_univ_fin_three (f : Fin 3 → ℕ) :
    univ.sup f = max (f 0) (max (f 1) (f 2)) := by
  simp [Fin.univ_succ]

@[local circuit_bound]
private theorem depth_mapOp_toExt {N : ℕ} (F : Formula Unbounded.signature N) :
    (F.mapOp toExt).depth = F.depth := by
  rw [← Formula.depthWith_one, Formula.depthWith_mapOp,
    show (1 : Unbounded.ExtOp → ℕ) ∘ toExt = 1 from rfl, Formula.depthWith_one]

private theorem cost_mapOp_toExt {N : ℕ} (w : Unbounded.ExtOp → ℕ) (hw : ∀ op, w (.ac op) = 0)
    (F : Formula Unbounded.signature N) : (F.mapOp toExt).cost w = 0 := by
  induction F with
  | input => rfl
  | gate op _ ih =>
    simp only [Formula.mapOp_gate, Formula.cost_gate, ih, sum_const_zero, zero_add]
    exact hw op

private theorem depthWith_mapOp_toExt {N : ℕ} (w : Unbounded.ExtOp → ℕ)
    (hw : ∀ op, w (.ac op) = 0) (F : Formula Unbounded.signature N) :
    (F.mapOp toExt).depthWith w = 0 := by
  induction F with
  | input => rfl
  | gate op _ ih =>
    rw [Formula.mapOp_gate, Formula.depthWith_gate]
    exact Nat.add_eq_zero_iff.2 ⟨Nat.le_zero.1 (Finset.sup_le fun _ _ => (ih _).le), hw op⟩

private theorem gateArity_le_of_cost_eq_zero {m ℓ : ℕ} {c : Circuit Unbounded.extSignature m 1}
    (h : c.program.cost (fun op => if op.gateArity ≤ ℓ then 0 else 1) = 0) (k : Fin c.size) :
    (c.program.lines k).op.gateArity ≤ ℓ := by
  rw [Program.cost_eq_sum, sum_eq_zero_iff] at h
  by_contra hk
  simpa [hk] using h k (mem_univ _)

private theorem cost_kernelCircuit (n κ g L : ℕ) (w : Unbounded.ExtOp → ℕ)
    (hw : ∀ op, w (.ac op) = 0) :
    (kernelCircuit n κ g L).program.cost w = w (.gate (edgeCount (κ * (κ + 1)) + κ)) := by
  have h₀ : ((prefixCircuit n κ g L).mapOp toExt).program.cost w = 0 :=
    (Program.cost_mapOp _ _).trans <|
      (congrArg _ (funext hw)).trans <| (Program.cost_const _ _).trans (Nat.zero_mul _)
  rw [kernelCircuit, Circuit.cost_program_comp, h₀, zero_add]
  simp only [circuit_simps, outputF, hw, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.sum_univ_add, cost_mapOp_toExt w hw,
    sum_const_zero, add_zero, zero_add]

private theorem depthWith_kernelCircuit_le (n κ g L : ℕ) :
    (kernelCircuit n κ g L).depthWith Unbounded.ExtOp.gateWeight ≤ 1 := by
  have h₀ : ((prefixCircuit n κ g L).mapOp toExt).depthWith Unbounded.ExtOp.gateWeight = 0 := by
    rw [Circuit.depthWith_mapOp,
      show Unbounded.ExtOp.gateWeight ∘ toExt = 0 from funext fun _ => rfl, Circuit.depthWith_zero]
  have hmap : ∀ {N : ℕ} (F : Formula Unbounded.signature N),
      (F.mapOp toExt).depthWith Unbounded.ExtOp.gateWeight = 0 :=
    depthWith_mapOp_toExt _ fun _ => rfl
  have happ : ∀ {N a b : ℕ} (u : Fin a → Formula Unbounded.signature N)
      (v : Fin b → Formula Unbounded.signature N) (i : Fin (a + b)),
      (Fin.append (fun j => (u j).mapOp toExt) (fun j => (v j).mapOp toExt) i).depthWith
        Unbounded.ExtOp.gateWeight = 0 := fun _ _ =>
    Fin.addCases (fun _ => by simpa using hmap _) (fun _ => by simpa using hmap _)
  circuit_bound [kernelCircuit, outputF, Unbounded.ExtOp.gateWeight, sup_univ_fin_three,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

@[local circuit_bound]
private theorem depth_activeF_le {n N : ℕ} (e : ∀ u v : Fin n, u ≠ v → Fin N) (α : Fin n → Fin N)
    (v : Fin n) : (activeF e α v).depth ≤ 4 := by
  circuit_bound [activeF]

@[local circuit_bound]
private theorem depth_selF_le {n N : ℕ} (g L : ℕ) (γ : Fin n → Fin N) (v : Fin n) (i : ℕ) :
    (selF g L γ v i).depth ≤ 2 * L + 4 := by
  circuit_bound [selF, sup_univ_fin_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

@[local circuit_bound]
private theorem depth_outputF_le {n N : ℕ} (κ g L : ℕ) (e : ∀ u v : Fin n, u ≠ v → Fin N)
    (α γ : Fin n → Fin N) (sel : Fin n → Fin (κ * (κ + 1)) → Fin N) :
    (outputF κ g L e α γ sel).depth ≤ 2 * L + 5 := by
  have harg : ∀ i : Fin (edgeCount (κ * (κ + 1)) + κ), (Fin.append
      (fun i => (bitF e sel (Quot.out ((edgeEquiv _).symm i).val)).mapOp toExt)
      (fun r : Fin κ => (paramF κ g L α r.val).mapOp toExt) i).depth ≤ 2 * L + 3 :=
    Fin.addCases
      (fun _ => by circuit_bound [bitF, sup_univ_fin_three,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])
      (fun _ => by circuit_bound [paramF])
  circuit_bound [outputF, sup_univ_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]

private theorem depth_kernelCircuit_le (n κ g L : ℕ) :
    (kernelCircuit n κ g L).depth ≤ 6 * L + 15 := by
  circuit_bound [kernelCircuit, prefixCircuit, layer, highF]

/-- The number of gates of a threshold of the circuit. -/
private theorem size_threshold_le {n N s g L t : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ n) (ht : t ≤ s + 1) (W : ι → Fin N) :
    (smallThreshold t g L W).size ≤
      5 * ((s + 1) ^ 2 * (n + 1) * ((s + 2) ^ g * (g + 2)) ^ L) := by
  have ht' : t + 1 ≤ s + 2 := by omega
  have h1 : 1 ≤ (s + 1) ^ 2 * (n + 1) * ((s + 2) ^ g * (g + 2)) ^ L :=
    Nat.one_le_of_lt (by positivity)
  have h2 : (2 * t ^ 2 + 2) * (Fintype.card ι + 1) * ((t + 1) ^ g * (g + 2)) ^ L ≤
      4 * (s + 1) ^ 2 * (n + 1) * ((s + 2) ^ g * (g + 2)) ^ L := by
    gcongr
    nlinarith
  have := size_smallThreshold_le t g L W
  linarith [show 4 * (s + 1) ^ 2 * (n + 1) * ((s + 2) ^ g * (g + 2)) ^ L =
    4 * ((s + 1) ^ 2 * (n + 1) * ((s + 2) ^ g * (g + 2)) ^ L) by ring]

private theorem size_kernelCircuit_le (n κ g L : ℕ) :
    (kernelCircuit n κ g L).size ≤ 28 * (κ * (κ + 1) + 1) ^ 3 * (n + 1) ^ 2 *
      ((κ * (κ + 1) + 2) ^ g * (g + 2)) ^ L := by
  set s := κ * (κ + 1) with hs
  set τ := ((s + 2) ^ g * (g + 2)) ^ L
  set X := (s + 1) ^ 2 * (n + 1) * τ
  have hτ : 1 ≤ τ := Nat.one_le_of_lt (by positivity)
  have hκs : κ ≤ s := by nlinarith
  have hsub {N t : ℕ} {p : Fin n → Prop} [DecidablePred p] (ht : t ≤ s + 1)
      (W : {u : Fin n // p u} → Fin N) : (smallThreshold t g L W).size ≤ 5 * X :=
    size_threshold_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) ht W
  have hall {N t : ℕ} (ht : t ≤ s + 1) (W : Fin n → Fin N) :
      (smallThreshold t g L W).size ≤ 5 * X := size_threshold_le (Fintype.card_fin n).le ht W
  have hhigh (v : Fin n) : (highF κ g L (fun _ _ h => edgeWire h) v).size ≤ 5 * X :=
    hsub (by omega) _
  have hactive {N : ℕ} (e : ∀ u v : Fin n, u ≠ v → Fin N) (α : Fin n → Fin N) (v : Fin n) :
      (activeF e α v).size ≤ 2 * n + 3 := by
    have : Fintype.card {u : Fin n // u ≠ v} ≤ n :=
      (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
    simp only [activeF, size_orOver, circuit_simps]
    omega
  have hselect {N : ℕ} (γ : Fin n → Fin N) (v : Fin n) (i : Fin s) :
      (selF g L γ v i.val).size ≤ 10 * X + 2 := by
    have := hsub (t := i.val) (by omega) fun u : {u : Fin n // u < v} => γ u.val
    have := hsub (t := i.val + 1) (by omega) fun u : {u : Fin n // u < v} => γ u.val
    circuit_bound [selF, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  have hbit {N : ℕ} (e : ∀ u v : Fin n, u ≠ v → Fin N) (sel : Fin n → Fin s → Fin N)
      (p : Fin s × Fin s) : (bitF e sel p).size ≤ n * n + 1 := by
    simp [bitF, size_orOver, Fin.sum_univ_three]
  have hparam {N : ℕ} (α : Fin n → Fin N) (r : Fin κ) :
      (paramF κ g L α r.val).size ≤ 5 * X + 1 := by
    have := hall (t := κ - r.val) (by omega) α
    simpa [paramF] using this
  have hα : ∀ {N : ℕ} (α : Fin n → Fin N), (smallThreshold (κ + 1) g L α).size ≤ 5 * X :=
    fun α => hall (by omega) α
  have hγ : ∀ {N : ℕ} (γ : Fin n → Fin N), (smallThreshold (s + 1) g L γ).size ≤ 5 * X :=
    fun γ => hall le_rfl γ
  have hedge : edgeCount s ≤ s ^ 2 := by linarith [two_mul_edgeCount_le s]
  have hout : (kernelCircuit n κ g L).size ≤
      n * (5 * X) + n * (2 * n + 3) + n * s * (10 * X + 2) +
        (10 * X + edgeCount s * (n * n + 1) + κ * (5 * X + 1) + 4) := by
    circuit_bound [kernelCircuit, prefixCircuit, outputF, layer, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.sum_univ_add,
      Formula.size_mapOp, ← hs]
  grw [hedge, hκs] at hout
  have h1 : (5 * n + 10 * n * s + 10 + 5 * s) * X ≤ 20 * (s + 1) * (n + 1) * X :=
    (Nat.mul_le_mul_right X (by nlinarith :
      5 * n + 10 * n * s + 10 + 5 * s ≤ 20 * (s + 1) * (n + 1))).trans_eq (by ring)
  have h2 : n * (2 * n + 3) + 2 * n * s + 4 + s ^ 2 * (n * n + 1) + s ≤
      8 * (s + 1) * (n + 1) * X :=
    calc _ ≤ 8 * ((s + 1) ^ 2 * (n + 1) ^ 2 * 1) := by nlinarith
      _ ≤ 8 * ((s + 1) ^ 3 * (n + 1) ^ 2 * τ) := by
          gcongr
          omega
      _ = 8 * (s + 1) * (n + 1) * X := by ring
  linarith [show n * (5 * X) + n * (2 * n + 3) + n * s * (10 * X + 2) +
      (10 * X + s ^ 2 * (n * n + 1) + s * (5 * X + 1) + 4) =
      (5 * n + 10 * n * s + 10 + 5 * s) * X +
        (n * (2 * n + 3) + 2 * n * s + 4 + s ^ 2 * (n * n + 1) + s) by ring,
    show 28 * (s + 1) ^ 3 * (n + 1) ^ 2 * τ = 28 * (s + 1) * (n + 1) * X by ring]

/-! ### Brute force on small graphs, and circuits from formulas -/

/-- Brute force over the vertex sets of size at most `κ`. -/
private noncomputable def bruteF (n κ : ℕ) : Formula Unbounded.signature (edgeCount n) :=
  orOver {S : Finset (Fin n) | S.card ≤ κ} fun S =>
    andOver univ fun q : {q : Fin n × Fin n // q.fst ≠ q.snd ∧ q.fst ∉ S ∧ q.snd ∉ S} =>
      .gate .not ![.input (edgeWire q.property.left)]

private theorem eval_bruteF {n κ : ℕ} (x : BitString (edgeCount n)) :
    (bruteF n κ).eval Unbounded.interpretation x = true ↔
      ∃ S : Finset (Fin n), S.card ≤ κ ∧ (BitString.Graph.graph x).IsVertexCover S := by
  simp only [bruteF, eval_orOver_eq_true_iff, eval_andOver_eq_true_iff, mem_filter, mem_univ,
    true_and, true_implies, Formula.eval_gate, interpretation_not, Matrix.cons_val_zero,
    Formula.eval_input, Bool.not_eq_true', ← Bool.not_eq_true, ← adj_iff_edgeWire]
  refine exists_congr fun S => and_congr_right fun _ =>
    ⟨fun h a b hab => ?_, fun h ⟨⟨_, _⟩, _, ha, hb⟩ hab => (h hab).elim ha hb⟩
  by_contra hn
  exact h ⟨(a, b), hab.ne, not_or.1 hn⟩ hab

private theorem size_bruteF_le {n : ℕ} (κ : ℕ) (hn : n < 8) : (bruteF n κ).size ≤ 6401 := by
  have h2 : 2 ^ n ≤ 128 :=
    calc 2 ^ n ≤ 2 ^ 7 := by
          gcongr
          omega
      _ = 128 := by norm_num
  have hcount : #{S : Finset (Fin n) | S.card ≤ κ} ≤ 128 :=
    (card_le_univ _).trans (by simpa using h2)
  have hS (S : Finset (Fin n)) :
      (andOver univ fun q : {q : Fin n × Fin n // q.fst ≠ q.snd ∧ q.fst ∉ S ∧ q.snd ∉ S} =>
        (.gate .not ![.input (edgeWire q.property.left)] :
          Formula Unbounded.signature (edgeCount n))).size ≤ 50 := by
    have : Fintype.card {q : Fin n × Fin n // q.fst ≠ q.snd ∧ q.fst ∉ S ∧ q.snd ∉ S} ≤ n * n :=
      (Fintype.card_subtype_le _).trans_eq (by simp)
    simp only [size_andOver, circuit_simps, zero_add, mul_one]
    nlinarith
  circuit_bound [bruteF, size_orOver]

private theorem depth_bruteF_le (n κ : ℕ) : (bruteF n κ).depth ≤ 3 := by
  circuit_bound [bruteF]

/-- Whether some edge avoids the vertex `v`: one disjunction of input bits. -/
private noncomputable def avoidF {n : ℕ} (v : Fin n) :
    Formula Unbounded.signature (edgeCount n) :=
  orOver univ fun q : {q : Fin n × Fin n // q.fst ≠ q.snd ∧ v ≠ q.fst ∧ v ≠ q.snd} =>
    .input (edgeWire q.property.left)

private theorem eval_avoidF_eq_false_iff {n : ℕ} (x : BitString (edgeCount n)) (v : Fin n) :
    (avoidF v).eval Unbounded.interpretation x = false ↔
      (BitString.Graph.graph x).IsVertexCover ({v} : Finset (Fin n)) := by
  rw [Bool.eq_false_iff, Ne, avoidF, eval_orOver_eq_true_iff]
  simp only [mem_univ, true_and, Formula.eval_input, coe_singleton, ← adj_iff_edgeWire]
  refine ⟨fun h a b hab => ?_, fun h ⟨⟨⟨_, _⟩, _, ha, hb⟩, hab⟩ => (h hab).elim ha.symm hb.symm⟩
  by_contra hn
  rw [not_or] at hn
  exact h ⟨⟨(a, b), hab.ne, Ne.symm hn.1, Ne.symm hn.2⟩, hab⟩

/-- Whether some vertex lies on every edge: the circuit at `C = 0`, where `k = 1`. -/
private noncomputable def starF (n : ℕ) : Formula Unbounded.signature (edgeCount n) :=
  orOver univ fun v : Fin n => .gate .not ![avoidF v]

private theorem eval_starF {n : ℕ} (hn : n ≠ 0) (x : BitString (edgeCount n)) :
    (starF n).eval Unbounded.interpretation x = true ↔
      ∃ S : Finset (Fin n), S.card ≤ 1 ∧ (BitString.Graph.graph x).IsVertexCover S := by
  simp only [starF, eval_orOver_eq_true_iff, mem_univ, true_and, Formula.eval_gate,
    interpretation_not, Matrix.cons_val_zero, Bool.not_eq_true', eval_avoidF_eq_false_iff]
  refine ⟨fun ⟨v, hv⟩ => ⟨{v}, (card_singleton v).le, hv⟩, fun ⟨S, hS, hc⟩ => ?_⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  obtain ⟨v, hv⟩ := card_le_one_iff_subset_singleton.1 hS
  exact ⟨v, fun a b hab => (hc hab).imp (hv ·) (hv ·)⟩

private theorem size_starF_le (n : ℕ) : (starF n).size ≤ (n + 1) ^ 2 := by
  simp only [starF, avoidF, size_orOver, circuit_simps, sum_const_zero, zero_add]
  nlinarith

private theorem depth_starF_le (n : ℕ) : (starF n).depth ≤ 3 := by
  circuit_bound [starF, avoidF]

/-- A formula over the unbounded fan-in basis as a circuit with no oracle gate. -/
private theorem exists_device_of_formula {d m : ℕ} (F : Formula Unbounded.signature m)
    (hd : F.depth ≤ d) : ∃ E : (ac0Model d).Device m, (ac0Model d).size E = F.size ∧
      (ac0Model d).queryCount E = 0 ∧ (∀ ℓ, (ac0Model d).QueryArityAtMost E ℓ) ∧
      (ac0Model d).adaptivity E = 0 ∧
      ∀ O x, (ac0Model d).eval E O x = F.eval Unbounded.interpretation x := by
  have hcost (w : Unbounded.ExtOp → ℕ) (hw : ∀ op, w (.ac op) = 0) :
      (F.mapOp toExt).toCircuit.program.cost w = 0 := by
    rw [Formula.cost_toCircuit, cost_mapOp_toExt w hw]
  exact ⟨⟨(F.mapOp toExt).toCircuit, (Formula.depth_toCircuit_le _).trans
      ((depth_mapOp_toExt F).trans_le hd)⟩,
    (Formula.size_toCircuit _).trans (Formula.size_mapOp _), hcost _ fun _ => rfl,
    fun _ => gateArity_le_of_cost_eq_zero (hcost _ fun _ => rfl),
    Nat.le_zero.1 ((Formula.depthWith_toCircuit_le _ _).trans_eq
      (depthWith_mapOp_toExt _ (fun _ => rfl) F)),
    fun _ _ => (Formula.eval_toCircuit _ _ _ _).trans (Formula.eval_mapOp _ _)⟩

/-! ### The size bound -/

/-- The polylogarithmic factor of the size bound, in terms of `ℓ = log₂ n`. -/
private def polylogBound (C ℓ : ℕ) : ℕ :=
  28 * (2 * ℓ ^ (2 * C) + 1) ^ 3 *
    ((2 * ℓ ^ (2 * C) + 2) ^ (Nat.sqrt ℓ + 22) * (Nat.sqrt ℓ + 24)) ^ (8 * C + 1)

/-- The size bound of the circuit on `n`-vertex graphs. -/
private def sizeBound (C n : ℕ) : ℕ := polylogBound C (Nat.log 2 n) * (n + 1) ^ 2

private theorem exists_kernelDevice (C n : ℕ) (hC : 1 ≤ C) (hn : 8 ≤ n) :
    ∃ E : (ac0Model (48 * C + 21)).Device (edgeCount n),
      (ac0Model (48 * C + 21)).size E ≤ sizeBound C n ∧
      (ac0Model (48 * C + 21)).queryCount E ≤ 1 ∧
      (ac0Model (48 * C + 21)).QueryArityAtMost E (Nat.log 2 n ^ (4 * C)) ∧
      (ac0Model (48 * C + 21)).adaptivity E ≤ 1 ∧
      ∀ x, (ac0Model (48 * C + 21)).eval E kernelOracle x = true ↔
        ∃ S : Finset (Fin n), S.card ≤ Nat.log 2 n ^ C ∧
          (BitString.Graph.graph x).IsVertexCover S := by
  set ℓ := Nat.log 2 n with hℓ
  have hℓ3 : 3 ≤ ℓ := Nat.le_log_of_pow_le one_lt_two (by omega)
  set κ := min (ℓ ^ C) n
  have hκ3 : 3 ≤ κ := le_min (hℓ3.trans (Nat.le_self_pow (by omega) _)) (by omega)
  set s := κ * (κ + 1) with hs
  have hs2 : s ≤ 2 * ℓ ^ (2 * C) := by
    have : κ ≤ ℓ ^ C := min_le_left _ _
    have : 1 ≤ ℓ ^ C := Nat.one_le_of_lt (by positivity)
    rw [two_mul C, pow_add]
    nlinarith
  have hg : 2 * (s + 1) ^ 2 + 2 ≤ (Nat.sqrt ℓ + 22) ^ (8 * C + 1) := by
    have : 1 ≤ ℓ ^ (2 * C) := Nat.one_le_of_lt (by positivity)
    have h3 : ℓ ≤ (Nat.sqrt ℓ + 22) ^ 2 := by
      refine (Nat.lt_succ_sqrt' ℓ).le.trans ?_
      gcongr
      omega
    calc 2 * (s + 1) ^ 2 + 2
        ≤ 22 * (ℓ ^ (2 * C)) ^ 2 := by nlinarith
      _ = 22 * ℓ ^ (4 * C) := by rw [← pow_mul, show 2 * C * 2 = 4 * C by ring]
      _ ≤ (Nat.sqrt ℓ + 22) * ((Nat.sqrt ℓ + 22) ^ 2) ^ (4 * C) := by
          gcongr
          omega
      _ = (Nat.sqrt ℓ + 22) ^ (8 * C + 1) := by
          rw [← pow_mul, show 2 * (4 * C) = 8 * C by ring, ← pow_succ']
  have harity : edgeCount s + κ ≤ ℓ ^ (4 * C) := by
    have h4 : κ ^ 4 ≤ ℓ ^ (4 * C) := by
      rw [show 4 * C = C * 4 by ring, pow_mul]
      gcongr
      exact min_le_left _ _
    have := two_mul_edgeCount_le s
    have : 3 * κ ^ 2 ≤ κ ^ 3 := by nlinarith
    have : 3 * κ ^ 3 ≤ κ ^ 4 := by nlinarith
    nlinarith
  refine ⟨⟨kernelCircuit n κ (Nat.sqrt ℓ + 22) (8 * C + 1),
    (depth_kernelCircuit_le _ _ _ _).trans (by omega)⟩, ?_,
    (cost_kernelCircuit _ _ _ _ _ fun _ => rfl).le,
    gateArity_le_of_cost_eq_zero ((cost_kernelCircuit _ _ _ _ _ fun _ => rfl).trans
      (ite_eq_left harity)),
    depthWith_kernelCircuit_le _ _ _ _, fun x => ?_⟩
  · refine (size_kernelCircuit_le _ _ _ _).trans ?_
    rw [sizeBound, polylogBound, ← hℓ, ← hs, mul_right_comm]
    gcongr
  · change (kernelCircuit _ _ _ _).eval (extInterpretation kernelOracle.slice) x 0 = true ↔ _
    rw [eval_kernelCircuit hg]
    exact exists_congr fun S => and_congr_left fun _ =>
      ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h (card_finset_fin_le S)⟩

private theorem polylogBound_le_pow (C : ℕ) {ℓ : ℕ} (hℓ : 100 ≤ ℓ) :
    polylogBound C ℓ ≤ ℓ ^ (((2 * C + 2) * (8 * C + 1) + 6 * C + 4) * (Nat.sqrt ℓ + 22)) := by
  set g := Nat.sqrt ℓ + 22
  have h2 : 2 * ℓ ^ (2 * C) + 2 ≤ ℓ ^ (2 * C + 1) := by
    rw [pow_succ]
    nlinarith [show 0 < ℓ ^ (2 * C) by positivity]
  have h3 : Nat.sqrt ℓ + 24 ≤ ℓ := by
    nlinarith [Nat.le_sqrt.2 (show 10 * 10 ≤ ℓ by omega), Nat.sqrt_le ℓ]
  calc polylogBound C ℓ
      ≤ ℓ * (ℓ ^ (2 * C + 1)) ^ 3 * ((ℓ ^ (2 * C + 1)) ^ g * ℓ) ^ (8 * C + 1) := by
        unfold polylogBound
        gcongr <;> omega
    _ = ℓ ^ ((2 * C + 1) * 3 + 1 + ((2 * C + 1) * g + 1) * (8 * C + 1)) := by
        rw [← pow_mul ℓ (2 * C + 1) g, ← pow_succ, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
    _ ≤ _ := by
        gcongr
        have : (14 * C + 5) * 1 ≤ (14 * C + 5) * g := by
          gcongr
          omega
        linarith

private theorem eventually_polylogBound_le (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ℓ : ℕ in atTop, (polylogBound C ℓ : ℝ) ≤ 2 ^ (δ * ℓ) := by
  set K := (2 * C + 2) * (8 * C + 1) + 6 * C + 4
  have hK0 : (0 : ℝ) < K := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_log_le_mul_rpow one_half_pos
        (show 0 < δ * Real.log 2 / (2 * K) by positivity)),
    eventually_ge_atTop 484] with ℓ hlogℓ h484
  have hsqrt : (Nat.sqrt ℓ + 22 : ℝ) ≤ 2 * √ℓ := by
    cast_linarith [Nat.le_sqrt.2 (by omega : 22 * 22 ≤ ℓ), Real.nat_sqrt_le_real_sqrt (a := ℓ)]
  rw [← Real.sqrt_eq_rpow] at hlogℓ
  have hpoly : (polylogBound C ℓ : ℝ) ≤ (ℓ : ℝ) ^ (K * (Nat.sqrt ℓ + 22)) := by
    exact_mod_cast polylogBound_le_pow C (by omega)
  have hmul : (K * (Nat.sqrt ℓ + 22) : ℕ) * Real.log ℓ ≤ Real.log 2 * (δ * ℓ) := by
    push_cast
    calc (K * (Nat.sqrt ℓ + 22) : ℝ) * Real.log ℓ
        ≤ (K * (2 * √ℓ)) * (δ * Real.log 2 / (2 * K) * √ℓ) := by gcongr
      _ = Real.log 2 * (δ * (√ℓ * √ℓ)) := by field_simp
      _ = Real.log 2 * (δ * ℓ) := by rw [Real.mul_self_sqrt (by positivity)]
  exact hpoly.trans (by real_log [hmul])

private theorem eventually_sizeBound_le (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ((sizeBound C (Nat.sqrt (2 * m) + 1) + 6401 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 + ε) := by
  have htend : Tendsto (fun m => Nat.log 2 (Nat.sqrt (2 * m) + 1)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨(2 ^ b) ^ 2, fun m hm =>
      Nat.le_log_of_pow_le one_lt_two <| (Nat.le_sqrt.2 (by nlinarith)).trans (Nat.le_succ _)⟩
  filter_upwards [htend.eventually (eventually_polylogBound_le C (half_pos hε)),
    tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_mul_rpow_add_le_rpow (show 1 + ε / 2 < 1 + ε by linarith)
        (by linarith) 9 6401),
    eventually_ge_atTop 8] with m h₁ hdom h₃
  set n := Nat.sqrt (2 * m) + 1 with hn
  have hnm : n ≤ m := Nat.sqrt_lt.2 (by nlinarith)
  have hP : (polylogBound C (Nat.log 2 n) : ℝ) ≤ (m : ℝ) ^ (ε / 2) := by
    refine h₁.trans ?_
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    gcongr
    exact_mod_cast (Nat.pow_log_le_self 2 (by omega)).trans hnm
  have hsqR : ((n : ℝ) + 1) ^ 2 ≤ 9 * m := by
    exact_mod_cast (show (n + 1) ^ 2 ≤ 9 * m by nlinarith [Nat.sqrt_le' (2 * m), hn])
  rw [sizeBound]
  push_cast
  calc (polylogBound C (Nat.log 2 n) : ℝ) * ((n : ℝ) + 1) ^ 2 + 6401
      ≤ (m : ℝ) ^ (ε / 2) * (9 * m) + 6401 := by gcongr
    _ = 9 * (m : ℝ) ^ (1 + ε / 2) + 6401 := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        ring
    _ ≤ (m : ℝ) ^ (1 + ε) := hdom

/-! ### The bullet -/

/-- The circuit on the graphs with `n ≠ 0` vertices: the test for a star at `C = 0`, and for `C ≥ 1`
brute force below eight vertices and the kernelization from there on. -/
private theorem exists_graphDevice (C n : ℕ) (hn0 : n ≠ 0) :
    ∃ E : (ac0Model (48 * C + 21)).Device (edgeCount n),
      (ac0Model (48 * C + 21)).size E ≤ sizeBound C n + 6401 ∧
      (ac0Model (48 * C + 21)).queryCount E ≤ 1 ∧
      (ac0Model (48 * C + 21)).QueryArityAtMost E (Nat.log 2 n ^ (4 * C)) ∧
      (ac0Model (48 * C + 21)).adaptivity E ≤ 1 ∧
      ∀ x, (ac0Model (48 * C + 21)).eval E kernelOracle x = true ↔
        ∃ S : Finset (Fin n), S.card ≤ Nat.log 2 n ^ C ∧
          (BitString.Graph.graph x).IsVertexCover S := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_device_of_formula (d := 48 * 0 + 21) (starF n)
      ((depth_starF_le _).trans (by omega))
    have hst := size_starF_le n
    have hsb : (n + 1) ^ 2 ≤ sizeBound 0 n := by
      have : 0 < polylogBound 0 (Nat.log 2 n) := by
        unfold polylogBound
        positivity
      unfold sizeBound
      nlinarith
    exact ⟨E, by omega, by omega, hℓ _, by omega, fun x => by simpa [he] using eval_starF hn0 x⟩
  by_cases hn : n < 8
  · obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_device_of_formula (d := 48 * C + 21)
      (bruteF n (Nat.log 2 n ^ C)) ((depth_bruteF_le _ _).trans (by omega))
    have hbr := size_bruteF_le (Nat.log 2 n ^ C) hn
    exact ⟨E, by omega, by omega, hℓ _, by omega, fun x => by rw [he, eval_bruteF]⟩
  · obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_kernelDevice C n hC (by omega)
    exact ⟨E, by omega, hq, hℓ, ha, he⟩

/-- **The \[OS18\] `k`-Vertex-Cover bullet of [ChenHiraharaOliveiraPichRajgopalSanthanam2020,
Proposition 63]** [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Appendix A.2, p. 52;
Section 2.5, Definition 11, p. 13]. For every `C`, `(log₂ n) ^ C`-Vertex-Cover on edge words is in
the local AC⁰ class of depth `48 C + 21` with, at input length `m = n.choose 2`,
- at most one oracle gate (quantity),
- of fan-in at most `(log₂ n) ^ (4 C)`, where `n = √(2 m) + 1` (locality),
- at most one oracle gate on any path (adaptivity),
- at most `S m` gates, where `S m ≤ m ^ (1 + ε)` for every `ε > 0` and all large `m`.

For `C ≥ 1` the circuit is Buss's kernelization followed by one query about the kernel
[Oliveira and Santhanam, Theorem 33][OliveiraSanthanam2018]. At `C = 0`, where `k = 1`, it has no
oracle gate and tests whether some vertex lies on every edge. The source's bound `m ^ (1 + ε_d)`
with `ε_d → 0` in the depth `d` holds here with one depth for every `ε`. The circuits are
nonuniform, and no complexity bound on the oracle is claimed. -/
theorem localAC0Class_edgeWords {C : ℕ} :
    ∃ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, (S m : ℝ) ≤ (m : ℝ) ^ (1 + ε)) ∧
      LocalAC0Class (48 * C + 21) (fun _ => 1)
        (fun m => Nat.log 2 (Nat.sqrt (2 * m) + 1) ^ (4 * C)) (fun _ => 1) S
        (edgeWords fun n => Nat.log 2 n ^ C) (edgeWords fun n => Nat.log 2 n ^ C)ᶜ := by
  refine ⟨fun m => sizeBound C (Nat.sqrt (2 * m) + 1) + 6401,
    fun ε hε => eventually_sizeBound_le C hε, kernelOracle, fun m => ?_⟩
  set k : ℕ → ℕ := fun n => Nat.log 2 n ^ C
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_device_of_formula (d := 48 * C + 21)
      (.gate (.and 0) Fin.elim0 : Formula Unbounded.signature 0) (by simp)
    refine ⟨E, by simp [hs], by omega, hℓ _, by omega, fun _ _ => he _ _, fun x hx => ?_⟩
    exact (hx ⟨0, fun _ => false, by simp, ∅, Nat.zero_le _,
      isVertexCover_empty_of_le_one zero_le_one _⟩).elim
  by_cases h : ∃ n, edgeCount n = m
  · obtain ⟨n, rfl⟩ := h
    have hn0 : n ≠ 0 := fun h => hm (by simp [h])
    have hsqrt := sqrt_two_mul_edgeCount_add_one hn0
    obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_graphDevice C n hn0
    have heval (x : BitString (edgeCount n)) :
        (ac0Model (48 * C + 21)).eval E kernelOracle x = true ↔ List.ofFn x ∈ edgeWords k :=
      (he x).trans (ofFn_mem_edgeWords_iff k x).symm
    exact ⟨E, by simpa only [hsqrt] using hs, hq, by simpa only [hsqrt] using hℓ, ha,
      fun x hx => (heval x).2 hx, fun x hx => Bool.eq_false_iff.2 fun h => hx ((heval x).1 h)⟩
  · obtain ⟨E, hs, hq, hℓ, ha, he⟩ := exists_device_of_formula (d := 48 * C + 21)
      (.gate (.or 0) Fin.elim0 : Formula Unbounded.signature m) (by simp)
    exact ⟨E, by simp [hs], by omega, hℓ _, by omega,
      fun _ ⟨n, _, hy, _⟩ => absurd ⟨n, by simpa using congrArg List.length hy⟩ h,
      fun _ _ => he _ _⟩

end Cslib.Complexity.VertexCover
