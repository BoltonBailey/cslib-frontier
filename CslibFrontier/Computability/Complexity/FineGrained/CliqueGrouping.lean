/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.FineGrained.Sparsification
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Clause-Grouping Reduction from 3-SAT to Parameterized Clique

This file formalizes the clause-grouping reduction from `ThreeSAT` to `Clique` of Cygan et al.,
*Parameterized Algorithms* (2016-05-30 companion PDF,
https://parameterized-algorithms.mimuw.edu.pl/parameterized-algorithms.pdf).
The proof of Theorem 14.21 (printed pp. 485–487) groups 3-Coloring vertices. Here the reduction
groups 3-CNF clauses.
Given a grouping parameter `r ≥ 1` and a 3-CNF formula `φ` with `m = φ.length` clauses,
partitioning `φ` into `r` blocks of at most
`⌈m / r⌉ = (m + r - 1) / r` clauses yields a graph `G` with at most `r * 2 ^ (3 * ⌈m / r⌉)`
vertices (one vertex per satisfying partial assignment to a block, with edges between compatible
assignments in distinct blocks) such that `⟨G, r⟩ ∈ Clique ↔ φ ∈ ThreeSAT`.

Uniformity of the padded polynomial-time reduction over `(r, φ)` gives an
`O(2 ^ (O(m / r)) * poly)` construction whose polynomial exponent `D` is independent of `r`.
The source chooses `r` large to turn an `f(k) * n ^ o(k)` algorithm for `Clique` into a
subexponential-time algorithm for 3-SAT, and so rules out such algorithms under the exponential
time hypothesis. That hypothesis is refuted (`CountingNativeEndpoint.not_ETH`), and `ThreeSAT` is
already decidable in subexponential time in `φ.length`
(`ETH_iff_not_decidableInSubexpTime_length`), so this module states no such transfer. A transfer
to a quantitative rate below the known one is tracked in #5342.
Under `SH`, an input-dependent block count rules out a fixed power saving in the target exponent
when the prefactor is exponential in a fixed power of the target clique size.

## Main definitions

* `Cslib.Complexity.SAT.groupClique`: the clause-grouping reduction mapping `(r, φ)` to
  `CliqueInstance` with graph `G` and target `r`.

## Main results

* `Cslib.Complexity.SAT.groupClique_mem_Clique_iff`: correctness for all `r ≥ 1` and `φ : CNF ℕ`.
* `Cslib.Complexity.SAT.length_groupClique_vertices_le`:
  `|V(G)| ≤ r * 2 ^ (3 * ((φ.length + r - 1) / r))`.
* `Cslib.Complexity.SAT.exists_computableInO_groupClique`: uniform runtime/size bound in
  `(r, φ)` via `ComputableInPolyTime.exists_computableInO_pad`.

* `Cslib.Complexity.SH.not_clique_powerEnc`, `Cslib.Complexity.SH.not_clique_powerVertex`:
  fixed-power lower bounds under SH in the encoded-length and vertex-count formulations.

## References

* Marek Cygan, Fedor V. Fomin, Łukasz Kowalik, Daniel Lokshtanov, Dániel Marx, Marcin Pilipczuk,
  Michał Pilipczuk, and Saket Saurabh, *Parameterized Algorithms* (2015).
-/

public section

open Cslib.Logic.PL Turing.MultiTapeTM

namespace Cslib.Complexity

namespace SAT

namespace GroupClique

/-- Upper bound on the number of clauses in each of `r` contiguous blocks of `φ`. -/
@[expose] def blockSize (φ : CNF ℕ) (r : ℕ) : ℕ :=
  (φ.length + r - 1) / r

/-- The `i`-th contiguous block of at most `blockSize φ r` clauses of `φ`. -/
@[expose] def block (φ : CNF ℕ) (r i : ℕ) : CNF ℕ :=
  (φ.drop (i * blockSize φ r)).take (blockSize φ r)

/-- Compatibility check between partial assignments `a₁` on `vs₁` and `a₂` on `vs₂`. -/
@[expose] def compat (vs₁ vs₂ : List ℕ) (a₁ a₂ : ℕ) : Bool :=
  vs₁.all fun x => !vs₂.contains x || (bitsAssignment vs₁ a₁ x == bitsAssignment vs₂ a₂ x)

/-- Encodes `(i, a)` as a vertex `i * bound + a`. -/
@[expose] def vertex (bound i a : ℕ) : ℕ :=
  i * bound + a

/-- Vertices for block assignments satisfying each block within `bound` codes per block. -/
@[expose] def verticesOfBound (r : ℕ) (φ : CNF ℕ) (bound : ℕ) : List ℕ :=
  (List.range r).flatMap fun i =>
    let b := block φ r i
    let vs := b.distinctVars
    ((List.range bound).filter fun a => b.eval (bitsAssignment vs a)).map (vertex bound i)

/-- Edges between compatible satisfying assignments in distinct blocks. -/
@[expose] def edgesOfBound (r : ℕ) (φ : CNF ℕ) (bound : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i =>
    let b₁ := block φ r i
    let vs₁ := b₁.distinctVars
    (List.range bound).flatMap fun a =>
      if !b₁.eval (bitsAssignment vs₁ a) then []
      else
        (List.range r).flatMap fun j =>
          if j == i then []
          else
            let b₂ := block φ r j
            let vs₂ := b₂.distinctVars
            ((List.range bound).filter fun b =>
              b₂.eval (bitsAssignment vs₂ b) && compat vs₁ vs₂ a b).map
                fun b => (vertex bound i a, vertex bound j b)

/-- Clique instance with graph and target `r`, using an explicit code bound `bound`. -/
@[expose] def graphOfBound (r : ℕ) (φ : CNF ℕ) (bound : ℕ) : CliqueInstance :=
  if r == 0 then
    ⟨⟨[], []⟩, 1⟩
  else if !φ.all (fun c => decide (c.length ≤ 3)) then
    ⟨⟨[], []⟩, r⟩
  else
    ⟨⟨verticesOfBound r φ bound, edgesOfBound r φ bound⟩, r⟩

end GroupClique

/-- Clause-grouping reduction from `ThreeSAT` to `Clique` with block count `r`. -/
@[expose] def groupClique (r : ℕ) (φ : CNF ℕ) : CliqueInstance :=
  GroupClique.graphOfBound r φ (2 ^ (3 * GroupClique.blockSize φ r))

/-! ### Block cover and variable-count bounds -/

private lemma blockSize_mul_ge {m r : ℕ} (hr : 1 ≤ r) :
    m ≤ r * ((m + r - 1) / r) := by
  have := Nat.div_add_mod (m + r - 1) r
  have := Nat.mod_lt (m + r - 1) hr
  omega

private lemma mem_block_of_mem {φ : CNF ℕ} {r : ℕ} (hr : 1 ≤ r) {c : Clause ℕ} (hc : c ∈ φ) :
    ∃ i < r, c ∈ GroupClique.block φ r i := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  set B := GroupClique.blockSize φ r with hB_def
  have hcov : φ.length ≤ r * B := blockSize_mul_ge hr
  have hB : 0 < B := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hcov; omega
  have hk_eq : k / B * B + k % B = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k B
  have htake : k % B < ((φ.drop (k / B * B)).take B).length := by
    rw [List.length_take, List.length_drop]
    exact lt_min (Nat.mod_lt k hB) (by omega)
  refine ⟨k / B, Nat.div_lt_of_lt_mul (hk.trans_le (by simpa [Nat.mul_comm] using hcov)),
    List.mem_iff_getElem.mpr ⟨k % B, htake, ?_⟩⟩
  simp only [GroupClique.block, ← hB_def, List.getElem_take, List.getElem_drop, hk_eq]

private lemma mem_of_mem_block {φ : CNF ℕ} {r i : ℕ} {c : Clause ℕ}
    (hc : c ∈ GroupClique.block φ r i) : c ∈ φ :=
  List.mem_of_mem_drop (List.mem_of_mem_take hc)

private lemma length_distinctVars_block_le {φ : CNF ℕ} {r i : ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    (GroupClique.block φ r i).distinctVars.length ≤ 3 * GroupClique.blockSize φ r :=
  ((GroupClique.block φ r i).length_distinctVars.trans_le
    (GroupClique.block φ r i).numVars_le_length_vars).trans <|
    (CNF.length_vars_le_mul_length fun c hc => h3 c (mem_of_mem_block hc)).trans
      (Nat.mul_le_mul_left 3 (List.length_take_le _ _))

/-! ### Vertex and edge characterization -/

private lemma vertex_div {bound i a : ℕ} (ha : a < bound) :
    GroupClique.vertex bound i a / bound = i := by
  rw [GroupClique.vertex, Nat.mul_comm, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le a) ha),
    Nat.div_eq_of_lt ha, Nat.add_zero]

private lemma vertex_mod {bound i a : ℕ} (ha : a < bound) :
    GroupClique.vertex bound i a % bound = a := by
  rw [GroupClique.vertex, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

private lemma vertex_inj {bound i₁ a₁ i₂ a₂ : ℕ} (ha₁ : a₁ < bound) (ha₂ : a₂ < bound)
    (h : GroupClique.vertex bound i₁ a₁ = GroupClique.vertex bound i₂ a₂) :
    i₁ = i₂ ∧ a₁ = a₂ :=
  ⟨by rw [← vertex_div (i := i₁) ha₁, h, vertex_div ha₂],
    by rw [← vertex_mod (i := i₁) ha₁, h, vertex_mod ha₂]⟩

private lemma mem_verticesOfBound_iff {r : ℕ} {φ : CNF ℕ} {bound v : ℕ} :
    v ∈ GroupClique.verticesOfBound r φ bound ↔
      ∃ i < r, ∃ a < bound,
        (GroupClique.block φ r i).eval
          (bitsAssignment (GroupClique.block φ r i).distinctVars a) = true ∧
        v = GroupClique.vertex bound i a := by
  simp only [GroupClique.verticesOfBound, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter]
  exact ⟨fun ⟨i, hi, a, ⟨ha, heval⟩, hv⟩ => ⟨i, hi, a, ha, heval, hv.symm⟩,
    fun ⟨i, hi, a, ha, heval, hv⟩ => ⟨i, hi, a, ⟨ha, heval⟩, hv.symm⟩⟩

/-- `compat vs₁ vs₂ a₁ a₂` holds when the two partial assignments agree on shared variables. -/
private lemma compat_iff {vs₁ vs₂ : List ℕ} {a₁ a₂ : ℕ} :
    GroupClique.compat vs₁ vs₂ a₁ a₂ = true ↔
      ∀ x ∈ vs₁, x ∈ vs₂ → bitsAssignment vs₁ a₁ x = bitsAssignment vs₂ a₂ x := by
  simp only [GroupClique.compat, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq, imp_iff_not_or]

private lemma compat_symm {vs₁ vs₂ : List ℕ} {a₁ a₂ : ℕ} :
    GroupClique.compat vs₁ vs₂ a₁ a₂ = true ↔ GroupClique.compat vs₂ vs₁ a₂ a₁ = true := by
  simp only [compat_iff]
  exact ⟨fun h x hx₂ hx₁ => (h x hx₁ hx₂).symm, fun h x hx₁ hx₂ => (h x hx₂ hx₁).symm⟩

private lemma mem_edgesOfBound_iff {r : ℕ} {φ : CNF ℕ} {bound : ℕ} {e : ℕ × ℕ} :
    e ∈ GroupClique.edgesOfBound r φ bound ↔
      ∃ i < r, ∃ a < bound, ∃ j < r, ∃ b < bound,
        j ≠ i ∧
        (GroupClique.block φ r i).eval
          (bitsAssignment (GroupClique.block φ r i).distinctVars a) = true ∧
        (GroupClique.block φ r j).eval
          (bitsAssignment (GroupClique.block φ r j).distinctVars b) = true ∧
        GroupClique.compat (GroupClique.block φ r i).distinctVars
          (GroupClique.block φ r j).distinctVars a b = true ∧
        e = (GroupClique.vertex bound i a, GroupClique.vertex bound j b) := by
  simp only [GroupClique.edgesOfBound, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, a, ha, ha_mem⟩
    split_ifs at ha_mem with he₁
    · simp at ha_mem
    · simp only [Bool.not_eq_true', Bool.not_eq_false] at he₁
      simp only [List.mem_flatMap, List.mem_range] at ha_mem
      rcases ha_mem with ⟨j, hj, hj_mem⟩
      split_ifs at hj_mem with hji
      · simp at hj_mem
      · simp only [beq_iff_eq] at hji
        simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true] at hj_mem
        rcases hj_mem with ⟨b, ⟨hb, he₂, hcomp⟩, rfl⟩
        exact ⟨i, hi, a, ha, j, hj, b, hb, hji, he₁, he₂, hcomp, rfl⟩
  · rintro ⟨i, hi, a, ha, j, hj, b, hb, hji, he₁, he₂, hcomp, rfl⟩
    exact ⟨i, hi, a, ha, by
      simpa [he₁, beq_false_of_ne hji] using ⟨j, hj, hji, b, ⟨hb, he₂, hcomp⟩, rfl⟩⟩

/-- Adjacency between two vertices of the bounded graph: their blocks differ and their partial
assignments are compatible. -/
private lemma adj_vertex_iff {r : ℕ} {φ : CNF ℕ} {bound i j a b : ℕ}
    (ha : a < bound) (hb : b < bound) (hi : i < r) (hj : j < r)
    (hea : (GroupClique.block φ r i).eval
      (bitsAssignment (GroupClique.block φ r i).distinctVars a) = true)
    (heb : (GroupClique.block φ r j).eval
      (bitsAssignment (GroupClique.block φ r j).distinctVars b) = true) :
    (Graph.mk (GroupClique.verticesOfBound r φ bound)
        (GroupClique.edgesOfBound r φ bound)).toSimpleGraph.Adj
        (GroupClique.vertex bound i a) (GroupClique.vertex bound j b) ↔
      i ≠ j ∧ GroupClique.compat (GroupClique.block φ r i).distinctVars
        (GroupClique.block φ r j).distinctVars a b = true := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨-, hedge | hedge⟩
    · obtain ⟨p, -, a', ha', q, -, b', hb', hqp, -, -, hc, he⟩ := mem_edgesOfBound_iff.mp hedge
      obtain ⟨rfl, rfl⟩ := vertex_inj ha ha' (Prod.mk.inj he).1
      obtain ⟨rfl, rfl⟩ := vertex_inj hb hb' (Prod.mk.inj he).2
      exact ⟨Ne.symm hqp, hc⟩
    · obtain ⟨p, -, a', ha', q, -, b', hb', hqp, -, -, hc, he⟩ := mem_edgesOfBound_iff.mp hedge
      obtain ⟨rfl, rfl⟩ := vertex_inj hb ha' (Prod.mk.inj he).1
      obtain ⟨rfl, rfl⟩ := vertex_inj ha hb' (Prod.mk.inj he).2
      exact ⟨hqp, compat_symm.mp hc⟩
  · rintro ⟨hij, hc⟩
    refine ⟨fun h => hij (vertex_inj ha hb h).1, Or.inl ?_⟩
    exact mem_edgesOfBound_iff.mpr ⟨i, hi, a, ha, j, hj, b, hb, Ne.symm hij, hea, heb, hc, rfl⟩

/-- A clique of size `r` in the bounded graph picks one compatible satisfying partial assignment
per block, and these glue to a satisfying assignment of `φ`. -/
private lemma satisfiable_of_mem_Clique {r : ℕ} (hr : 1 ≤ r) {φ : CNF ℕ} {bound : ℕ}
    (h : (⟨⟨GroupClique.verticesOfBound r φ bound, GroupClique.edgesOfBound r φ bound⟩, r⟩ :
      CliqueInstance) ∈ Clique) :
    φ.Satisfiable := by
  obtain ⟨S, hSV, hclique⟩ := mem_Clique_iff_mk.mp h
  have hV := fun v hv => mem_verticesOfBound_iff.mp (hSV v hv)
  have hinj : Set.InjOn (fun v => v / bound) S := by
    intro v₁ hv₁ v₂ hv₂ hdiv
    by_contra hne
    obtain ⟨i, hi, a, ha, hea, rfl⟩ := hV v₁ hv₁
    obtain ⟨j, hj, b, hb, heb, rfl⟩ := hV v₂ hv₂
    exact ((adj_vertex_iff ha hb hi hj hea heb).mp (hclique.isClique hv₁ hv₂ hne)).1
      (by simpa only [vertex_div ha, vertex_div hb] using hdiv)
  have himg : S.image (fun v => v / bound) = Finset.range r := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨i', hi', a', ha', -, rfl⟩ := hV v hv
      simpa only [vertex_div ha', Finset.mem_range] using hi'
    · rw [Finset.card_image_of_injOn hinj, hclique.card_eq, Finset.card_range]
  have hpick : ∀ i < r, ∃ a < bound, (GroupClique.block φ r i).eval
      (bitsAssignment (GroupClique.block φ r i).distinctVars a) = true ∧
      GroupClique.vertex bound i a ∈ S := by
    intro i hi
    obtain ⟨v, hv, hvi⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hi)
    obtain ⟨i', -, a, ha, hea, rfl⟩ := hV v hv
    exact (vertex_div ha ▸ hvi) ▸ ⟨a, ha, hea, hv⟩
  choose! code hcode_lt hcode_eval hcode_mem using hpick
  have hagree : ∀ i < r, ∀ j < r, ∀ x ∈ (GroupClique.block φ r i).distinctVars,
      x ∈ (GroupClique.block φ r j).distinctVars →
      bitsAssignment (GroupClique.block φ r i).distinctVars (code i) x =
        bitsAssignment (GroupClique.block φ r j).distinctVars (code j) x := by
    intro i hi j hj x hxi hxj
    by_cases hij : i = j
    · exact hij ▸ rfl
    · have hne : GroupClique.vertex bound i (code i) ≠ GroupClique.vertex bound j (code j) :=
        fun h => hij (vertex_inj (hcode_lt i hi) (hcode_lt j hj) h).1
      have hc := ((adj_vertex_iff (hcode_lt i hi) (hcode_lt j hj) hi hj (hcode_eval i hi)
        (hcode_eval j hj)).mp (hclique.isClique (hcode_mem i hi) (hcode_mem j hj) hne)).2
      exact compat_iff.mp hc x hxi hxj
  classical
  let τ : ℕ → Bool := fun x =>
    if hx : ∃ i < r, x ∈ (GroupClique.block φ r i).distinctVars then
      bitsAssignment (GroupClique.block φ r (Nat.find hx)).distinctVars (code (Nat.find hx)) x
    else false
  have hτ : ∀ i < r, ∀ x ∈ (GroupClique.block φ r i).distinctVars,
      bitsAssignment (GroupClique.block φ r i).distinctVars (code i) x = τ x := by
    intro i hi x hx
    have hex : ∃ i < r, x ∈ (GroupClique.block φ r i).distinctVars := ⟨i, hi, hx⟩
    simp only [τ, hex, ↓reduceDIte]
    exact hagree i hi _ (Nat.find_spec hex).1 x hx (Nat.find_spec hex).2
  refine ⟨τ, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
  obtain ⟨i, hi, hci⟩ := mem_block_of_mem hr hc
  have hblock : (GroupClique.block φ r i).eval τ = true :=
    (CNF.eval_congr fun x hx => hτ i hi x (CNF.mem_distinctVars.mpr hx)).symm.trans
      (hcode_eval i hi)
  exact (CNF.eval_eq_true_iff _ _).mp hblock c hci

/-- A satisfying assignment of `φ` restricts to one satisfying code per block; these `r`
vertices form a clique in the bounded graph once `bound` covers every block's codes. -/
private lemma mem_Clique_of_satisfiable {r : ℕ} {φ : CNF ℕ} {bound : ℕ}
    (hbound : ∀ i, 2 ^ (GroupClique.block φ r i).distinctVars.length ≤ bound)
    (hφ : φ.Satisfiable) :
    (⟨⟨GroupClique.verticesOfBound r φ bound, GroupClique.edgesOfBound r φ bound⟩, r⟩ :
      CliqueInstance) ∈ Clique := by
  obtain ⟨τ, hτ⟩ := hφ
  choose code hcode_lt hcode_eq using fun i =>
    exists_lt_two_pow_bitsAssignment_eq (vs := (GroupClique.block φ r i).distinctVars) τ
  have hcode_bound : ∀ i, code i < bound := fun i => (hcode_lt i).trans_le (hbound i)
  have hcode_eval : ∀ i, (GroupClique.block φ r i).eval
      (bitsAssignment (GroupClique.block φ r i).distinctVars (code i)) = true := fun i =>
    (CNF.eval_congr fun x hx => hcode_eq i x (CNF.mem_distinctVars.mpr hx)).trans
      ((CNF.eval_eq_true_iff _ _).mpr fun c hc =>
        (CNF.eval_eq_true_iff _ _).mp hτ c (mem_of_mem_block hc))
  let f : ℕ → ℕ := fun i => GroupClique.vertex bound i (code i)
  have hf_inj : Set.InjOn f (Finset.range r) := fun i _ j _ hij =>
    (vertex_inj (hcode_bound i) (hcode_bound j) hij).1
  rw [mem_Clique_iff_mk]
  refine ⟨(Finset.range r).image f, fun v hv => ?_, ⟨fun u hu v hv huv => ?_, ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact mem_verticesOfBound_iff.mpr
      ⟨i, Finset.mem_range.mp hi, code i, hcode_bound i, hcode_eval i, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    refine (adj_vertex_iff (hcode_bound i) (hcode_bound j) (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) (hcode_eval i) (hcode_eval j)).mpr
      ⟨fun h => huv (by rw [h]), compat_iff.mpr fun x hxi hxj => ?_⟩
    rw [hcode_eq i x hxi, hcode_eq j x hxj]
  · rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]

/-! ### Correctness and vertex-count bounds -/

/-- For every `r ≥ 1` and `φ : CNF ℕ`, `SAT.groupClique r φ` sets target clique size `r`. -/
theorem groupClique_snd {r : ℕ} (hr : 1 ≤ r) (φ : CNF ℕ) :
    (groupClique r φ).m = r := by
  have hr0 : (r == 0) = false := beq_false_of_ne (by omega)
  simp only [groupClique, GroupClique.graphOfBound, hr0, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-- Vertex list length bound: `|V(SAT.groupClique r φ)| ≤ r * 2 ^ (3 * ⌈|φ| / r⌉)`. -/
theorem length_groupClique_vertices_le (r : ℕ) (φ : CNF ℕ) :
    let graph := (groupClique r φ).graph
    let verts := graph.vertices
    verts.length ≤ r * 2 ^ (3 * ((φ.length + r - 1) / r)) := by
  dsimp only
  rw [groupClique, GroupClique.graphOfBound]
  split_ifs
  · simp
  · simp
  · unfold GroupClique.verticesOfBound
    simpa only [List.length_range, GroupClique.blockSize] using
      (List.length_flatMap_le fun i _ => by
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans_eq List.length_range :
        (GroupClique.verticesOfBound r φ (2 ^ (3 * GroupClique.blockSize φ r))).length ≤
          (List.range r).length * 2 ^ (3 * GroupClique.blockSize φ r))

/-- Vertex finset cardinality bound for `SAT.groupClique r φ`. -/
theorem card_groupClique_vertices_le (r : ℕ) (φ : CNF ℕ) :
    let graph := (groupClique r φ).graph
    let verts := graph.vertices
    verts.toFinset.card ≤ r * 2 ^ (3 * ((φ.length + r - 1) / r)) :=
  le_trans (List.toFinset_card_le _) (length_groupClique_vertices_le r φ)

/-- Soundness and completeness of `SAT.groupClique`: for every `r ≥ 1` and `φ : CNF ℕ`,
`SAT.groupClique r φ ∈ Clique ↔ φ ∈ ThreeSAT`. -/
theorem groupClique_mem_Clique_iff {r : ℕ} (hr : 1 ≤ r) (φ : CNF ℕ) :
    groupClique r φ ∈ Clique ↔ φ ∈ ThreeSAT := by
  have hr0 : (r == 0) = false := beq_false_of_ne (by omega)
  by_cases h3 : ∀ c ∈ φ, c.length ≤ 3
  · have hnot : (!φ.all fun c => decide (c.length ≤ 3)) = false := by
      simpa only [Bool.not_eq_false', List.all_eq_true, decide_eq_true_eq] using h3
    simp only [groupClique, GroupClique.graphOfBound, hr0, hnot, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => ⟨h3, satisfiable_of_mem_Clique hr h⟩,
      fun h => mem_Clique_of_satisfiable (fun i => ?_) h.2⟩
    exact Nat.pow_le_pow_right (by omega) (length_distinctVars_block_le h3)
  · have hnot : (!φ.all fun c => decide (c.length ≤ 3)) = true := by
      simpa only [Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq, not_le,
        not_forall, not_le, exists_prop] using h3
    simp only [groupClique, GroupClique.graphOfBound, hr0, hnot, Bool.false_eq_true, ↓reduceIte,
      mem_Clique_iff_mk]
    refine ⟨fun ⟨S, hSV, hclique⟩ => ?_, fun h => absurd h.1 h3⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hclique.card_eq ▸ hr)
    exact absurd (hSV v hv) List.not_mem_nil

/-! ### Polynomial-time computability of the bounded builder -/

@[local program_certificate]
private theorem computableInPolyTime_blockSize {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {r : γ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun g => GroupClique.blockSize (φ g) (r g)) encIn encUnary := by
  have hlen := SAT.computableInPolyTime_length hφ
  polytime [GroupClique.blockSize]

@[local program_certificate]
private theorem computableInPolyTime_block {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {r i : γ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun g => GroupClique.block (φ g) (r g) (i g)) encIn encCNF := by
  polytime [GroupClique.block]

@[local program_certificate]
private theorem computableInPolyTime_compat {γ : Type} {encIn : γ ↪ List Bool}
    {vs₁ vs₂ : γ → List ℕ} {a₁ a₂ : γ → ℕ}
    (hvs₁ : ComputableInPolyTime vs₁ encIn (encList encNat))
    (hvs₂ : ComputableInPolyTime vs₂ encIn (encList encNat))
    (ha₁ : ComputableInPolyTime a₁ encIn encNat)
    (ha₂ : ComputableInPolyTime a₂ encIn encNat) :
    ComputableInPolyTime
      (fun g => GroupClique.compat (vs₁ g) (vs₂ g) (a₁ g) (a₂ g)) encIn encBool := by
  polytime [GroupClique.compat, bitsAssignment]

@[local program_certificate]
private theorem computableInPolyTime_evalBlock {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {r i a : γ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime
      (fun g =>
        (GroupClique.block (φ g) (r g) (i g)).eval
          (bitsAssignment (GroupClique.block (φ g) (r g) (i g)).distinctVars (a g)))
      encIn encBool := by
  exact computableInPolyTime_eval_bitsAssignment.comp
    (g := fun g =>
      ((GroupClique.block (φ g) (r g) (i g),
        (GroupClique.block (φ g) (r g) (i g)).distinctVars), a g))
    (by polytime)

@[local program_certificate]
private theorem computableInPolyTime_vertex {γ : Type} {encIn : γ ↪ List Bool}
    {bound i a : γ → ℕ}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun g => GroupClique.vertex (bound g) (i g) (a g)) encIn encNat := by
  polytime [GroupClique.vertex]

@[local fun_prop, local program_certificate]
private theorem computableInPolyTime_verticesOfBound :
    ComputableInPolyTime
      (fun p : (ℕ × CNF ℕ) × ℕ => GroupClique.verticesOfBound p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encCNF) encUnary) (encList encNat) := by
  polytime [GroupClique.verticesOfBound]

@[local fun_prop, local program_certificate]
private theorem computableInPolyTime_edgesOfBound :
    ComputableInPolyTime
      (fun p : (ℕ × CNF ℕ) × ℕ => GroupClique.edgesOfBound p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encCNF) encUnary) (encList (encProd encNat encNat)) := by
  polytime [GroupClique.edgesOfBound]

private theorem computableInPolyTime_graphOfBound :
    ComputableInPolyTime
      (fun p : (ℕ × CNF ℕ) × ℕ => GroupClique.graphOfBound p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encCNF) encUnary) encCliqueInstance := by
  have := computableInPolyTime_all_length_le 3
  unfold GroupClique.graphOfBound
  fun_prop

/-- Uniform runtime and output-size bound for `(r, φ) ↦ SAT.groupClique r φ`: the exponential
exponent scales linearly in `3 * ((φ.length + r - 1) / r)` with polynomial degree `D` independent
of `r`. -/
theorem exists_computableInO_groupClique :
    ∃ C D : ℕ,
      ComputableInOWithOutput (fun p : ℕ × CNF ℕ => groupClique p.1 p.2)
        (encProd encUnary encCNF) encCliqueInstance
        (fun p => C * 2 ^ (D * (3 * GroupClique.blockSize p.2 p.1)) *
          ((encProd encUnary encCNF p).length + 1) ^ D)
        (fun p => C * 2 ^ (D * (3 * GroupClique.blockSize p.2 p.1)) *
          ((encProd encUnary encCNF p).length + 1) ^ D) :=
  ComputableInPolyTime.exists_computableInO_pad computableInPolyTime_graphOfBound (by polytime)

private lemma blockSize_real_le {m r : ℕ} (hr : 1 ≤ r) :
    (((m + r - 1) / r : ℕ) : ℝ) ≤ (m : ℝ) / (r : ℝ) + 1 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [div_add_one hr0.ne', le_div_iff₀ hr0]
  exact_mod_cast (Nat.div_mul_le_self (m + r - 1) r).trans (by omega)

end SAT

/-- A graph instance has no more declared vertices than the length of its encoding. -/
private lemma length_vertices_le_encCliqueInstance (x : CliqueInstance) :
    x.graph.vertices.length ≤ (encCliqueInstance x).length := by
  have h := length_le_encProd_left encGraph encNat (x.graph, x.m)
  rw [encCliqueInstance_apply]
  exact x.graph.length_vertices_le_encGraph.trans h

/-! ### Fixed-power bounds for parameterized Clique under SH -/

namespace SAT

/-- Relabel valid width-three formulas densely. Replace rejected widths with an empty clause so
both the input to the grouping compiler and its output have size controlled by the clause count. -/
private def prepareCliqueCNF (φ : CNF ℕ) : CNF ℕ :=
  if φ.all (fun c => decide (c.length ≤ 3)) then φ.denseRelabel else [[]]

private theorem prepareCliqueCNF_mem_iff (φ : CNF ℕ) :
    prepareCliqueCNF φ ∈ ThreeSAT ↔ φ ∈ ThreeSAT := by
  unfold prepareCliqueCNF
  split_ifs with hw
  · simp only [ThreeSAT, Set.mem_ofPred_eq, CNF.all_length_le_denseRelabel,
      CNF.satisfiable_denseRelabel]
  · have hwidth : ¬∀ c ∈ φ, c.length ≤ 3 := by simpa using hw
    exact ⟨fun ⟨_, _, hσ⟩ => by simp at hσ, fun h => (hwidth h.1).elim⟩

private theorem computableInPolyTime_prepareCliqueCNF :
    ComputableInPolyTime prepareCliqueCNF encCNF encCNF :=
  ComputableInPolyTime.ite' (computableInPolyTime_all_length_le 3)
    computableInPolyTime_denseRelabel (ComputableInPolyTime.const _)

private theorem length_enc_prepareCliqueCNF_le (φ : CNF ℕ) :
    (encCNF (prepareCliqueCNF φ)).length + 1 ≤ 128 * (φ.length + 1) ^ 2 := by
  unfold prepareCliqueCNF
  split_ifs with hw
  · have hwidth : ∀ c ∈ φ, c.length ≤ 3 := by simpa using hw
    have hv := φ.numVars_le_length_vars.trans (CNF.length_vars_le_mul_length hwidth)
    let n := φ.length + 1
    have hclause (c : Clause ℕ) (hc : c ∈ φ.denseRelabel) :
        (encList (encProd encNat encBool) c).length ≤ 51 * n := by
      have hlen := (CNF.all_length_le_denseRelabel φ).mpr hwidth c hc
      have henc := length_encList_le (encProd encNat encBool) c (b := 6 * n + 2) fun l hl => by
        have hbits := (Nat.size_le_self l.1).trans
          ((φ.mem_vars_denseRelabel_lt (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)).le.trans hv)
        enc_len [length_encNat_eq_size]
      exact henc.trans ((Nat.mul_le_mul_right _ hlen).trans (by dsimp only [n]; omega))
    have henc := length_encList_le (encList (encProd encNat encBool)) φ.denseRelabel hclause
    change (encList (encList (encProd encNat encBool)) φ.denseRelabel).length + 1 ≤ _
    rw [CNF.length_denseRelabel] at henc
    dsimp only [n] at henc
    nlinarith only [henc, Nat.zero_le φ.length, Nat.zero_le (φ.length ^ 2)]
  · exact (by decide : (encCNF ([[]] : CNF ℕ)).length + 1 ≤ 128).trans
      (Nat.le_mul_of_pos_right 128 (Nat.one_le_pow _ _ (by omega)))

/-- Round a fixed small power of the positive clause count upward to a power of two. -/
private def powerBlockCount (d m : ℕ) : ℕ := 2 ^ Nat.clog (2 ^ d) (m + 1)

private theorem one_le_powerBlockCount (d m : ℕ) : 1 ≤ powerBlockCount d m :=
  Nat.one_le_two_pow

private theorem powerBlockCount_bounds {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    (m + 1 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * powerBlockCount d m ∧
    (powerBlockCount d m : ℝ) ≤ 2 * (m + 1 : ℝ) ^ (1 / (d : ℝ)) := by
  have hb : 1 < (2 : ℕ) ^ d :=
    (by decide : 1 < (2 : ℕ) ^ 1).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hlog : Real.logb (((2 : ℕ) ^ d : ℕ) : ℝ) ((2 : ℕ) : ℝ) = 1 / (d : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb, Real.log_pow]
    field_simp [(Real.log_pos one_lt_two).ne']
  constructor
  · have hlower := Nat.rpow_logb_le_mul_pow_log (a := 2) hb (by decide) (m + 1)
    rw [hlog, Nat.cast_ofNat, Nat.cast_succ] at hlower
    refine hlower.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.log_le_clog (2 ^ d) (m + 1))
  · have hupper := Nat.pow_clog_le_mul_rpow_logb (a := 2) (n := m + 1) hb (by decide)
      (Nat.succ_ne_zero _)
    rwa [hlog, Nat.cast_ofNat, Nat.cast_succ] at hupper

private theorem computableInPolyTime_powerBlockCount (d : ℕ) :
    ComputableInPolyTime (fun φ : CNF ℕ => powerBlockCount d φ.length) encCNF encUnary :=
  ComputableInPolyTime.unary_pow_clog_const (by polytime) 2 (2 ^ d)

private def powerGroupingInput (d : ℕ) (φ : CNF ℕ) : ℕ × CNF ℕ :=
  (powerBlockCount d φ.length, prepareCliqueCNF φ)

private def powerGrouping (d : ℕ) (φ : CNF ℕ) : CliqueInstance :=
  groupClique (powerGroupingInput d φ).1 (powerGroupingInput d φ).2

private theorem powerGrouping_mem_iff (d : ℕ) (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ powerGrouping d φ ∈ Clique :=
  (prepareCliqueCNF_mem_iff φ).symm.trans
    (groupClique_mem_Clique_iff (one_le_powerBlockCount d φ.length) (prepareCliqueCNF φ)).symm

private theorem powerGrouping_m (d : ℕ) (φ : CNF ℕ) :
    (powerGrouping d φ).m = powerBlockCount d φ.length :=
  groupClique_snd (one_le_powerBlockCount d φ.length) _

private theorem powerGroupingInput_blockSize_le {d : ℕ} (hd : 2 ≤ d) (φ : CNF ℕ) :
    (GroupClique.blockSize (powerGroupingInput d φ).2 (powerGroupingInput d φ).1 : ℝ) ≤
      3 * (φ.length + 1 : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  let x : ℝ := φ.length + 1
  let r := powerBlockCount d φ.length
  let δ : ℝ := 1 / (d : ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hr : (0 : ℝ) < r := by exact_mod_cast one_le_powerBlockCount d φ.length
  have hδ : δ ≤ 1 := div_le_one_of_le₀ (by cast_linarith) (by positivity)
  have hq : 1 ≤ x ^ (1 - δ) := Real.one_le_rpow hx (sub_nonneg.mpr hδ)
  have hlen : (prepareCliqueCNF φ).length ≤ φ.length + 1 := by
    unfold prepareCliqueCNF; split_ifs <;> simp [CNF.length_denseRelabel]
  have hdiv : x / r ≤ 2 * x ^ (1 - δ) := by
    rw [Real.rpow_sub (by positivity : 0 < x), Real.rpow_one, ← mul_div_assoc,
      div_le_div_iff₀ hr (by positivity)]
    have h := (powerBlockCount_bounds hd φ.length).1
    nlinarith [show 0 ≤ x by positivity]
  have h₁ := blockSize_real_le (m := (prepareCliqueCNF φ).length)
    (one_le_powerBlockCount d φ.length)
  have h₂ : ((prepareCliqueCNF φ).length : ℝ) / r ≤ x / r :=
    div_le_div_of_nonneg_right (by
      dsimp only [x]
      exact_mod_cast hlen) hr.le
  change (GroupClique.blockSize (prepareCliqueCNF φ) r : ℝ) ≤ 3 * x ^ (1 - δ)
  exact h₁.trans (by linarith)

private theorem length_powerGroupingInput_le {d : ℕ} (hd : 2 ≤ d) (φ : CNF ℕ) :
    ((encProd encUnary encCNF (powerGroupingInput d φ)).length + 1 : ℝ) ≤
      134 * (φ.length + 1 : ℝ) ^ 2 := by
  have hx : (1 : ℝ) ≤ φ.length + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hδ : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by cast_linarith) (by positivity)
  have hr : (powerBlockCount d φ.length : ℝ) ≤ 2 * (φ.length + 1 : ℝ) :=
    (powerBlockCount_bounds hd φ.length).2.trans <| by
      simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx hδ) (by norm_num)
  have hlen : (encProd encUnary encCNF (powerGroupingInput d φ)).length =
      2 * powerBlockCount d φ.length + 1 + (encCNF (prepareCliqueCNF φ)).length := by
    enc_len [powerGroupingInput]
  rw [hlen]
  cast_nlinarith [length_enc_prepareCliqueCNF_le φ]

/-- A polynomial in the clause count can be absorbed into any positive power in the exponent. -/
private theorem logb_poly_le {x q : ℝ} (hx : 1 ≤ x) (hq : 0 < q) :
    Real.logb 2 (134 * x ^ (2 : ℕ)) ≤
      (Real.logb 2 134 + 2 / (q * Real.log 2)) * x ^ q := by
  have hlog : Real.logb 2 x ≤ x ^ q / (q * Real.log 2) := by
    rw [Real.logb, ← div_div]
    exact div_le_div_of_nonneg_right (Real.log_le_rpow_div (by linarith) hq)
      (Real.log_pos one_lt_two).le
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Nat.cast_ofNat]
  have heq : 2 * (x ^ q / (q * Real.log 2)) = 2 / (q * Real.log 2) * x ^ q := by ring
  nlinarith [Real.one_le_rpow hx hq.le, Real.logb_nonneg one_lt_two (by norm_num : (1 : ℝ) ≤ 134)]

private theorem powerGrouping_resources {d : ℕ} (hd : 2 ≤ d) :
    ∃ A e : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ComputableInTimeO (powerGrouping d) encCNF encCliqueInstance
        (fun φ => (2 : ℝ) ^ (A * (φ.length + 1 : ℝ) ^ (1 - 1 / (d : ℝ))) *
          ((encCNF φ).length + 1) ^ e) ∧
      ∀ φ, Real.logb 2 ((encCliqueInstance (powerGrouping d φ)).length + 1 : ℝ) ≤
        B * (φ.length + 1 : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  let q : ℝ := 1 - 1 / (d : ℝ)
  have hq : 0 < q := sub_pos.mpr ((div_lt_one (by cast_linarith)).mpr (by cast_linarith))
  obtain ⟨e, _, hprep⟩ :=
    ((computableInPolyTime_powerBlockCount d).prod
      computableInPolyTime_prepareCliqueCNF).exists_degree
  obtain ⟨C, D, hgroup⟩ := exists_computableInO_groupClique
  obtain ⟨l, hlength⟩ := hgroup.length_le_time
  let H : ℝ := Real.logb 2 134 + 2 / (q * Real.log 2)
  have hH : 0 ≤ H := add_nonneg (Real.logb_nonneg one_lt_two (by norm_num)) (by positivity)
  let Y : ℝ := 9 * D + H * D
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  let K : ℝ := (l + 1 : ℝ) * (C + 1 : ℝ)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg l)) (le_add_of_nonneg_left (Nat.cast_nonneg C))
  let groupTime (φ : CNF ℕ) : ℕ :=
    let input := powerGroupingInput d φ
    C * 2 ^ (D * (3 * GroupClique.blockSize input.2 input.1)) *
      ((encProd encUnary encCNF input).length + 1) ^ D
  have hGroupTime (φ : CNF ℕ) :
      (groupTime φ : ℝ) ≤ C * (2 : ℝ) ^ (Y * (φ.length + 1 : ℝ) ^ q) := by
    let x : ℝ := φ.length + 1
    let N := (encProd encUnary encCNF (powerGroupingInput d φ)).length
    let s := GroupClique.blockSize (powerGroupingInput d φ).2 (powerGroupingInput d φ).1
    have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hlog₂ : Real.logb 2 (N + 1 : ℝ) ≤ H * x ^ q :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity)
        (length_powerGroupingInput_le hd φ)).trans (logb_poly_le hx hq)
    have hP : (N + 1 : ℝ) ≤ 2 ^ (H * x ^ q) :=
      (Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le one_le_two hlog₂)
    have hT : (2 : ℝ) ^ (D * (3 * s) : ℕ) ≤ 2 ^ (9 * D * x ^ q) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      cast_nlinarith [mul_le_mul_of_nonneg_left (powerGroupingInput_blockSize_le hd φ)
        (Nat.cast_nonneg (α := ℝ) D)]
    change ((C * 2 ^ (D * (3 * s)) * (N + 1) ^ D : ℕ) : ℝ) ≤ _
    push_cast
    calc _ ≤ (C : ℝ) * ((2 : ℝ) ^ (9 * D * x ^ q) * ((2 : ℝ) ^ (H * x ^ q)) ^ D) := by
          rw [mul_assoc]; gcongr
      _ = _ := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (H * x ^ q)) D, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_add two_pos]
          congr 2; dsimp only [Y, x]; ring
  have hlogK := Real.logb_nonneg one_lt_two hK
  refine ⟨⌈Y⌉₊, e, Real.logb 2 K + Y, add_nonneg hlogK hY, ?_, ?_⟩
  · refine (ComputableInTimeO.of_computableInO (hgroup.comp hprep.inO)
      (T := fun φ => (C + 1 : ℝ) * ((2 : ℝ) ^ ((⌈Y⌉₊ : ℝ) * (φ.length + 1 : ℝ) ^ q) *
        ((encCNF φ).length + 1) ^ e)) (fun φ => ?_)).mono (C + 1)
      (fun _ => by push_cast; exact le_add_of_nonneg_right (by positivity))
      (fun _ => by positivity)
    let P : ℝ := ((encCNF φ).length + 1 : ℝ) ^ e
    let X : ℝ := (2 : ℝ) ^ ((⌈Y⌉₊ : ℝ) * (φ.length + 1 : ℝ) ^ q)
    have hP : 1 ≤ P := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hX : 1 ≤ X := Real.one_le_rpow one_le_two (by positivity)
    have ht : (groupTime φ : ℝ) ≤ C * X := (hGroupTime φ).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right (Nat.le_ceil Y) (by positivity))) (Nat.cast_nonneg C)
    change ((((encCNF φ).length + 1) ^ e + groupTime φ : ℕ) : ℝ) ≤ (C + 1 : ℝ) * (X * P)
    push_cast; change P + (groupTime φ : ℝ) ≤ (C + 1 : ℝ) * (X * P)
    nlinarith [le_mul_of_one_le_left (zero_le_one.trans hP) hX,
      le_mul_of_one_le_right (zero_le_one.trans hX) hP, Nat.cast_nonneg (α := ℝ) C]
  · intro φ
    let x : ℝ := φ.length + 1
    let X : ℝ := (2 : ℝ) ^ (Y * x ^ q)
    have hxq := Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg φ.length)) hq.le
    have hX : 1 ≤ X := Real.one_le_rpow one_le_two (by positivity)
    have hlen : ((encCliqueInstance (powerGrouping d φ)).length : ℝ) ≤
        l * ((groupTime φ : ℝ) + 1) := by exact_mod_cast hlength (powerGroupingInput d φ)
    have ht : (groupTime φ : ℝ) ≤ C * X := hGroupTime φ
    have hLX : ((encCliqueInstance (powerGrouping d φ)).length : ℝ) + 1 ≤ K * X := by
      have hTX : (groupTime φ : ℝ) + 1 ≤ (C + 1 : ℝ) * X := by linarith
      have h1 : 1 ≤ (C + 1 : ℝ) * X :=
        one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg C)) hX
      have h2 := mul_le_mul_of_nonneg_left hTX (Nat.cast_nonneg (α := ℝ) l)
      dsimp only [K]; linarith
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hLX
    rw [Real.logb_mul (zero_lt_one.trans_le hK).ne' (zero_lt_one.trans_le hX).ne',
      show Real.logb 2 X = Y * x ^ q from Real.logb_rpow two_pos one_lt_two.ne'] at hlog
    nlinarith [mul_le_mul_of_nonneg_left hxq hlogK]

end SAT

open SAT in
/-- Under SH, parameterized Clique admits no deterministic multitape algorithm in time
`2 ^ O((k + 1) ^ a) * (L + 1) ^ O((k + 1) ^ p)` for fixed `a > 0` and `0 < p < 1`,
where `L` is the length of the binary graph and target-size encoding. The clause grouping
chooses `k` within a constant factor of a small fixed power of the clause count. -/
theorem SH.not_clique_powerEnc (hSH : SH) {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (hp1 : p < 1)
    (C D : ℕ) :
    ¬DecidableInTimeO Clique encCliqueInstance (fun x =>
      (2 : ℝ) ^ (C * (x.m + 1 : ℝ) ^ a) *
        ((encCliqueInstance x).length + 1 : ℝ) ^ (D * (x.m + 1 : ℝ) ^ p)) := by
  intro h
  obtain ⟨d, hd⟩ := exists_nat_gt (max a 2)
  have hd₂ : 2 ≤ d := by exact_mod_cast ((le_max_right a 2).trans hd.le : (2 : ℝ) ≤ d)
  have hdpos : (0 : ℝ) < d := by cast_linarith
  let δ : ℝ := 1 / (d : ℝ)
  let q := 1 - δ
  let b := max (δ * a) (δ * p + q)
  have hδ : 0 < δ := one_div_pos.mpr hdpos
  have hb₁ : b < 1 := max_lt
    (by
      rw [one_div_mul_eq_div, div_lt_one hdpos]
      exact (le_max_left a 2).trans_lt hd)
    (by
      dsimp only [q]
      nlinarith)
  let budget (x : CliqueInstance) : ℝ :=
    (x.m + 1 : ℝ) ^ a + (x.m + 1 : ℝ) ^ p * Real.logb 2 ((encCliqueInstance x).length + 1 : ℝ)
  let μ (x : CliqueInstance) : ℕ := ⌈budget x⌉₊
  have hlog0 (x : CliqueInstance) : 0 ≤ Real.logb 2 ((encCliqueInstance x).length + 1 : ℝ) :=
    Real.logb_nonneg one_lt_two (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hfast : DecidableInPowerExpTime Clique encCliqueInstance μ 1 := by
    refine ⟨C + D, 0, h.mono 1 (fun x => ?_) (fun _ => by positivity)⟩
    simp only [Real.rpow_one, pow_zero, mul_one, Nat.cast_one, one_mul]
    let k : ℝ := x.m + 1
    let L : ℝ := (encCliqueInstance x).length + 1
    have hceil : budget x ≤ (μ x : ℝ) + 1 :=
      (Nat.le_ceil (budget x)).trans (le_add_of_nonneg_right zero_le_one)
    have hK : k ^ a ≤ (μ x : ℝ) + 1 :=
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (hlog0 x))).trans hceil
    have hP : k ^ p * Real.logb 2 L ≤ (μ x : ℝ) + 1 :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ k ^ a)).trans hceil
    have hEq : L ^ (D * k ^ p) = (2 : ℝ) ^ ((D * k ^ p) * Real.logb 2 L) := by
      rw [mul_comm (D * k ^ p), Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos one_lt_two.ne' (by positivity)]
    change (2 : ℝ) ^ (C * k ^ a) * L ^ (D * k ^ p) ≤ 2 ^ _ + 1
    rw [hEq, ← Real.rpow_add two_pos]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
      (le_add_of_nonneg_right zero_le_one)
    push_cast
    rw [mul_assoc (D : ℝ)]
    nlinarith [Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) D]
  obtain ⟨A, e, B, hB, hred, hlen⟩ := powerGrouping_resources hd₂
  apply hSH.not_decidableInPowerExpTime_of_reduction (q := q) (b := b) (p := 1)
    (sub_lt_self _ hδ) ((mul_pos hδ ha).trans_le (le_max_left _ _)) zero_lt_one (by simpa using hb₁)
    _ (powerGrouping_mem_iff d) _ hfast
  · refine ⟨A, e, hred.mono 1 (fun φ => ?_) (fun _ => by positivity)⟩
    have hbase : (φ.length + 1 : ℝ) ≤ ((φ.numVars + φ.length : ℕ) + 1 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.le_add_left φ.length φ.numVars) 1
    have hq₀ : 0 ≤ q := sub_nonneg.mpr (div_le_one_of_le₀ (by cast_linarith) hdpos.le)
    simp only [Nat.cast_one, one_mul]
    exact (two_rpow_mul_pow_le_two_rpow_mul_pow
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hq₀)
        (Nat.cast_nonneg A)) le_rfl).trans (le_add_of_nonneg_right zero_le_one)
  · intro η hη
    let W : ℝ := (3 : ℝ) ^ a + (3 : ℝ) ^ p * B + 2
    refine ⟨⌈W⌉₊, fun φ => ?_⟩
    let x : ℝ := φ.length + 1
    let y := powerGrouping d φ
    let z : ℝ := (φ.numVars + φ.length : ℕ) + 1
    have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hxz : x ≤ z := by
      dsimp only [x, z]
      exact_mod_cast Nat.add_le_add_right (Nat.le_add_left φ.length φ.numVars) 1
    have hk : (y.m + 1 : ℝ) ≤ 3 * x ^ δ := by
      change ((powerGrouping d φ).m + 1 : ℝ) ≤ _
      rw [powerGrouping_m]
      have h : (powerBlockCount d φ.length : ℝ) ≤ 2 * x ^ δ :=
        (powerBlockCount_bounds hd₂ φ.length).2
      linarith [Real.one_le_rpow hx hδ.le]
    have hpow_m {r : ℝ} (hr : 0 ≤ r) : (y.m + 1 : ℝ) ^ r ≤ (3 : ℝ) ^ r * x ^ (δ * r) := by
      have h := Real.rpow_le_rpow (by positivity) hk hr
      rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h
    have hA : (y.m + 1 : ℝ) ^ a ≤ (3 : ℝ) ^ a * x ^ b :=
      (hpow_m ha.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)) (by positivity))
    have hP : (y.m + 1 : ℝ) ^ p * Real.logb 2 ((encCliqueInstance y).length + 1 : ℝ) ≤
        (3 : ℝ) ^ p * B * x ^ b := calc
      _ ≤ ((3 : ℝ) ^ p * x ^ (δ * p)) * (B * x ^ q) :=
          mul_le_mul (hpow_m hp.le) (hlen φ) (hlog0 y) (by positivity)
      _ = (3 : ℝ) ^ p * B * x ^ (δ * p + q) := by
          rw [Real.rpow_add (by positivity)]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)) (by positivity)
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ budget y from add_nonneg (by positivity) (mul_nonneg (by positivity) (hlog0 y)))
    have hb0 : 0 ≤ b := (mul_pos hδ ha).le.trans (le_max_left _ _)
    have hsmall : (μ y + 1 : ℝ) ≤ W * x ^ b := by
      have hsum : budget y ≤ ((3 : ℝ) ^ a + (3 : ℝ) ^ p * B) * x ^ b := by
        dsimp only [budget]
        rw [add_mul]
        exact add_le_add hA hP
      dsimp only [μ, W]
      nlinarith [Real.one_le_rpow hx hb0]
    have hpow : x ^ b ≤ z ^ (b + η) :=
      (Real.rpow_le_rpow (by positivity) hxz hb0).trans
        (Real.rpow_le_rpow_of_exponent_le (hx.trans hxz) (le_add_of_nonneg_right hη.le))
    exact hsmall.trans (mul_le_mul ((Nat.le_ceil W).trans (le_add_of_nonneg_right zero_le_one))
      hpow (by positivity) (by positivity))

/-- Under SH, parameterized Clique admits no deterministic multitape algorithm in time
`2 ^ O((k + 1) ^ a) * (|V| + 1) ^ O((k + 1) ^ p) * (L + 1) ^ O(1)` for fixed
`a > 0` and `0 < p < 1`. The vertex-count factor uses the length of the declared vertex list,
and `L` is the length of the binary graph and target-size encoding. -/
theorem SH.not_clique_powerVertex (hSH : SH) {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (hp1 : p < 1)
    (C D e : ℕ) :
    ¬DecidableInTimeO Clique encCliqueInstance (fun x =>
      (2 : ℝ) ^ (C * (x.m + 1 : ℝ) ^ a) *
        (x.graph.vertices.length + 1 : ℝ) ^ (D * (x.m + 1 : ℝ) ^ p) *
        ((encCliqueInstance x).length + 1) ^ e) := by
  intro h
  apply hSH.not_clique_powerEnc ha hp hp1 C (D + e)
  refine h.mono 1 (fun x => ?_) (fun _ => by positivity)
  let L : ℝ := (encCliqueInstance x).length + 1
  let k : ℝ := x.m + 1
  have hVL : (x.graph.vertices.length + 1 : ℝ) ≤ L := by
    dsimp only [L]; exact_mod_cast Nat.add_le_add_right (length_vertices_le_encCliqueInstance x) 1
  have he : D * k ^ p + e ≤ (D + e : ℕ) * k ^ p := by
    push_cast; rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg e)
      (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) hp.le))
  simp only [Nat.cast_one, one_mul]
  change (2 : ℝ) ^ (C * k ^ a) * (x.graph.vertices.length + 1 : ℝ) ^ (D * k ^ p) * L ^ e ≤
    2 ^ (C * k ^ a) * L ^ ((D + e : ℕ) * k ^ p) + 1
  calc _ ≤ (2 : ℝ) ^ (C * k ^ a) * L ^ (D * k ^ p) * L ^ e := by
        gcongr
     _ = (2 : ℝ) ^ (C * k ^ a) * L ^ (D * k ^ p + e) := by
        rw [Real.rpow_add (by positivity), Real.rpow_natCast, mul_assoc]
     _ ≤ _ := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) he)
        (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

end Cslib.Complexity
