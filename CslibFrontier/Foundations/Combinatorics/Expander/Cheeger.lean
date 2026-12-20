/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.MarkovChain.Conductance
import CslibFrontier.Tactic.LinarithCast

/-!
# Cheeger's inequality for regular graphs

The edge expansion `h(G)` of a regular graph measures combinatorially how well it is connected: it
is the least number of edges leaving a set of at most half of the vertices, per vertex of the set.
Its spectral counterpart is the gap `1 - λ₂(G)` between the two largest eigenvalues of the walk
operator (`walkEuclidean_eigenvalues_zero`, `secondEigenvalue_eq_walkEuclidean_eigenvalues_one`).
The **discrete Cheeger inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09] says that the two agree up to a square: for a
`d`-regular graph,

`d (1 - λ₂(G)) / 2 ≤ h(G) ≤ d √(2 (1 - λ₂(G)))`.

The edge expansion `h(G)` (`edgeExpansion`) is normalized as in
[Hoory, Linial and Wigderson, Definition 2.1][HooryLinialWigderson2006]: it is the minimum of
`e(S, Sᶜ) / |S|` over the nonempty sets `S` of at most half of the vertices, where `e(S, Sᶜ)` counts
the edges between `S` and its complement; [Arora and Barak, Section 21.2][AroraBarak09] divides it
by `d`. The second eigenvalue `λ₂(G)` (`secondEigenvalue`) is the supremum of the Rayleigh quotient
`𝔼 f · G.walk f / 𝔼 f²` over the nonzero functions `f` of expectation zero
(`secondEigenvalue_eq_orthogonalWalk_eigenvalues_zero`). It lies between `-λ(G)`
and `λ(G)`, and equals the spectral expansion `λ(G)` when the walk operator is positive
semidefinite. Both are defined without spectral theory and used through their characterizations
`secondEigenvalue_le_iff` and `le_edgeExpansion_iff`; on fewer than two vertices both are `0` by
convention.

The easy half is the one-sided expander mixing lemma
`le_card_interedges_compl_of_expect_mul_walk_le`. The hard half specializes the reversible
Markov-chain Cheeger inequality
(`Cslib.Probability.MarkovChain.IsReversible.conductance_sq_div_two_le_spectralGap`) to the
reversible walk induced by the symmetric edge multiplicities `G.edgeCount` and constant vertex
weight `|D|`, whose stationary distribution is uniform, whose cut flow is `e(S, Sᶜ) / (|V| |D|)`,
and whose Dirichlet form is `𝔼 f² - 𝔼 f · G.walk f`.

Edge expansion bounds `λ₂(G)` but not `λ(G)`: a bipartite graph can be a good edge expander, yet
`-1` is an eigenvalue of its walk operator. The lazy walk `(f + G.walk f) / 2` of the lazy graph
`Cslib.RotationMap.lazy`, which stays put with probability `1 / 2`, is positive semidefinite, so
its spectral expansion is at most `1 - h(G)² / (4 d²)`
(`Cslib.RotationMap.spectralExpansion_lazy_le_one_sub_edgeExpansion_sq_div`).

## Main definitions

* `Cslib.RotationMap.secondEigenvalue`: the second eigenvalue `λ₂(G)` of the walk operator.
* `Cslib.RotationMap.edgeExpansion`: the edge expansion `h(G)`.

## Main results

* `Cslib.RotationMap.secondEigenvalue_le_iff`, `Cslib.RotationMap.le_edgeExpansion_iff`: the
  characterizations of `λ₂(G)` and `h(G)`.
* `Cslib.RotationMap.edgeExpansion_mul_card_div_three_le_card_interedges`: at least
  `h(G) |V| / 3` edges leave every set of between a third and two thirds of the vertices.
* `Cslib.RotationMap.abs_secondEigenvalue_le_spectralExpansion`: `|λ₂(G)| ≤ λ(G)`.
* `Cslib.RotationMap.spectralExpansion_eq_secondEigenvalue_of_nonneg`: `λ(G) = λ₂(G)` when the
  walk operator is positive semidefinite.
* `Cslib.RotationMap.card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion`,
  `Cslib.RotationMap.le_edgeExpansion_of_spectralExpansion_le`: the easy half of Cheeger's
  inequality.
* `Cslib.RotationMap.expect_mul_walk_le_of_mul_card_le_card_interedges_compl`: the hard half of
  Cheeger's inequality in one-sided form, from any lower bound on the edges leaving small sets.
* `Cslib.RotationMap.edgeExpansion_le_card_mul_sqrt`,
  `Cslib.RotationMap.secondEigenvalue_le_one_sub_edgeExpansion_sq_div`: the hard half of
  Cheeger's inequality.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V D : Type*} [Fintype V] [Fintype D] (G : RotationMap V D)

section SecondEigenvalue

/-- The **second eigenvalue** `λ₂(G)` of the walk operator: the supremum of the Rayleigh quotient
`𝔼 v, f v * G.walk f v / 𝔼 v, f v ^ 2` over the nonzero functions `f` of expectation zero, that
is over the nonzero functions orthogonal to the constants. When `V` has at most one vertex there
is no such function, and `λ₂(G) = 0` by convention. Otherwise, as the walk operator is
self-adjoint and fixes the constants, this is the largest eigenvalue of its restriction to the
functions of expectation zero (`secondEigenvalue_eq_orthogonalWalk_eigenvalues_zero`) and its
second largest eigenvalue on the full space counted with multiplicity
(`secondEigenvalue_eq_walkEuclidean_eigenvalues_one`), but nothing here depends on spectral
theory: `λ₂(G)` is used through `expect_mul_walk_le_secondEigenvalue_mul` and
`secondEigenvalue_le_iff`. -/
noncomputable def secondEigenvalue : ℝ :=
  ⨆ f : {f : V → ℝ // 𝔼 v, f v = 0 ∧ f ≠ 0}, (𝔼 v, f.val v * G.walk f.val v) / 𝔼 v, f.val v ^ 2

/-- With at least two vertices, some nonzero function has expectation zero. -/
private theorem exists_expect_eq_zero_ne_zero [Nontrivial V] :
    ∃ f : V → ℝ, 𝔼 v, f v = 0 ∧ f ≠ 0 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  exact ⟨Pi.single a 1 - Pi.single b 1, by simp [Fintype.expect_eq_sum_div_card],
    fun h ↦ by simpa [hab] using congrFun h a⟩

/-- The Rayleigh quotient of a function of expectation zero is at most `λ(G)`. -/
private theorem div_le_spectralExpansion {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    (𝔼 v, f v * G.walk f v) / 𝔼 v, f v ^ 2 ≤ G.spectralExpansion :=
  div_le_of_le_mul₀ (expect_nonneg fun _ _ ↦ sq_nonneg _) G.spectralExpansion_nonneg
    ((le_abs_self _).trans (G.abs_expect_mul_walk_le hf))

/-- The Rayleigh quotients of the nonzero functions of expectation zero are bounded above. -/
private theorem bddAbove_range_div :
    BddAbove (Set.range fun f : {f : V → ℝ // 𝔼 v, f v = 0 ∧ f ≠ 0} ↦
      (𝔼 v, f.val v * G.walk f.val v) / 𝔼 v, f.val v ^ 2) :=
  ⟨G.spectralExpansion, Set.forall_mem_range.2 fun f ↦ G.div_le_spectralExpansion f.property.1⟩

/-- For `f` of expectation zero, `𝔼 v, f v * G.walk f v ≤ λ₂(G) 𝔼 f²`. -/
theorem expect_mul_walk_le_secondEigenvalue_mul {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    𝔼 v, f v * G.walk f v ≤ G.secondEigenvalue * 𝔼 v, f v ^ 2 :=
  (eq_or_ne f 0).elim (fun h ↦ by simp [h]) fun hf0 ↦
    (div_le_iff₀ (Fintype.expect_sq_pos hf0)).1 (le_ciSup G.bddAbove_range_div ⟨f, hf, hf0⟩)

/-- On at least two vertices, `λ₂(G) ≤ μ` exactly when `𝔼 v, f v * G.walk f v ≤ μ 𝔼 f²` for every
function `f` of expectation zero. -/
theorem secondEigenvalue_le_iff [Nontrivial V] {μ : ℝ} :
    G.secondEigenvalue ≤ μ ↔
      ∀ f : V → ℝ, 𝔼 v, f v = 0 → 𝔼 v, f v * G.walk f v ≤ μ * 𝔼 v, f v ^ 2 :=
  ⟨fun h _ hf ↦ (G.expect_mul_walk_le_secondEigenvalue_mul hf).trans
    (mul_le_mul_of_nonneg_right h (expect_nonneg fun _ _ ↦ sq_nonneg _)), fun h ↦
    have := nonempty_subtype.2 (exists_expect_eq_zero_ne_zero (V := V))
    ciSup_le fun f ↦ (div_le_iff₀ (Fintype.expect_sq_pos f.property.2)).2 (h f.val f.property.1)⟩

/-- On at most one vertex, `λ₂(G) = 0` by convention. -/
theorem secondEigenvalue_eq_zero_of_subsingleton [Subsingleton V] : G.secondEigenvalue = 0 :=
  @Real.iSup_of_isEmpty _ ⟨fun ⟨_, hf, hf0⟩ ↦ hf0 <| funext fun v ↦
    have : Unique V := uniqueOfSubsingleton v
    by simpa only [Fintype.expect_unique, Pi.zero_apply, Subsingleton.elim default v] using hf⟩ _

/-- The second eigenvalue is at most the spectral expansion. -/
theorem secondEigenvalue_le_spectralExpansion : G.secondEigenvalue ≤ G.spectralExpansion :=
  Real.iSup_le (fun f ↦ G.div_le_spectralExpansion f.property.1) G.spectralExpansion_nonneg

/-- The second eigenvalue is at least minus the spectral expansion. -/
theorem neg_spectralExpansion_le_secondEigenvalue : -G.spectralExpansion ≤ G.secondEigenvalue := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [G.secondEigenvalue_eq_zero_of_subsingleton, G.spectralExpansion_nonneg]
  obtain ⟨f, hf, hf0⟩ := exists_expect_eq_zero_ne_zero (V := V)
  exact ((le_div_iff₀ (Fintype.expect_sq_pos hf0)).2
    ((neg_mul G.spectralExpansion _).symm ▸ neg_le_of_abs_le (G.abs_expect_mul_walk_le hf))).trans
    (le_ciSup G.bddAbove_range_div ⟨f, hf, hf0⟩)

/-- The second eigenvalue is at most the spectral expansion in absolute value. -/
theorem abs_secondEigenvalue_le_spectralExpansion : |G.secondEigenvalue| ≤ G.spectralExpansion :=
  abs_le.2 ⟨G.neg_spectralExpansion_le_secondEigenvalue, G.secondEigenvalue_le_spectralExpansion⟩

/-- The second eigenvalue is at most one. -/
theorem secondEigenvalue_le_one : G.secondEigenvalue ≤ 1 :=
  G.secondEigenvalue_le_spectralExpansion.trans G.spectralExpansion_le_one

/-- The second eigenvalue is at least minus one. -/
theorem neg_one_le_secondEigenvalue : -1 ≤ G.secondEigenvalue :=
  (neg_le_neg G.spectralExpansion_le_one).trans G.neg_spectralExpansion_le_secondEigenvalue

/-- The correlation of any function with its image under the walk operator is at most its second
moment in absolute value. -/
theorem abs_expect_mul_walk_le_expect_sq (f : V → ℝ) :
    |𝔼 v, f v * G.walk f v| ≤ 𝔼 v, f v ^ 2 :=
  abs_le_of_sq_le_sq ((sq (𝔼 v, f v ^ 2)).symm ▸ (expect_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left (G.expect_walk_sq_le f) (expect_nonneg fun _ _ ↦ sq_nonneg _)))
    (expect_nonneg fun _ _ ↦ sq_nonneg _)

/-- If the walk operator is positive semidefinite, `0 ≤ 𝔼 v, f v * G.walk f v` for every `f`, then
the spectral expansion is the second eigenvalue: `λ(G) = λ₂(G)`. -/
theorem spectralExpansion_eq_secondEigenvalue_of_nonneg
    (h : ∀ f : V → ℝ, 0 ≤ 𝔼 v, f v * G.walk f v) :
    G.spectralExpansion = G.secondEigenvalue := by
  refine le_antisymm ?_ G.secondEigenvalue_le_spectralExpansion
  have hlam : 0 ≤ G.secondEigenvalue :=
    Real.iSup_nonneg fun f ↦ div_nonneg (h f.val) (expect_nonneg fun _ _ ↦ sq_nonneg _)
  refine (spectralExpansion_le_iff hlam).2 fun f hf ↦ ?_
  have hq (t : ℝ) : 0 ≤ (𝔼 v, G.walk f v * G.walk (G.walk f) v) - t * (𝔼 v, G.walk f v ^ 2) -
      (t * (𝔼 v, G.walk f v ^ 2) - t * (t * 𝔼 v, f v * G.walk f v)) := by
    simpa [sub_mul, mul_sub, mul_assoc, mul_left_comm (G.walk f _) t, mul_left_comm (f _) t,
      expect_sub_distrib, ← mul_expect, G.expect_mul_walk_comm f (G.walk f), ← sq] using
      h (G.walk f - t • f)
  have h1 := G.expect_mul_walk_le_secondEigenvalue_mul hf
  have h2 := G.expect_mul_walk_le_secondEigenvalue_mul (G.expect_walk_eq_zero hf)
  rcases hlam.eq_or_lt with h0 | hpos
  · rw [← h0] at h1 h2 ⊢
    linarith [hq 1]
  · nlinarith only [hq G.secondEigenvalue, h1, h2, hpos, sq_nonneg G.secondEigenvalue]

end SecondEigenvalue

section EdgeExpansion

variable [DecidableEq V]

/-- The **edge expansion** `h(G)`
[Hoory, Linial and Wigderson, Definition 2.1][HooryLinialWigderson2006]: the least ratio
`e(S, Sᶜ) / |S|` of the number `e(S, Sᶜ)` of edges leaving `S` to the size of `S`, over the nonempty
sets `S` of at most half of the vertices. It counts edges, so `0 ≤ h(G) ≤ |D|`;
[Arora and Barak, Section 21.2][AroraBarak09] divides it by the degree `|D|` instead. When `V` has
at most one vertex there is no such set, and `h(G) = 0` by convention. -/
noncomputable def edgeExpansion : ℝ :=
  ⨅ S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V},
    (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val

/-- The edge expansion is nonnegative. -/
theorem edgeExpansion_nonneg : 0 ≤ G.edgeExpansion :=
  Real.iInf_nonneg fun _ ↦ by positivity

/-- At least `h(G) |S|` edges leave every set `S` of at most half of the vertices. -/
theorem edgeExpansion_mul_card_le {S : Finset V} (hS : 2 * #S ≤ Fintype.card V) :
    G.edgeExpansion * #S ≤ #(G.interedges S Sᶜ) :=
  S.eq_empty_or_nonempty.elim (fun h ↦ by simp [h]) fun hne ↦
    (le_div_iff₀ (Nat.cast_pos.2 hne.card_pos)).1 <|
      ciInf_le (f := fun S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} ↦
        (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val)
        ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩ ⟨S, hne, hS⟩

/-- On at least two vertices, `c ≤ h(G)` exactly when at least `c |S|` edges leave every set `S` of
at most half of the vertices. -/
theorem le_edgeExpansion_iff [Nontrivial V] {c : ℝ} :
    c ≤ G.edgeExpansion ↔
      ∀ S : Finset V, 2 * #S ≤ Fintype.card V → c * #S ≤ #(G.interedges S Sᶜ) :=
  ⟨fun h S hS ↦ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
    (G.edgeExpansion_mul_card_le hS), fun h ↦
    have : Nonempty {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} :=
      ⟨⟨{Classical.arbitrary V}, singleton_nonempty _,
        by simpa only [card_singleton, mul_one] using Nat.succ_le_of_lt Fintype.one_lt_card⟩⟩
    le_ciInf fun S ↦ (le_div_iff₀ (Nat.cast_pos.2 S.property.1.card_pos)).2 (h S.val S.property.2)⟩

/-- On at most one vertex, `h(G) = 0` by convention. -/
theorem edgeExpansion_eq_zero_of_subsingleton [Subsingleton V] : G.edgeExpansion = 0 :=
  @Real.iInf_of_isEmpty _ ⟨fun ⟨_, hne, hS⟩ ↦ by
    linarith [Fintype.card_le_one_iff_subsingleton.2 ‹_›, hne.card_pos]⟩ _

/-- The edge expansion is at most the degree `|D|`. -/
theorem edgeExpansion_le_card : G.edgeExpansion ≤ Fintype.card D := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact G.edgeExpansion_eq_zero_of_subsingleton.trans_le (Nat.cast_nonneg _)
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have h := G.edgeExpansion_mul_card_le (S := {v}) (by simp [Nat.succ_le_of_lt Fintype.one_lt_card])
  simpa using h.trans (Nat.cast_le.2 (Nat.le_of_add_left_le
    (G.card_interedges_add_card_interedges_compl {v} {v}).le))

/-- At least `h(G) |V| / 3` edges leave every set of between a third and two thirds of the
vertices: the set, or its complement, has at most half and at least a third of the vertices. -/
theorem edgeExpansion_mul_card_div_three_le_card_interedges {S : Finset V}
    (h₁ : Fintype.card V ≤ 3 * #S) (h₂ : 3 * #S ≤ 2 * Fintype.card V) :
    G.edgeExpansion * Fintype.card V / 3 ≤ #(G.interedges S Sᶜ) := by
  have hc := card_add_card_compl S
  rcases le_or_gt (2 * #S) (Fintype.card V) with h | h
  · cast_nlinarith [G.edgeExpansion_mul_card_le h, G.edgeExpansion_nonneg]
  · cast_nlinarith [G.card_interedges_comm Sᶜ S ▸ compl_compl S ▸
      G.edgeExpansion_mul_card_le (S := Sᶜ) (by omega), G.edgeExpansion_nonneg]

end EdgeExpansion

section Cheeger

variable [DecidableEq V]

/-- **The easy half of Cheeger's inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09]: on at least two vertices,
`|D| (1 - λ₂(G)) / 2 ≤ h(G)`. -/
theorem card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion [Nontrivial V] :
    Fintype.card D * (1 - G.secondEigenvalue) / 2 ≤ G.edgeExpansion := by
  refine G.le_edgeExpansion_iff.2 fun S hS ↦ le_trans ?_
    (G.le_card_interedges_compl_of_expect_mul_walk_le
      (fun _ hf ↦ G.expect_mul_walk_le_secondEigenvalue_mul hf) S)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos (Nat.cast_pos.2 Fintype.card_pos)]
  cast_nlinarith [card_compl_add_card S, mul_nonneg (mul_nonneg
    (sub_nonneg.2 G.secondEigenvalue_le_one) (Nat.cast_nonneg (Fintype.card D)))
    (Nat.cast_nonneg #S)]

variable {G} in
/-- By the easy half of Cheeger's inequality, a regular multigraph on at least two vertices of
spectral expansion at most `μ` has edge expansion at least `|D| (1 - μ) / 2`. -/
theorem le_edgeExpansion_of_spectralExpansion_le [Nontrivial V] {μ : ℝ}
    (hG : G.spectralExpansion ≤ μ) :
    Fintype.card D * (1 - μ) / 2 ≤ G.edgeExpansion := by
  refine le_trans ?_ G.card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion
  have := G.secondEigenvalue_le_spectralExpansion.trans hG
  gcongr

omit [Fintype V] in
/-- Summing edge multiplicities over `A × B` counts the darts from `A` to `B`. -/
theorem sum_edgeCount_eq_card_interedges (A B : Finset V) :
    ∑ u ∈ A, ∑ v ∈ B, G.edgeCount u v = #(G.interedges A B) := by
  rw [interedges, card_filter, sum_product]
  simp_rw [edgeCount_eq_card_filter, card_filter, sum_comm (s := B), sum_ite_eq]

open Cslib.Probability.MarkovChain in
/-- **Edge expansion bounds the second eigenvalue**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09]: if `c ≥ 0` and at least `c |S|` edges leave every set
`S` of at most half of the vertices, then `𝔼 v, f v * G.walk f v ≤ (1 - c ^ 2 / (2 |D| ^ 2)) 𝔼 f²`
for every `f` of expectation zero. This is the hard half of the discrete Cheeger inequality in
one-sided form, converse to `le_card_interedges_compl_of_expect_mul_walk_le`. -/
theorem expect_mul_walk_le_of_mul_card_le_card_interedges_compl [Nonempty D] {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : ∀ S : Finset V, 2 * #S ≤ Fintype.card V → c * #S ≤ #(G.interedges S Sᶜ))
    {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    𝔼 v, f v * G.walk f v ≤ (1 - c ^ 2 / (2 * Fintype.card D ^ 2)) * 𝔼 v, f v ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hf2 : 0 < 𝔼 v, f v ^ 2 := Fintype.expect_sq_pos hf0
  have : Nonempty V := ⟨(Function.ne_iff.1 hf0).choose⟩
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  let w : V → ℝ := fun _ ↦ Fintype.card D
  have hW : 0 < ∑ u, w u := by simpa [w] using mul_pos hn hd
  have hπ (hnn) (u : V) : (stationaryOfWeights w hnn hW u).toReal = (Fintype.card V : ℝ)⁻¹ := by
    simp [stationaryOfWeights_apply_toReal, w, div_mul_eq_div_div_swap, hd.ne']
  have hsum (hnn) (g : V → ℝ) : ∑ u, (stationaryOfWeights w hnn hW u).toReal * g u = 𝔼 u, g u := by
    simp only [hπ, ← div_eq_inv_mul, ← sum_div, ← Fintype.expect_eq_sum_div_card]
  have hdir : (1 / 2) * ∑ u, ∑ v, (G.edgeCount u v : ℝ) * (f u - f v) ^ 2 =
      Fintype.card V * Fintype.card D * (𝔼 v, f v ^ 2 - 𝔼 v, f v * G.walk f v) := by
    simp only [edgeCount_eq_card_filter, ← sum_boole, sum_mul, ite_mul, one_mul, zero_mul]
    simp_rw [sum_comm (t := (univ : Finset D)), sum_ite_eq, mem_univ, ite_true,
      sum_comm (s := (univ : Finset D)), ← Fintype.card_mul_expect, ← mul_expect,
      G.expect_expect_sub_sq_neighbor f]
    ring
  obtain ⟨A, -, hA0, hA_half, -, hcut⟩ :=
    (isReversible_ofSymmetricWeights (fun u v ↦ (G.edgeCount u v : ℝ)) w
      (fun _ _ ↦ Nat.cast_nonneg _) (fun u v ↦ congrArg Nat.cast (G.edgeCount_comm u v))
      (fun u ↦ show _ ≤ (Fintype.card D : ℝ) by exact_mod_cast (G.sum_edgeCount u).le)
      hW).exists_sweep_cut_le ((hsum _ f).trans hf) (hsum _ _ ▸ hf2)
  simp only [hπ, w, sum_const, card_univ, nsmul_eq_mul, ← div_eq_mul_inv, ← div_eq_inv_mul,
    ← sum_div, ← Fintype.expect_eq_sum_div_card,
    edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ (disjoint_compl_right (a := A)),
    dirichletForm_ofSymmetricWeights, hdir, mul_div_cancel_left₀ _ (mul_pos hn hd).ne',
    ← Nat.cast_sum, G.sum_edgeCount_eq_card_interedges] at hA0 hA_half hcut
  have hsq := (pow_le_pow_left₀ (div_nonneg hc₀ hd.le) (le_trans (by
    rw [le_div_iff₀ hA0, div_mul_div_comm, mul_comm (Fintype.card D : ℝ)]
    exact div_le_div_of_nonneg_right (hc A (by exact_mod_cast (by
      linarith [(div_le_iff₀ hn).1 hA_half] : 2 * (#A : ℝ) ≤ Fintype.card V))) (by positivity))
    hcut) 2).trans_eq (Real.sq_sqrt (mul_nonneg zero_le_two (div_nonneg
    (sub_nonneg.2 ((le_abs_self _).trans (G.abs_expect_mul_walk_le_expect_sq f))) hf2.le)))
  field_simp at hsq ⊢
  linarith

/-- **The hard half of Cheeger's inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09], as a bound on the second eigenvalue:
`λ₂(G) ≤ 1 - h(G) ^ 2 / (2 |D| ^ 2)`. -/
theorem secondEigenvalue_le_one_sub_edgeExpansion_sq_div [Nonempty D] :
    G.secondEigenvalue ≤ 1 - G.edgeExpansion ^ 2 / (2 * Fintype.card D ^ 2) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [G.secondEigenvalue_eq_zero_of_subsingleton, G.edgeExpansion_eq_zero_of_subsingleton]
  exact G.secondEigenvalue_le_iff.2 fun _ ↦
    G.expect_mul_walk_le_of_mul_card_le_card_interedges_compl G.edgeExpansion_nonneg
      fun _ ↦ G.edgeExpansion_mul_card_le

/-- **The hard half of Cheeger's inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09], squared: `h(G) ^ 2 ≤ 2 |D| ^ 2 (1 - λ₂(G))`. -/
theorem edgeExpansion_sq_le :
    G.edgeExpansion ^ 2 ≤ 2 * Fintype.card D ^ 2 * (1 - G.secondEigenvalue) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [le_antisymm (by simpa using G.edgeExpansion_le_card) G.edgeExpansion_nonneg]
  exact (div_le_iff₀' (mul_pos two_pos (pow_pos (Nat.cast_pos.2 Fintype.card_pos) 2))).1
    (by linarith [G.secondEigenvalue_le_one_sub_edgeExpansion_sq_div])

/-- **The hard half of Cheeger's inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09]: `h(G) ≤ |D| √(2 (1 - λ₂(G)))`. -/
theorem edgeExpansion_le_card_mul_sqrt :
    G.edgeExpansion ≤ Fintype.card D * √(2 * (1 - G.secondEigenvalue)) := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg (Fintype.card D)), ← Real.sqrt_mul (sq_nonneg _),
    ← mul_assoc, mul_comm (_ ^ 2 : ℝ) 2]
  exact (le_abs_self _).trans (Real.abs_le_sqrt G.edgeExpansion_sq_le)

end Cheeger

end Cslib.RotationMap
