/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.StandardMonomials
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PseudoReduction
import CslibFrontier.Tactic.LinarithCast

/-!
# The expansion pseudo-reduction operator

Section 5.1 of the ECCC preprint TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
builds a pseudo-reduction operator from boundary expansion, as a special case of the method of
Mikša and Nordström [MiksaNordstrom2024]. The axioms are split into *background axioms* `F₀` and
*left clusters* `F_u` (`u ∈ L`), the variables are partitioned into *right clusters* `V_v`
(`v ∈ R`), and a bipartite graph joins `u` to the clusters its axioms use
(`Cslib.Logic.PL.PC.ClusteredAxioms`). For a set `A` of right vertices, the *`s`-support*
`Sup_s(A)` is the union of the sets `J` of at most `s` left vertices whose boundary (their unique
neighbours) lies in `A`. Proposition 5.1: on an `(s, c)`-boundary expander, if `|A| ≤ c s / 2` then
the support is itself such a set, of at most `|A| / c ≤ s / 2` vertices.

Definition 5.2 sends a standard monomial `t` (modulo the background) of degree at most `K` to its
normal form modulo the ideal of the background and of the clusters in the support of the right
clusters it touches (`Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator`). Lemma 5.3, credited
to Mikša and Nordström, says it is a degree-`K` pseudo-reduction operator for the axioms.

The proof follows Lemmas 3.23–3.27 and the proof of Theorem 3.8 in [MiksaNordstrom2024]:
* enlarging the ideal by clusters outside the support does not change the normal form of a
  monomial (Lemma 3.25), since each extra cluster can be removed by restricting one of its
  boundary clusters with a respectful assignment (Lemma 3.23);
* normal forms do not touch new right clusters except neighbours of the support (Lemma 3.24);
* multiplying by a variable is compatible with the supports (Lemma 3.27), which gives
  `R(x R(t)) = R(x t)` for `t` of degree at most `K`.

## Main definitions

* `Cslib.Logic.PL.PC.ClusteredAxioms`: a clustered representation of a set of axioms.
* `Cslib.Logic.PL.PC.ClusteredAxioms.support`: the `s`-support `Sup_s(A)`.
* `Cslib.Logic.PL.PC.ClusteredAxioms.IsBoundaryExpander`: `(s, c)`-boundary expansion.
* `Cslib.Logic.PL.PC.ClusteredAxioms.IsRespectful`: the respectful condition of Section 5.1.
* `Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator`: the operator of Definition 5.2.
* `Cslib.Logic.PL.PC.ClusteredAxioms.reduction`: the underlying linear map sending each monomial
  to its normal form modulo the support of its touched clusters.
* `Cslib.Logic.PL.PC.ClusteredAxioms.IsCompatible`: each axiom of a left cluster depends only on
  variables in the right clusters adjacent to it.

## Main results

* `Cslib.Logic.PL.PC.ClusteredAxioms.boundary_support_subset`,
  `Cslib.Logic.PL.PC.ClusteredAxioms.card_support_le`: Proposition 5.1.
* `Cslib.Logic.PL.PC.ClusteredAxioms.isPseudoReduction_expansionOperator`: Lemma 5.3.
* `Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_mem_lowDegree_of_sub_mem`: the operator
  does not increase degree (Lemma 5.3), degree being the least degree of a representative modulo
  `F₀`.
* `Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_monomial`: the operator on a standard
  monomial is as in Definition 5.2.
* `Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator_monomial_eq_self`: equation (13), a
  standard monomial with empty support is fixed; in particular the constant `1` is fixed
  (`expansionOperator_one`).
* `Cslib.Logic.PL.PC.ClusteredAxioms.one_notMem_cubeDerivableModulo`: so the axioms have no
  refutation of degree at most `K` modulo the background.
* `Cslib.Logic.PL.PC.ClusteredAxioms.reduction_mul_reduction_monomial`: Lemma 3.27 of
  [MiksaNordstrom2024] on monomials.

## Implementation notes

* The coefficients lie in any field, as in [MiksaNordstrom2024]; the report works over `𝔽₂`. The
  admissible order is arbitrary (`Cslib.BitString.AdmissibleOrder`).
* The graph is given, and each axiom of `F_u` depends only on variables in clusters adjacent to `u`
  (`IsCompatible`). The report also asks that every axiom have degree at most `K`; this is not
  needed. If an axiom is congruent modulo the background to a function `q` of degree at most `K`,
  the leading monomial of its normal form has at most `K` variables, and it touches every
  neighbour of `u`, since otherwise restricting that neighbour with a respectful assignment would
  keep the leading monomial of a function in the ideal. So `u` has at most `K` neighbours, which is
  all the proof uses.
* Respectfulness is required for every edge `(u, v)`; the report's condition for a boundary vertex
  `v` of `J` with unique neighbour `u`, applied to `J = {u}`, is the same.
* Right clusters without neighbours lie in no boundary, so supports ignore them
  (`ClusteredAxioms.touched` keeps only clusters with a neighbour), and no respectful assignment
  is needed for them.
* The report takes `K ≤ c s / 2 - 1`; the proof also uses `1 ≤ s` (which together with
  `K + 1 ≤ c s / 2` implies `0 < c`), so that a support of at most `s / 2` vertices plus one more
  vertex still has at most `s` vertices. Without it the lemma fails: for `s < 1` boundary expansion
  says nothing, every support is empty, and the operator sends an axiom of `F_u` to its normal form
  modulo the background, which need not be `0`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 5.1
* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 3; numbering of the arXiv version 1505.01358
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Cslib.BitString Cslib.Bipartite

/-- A **clustered representation** of a set of axioms
[Alekseev et al., Section 5.1][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: left clusters
of axioms indexed by `L`, background axioms, a partition of the variables into right clusters
indexed by `R`, and a bipartite graph between `L` and `R`. -/
structure ClusteredAxioms (𝕜 V L R : Type*) where
  /-- The left cluster `F_u` of axioms. -/
  axioms : L → Set ((V → Bool) → 𝕜)
  /-- The background axioms `F₀`. -/
  background : Set ((V → Bool) → 𝕜)
  /-- The right cluster of each variable. -/
  cluster : V → R
  /-- The right neighbours of each left vertex. -/
  nbrs : L → Finset R

namespace ClusteredAxioms

variable {𝕜 V L R : Type*} (C : ClusteredAxioms 𝕜 V L R)

/-! ### Ideals of clusters -/

section Ideals

variable [CommRing 𝕜]

/-- The ideal generated by the background and the clusters in `J`. -/
@[expose] def ideal (J : Finset L) : Ideal ((V → Bool) → 𝕜) :=
  Ideal.span (C.background ∪ ⋃ u ∈ J, C.axioms u)

variable {C}

theorem ideal_mono {J J' : Finset L} (h : J ⊆ J') : C.ideal J ≤ C.ideal J' :=
  Ideal.span_mono fun f hf => by
    rcases hf with hf | hf
    · exact Or.inl hf
    · obtain ⟨u, hu, hf⟩ := Set.mem_iUnion₂.1 hf
      exact Or.inr (Set.mem_iUnion₂.2 ⟨u, h hu, hf⟩)

private theorem span_background_le (J : Finset L) : Ideal.span C.background ≤ C.ideal J :=
  Ideal.span_mono Set.subset_union_left

theorem ideal_empty : C.ideal ∅ = Ideal.span C.background := by
  simp [ideal]

theorem axiom_mem_ideal {J : Finset L} {u : L} (hu : u ∈ J) {f : (V → Bool) → 𝕜}
    (hf : f ∈ C.axioms u) : f ∈ C.ideal J :=
  Ideal.subset_span (Or.inr (Set.mem_iUnion₂.2 ⟨u, hu, hf⟩))

/-- If the background axioms have a common zero, `1` is not in the ideal they generate. -/
theorem one_notMem_span_background [Nontrivial 𝕜] {x : V → Bool}
    (hx : ∀ g ∈ C.background, g x = 0) :
    (1 : (V → Bool) → 𝕜) ∉ Ideal.span C.background := fun h => by
  have hle : Ideal.span C.background ≤ RingHom.ker (Pi.evalRingHom (fun _ : V → Bool => 𝕜) x) :=
    Ideal.span_le.2 fun g hg => by simp [hx g hg]
  simpa using hle h

end Ideals

/-- Each axiom of a left cluster `u` depends only on variables in right clusters adjacent to
`u`. -/
@[expose] def IsCompatible : Prop :=
  ∀ u, ∀ f ∈ C.axioms u, ∀ x y : V → Bool, (∀ i, C.cluster i ∈ C.nbrs u → x i = y i) → f x = f y

/-! ### The graph -/

section Graph

variable [Fintype R] [DecidableEq R]

/-- Adjacency in the graph of a clustered representation. -/
@[expose] def Adj (u : L) (v : R) : Prop := v ∈ C.nbrs u

instance (u : L) (v : R) : Decidable (C.Adj u v) := inferInstanceAs (Decidable (v ∈ C.nbrs u))

/-- The boundary `∂(J)` of a set of left vertices: its unique neighbours. -/
@[expose] def boundary (J : Finset L) : Finset R := uniqueNeighbors C.Adj J

/-- **`(s, c)`-boundary expansion**: every set `J` of at most `s` left vertices has at least
`c |J|` boundary vertices. -/
@[expose] def IsBoundaryExpander (s c : ℝ) : Prop :=
  ∀ J : Finset L, (#J : ℝ) ≤ s → c * #J ≤ #(C.boundary J)

/-- The variables `V_v` of the right cluster `v`. -/
@[expose] def vars [Fintype V] (v : R) : Finset V := {i | C.cluster i = v}

variable {C}

omit [Fintype R] [DecidableEq R] in
@[simp] theorem adj_iff {u : L} {v : R} : C.Adj u v ↔ v ∈ C.nbrs u :=
  Iff.rfl

omit [Fintype R] in
theorem mem_vars [Fintype V] {v : R} {i : V} : i ∈ C.vars v ↔ C.cluster i = v := by
  simp [vars]

end Graph

section Touched

variable [Fintype L] [Fintype R] [DecidableEq R]

/-- The right clusters with a neighbour that a monomial touches. -/
@[expose] def touched (S : Finset V) : Finset R := S.image C.cluster ∩ neighbors C.Adj univ

variable {C}

theorem mem_touched {S : Finset V} {v : R} :
    v ∈ C.touched S ↔ v ∈ S.image C.cluster ∧ ∃ u : L, v ∈ C.nbrs u := by
  simp [touched, mem_neighbors]

private theorem card_touched_le (S : Finset V) : #(C.touched S) ≤ #S :=
  (card_le_card inter_subset_left).trans card_image_le

private theorem touched_mono {S T : Finset V} (h : S ⊆ T) : C.touched S ⊆ C.touched T :=
  inter_subset_inter_right (image_subset_image h)

private theorem touched_union [DecidableEq V] (S T : Finset V) :
    C.touched (S ∪ T) = C.touched S ∪ C.touched T := by
  simp [touched, image_union, union_inter_distrib_right]

/-- A monomial touching only clusters in `A` avoids the variables of an active cluster outside
`A`. -/
private theorem disjoint_vars_of_touched_subset [Fintype V] {S : Finset V} {A : Finset R}
    (hS : C.touched S ⊆ A) {v : R} (hv : v ∈ neighbors C.Adj univ) (hvA : v ∉ A) :
    Disjoint S (C.vars v) := by
  refine disjoint_left.2 fun i hi hiv => hvA (hS ?_)
  rw [mem_vars] at hiv
  exact mem_inter.2 ⟨mem_image.2 ⟨i, hi, hiv⟩, hv⟩

end Touched

/-! ### Supports: Proposition 5.1 -/

section Supports

variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The **`s`-support** `Sup_s(A)` of a set of right vertices: the union of the sets of at most `s`
left vertices whose boundary lies in `A`. -/
@[expose] noncomputable def support (s : ℝ) (A : Finset R) : Finset L :=
  ({J | (#J : ℝ) ≤ s ∧ C.boundary J ⊆ A} : Finset (Finset L)).sup id

variable {C}

theorem subset_support {s : ℝ} {A : Finset R} {J : Finset L} (hJ : (#J : ℝ) ≤ s)
    (h : C.boundary J ⊆ A) : J ⊆ C.support s A :=
  le_sup (f := id) (mem_filter.2 ⟨mem_univ _, hJ, h⟩)

theorem support_subset_iff {s : ℝ} {A : Finset R} {U : Finset L} :
    C.support s A ⊆ U ↔ ∀ J : Finset L, (#J : ℝ) ≤ s → C.boundary J ⊆ A → J ⊆ U := by
  simp [support, Finset.sup_le_iff]

theorem support_mono {s : ℝ} {A B : Finset R} (h : A ⊆ B) : C.support s A ⊆ C.support s B :=
  sup_mono fun J hJ => by
    simp only [mem_filter, mem_univ, true_and] at hJ ⊢
    exact ⟨hJ.1, hJ.2.trans h⟩

/-- Supports do not see right clusters without neighbours. -/
private theorem support_inter_active (s : ℝ) (A : Finset R) :
    C.support s (A ∩ neighbors C.Adj univ) = C.support s A := by
  unfold support
  congr 1
  ext J
  simp only [mem_filter, mem_univ, true_and, subset_inter_iff, and_congr_right_iff]
  refine fun _ => and_iff_left ?_
  exact (uniqueNeighbors_subset_neighbors J).trans fun v hv => by
    obtain ⟨w, -, hw⟩ := mem_neighbors.1 hv
    exact mem_neighbors.2 ⟨w, mem_univ w, hw⟩

/-- The support of the clusters of a monomial, as in the report, is that of its touched
clusters. -/
theorem support_image_cluster (s : ℝ) (S : Finset V) :
    C.support s (S.image C.cluster) = C.support s (C.touched S) :=
  (support_inter_active s _).symm

variable {s c : ℝ}

private theorem pos_of_card_le {K : ℕ} (hs : 1 ≤ s) (hK : (K : ℝ) + 1 ≤ c * s / 2) : 0 < c := by
  have hs0 : 0 < s := by linarith
  have hcs : 0 < c * s := by cast_linarith
  nlinarith

omit [Fintype R] [DecidableEq R] in
private theorem nonneg_of_card_le (hc : 0 < c) {A : Finset R} (hA : (#A : ℝ) ≤ c * s / 2) :
    0 ≤ s := by
  by_contra h
  have := mul_neg_of_pos_of_neg hc (not_le.1 h)
  have : (0 : ℝ) ≤ #A := by positivity
  linarith

omit [Fintype L] [DecidableEq L] in
/-- The sets in the union defining a support have at most `s / 2` vertices. -/
private theorem card_le_half (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) {A : Finset R}
    (hA : (#A : ℝ) ≤ c * s / 2) {J : Finset L} (hJ : (#J : ℝ) ≤ s) (h : C.boundary J ⊆ A) :
    c * #J ≤ #A ∧ (#J : ℝ) ≤ s / 2 := by
  have h₁ := hexp J hJ
  have h₂ : (#(C.boundary J) : ℝ) ≤ #A := by exact_mod_cast card_le_card h
  refine ⟨h₁.trans h₂, ?_⟩
  have : c * #J ≤ c * (s / 2) := by linarith
  exact le_of_mul_le_mul_left this hc

/-- **Proposition 5.1**, first part: the support of a small set `A` is a set of at most `s`
vertices whose boundary lies in `A`. -/
private theorem support_spec (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) {A : Finset R}
    (hA : (#A : ℝ) ≤ c * s / 2) : (#(C.support s A) : ℝ) ≤ s ∧ C.boundary (C.support s A) ⊆ A := by
  have hs := nonneg_of_card_le hc hA
  refine sup_induction (p := fun J => (#J : ℝ) ≤ s ∧ C.boundary J ⊆ A)
    ⟨by simpa using hs, by simp [boundary]⟩ (fun J₁ h₁ J₂ h₂ => ⟨?_, ?_⟩)
    fun J hJ => (mem_filter.1 hJ).2
  · have := (card_le_half hexp hc hA h₁.1 h₁.2).2
    have := (card_le_half hexp hc hA h₂.1 h₂.2).2
    cast_linarith [card_union_le J₁ J₂]
  · exact (uniqueNeighbors_union_subset J₁ J₂).trans (union_subset h₁.2 h₂.2)

/-- **Proposition 5.1**: the boundary of the support of a set lies in the set. This needs no
expansion: the boundary of a union lies in the union of the boundaries. -/
theorem boundary_support_subset {A : Finset R} : C.boundary (C.support s A) ⊆ A :=
  sup_induction (p := fun J => C.boundary J ⊆ A) (by simp [boundary])
    (fun J₁ h₁ J₂ h₂ => (uniqueNeighbors_union_subset J₁ J₂).trans (union_subset h₁ h₂))
    fun J hJ => (mem_filter.1 hJ).2.2

/-- **Proposition 5.1**: the support of a small set `A` has at most `|A| / c ≤ s / 2` vertices. -/
theorem card_support_le (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) {A : Finset R}
    (hA : (#A : ℝ) ≤ c * s / 2) : c * #(C.support s A) ≤ #A ∧ (#(C.support s A) : ℝ) ≤ s / 2 :=
  card_le_half hexp hc hA (support_spec hexp hc hA).1 (support_spec hexp hc hA).2

/-- On a boundary expander with `c > 0`, the empty set has empty support. -/
theorem support_empty (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) : C.support s ∅ = ∅ := by
  refine (Finset.sup_eq_bot_iff _ _).2 fun J hJ => ?_
  obtain ⟨hJs, hJ⟩ := (mem_filter.1 hJ).2
  have h := hexp J hJs
  rw [subset_empty.1 hJ, card_empty, Nat.cast_zero] at h
  have : (#J : ℝ) ≤ 0 := by
    by_contra h'
    have := mul_pos hc (not_le.1 h')
    linarith
  exact card_eq_zero.1 (by exact_mod_cast le_antisymm this (by positivity))

/-- On an `(s, c)`-boundary expander with `c > 0`, for `|A|, |B| ≤ c s / 2`: if `A` lies in `B`
together with the neighbours of the support of `B`, the support of `A` lies in that of `B`. The size
bounds give the union of the two supports at most `s` vertices, and its boundary lies in `B`
(equation (3.5) of [MiksaNordstrom2024]). -/
theorem support_subset_support (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) {A B : Finset R}
    (hA : (#A : ℝ) ≤ c * s / 2) (hB : (#B : ℝ) ≤ c * s / 2)
    (hAB : A ⊆ B ∪ neighbors C.Adj (C.support s B)) : C.support s A ⊆ C.support s B := by
  have h₁ := (card_support_le hexp hc hA).2
  have h₂ := (card_support_le hexp hc hB).2
  have hcard : (#(C.support s A ∪ C.support s B) : ℝ) ≤ s := by
    cast_linarith [card_union_le (C.support s A) (C.support s B)]
  refine subset_union_left.trans (subset_support hcard fun v hv => ?_)
  obtain ⟨w, hw, hadj, huniq⟩ := mem_uniqueNeighbors_iff.1 hv
  by_cases hw₂ : w ∈ C.support s B
  · exact boundary_support_subset
      (mem_uniqueNeighbors_of_subset subset_union_right hw₂ hadj huniq)
  have hw₁ : w ∈ C.support s A := (mem_union.1 hw).resolve_right hw₂
  rcases mem_union.1 (hAB (boundary_support_subset
    (mem_uniqueNeighbors_of_subset subset_union_left hw₁ hadj huniq))) with hvB | hvN
  · exact hvB
  · obtain ⟨w', hw', hadj'⟩ := mem_neighbors.1 hvN
    exact absurd (huniq w' (mem_union_right _ hw') hadj' ▸ hw' : w ∈ C.support s B) hw₂

end Supports

/-! ### Respectful restrictions -/

section Restrictions

variable [Field 𝕜] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]

/-- The representation is **respectful** [Alekseev et al., Section 5.1]: for every edge `(u, v)`,
some assignment to the cluster `V_v` sets every axiom of `F_u` to zero and either sets to zero or
leaves unchanged each background axiom. -/
@[expose] def IsRespectful : Prop :=
  ∀ u, ∀ v ∈ C.nbrs u, ∃ b : V → Bool, (∀ f ∈ C.axioms u, restrictOn 𝕜 (C.vars v) b f = 0) ∧
    ∀ g ∈ C.background, restrictOn 𝕜 (C.vars v) b g = 0 ∨ restrictOn 𝕜 (C.vars v) b g = g

variable {C}

omit [Fintype R] in
/-- An axiom of a cluster not adjacent to `v` does not depend on the variables of `v`. -/
private theorem restrictOn_axiom (hcomp : C.IsCompatible) {u : L} {f : (V → Bool) → 𝕜}
    (hf : f ∈ C.axioms u) {v : R} (hv : v ∉ C.nbrs u) (b : V → Bool) :
    restrictOn 𝕜 (C.vars v) b f = f := by
  funext x
  rw [restrictOn_apply]
  exact hcomp u f hf _ _ fun i hi =>
    Finset.piecewise_eq_of_notMem _ _ _ fun h => hv (mem_vars.1 h ▸ hi)

omit [Fintype R] in
/-- A restriction of the cluster `v` maps the ideal of `J` into that of `J'` when it sets to zero
or keeps each background axiom, and each cluster of `J` is either set to zero or lies in `J'` and
is not adjacent to `v`. -/
private theorem restrictOn_mem_ideal (hcomp : C.IsCompatible) {J J' : Finset L} {v : R}
    {b : V → Bool}
    (hbg : ∀ g ∈ C.background, restrictOn 𝕜 (C.vars v) b g = 0 ∨ restrictOn 𝕜 (C.vars v) b g = g)
    (hJ : ∀ u ∈ J, (u ∈ J' ∧ v ∉ C.nbrs u) ∨ ∀ f ∈ C.axioms u, restrictOn 𝕜 (C.vars v) b f = 0)
    {f : (V → Bool) → 𝕜} (hf : f ∈ C.ideal J) : restrictOn 𝕜 (C.vars v) b f ∈ C.ideal J' := by
  have : C.ideal J ≤ (C.ideal J').comap (restrictOn 𝕜 (C.vars v) b) := by
    refine Ideal.span_le.2 fun g hg => ?_
    rcases hg with hg | hg
    · rcases hbg g hg with h | h
      · simp [h]
      · change restrictOn 𝕜 (C.vars v) b g ∈ C.ideal J'
        rw [h]
        exact Ideal.subset_span (Or.inl hg)
    · obtain ⟨u, hu, hg⟩ := Set.mem_iUnion₂.1 hg
      rcases hJ u hu with ⟨hu', hv⟩ | h
      · change restrictOn 𝕜 (C.vars v) b g ∈ C.ideal J'
        rw [restrictOn_axiom hcomp hg hv]
        exact axiom_mem_ideal hu' hg
      · simp [h g hg]
  exact this hf

end Restrictions

/-! ### Normal forms modulo clusters: Lemmas 3.23–3.25 of [MiksaNordstrom2024] -/

section NormalForms

variable [Field 𝕜] [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype R]
  [DecidableEq R]

/-- The operator that sends each monomial to its normal form modulo the ideal of the support of
the clusters it touches, extended linearly to all functions. -/
noncomputable def reduction (o : AdmissibleOrder V) (s : ℝ) :
    ((V → Bool) → 𝕜) →ₗ[𝕜] ((V → Bool) → 𝕜) :=
  (monomialBasis 𝕜 V).constr 𝕜 fun S =>
    normalForm o (C.ideal (C.support s (C.touched S))) (monomial 𝕜 S)

/-- **The expansion pseudo-reduction operator**
[Alekseev et al., Definition 5.2][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: a function of
degree at most `K` is reduced modulo the background, and each standard monomial `t` of the result
is sent to its normal form modulo the background and the clusters of `Sup_s(t)`. -/
noncomputable def expansionOperator (o : AdmissibleOrder V) (s : ℝ) (K : ℕ) :
    lowDegree 𝕜 V K →ₗ[𝕜] ((V → Bool) → 𝕜) :=
  C.reduction o s ∘ₗ normalForm o (Ideal.span C.background) ∘ₗ (lowDegree 𝕜 V K).subtype

variable {C} {K : ℕ} {s c : ℝ} (o : AdmissibleOrder V)

omit [DecidableEq L] in
/-- **Lemma 3.24** of [MiksaNordstrom2024]: the monomials of the normal form of `g` modulo the
ideal of `J` touch only clusters touched by `g` or adjacent to `J`. -/
theorem touched_subset_of_repr_normalForm (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    {J : Finset L} {A : Finset R} {g : (V → Bool) → 𝕜}
    (hg : ∀ T, (monomialBasis 𝕜 V).repr g T ≠ 0 → C.touched T ⊆ A) {T : Finset V}
    (hT : (monomialBasis 𝕜 V).repr (normalForm o (C.ideal J) g) T ≠ 0) :
    C.touched T ⊆ A ∪ neighbors C.Adj J := by
  intro v hv
  by_contra hvA
  rw [mem_union, not_or] at hvA
  have hvact : v ∈ neighbors C.Adj univ := (mem_inter.1 hv).2
  obtain ⟨u, -, hu⟩ := mem_neighbors.1 hvact
  obtain ⟨b, -, hbg⟩ := hresp u v hu
  have hI : ∀ f ∈ C.ideal J, restrictOn 𝕜 (C.vars v) b f ∈ C.ideal J := fun f hf =>
    restrictOn_mem_ideal hcomp hbg (fun u' hu' => Or.inl ⟨hu', fun h =>
      hvA.2 (mem_neighbors.2 ⟨u', hu', h⟩)⟩) hf
  have hd := normalForm_disjoint hI
    (fun T' hT' => disjoint_vars_of_touched_subset (hg T' hT') hvact hvA.1) hT
  obtain ⟨i, hi, hiv⟩ := mem_image.1 (mem_inter.1 hv).1
  exact disjoint_left.1 hd hi (mem_vars.2 hiv)

variable {o}

/-- **Lemma 3.25** of [MiksaNordstrom2024]: if the monomials of `g` touch only clusters in `A`,
adding clusters to the support of `A`, up to `s` of them in all, does not change the normal form of
`g`. Each added cluster has a boundary cluster outside `A` and outside the neighbours of the
support; restricting it with a respectful assignment removes the cluster (Lemma 3.23). -/
theorem normalForm_ideal_eq (hcomp : C.IsCompatible) (hresp : C.IsRespectful) {A : Finset R}
    {U : Finset L} (hsub : C.support s A ⊆ U) (hU : (#U : ℝ) ≤ s) {g : (V → Bool) → 𝕜}
    (hg : ∀ T, (monomialBasis 𝕜 V).repr g T ≠ 0 → C.touched T ⊆ A) :
    normalForm o (C.ideal U) g = normalForm o (C.ideal (C.support s A)) g := by
  refine normalForm_eq_of_sub_mem (mem_standardSpan_iff.2 fun T hT => ?_)
    (ideal_mono hsub (sub_normalForm_mem g))
  have hstd₀ := mem_standardSpan_iff.1
    (normalForm_mem_standardSpan (o := o) (I := C.ideal (C.support s A)) g) T hT
  have htouch := touched_subset_of_repr_normalForm o hcomp hresp hg hT
  suffices ∀ n, ∀ U' : Finset L, C.support s A ⊆ U' → U' ⊆ U → #(U' \ C.support s A) = n →
      IsStandard o (C.ideal U') T from this _ U hsub subset_rfl rfl
  intro n
  induction n with
  | zero =>
    intro U' h₁ _ h₃
    rwa [le_antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h₃)) h₁]
  | succ n ih =>
    intro U' h₁ h₂ h₃
    have hU' : (#U' : ℝ) ≤ s := le_trans (by exact_mod_cast card_le_card h₂) hU
    -- `U'` is larger than the support, so its boundary leaves `A`
    have hnot : ¬ C.boundary U' ⊆ A := fun h => by
      rw [sdiff_eq_empty_iff_subset.2 (subset_support hU' h), card_empty] at h₃
      exact Nat.succ_ne_zero n h₃.symm
    obtain ⟨v, hv, hvA⟩ := not_subset.1 hnot
    obtain ⟨F, hF, hadj, huniq⟩ := mem_uniqueNeighbors_iff.1 hv
    have hFJ₀ : F ∉ C.support s A := fun hF₀ => hvA (boundary_support_subset
      (mem_uniqueNeighbors_of_subset h₁ hF₀ hadj huniq))
    have hvN : v ∉ neighbors C.Adj (C.support s A) := fun h => by
      obtain ⟨w, hw, hadjw⟩ := mem_neighbors.1 h
      exact hFJ₀ (huniq w (h₁ hw) hadjw ▸ hw)
    obtain ⟨b, hbF, hbg⟩ := hresp F v hadj
    have hvact : v ∈ neighbors C.Adj univ := mem_neighbors.2 ⟨F, mem_univ F, hadj⟩
    have hTv : Disjoint T (C.vars v) := by
      refine disjoint_vars_of_touched_subset htouch hvact ?_
      rw [mem_union, not_or]
      exact ⟨hvA, hvN⟩
    have hI : ∀ f ∈ C.ideal U', restrictOn 𝕜 (C.vars v) b f ∈ C.ideal (U'.erase F) :=
      fun f hf => restrictOn_mem_ideal hcomp hbg (fun u hu => by
        by_cases huF : u = F
        · subst huF
          exact Or.inr hbF
        · exact Or.inl ⟨mem_erase.2 ⟨huF, hu⟩, fun h => huF (huniq u hu h)⟩) hf
    refine IsStandard.of_restrictOn hI hTv (ih _ ?_ ((erase_subset F U').trans h₂) ?_)
    · exact fun w hw => mem_erase.2 ⟨fun h => hFJ₀ (h ▸ hw), h₁ hw⟩
    · rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.2 ⟨hF, hFJ₀⟩), h₃, Nat.add_sub_cancel]

/-! ### The operator on monomials -/

variable (C o) in
theorem reduction_monomial (s : ℝ) (S : Finset V) :
    C.reduction o s (monomial 𝕜 S) =
      normalForm o (C.ideal (C.support s (C.touched S))) (monomial 𝕜 S) := by
  simpa only [reduction, monomialBasis_apply] using (monomialBasis 𝕜 V).constr_basis 𝕜
    (fun S => normalForm o (C.ideal (C.support s (C.touched S))) (monomial 𝕜 S)) S

variable (C o) in
private theorem reduction_eq_sum (s : ℝ) (g : (V → Bool) → 𝕜) :
    C.reduction o s g = ∑ T, (monomialBasis 𝕜 V).repr g T •
      normalForm o (C.ideal (C.support s (C.touched T))) (monomial 𝕜 T) := by
  conv_lhs => rw [eq_sum_repr_smul_monomial g]
  simp only [map_sum, map_smul, reduction_monomial]

omit [Fintype V] [DecidableEq V] in
private theorem eq_on_lowDegree {D : ℕ} {f g : ((V → Bool) → 𝕜) →ₗ[𝕜] ((V → Bool) → 𝕜)}
    (h : ∀ S : Finset V, #S ≤ D → f (monomial 𝕜 S) = g (monomial 𝕜 S))
    {p : (V → Bool) → 𝕜} (hp : p ∈ lowDegree 𝕜 V D) : f p = g p := by
  have hle : lowDegree 𝕜 V D ≤ LinearMap.ker (f - g) := Submodule.span_le.2 fun _ hq => by
    obtain ⟨S, hS, rfl⟩ := hq
    simp [h S hS]
  exact sub_eq_zero.1 (hle hp)

/-- The operator does not increase degree. -/
private theorem reduction_mem_lowDegree {D : ℕ} {g : (V → Bool) → 𝕜} (hg : g ∈ lowDegree 𝕜 V D) :
    C.reduction o s g ∈ lowDegree 𝕜 V D := by
  refine (Submodule.span_le.2 ?_ :
    lowDegree 𝕜 V D ≤ (lowDegree 𝕜 V D).comap (C.reduction o s)) hg
  rintro _ ⟨S, hS, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, reduction_monomial]
  exact normalForm_mem_lowDegree (monomial_mem_lowDegree hS)

omit [DecidableEq V] in
/-- The only monomial of a monomial is itself. -/
private theorem eq_of_repr_monomial_ne_zero {S T : Finset V}
    (h : (monomialBasis 𝕜 V).repr (monomial 𝕜 S) T ≠ 0) : T = S := by
  classical
  rw [← monomialBasis_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
  by_contra hTS
  exact h (ite_eq_right hTS)

omit [DecidableEq V] [DecidableEq L] in
private theorem touched_subset_of_repr_monomial {S T : Finset V}
    (h : (monomialBasis 𝕜 V).repr (monomial 𝕜 S) T ≠ 0) : C.touched T ⊆ C.touched S :=
  Finset.subset_of_eq (congrArg C.touched (eq_of_repr_monomial_ne_zero h))

omit [Field 𝕜] [Fintype V] [DecidableEq V] [DecidableEq L] in
/-- Monomials of degree at most `K + 1` touch at most `c s / 2` clusters. -/
private theorem card_touched_le_of_card_le (hK : (K : ℝ) + 1 ≤ c * s / 2) {S : Finset V}
    (hS : #S ≤ K + 1) : (#(C.touched S) : ℝ) ≤ c * s / 2 := by
  have h : #(C.touched S) ≤ K + 1 := (card_touched_le S).trans hS
  cast_linarith

/-- **The operator as one normal form**: if the support of the clusters touched by each monomial
of `g` lies in a set `U₀` of at most `s` left vertices, the operator reduces `g` modulo the ideal of
`U₀` (Lemma 3.25). -/
private theorem reduction_eq_normalForm (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    {U₀ : Finset L} (hU₀ : (#U₀ : ℝ) ≤ s) {g : (V → Bool) → 𝕜}
    (hg : ∀ T, (monomialBasis 𝕜 V).repr g T ≠ 0 → C.support s (C.touched T) ⊆ U₀) :
    C.reduction o s g = normalForm o (C.ideal U₀) g := by
  rw [reduction_eq_sum]
  conv_rhs => rw [eq_sum_repr_smul_monomial g]
  rw [map_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [map_smul]
  by_cases hT : (monomialBasis 𝕜 V).repr g T = 0
  · simp [hT]
  rw [normalForm_ideal_eq hcomp hresp (hg T hT) hU₀ fun _ hT' =>
    touched_subset_of_repr_monomial hT']

/-- Reducing modulo the background first does not change the operator on functions of degree at
most `K + 1`: the monomials of the normal form of a monomial touch only its clusters
(Lemma 3.24), so their supports lie in its support. -/
private theorem reduction_normalForm (hexp : C.IsBoundaryExpander s c) (hc : 0 < c)
    (hcomp : C.IsCompatible) (hresp : C.IsRespectful) (hK : (K : ℝ) + 1 ≤ c * s / 2)
    {g : (V → Bool) → 𝕜} (hg : g ∈ lowDegree 𝕜 V (K + 1)) :
    C.reduction o s (normalForm o (Ideal.span C.background) g) = C.reduction o s g := by
  refine eq_on_lowDegree (f := C.reduction o s ∘ₗ normalForm o (Ideal.span C.background))
    (g := C.reduction o s) (fun S hS => ?_) hg
  have hA := card_touched_le_of_card_le (C := C) hK hS
  have hsub : ∀ T, (monomialBasis 𝕜 V).repr
      (normalForm o (Ideal.span C.background) (monomial 𝕜 S)) T ≠ 0 →
      C.support s (C.touched T) ⊆ C.support s (C.touched S) := by
    intro T hT
    rw [← ideal_empty] at hT
    have hTS := touched_subset_of_repr_normalForm o hcomp hresp
      (fun _ hT' => touched_subset_of_repr_monomial hT') hT
    rw [neighbors_empty, union_empty] at hTS
    exact support_mono hTS
  simpa using (reduction_eq_normalForm hcomp hresp (support_spec hexp hc hA).1 hsub).trans
    (by rw [normalForm_normalForm_of_le (span_background_le _), ← reduction_monomial])

/-- **The operator vanishes on the axioms**: if the normal form `r` of an axiom of `F_u` modulo the
background has degree at most `K`, then `R(r) = 0`. The leading monomial of `r` touches every
neighbour of `u` (restricting a neighbour with a respectful assignment would otherwise keep it as
the leading monomial of a function in the background ideal that vanishes), so `u` has at most `K`
neighbours, and `r` lies in the ideal of `u` together with the support of its neighbours, a set of
at most `s` left vertices. -/
private theorem reduction_axiom (hexp : C.IsBoundaryExpander s c) (hs : 1 ≤ s)
    (hcomp : C.IsCompatible) (hresp : C.IsRespectful) (hK : (K : ℝ) + 1 ≤ c * s / 2) {u : L}
    {f : (V → Bool) → 𝕜} (hf : f ∈ C.axioms u)
    (hdeg : normalForm o (Ideal.span C.background) f ∈ lowDegree 𝕜 V K) :
    C.reduction o s (normalForm o (Ideal.span C.background) f) = 0 := by
  have hc := pos_of_card_le hs hK
  -- the monomials of `f`, and of its normal form, touch only neighbours of `u`
  have hf_touch : ∀ T, (monomialBasis 𝕜 V).repr f T ≠ 0 → C.touched T ⊆ C.nbrs u := by
    intro T hT v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_inter.1 hv).1
    exact (mem_filter.1 (subset_of_repr_ne_zero (T := univ.filter fun j => C.cluster j ∈ C.nbrs u)
      (fun x y hxy => hcomp u f hf x y fun j hj => hxy j (mem_filter.2 ⟨mem_univ j, hj⟩)) hT hi)).2
  have hr_touch : ∀ T, (monomialBasis 𝕜 V).repr
      (normalForm o (Ideal.span C.background) f) T ≠ 0 → C.touched T ⊆ C.nbrs u := by
    intro T hT
    rw [← ideal_empty] at hT
    have := touched_subset_of_repr_normalForm o hcomp hresp (J := ∅) hf_touch hT
    rwa [neighbors_empty, union_empty] at this
  by_cases hr0 : normalForm o (Ideal.span C.background) f = 0
  · rw [hr0, map_zero]
  -- the leading monomial of the normal form touches every neighbour of `u`
  obtain ⟨S, hS⟩ := exists_isLeading (o := o) hr0
  have hSK : #S ≤ K := mem_lowDegree_iff_repr.1 hdeg S hS.1
  have hnbrs : C.nbrs u ⊆ S.image C.cluster := by
    intro v hv
    by_contra hvS
    obtain ⟨b, hbf, hbg⟩ := hresp u v hv
    have hdisj : Disjoint S (C.vars v) :=
      disjoint_left.2 fun i hi hiv => hvS (mem_image.2 ⟨i, hi, mem_vars.1 hiv⟩)
    have hI : ∀ g ∈ Ideal.span C.background,
        restrictOn 𝕜 (C.vars v) b g ∈ Ideal.span C.background := by
      rw [← ideal_empty]
      exact fun g hg => restrictOn_mem_ideal hcomp hbg (fun w hw => absurd hw (notMem_empty w)) hg
    have hmem : restrictOn 𝕜 (C.vars v) b (normalForm o (Ideal.span C.background) f) ∈
        Ideal.span C.background := by
      have := hI _ (sub_normalForm_mem (o := o) f)
      rwa [map_sub, hbf f hf, zero_sub, neg_mem_iff] at this
    have hzero : restrictOn 𝕜 (C.vars v) b (normalForm o (Ideal.span C.background) f) = 0 := by
      rw [← normalForm_eq_self (restrictOn_mem_standardSpan (normalForm_mem_standardSpan f)
        (C.vars v) b), normalForm_eq_zero_of_mem hmem]
    exact (hS.restrictOn hdisj b).1 (by rw [hzero]; simp)
  have hcard : #(C.nbrs u) ≤ K := (card_le_card hnbrs).trans (card_image_le.trans hSK)
  have hA : (#(C.nbrs u) : ℝ) ≤ c * s / 2 := by cast_linarith
  have hJ₀ : (#(C.support s (C.nbrs u)) : ℝ) ≤ s / 2 := (card_support_le hexp hc hA).2
  have hU : (#(insert u (C.support s (C.nbrs u))) : ℝ) ≤ s := by
    have h₁ := card_insert_le u (C.support s (C.nbrs u))
    rcases Nat.eq_zero_or_pos #(C.support s (C.nbrs u)) with h₀ | h₀
    · rw [h₀] at h₁
      cast_linarith
    · cast_linarith
  rw [reduction_eq_normalForm hcomp hresp hU fun T hT =>
    (support_mono (hr_touch T hT)).trans (subset_insert _ _)]
  refine normalForm_eq_zero_of_mem ?_
  have := sub_mem (axiom_mem_ideal (mem_insert_self u (C.support s (C.nbrs u))) hf)
    (span_background_le _ (sub_normalForm_mem (o := o) f))
  rwa [sub_sub_cancel] at this

/-- **Multiplication by a variable** (Lemma 3.27 of [MiksaNordstrom2024]): on an `(s, c)`-boundary
expander with `c > 0` and `K + 1 ≤ c s / 2`, for a compatible and respectful representation and a
monomial `t` of degree at most `K`, `R(x R(t)) = R(x t)`. The monomials of `R(t)` touch only
clusters of `t` and neighbours of its support, so the supports of the monomials of `x R(t)` lie in
that of `x t`. -/
theorem reduction_mul_reduction_monomial (hexp : C.IsBoundaryExpander s c) (hc : 0 < c)
    (hcomp : C.IsCompatible) (hresp : C.IsRespectful) (hK : (K : ℝ) + 1 ≤ c * s / 2) (i : V)
    {T : Finset V} (hT : #T ≤ K) :
    C.reduction o s (monomial 𝕜 {i} * C.reduction o s (monomial 𝕜 T)) =
      C.reduction o s (monomial 𝕜 {i} * monomial 𝕜 T) := by
  have hiT : #({i} ∪ T) ≤ K + 1 := by
    rw [singleton_union]
    exact (card_insert_le i T).trans (Nat.add_le_add_right hT 1)
  have hA' := card_touched_le_of_card_le (C := C) hK hiT
  have hJJ' : C.support s (C.touched T) ⊆ C.support s (C.touched ({i} ∪ T)) :=
    support_mono (touched_mono subset_union_right)
  have hsub : ∀ U, (monomialBasis 𝕜 V).repr (monomial 𝕜 {i} *
      normalForm o (C.ideal (C.support s (C.touched T))) (monomial 𝕜 T)) U ≠ 0 →
      C.support s (C.touched U) ⊆ C.support s (C.touched ({i} ∪ T)) := by
    intro U hU
    obtain ⟨U', hU', rfl⟩ := exists_of_repr_monomial_mul_ne_zero hU
    have hU'T := touched_subset_of_repr_normalForm o hcomp hresp
      (fun _ hT' => touched_subset_of_repr_monomial hT') hU'
    have hcard : #U' ≤ K := (o.card_le_of_key_le (repr_normalForm_monomial hU').2).trans hT
    have hiU' : #({i} ∪ U') ≤ K + 1 := by
      rw [singleton_union]
      exact (card_insert_le i U').trans (Nat.add_le_add_right hcard 1)
    have hA := card_touched_le_of_card_le (C := C) hK hiU'
    refine support_subset_support hexp hc hA hA' ?_
    rw [touched_union]
    refine union_subset ((touched_mono subset_union_left).trans subset_union_left)
      (hU'T.trans (union_subset_union (touched_mono subset_union_right) fun v hv => ?_))
    obtain ⟨w, hw, hadj⟩ := mem_neighbors.1 hv
    exact mem_neighbors.2 ⟨w, hJJ' hw, hadj⟩
  rw [reduction_monomial, reduction_eq_normalForm hcomp hresp (support_spec hexp hc hA').1 hsub,
    normalForm_mul_normalForm (ideal_mono hJJ'), monomial_mul, reduction_monomial]

/-- **Multiplication by a variable**, for every function of degree at most `K`. -/
private theorem reduction_mul_reduction (hexp : C.IsBoundaryExpander s c) (hc : 0 < c)
    (hcomp : C.IsCompatible) (hresp : C.IsRespectful) (hK : (K : ℝ) + 1 ≤ c * s / 2) (i : V)
    {g : (V → Bool) → 𝕜} (hg : g ∈ lowDegree 𝕜 V K) :
    C.reduction o s (monomial 𝕜 {i} * C.reduction o s g) =
      C.reduction o s (monomial 𝕜 {i} * g) :=
  eq_on_lowDegree
    (f := C.reduction o s ∘ₗ LinearMap.mulLeft 𝕜 (monomial 𝕜 {i}) ∘ₗ C.reduction o s)
    (g := C.reduction o s ∘ₗ LinearMap.mulLeft 𝕜 (monomial 𝕜 {i}))
    (fun _ hT => reduction_mul_reduction_monomial hexp hc hcomp hresp hK i hT) hg

/-! ### Lemma 5.3 -/

theorem expansionOperator_apply (K : ℕ) (p : lowDegree 𝕜 V K) :
    C.expansionOperator o s K p =
      C.reduction o s (normalForm o (Ideal.span C.background) (p : (V → Bool) → 𝕜)) := by rfl

/-- **Lemma 5.3** [Alekseev et al.][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], after
[Mikša, Nordström, Theorem 3.8][MiksaNordstrom2024]: on an `(s, c)`-boundary expander with
`s ≥ 1` and `K + 1 ≤ c s / 2`, for a compatible and respectful representation, the expansion
operator is a degree-`K` pseudo-reduction operator for all the axioms, background and clusters,
modulo the background. -/
theorem isPseudoReduction_expansionOperator (hexp : C.IsBoundaryExpander s c)
    (hs : 1 ≤ s) (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (K : ℝ) + 1 ≤ c * s / 2) :
    IsPseudoReduction (Ideal.span C.background) (C.background ∪ ⋃ u, C.axioms u)
      (C.expansionOperator o s K) where
  map_axiom f hf q hq := by
    rw [expansionOperator_apply, normalForm_congr hq]
    rcases hf with rfl | hf | hf
    · simp
    · rw [normalForm_eq_zero_of_mem (Ideal.subset_span hf), map_zero]
    obtain ⟨u, hf⟩ := Set.mem_iUnion.1 hf
    refine reduction_axiom hexp hs hcomp hresp hK hf ?_
    have := normalForm_mem_lowDegree (o := o) (I := Ideal.span C.background) q.property
    rwa [normalForm_congr hq] at this
  map_bitVal_mul p q i hq hp := by
    have hc := pos_of_card_le hs hK
    rw [expansionOperator_apply] at hp ⊢
    rw [← monomial_singleton] at hq
    have hdeg : monomial 𝕜 {i} * normalForm o (Ideal.span C.background) (p : (V → Bool) → 𝕜) ∈
        lowDegree 𝕜 V (K + 1) := by
      rw [add_comm]
      exact mul_mem_lowDegree (monomial_mem_lowDegree (by simp))
        (normalForm_mem_lowDegree p.property)
    rw [normalForm_congr hq, ← normalForm_mul_normalForm le_rfl,
      reduction_normalForm hexp hc hcomp hresp hK hdeg,
      ← reduction_mul_reduction hexp hc hcomp hresp hK i
        (normalForm_mem_lowDegree (o := o) (I := Ideal.span C.background) p.property), hp,
      mul_zero, map_zero]

/-- **The operator does not increase degree** modulo the background (Lemma 5.3): if `p` is
congruent modulo the background to a function of degree at most `D`, its image has degree at most
`D`. -/
theorem expansionOperator_mem_lowDegree_of_sub_mem {K D : ℕ} (p : lowDegree 𝕜 V K)
    {p' : (V → Bool) → 𝕜} (hp' : p' ∈ lowDegree 𝕜 V D)
    (hp : (p : (V → Bool) → 𝕜) - p' ∈ Ideal.span C.background) :
    C.expansionOperator o s K p ∈ lowDegree 𝕜 V D := by
  rw [expansionOperator_apply, normalForm_congr hp]
  exact reduction_mem_lowDegree (normalForm_mem_lowDegree hp')

/-- **Definition 5.2**: on a standard monomial `t` modulo the background, of degree at most `K`,
the operator is the normal form of `t` modulo the background and the clusters of `Sup_s(t)`. -/
theorem expansionOperator_monomial {K : ℕ} {S : Finset V} (hS : #S ≤ K)
    (hstd : IsStandard o (Ideal.span C.background) S) :
    C.expansionOperator o s K ⟨monomial 𝕜 S, monomial_mem_lowDegree hS⟩ =
      normalForm o (C.ideal (C.support s (S.image C.cluster))) (monomial 𝕜 S) := by
  change C.reduction o s (normalForm o (Ideal.span C.background) (monomial 𝕜 S)) = _
  rw [normalForm_eq_self (monomial_mem_standardSpan hstd), reduction_monomial,
    support_image_cluster]

/-- **Equation (13)**: a standard monomial modulo the background whose support is empty is fixed
by the operator. -/
theorem expansionOperator_monomial_eq_self {K : ℕ} {S : Finset V} (hS : #S ≤ K)
    (hstd : IsStandard o (Ideal.span C.background) S)
    (hsupp : C.support s (S.image C.cluster) = ∅) :
    C.expansionOperator o s K ⟨monomial 𝕜 S, monomial_mem_lowDegree hS⟩ = monomial 𝕜 S := by
  rw [expansionOperator_monomial hS hstd, hsupp, ideal_empty,
    normalForm_eq_self (monomial_mem_standardSpan hstd)]

/-- The operator fixes the constant `1` when the background does not refute itself: the empty
monomial is standard and has empty support. -/
theorem expansionOperator_one (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) (K : ℕ)
    (h1 : (1 : (V → Bool) → 𝕜) ∉ Ideal.span C.background) :
    C.expansionOperator o s K ⟨1, one_mem_lowDegree K⟩ = 1 := by
  simpa [monomial_empty] using
    expansionOperator_monomial_eq_self (C := C) (o := o) (s := s) (K := K) (S := ∅)
      (by simp) (isStandard_empty h1) (by simpa using support_empty hexp hc)

omit [Fintype L] [DecidableEq L] in
/-- **The degree lower bound**: on an `(s, c)`-boundary expander with `s ≥ 1` and
`K + 1 ≤ c s / 2`, a compatible and respectful representation whose background does not refute
itself has no polynomial calculus refutation of degree at most `K` modulo the background. -/
theorem one_notMem_cubeDerivableModulo [Finite L] (hexp : C.IsBoundaryExpander s c)
    (hs : 1 ≤ s) (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (K : ℝ) + 1 ≤ c * s / 2)
    (h1 : (1 : (V → Bool) → 𝕜) ∉ Ideal.span C.background) :
    (1 : (V → Bool) → 𝕜) ∉
      cubeDerivableModulo (Ideal.span C.background) (C.background ∪ ⋃ u, C.axioms u) K := by
  classical
  have := Fintype.ofFinite L
  have hc := pos_of_card_le hs hK
  exact (isPseudoReduction_expansionOperator (o := AdmissibleOrder.graded V) hexp hs hcomp hresp
    hK).one_notMem_cubeDerivableModulo fun h => by
      have := LinearMap.congr_fun h ⟨1, one_mem_lowDegree K⟩
      rw [expansionOperator_one hexp hc K h1, LinearMap.zero_apply] at this
      exact one_ne_zero this

/-! ### Non-vacuity witness: a single clause -/

section ClauseWitness

private def clause : ClusteredAxioms ℚ (Fin 2) (Fin 1) (Fin 2) where
  axioms _ := {monomial ℚ univ}
  background := ∅
  cluster := id
  nbrs _ := univ

private theorem clause_boundary_zero : clause.boundary {0} = univ := by
  ext v
  simp only [boundary, mem_uniqueNeighbors_iff, adj_iff, mem_singleton, mem_univ, iff_true]
  exact ⟨0, rfl, mem_univ v, fun w' hw' _ => hw'⟩

private theorem clause_subsets_fin_one (J : Finset (Fin 1)) : J = ∅ ∨ J = {0} := by
  revert J
  decide

private theorem clause_expander : clause.IsBoundaryExpander 3 2 := by
  intro J _
  rcases clause_subsets_fin_one J with rfl | rfl
  · simp [boundary]
  · rw [clause_boundary_zero]
    norm_num

private theorem clause_isCompatible : clause.IsCompatible := by
  intro _ _ _ x y hxy
  rw [funext fun i => hxy i (mem_univ i)]

private theorem clause_isRespectful : clause.IsRespectful := by
  intro _ v _
  refine ⟨fun _ => false, fun f hf => ?_, fun g hg => absurd hg (Set.notMem_empty g)⟩
  rw [Set.mem_singleton_iff.1 hf, restrictOn_monomial, ite_eq_right]
  simp only [mem_inter, mem_univ, true_and, mem_vars, Bool.false_eq_true, imp_false, not_forall,
    not_not]
  exact ⟨v, rfl⟩

private theorem clause_one_notMem : (1 : (Fin 2 → Bool) → ℚ) ∉ Ideal.span clause.background :=
  clause.one_notMem_span_background (x := fun _ => true) fun g hg => absurd hg (Set.notMem_empty g)

private theorem clause_isStandard_bot (S : Finset (Fin 2)) :
    IsStandard (AdmissibleOrder.graded (Fin 2)) (⊥ : Ideal ((Fin 2 → Bool) → ℚ)) S := by
  intro g hg hlead
  rw [Ideal.mem_bot] at hg
  subst hg
  exact hlead.1 (by simp)

private theorem clause_support_zero : clause.support 3 {0} = ∅ := by
  have h := boundary_support_subset (C := clause) (s := 3) (A := {0})
  rcases clause_subsets_fin_one (clause.support 3 {0}) with h' | h'
  · exact h'
  · rw [h', clause_boundary_zero] at h
    exact absurd (h (mem_univ 1)) (by decide)

example : ∀ g : (Fin 2 → Bool) → ℚ, normalForm (AdmissibleOrder.graded (Fin 2)) ⊥ g = g :=
  fun _ => normalForm_eq_self (mem_standardSpan_iff.2 fun S _ => clause_isStandard_bot S)

example : IsPseudoReduction (Ideal.span clause.background)
    (clause.background ∪ ⋃ u, clause.axioms u)
    (clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2) :=
  clause.isPseudoReduction_expansionOperator clause_expander (by norm_num) clause_isCompatible
    clause_isRespectful (by norm_num)

example : (1 : (Fin 2 → Bool) → ℚ) ∉
    cubeDerivableModulo (Ideal.span clause.background)
      (clause.background ∪ ⋃ u, clause.axioms u) 2 :=
  clause.one_notMem_cubeDerivableModulo clause_expander (by norm_num) clause_isCompatible
    clause_isRespectful (by norm_num) clause_one_notMem

example : clause.support 3 univ = {0} :=
  subset_antisymm (fun w _ => mem_singleton.2 (Subsingleton.elim w 0))
    (subset_support (by norm_num) (subset_univ _))

example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨1, one_mem_lowDegree 2⟩ = 1 :=
  clause.expansionOperator_one clause_expander (by norm_num) 2 clause_one_notMem

example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨monomial ℚ {0}, monomial_mem_lowDegree (by simp)⟩ = monomial ℚ {0} := by
  refine expansionOperator_monomial_eq_self (by simp) ?_ ?_
  · simpa [clause, Ideal.span_empty] using clause_isStandard_bot {0}
  · rw [image_singleton]
    exact clause_support_zero

example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨monomial ℚ univ, monomial_mem_lowDegree (by simp)⟩ = 0 :=
  (clause.isPseudoReduction_expansionOperator clause_expander (by norm_num) clause_isCompatible
    clause_isRespectful (by norm_num)).map_axiom _
    (Set.mem_insert_of_mem _ (Or.inr (Set.mem_iUnion.2 ⟨0, Set.mem_singleton _⟩))) _ (by simp)

end ClauseWitness

end NormalForms

end ClusteredAxioms

end Cslib.Logic.PL.PC
