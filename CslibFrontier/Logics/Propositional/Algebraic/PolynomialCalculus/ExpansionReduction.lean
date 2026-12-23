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
*left clusters* `F_u` (`u ∈ L`), the variables are grouped into *right clusters* `V_v`
(`v ∈ R`), and a bipartite graph joins `u` to the clusters its axioms use
(`Cslib.Logic.PL.PC.ClusteredAxioms`). The report partitions the variables; here a variable may
lie in several right clusters, as in Section 4 of [MiksaNordstrom2024] (the *overlap* of
Definition 4.9 is the largest number of clusters containing one variable).

For a set `A` of right vertices, the *`s`-support* `Sup_s(A)` is the union of the sets `J` of at
most `s` left vertices whose boundary (their unique neighbours) lies in `A`. Proposition 5.1: on an
`(s, c)`-boundary expander, if `|A| ≤ c s / 2` then the support is itself such a set, of at most
`|A| / c ≤ s / 2` vertices.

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
* `Cslib.Logic.PL.PC.ClusteredAxioms.IsSlackExpander`: `(s, c, ξ)`-boundary expansion with
  additive slack `ξ`, as in Definition 4.8 of [MiksaNordstrom2024].
* `Cslib.Logic.PL.PC.ClusteredAxioms.IsRespectful`: the respectful condition of Section 5.1.
* `Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator`: the operator of Definition 5.2.
* `Cslib.Logic.PL.PC.ClusteredAxioms.reduction`: the underlying linear map sending each monomial
  to its normal form modulo the support of its touched clusters.
* `Cslib.Logic.PL.PC.ClusteredAxioms.IsCompatible`: each axiom of a left cluster depends only on
  variables all of whose right clusters are adjacent to it.

## Main results

* `Cslib.Logic.PL.PC.ClusteredAxioms.boundary_support_subset`,
  `Cslib.Logic.PL.PC.ClusteredAxioms.card_support_le`: Proposition 5.1.
* `Cslib.Logic.PL.PC.ClusteredAxioms.isPseudoReduction_expansionOperator`: Lemma 5.3, for
  overlap at most `ℓ` under `ℓ (K + 1) ≤ c s / 2` (`ℓ = 1` for the report).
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
* The additive-slack forms, with `ℓ (K + 1) + ξ ≤ c s / 2` in place of `ℓ (K + 1) ≤ c s / 2` (the
  forms above are their case `ξ = 0`): `card_support_le_slack` and `support_subset_support_slack`
  (Proposition 5.1 and equation (3.5)), `reduction_mul_reduction_monomial_slack` (Lemma 3.27),
  `isPseudoReduction_expansionOperator_slack` (Lemma 5.3), `expansionOperator_one_slack` and
  `one_notMem_cubeDerivableModulo_slack` (a cube degree bound for the slack operator, in the form
  used for Theorem 5.4 and one degree weaker than Theorem 4.11, see the implementation notes), all
  in `Cslib.Logic.PL.PC.ClusteredAxioms`.

## Implementation notes

* **Overlap.** A monomial of degree at most `K + 1` touches at most `ℓ (K + 1)` right clusters when
  every variable lies in at most `ℓ` of them, so the hypothesis of the partition case,
  `K + 1 ≤ c s / 2`, becomes `ℓ (K + 1) ≤ c s / 2`; nothing else changes. An axiom is compatible
  when it depends only on variables all of whose clusters are neighbours of `u`.
* **One degree weaker than the source (a stated deviation).** [MiksaNordstrom2024, Corollary 4.14]
  excludes every refutation of degree `D ≤ c s / (2 ℓ)`, that is, it has degree `> c s / (2 ℓ)`.
  `one_notMem_cubeDerivableModulo` excludes degree `K` only when `ℓ (K + 1) ≤ c s / 2`, that is,
  `K + 1 ≤ c s / (2 ℓ)`, so it has degree `≥ ⌊c s / (2 ℓ)⌋`. For an integer degree the source's `>
  c s / (2 ℓ)` means `≥ ⌊c s / (2 ℓ)⌋ + 1`, so this is not a rounding of the same statement: it is
  one degree weaker, with the same asymptotics. For `ℓ = 1` the hypothesis is the report's `K + 1
  ≤ c s / 2`, so the gap comes from the pseudo-reduction framework, not from overlap. Its cause:
  derivability on the cube (`cubeDerivableModulo`) multiplies a derivable function of degree at
  most `K` by a variable whenever the product has degree at most `K`, without recording that in a
  formal derivation of degree `K` the factor has formal degree at most `K - 1`; so the operator
  has to be defined on, and the support bound has to hold for, degree `K + 1`. The source's
  operator only needs degree `K`. Closing the gap through `cubeDerivableModulo` would mean
  changing it and `IsPseudoReduction`, which the Σ Π Σ Π results also use.
* **Slack.** Definition 4.8 of [MiksaNordstrom2024] allows an additive slack `ξ ≥ 0` in the
  expansion, `|∂(J)| ≥ c |J| - ξ` (`IsSlackExpander`), used for Theorem 4.11 and its application
  Theorem 5.4. The support lemmas, the multiplication lemma and the operator theorems have a
  `_slack` form, with `ℓ (K + 1) + ξ ≤ c s / 2` replacing `ℓ (K + 1) ≤ c s / 2`; the forms without
  slack are their special case `ξ = 0`. With slack a set of at most `s` left vertices may have an
  empty boundary, so the support of the empty set need not be empty; instead of `support_empty`
  the degree bound (`one_notMem_cubeDerivableModulo_slack`) assumes, as Theorem 4.11 does by
  satisfiability, that `1` lies in the ideal of no set of at most `s` left clusters together with
  the background. For a finite set of variables over a field this is the same as the source's
  condition: if the background and the axioms have no common zero on the cube, each point
  indicator is a multiple of one of them, and the indicators add up to `1`; a common zero keeps
  `1` out (`one_notMem_ideal`). The degree bound is an independent step that is one degree weaker
  than Theorem 4.11 (the same gap as `one_notMem_cubeDerivableModulo`, see above), with the source
  as background; its exact endpoint is not covered. Definition 4.8 counts the *respectful*
  boundary of `J` and separately requires every right variable set to respect the background
  (Definition 4.4). Here `IsSlackExpander` counts the ordinary boundary, and respectfulness is the
  separate hypothesis `IsRespectful`, that every edge has a respectful assignment; that hypothesis
  makes the ordinary boundary the respectful one, which is the equality the graph applications
  use.
* The coefficients lie in any field, as in [MiksaNordstrom2024]; the report works over `𝔽₂`. The
  admissible order is arbitrary (`Cslib.BitString.AdmissibleOrder`).
* The graph is given, and each axiom of `F_u` depends only on variables all of whose clusters are
  adjacent to `u` (`IsCompatible`; a variable in no cluster imposes no condition). The report also
  asks that every axiom have degree at most `K`; this is not needed. If an axiom is congruent
  modulo the background to a function `q` of degree at most `K`, the leading monomial of its
  normal form has at most `K` variables, and it touches every neighbour of `u`, since otherwise
  restricting that neighbour with a respectful assignment would keep the leading monomial of a
  function in the ideal. So `u` has at most `ℓ K` neighbours, which is all the proof uses.
* Respectfulness is required for every edge `(u, v)`; the report's condition for a boundary vertex
  `v` of `J` with unique neighbour `u`, applied to `J = {u}`, is the same.
* Right clusters without neighbours lie in no boundary, so supports ignore them
  (`ClusteredAxioms.touched` keeps only clusters with a neighbour), and no respectful assignment
  is needed for them.
* The report takes `K ≤ c s / 2 - 1`; the proof also uses `1 ≤ s` (which together with `ℓ (K + 1)
  ≤ c s / 2` and `1 ≤ ℓ` implies `0 < c`; for `ℓ = 0` no variable lies in a cluster and no
  positivity is needed), so that a support of at most `s / 2` vertices plus one more vertex still
  has at most `s` vertices. Without it the lemma fails: for `s < 1` boundary expansion says
  nothing, every support is empty, and the operator sends an axiom of `F_u` to its normal form
  modulo the background, which need not be `0`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 5.1
* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 3 (numbering of the arXiv version 1505.01358) and, for the
  overlap, Section 4 (Definition 4.9, Corollary 4.14, Definition 4.26 and Lemmas 4.31 and 4.33) and,
  for the additive slack, Definitions 4.4 and 4.8, Theorem 4.11 and its application Theorem 5.4
  (J. ACM 71(6), 2024)
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Cslib.BitString Cslib.Bipartite

/-- A **clustered representation** of a set of axioms
[Alekseev et al., Section 5.1][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: left clusters
of axioms indexed by `L`, background axioms, right clusters of variables indexed by `R`, and a
bipartite graph between `L` and `R`. The right clusters need not partition the variables: a
variable may lie in several of them, or in none
[Mikša and Nordström, Definition 4.9][MiksaNordstrom2024]. In the report each variable lies in
exactly one (`clusters i = {c i}`). -/
structure ClusteredAxioms (𝕜 V L R : Type*) where
  /-- The left cluster `F_u` of axioms. -/
  axioms : L → Set ((V → Bool) → 𝕜)
  /-- The background axioms `F₀`. -/
  background : Set ((V → Bool) → 𝕜)
  /-- The right clusters of each variable: `v ∈ clusters i` when `i` lies in the cluster `V_v`. -/
  clusters : V → Finset R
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
  Ideal.span_mono <| Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left h)

private theorem span_background_le (J : Finset L) : Ideal.span C.background ≤ C.ideal J :=
  Ideal.span_mono Set.subset_union_left

theorem ideal_empty : C.ideal ∅ = Ideal.span C.background := by
  simp [ideal]

theorem axiom_mem_ideal {J : Finset L} {u : L} (hu : u ∈ J) {f : (V → Bool) → 𝕜}
    (hf : f ∈ C.axioms u) : f ∈ C.ideal J :=
  Ideal.subset_span (Or.inr (Set.mem_iUnion₂.2 ⟨u, hu, hf⟩))

/-- If the background and the axioms of the clusters in `J` have a common zero, `1` is not in the
ideal of `J`. -/
theorem one_notMem_ideal [Nontrivial 𝕜] {J : Finset L} {x : V → Bool}
    (hx : ∀ g ∈ C.background, g x = 0) (hJ : ∀ u ∈ J, ∀ f ∈ C.axioms u, f x = 0) :
    (1 : (V → Bool) → 𝕜) ∉ C.ideal J := fun h =>
  one_ne_zero <| (Ideal.span_le (I := RingHom.ker (Pi.evalRingHom (fun _ => 𝕜) x)).2
    (by
      rintro g (hg | hg)
      · exact hx g hg
      · obtain ⟨u, hu, hf⟩ := Set.mem_iUnion₂.1 hg
        exact hJ u hu g hf) h)

/-- If the background axioms have a common zero, `1` is not in the ideal they generate. -/
theorem one_notMem_span_background [Nontrivial 𝕜] {x : V → Bool}
    (hx : ∀ g ∈ C.background, g x = 0) :
    (1 : (V → Bool) → 𝕜) ∉ Ideal.span C.background := by
  rw [← ideal_empty]
  exact one_notMem_ideal hx (by simp)

end Ideals

/-- Each axiom of a left cluster `u` depends only on variables all of whose right clusters are
adjacent to `u`. For a partition, these are the variables in right clusters adjacent to `u`; a
variable in no cluster imposes no condition. -/
@[expose] def IsCompatible : Prop :=
  ∀ u, ∀ f ∈ C.axioms u, ∀ x y : V → Bool, (∀ i, C.clusters i ⊆ C.nbrs u → x i = y i) →
    f x = f y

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

/-- **`(s, c, ξ)`-boundary expansion with additive slack**, the ordinary-boundary form of
[Mikša and Nordström, Definition 4.8][MiksaNordstrom2024]: every set `J` of at most `s` left
vertices has at least `c |J| - ξ` boundary vertices. The definition of the source counts the
respectful boundary, which `IsRespectful` makes equal to this one. With `ξ = 0` this is
`IsBoundaryExpander`. -/
@[expose] def IsSlackExpander (s c ξ : ℝ) : Prop :=
  ∀ J : Finset L, (#J : ℝ) ≤ s → c * #J ≤ #(C.boundary J) + ξ

/-- The variables `V_v` of the right cluster `v`. -/
@[expose] def vars [Fintype V] (v : R) : Finset V := {i | v ∈ C.clusters i}

variable {C}

/-- Boundary expansion is boundary expansion with slack `0`. -/
theorem IsBoundaryExpander.isSlackExpander {s c : ℝ} (h : C.IsBoundaryExpander s c) :
    C.IsSlackExpander s c 0 := fun J hJ => by simpa using h J hJ

/-- The slack is nonnegative when `s ≥ 0`: for `J = ∅` the expansion reads `0 ≤ ξ`. -/
theorem IsSlackExpander.nonneg {s c ξ : ℝ} (h : C.IsSlackExpander s c ξ) (hs : 0 ≤ s) : 0 ≤ ξ := by
  simpa [boundary] using h ∅ (by simpa using hs)

omit [Fintype R] [DecidableEq R] in
@[simp] theorem adj_iff {u : L} {v : R} : C.Adj u v ↔ v ∈ C.nbrs u :=
  Iff.rfl

omit [Fintype R] in
theorem mem_vars [Fintype V] {v : R} {i : V} : i ∈ C.vars v ↔ v ∈ C.clusters i := by
  simp [vars]

end Graph

section Touched

variable [Fintype L] [Fintype R] [DecidableEq R]

/-- The right clusters with a neighbour that a monomial touches: those containing one of its
variables. -/
@[expose] def touched (S : Finset V) : Finset R := S.biUnion C.clusters ∩ neighbors C.Adj univ

variable {C}

theorem mem_touched {S : Finset V} {v : R} :
    v ∈ C.touched S ↔ (∃ i ∈ S, v ∈ C.clusters i) ∧ ∃ u : L, v ∈ C.nbrs u := by
  simp [touched, mem_neighbors]

private theorem touched_mono {S T : Finset V} (h : S ⊆ T) : C.touched S ⊆ C.touched T :=
  inter_subset_inter_right (biUnion_subset_biUnion_of_subset_left _ h)

private theorem touched_union [DecidableEq V] (S T : Finset V) :
    C.touched (S ∪ T) = C.touched S ∪ C.touched T := by
  simp only [touched]
  rw [union_biUnion, union_inter_distrib_right]

/-- A monomial touching only clusters in `A` avoids the variables of an active cluster outside
`A`. -/
private theorem disjoint_vars_of_touched_subset [Fintype V] {S : Finset V} {A : Finset R}
    (hS : C.touched S ⊆ A) {v : R} (hv : v ∈ neighbors C.Adj univ) (hvA : v ∉ A) :
    Disjoint S (C.vars v) :=
  disjoint_left.2 fun i hi hiv =>
    hvA (hS (mem_inter.2 ⟨mem_biUnion.2 ⟨i, hi, mem_vars.1 hiv⟩, hv⟩))

/-- When each variable lies in exactly one right cluster `cl i`, the clusters touched by a monomial
are the clusters of its variables that have a neighbour. -/
theorem touched_eq_of_clusters_eq {cl : V → R} (hcl : ∀ i, C.clusters i = {cl i}) (S : Finset V) :
    C.touched S = S.image cl ∩ neighbors C.Adj univ := by
  have : S.biUnion C.clusters = S.image cl := by
    ext v
    simp [hcl, eq_comm]
  rw [touched, this]

/-- **Overlap**: if every variable lies in at most `ℓ` right clusters
[Mikša and Nordström, Definition 4.9][MiksaNordstrom2024], a monomial touches at most `ℓ` times as
many clusters as it has variables. -/
private theorem card_touched_le {ℓ : ℕ} (hℓ : ∀ i, #(C.clusters i) ≤ ℓ) (S : Finset V) :
    #(C.touched S) ≤ #S * ℓ :=
  (card_le_card inter_subset_left).trans (card_biUnion_le_card_mul _ _ _ fun i _ => hℓ i)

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
  sup_mono fun _ hJ =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hJ).2.1, (mem_filter.1 hJ).2.2.trans h⟩

omit [Fintype L] [DecidableEq L] in
private theorem neighbors_mono {J J' : Finset L} (h : J ⊆ J') :
    neighbors C.Adj J ⊆ neighbors C.Adj J' := fun _ hv =>
  mem_neighbors.2 <| (mem_neighbors.1 hv).imp fun _ hw => ⟨h hw.1, hw.2⟩

/-- The support of all the clusters of the variables of a monomial, as in the report, is that of
its touched clusters: clusters without a neighbour lie in no boundary, so they do not change it. -/
theorem support_biUnion_clusters (s : ℝ) (S : Finset V) :
    C.support s (S.biUnion C.clusters) = C.support s (C.touched S) := by
  rw [touched]
  exact congrArg (Finset.sup · id) <| Finset.ext fun J => by
    simp only [mem_filter, mem_univ, true_and, subset_inter_iff]
    simp [boundary, (uniqueNeighbors_subset_neighbors J).trans (neighbors_mono (subset_univ J))]

variable {s c ξ : ℝ}

private theorem pos_of_card_le {K ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (hξ : 0 ≤ ξ)
    (hK : (ℓ : ℝ) * (K + 1) + ξ ≤ c * s / 2) : 0 < c := by
  cast_nlinarith [Nat.cast_nonneg (α := ℝ) K, hℓ]

omit [Fintype L] [DecidableEq L] in
/-- The sets in the union defining a support have at most `s / 2` vertices. -/
private theorem card_le_half (hexp : C.IsSlackExpander s c ξ) (hc : 0 < c) {A : Finset R}
    (hA : (#A : ℝ) + ξ ≤ c * s / 2) {J : Finset L} (hJ : (#J : ℝ) ≤ s) (h : C.boundary J ⊆ A) :
    c * #J ≤ #A + ξ ∧ (#J : ℝ) ≤ s / 2 :=
  have h₁ : c * #J ≤ #A + ξ :=
    (hexp J hJ).trans (add_le_add_left (by exact_mod_cast card_le_card h) ξ)
  ⟨h₁, by nlinarith⟩

/-- **Proposition 5.1**, first part: the support of a small set `A` is a set of at most `s`
vertices whose boundary lies in `A`. -/
private theorem support_spec (hexp : C.IsSlackExpander s c ξ) (hc : 0 < c) (hξ : 0 ≤ ξ)
    {A : Finset R} (hA : (#A : ℝ) + ξ ≤ c * s / 2) :
    (#(C.support s A) : ℝ) ≤ s ∧ C.boundary (C.support s A) ⊆ A :=
  sup_induction (p := fun J => (#J : ℝ) ≤ s ∧ C.boundary J ⊆ A)
    ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) #A, show (#(⊥ : Finset L) : ℝ) = 0 by simp],
     by simp [boundary]⟩
    (fun J₁ h₁ J₂ h₂ => ⟨by cast_linarith [(card_le_half hexp hc hA h₁.1 h₁.2).2,
        (card_le_half hexp hc hA h₂.1 h₂.2).2, card_union_le J₁ J₂],
      (uniqueNeighbors_union_subset J₁ J₂).trans (union_subset h₁.2 h₂.2)⟩)
    fun _ hJ => (mem_filter.1 hJ).2

/-- **Proposition 5.1**: the boundary of the support of a set lies in the set. This needs no
expansion: the boundary of a union lies in the union of the boundaries. -/
theorem boundary_support_subset {A : Finset R} : C.boundary (C.support s A) ⊆ A :=
  sup_induction (p := fun J => C.boundary J ⊆ A) (by simp [boundary])
    (fun J₁ h₁ J₂ h₂ => (uniqueNeighbors_union_subset J₁ J₂).trans (union_subset h₁ h₂))
    fun J hJ => (mem_filter.1 hJ).2.2

/-- **Proposition 5.1** with slack: the support of a set `A` with `|A| + ξ ≤ c s / 2` has at most
`(|A| + ξ) / c ≤ s / 2` vertices. -/
theorem card_support_le_slack (hexp : C.IsSlackExpander s c ξ) (hc : 0 < c) (hξ : 0 ≤ ξ)
    {A : Finset R} (hA : (#A : ℝ) + ξ ≤ c * s / 2) :
    c * #(C.support s A) ≤ #A + ξ ∧ (#(C.support s A) : ℝ) ≤ s / 2 :=
  card_le_half hexp hc hA (support_spec hexp hc hξ hA).1 (support_spec hexp hc hξ hA).2

/-- **Proposition 5.1**: the support of a small set `A` has at most `|A| / c ≤ s / 2` vertices. -/
theorem card_support_le (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) {A : Finset R}
    (hA : (#A : ℝ) ≤ c * s / 2) : c * #(C.support s A) ≤ #A ∧ (#(C.support s A) : ℝ) ≤ s / 2 := by
  simpa using card_support_le_slack hexp.isSlackExpander hc le_rfl (by simpa using hA)

/-- On a boundary expander with `c > 0`, the empty set has empty support. -/
theorem support_empty (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) : C.support s ∅ = ∅ :=
  (Finset.sup_eq_bot_iff _ _).2 fun J hJ => card_eq_zero.1 <| by
    have h : c * #J ≤ 0 := by
      simpa [subset_empty.1 (mem_filter.1 hJ).2.2] using hexp J (mem_filter.1 hJ).2.1
    exact_mod_cast le_antisymm (by nlinarith : (#J : ℝ) ≤ 0) (Nat.cast_nonneg _)

/-- For `s < 0` no set of left vertices has at most `s` vertices, so every support is empty. -/
private theorem support_eq_empty_of_neg (hs : s < 0) (A : Finset R) : C.support s A = ∅ :=
  (Finset.sup_eq_bot_iff _ _).2 fun _ hJ =>
    absurd (mem_filter.1 hJ).2.1 (not_le.2 (hs.trans_le (Nat.cast_nonneg _)))

/-- On an `(s, c, ξ)`-boundary expander, for `|A| + ξ, |B| + ξ ≤ c s / 2`: if `A` lies in `B`
together with the neighbours of the support of `B`, the support of `A` lies in that of `B`. The
size bounds give the union of the two supports at most `s` vertices, and its boundary lies in `B`
(equation (3.5) of [MiksaNordstrom2024]). For `0 ≤ s` and `c ≤ 0` the size bounds force
`A = B = ∅`. -/
theorem support_subset_support_slack (hexp : C.IsSlackExpander s c ξ)
    {A B : Finset R} (hA : (#A : ℝ) + ξ ≤ c * s / 2) (hB : (#B : ℝ) + ξ ≤ c * s / 2)
    (hAB : A ⊆ B ∪ neighbors C.Adj (C.support s B)) : C.support s A ⊆ C.support s B := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [support_eq_empty_of_neg hs]
    exact empty_subset _
  have hξ := hexp.nonneg hs
  rcases le_or_gt c 0 with hc | hc
  · have hcs : c * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hs
    have h0 : ∀ {X : Finset R}, (#X : ℝ) + ξ ≤ c * s / 2 → X = ∅ := fun {X} h =>
      card_eq_zero.1 <| (Nat.cast_eq_zero (R := ℝ)).1 <|
        le_antisymm (by linarith) (Nat.cast_nonneg _)
    obtain rfl := h0 hA
    obtain rfl := h0 hB
    exact subset_rfl
  exact subset_union_left.trans <| subset_support
    (by cast_linarith [(card_support_le_slack hexp hc hξ hA).2,
      (card_support_le_slack hexp hc hξ hB).2,
      card_union_le (C.support s A) (C.support s B)]) fun v hv =>
    let ⟨w, hw, hadj, huniq⟩ := mem_uniqueNeighbors_iff.1 hv
    (em (w ∈ C.support s B)).elim
      (fun hw₂ => boundary_support_subset
        (mem_uniqueNeighbors_of_subset subset_union_right hw₂ hadj huniq))
      fun hw₂ => (mem_union.1 (hAB (boundary_support_subset
        (mem_uniqueNeighbors_of_subset subset_union_left
          ((mem_union.1 hw).resolve_right hw₂) hadj huniq)))).resolve_right fun hvN =>
        let ⟨w', hw', hadj'⟩ := mem_neighbors.1 hvN
        hw₂ (huniq w' (mem_union_right _ hw') hadj' ▸ hw')

/-- On an `(s, c)`-boundary expander, for `|A|, |B| ≤ c s / 2`: if `A` lies in `B` together with
the neighbours of the support of `B`, the support of `A` lies in that of `B` (equation (3.5) of
[MiksaNordstrom2024]). -/
theorem support_subset_support (hexp : C.IsBoundaryExpander s c) {A B : Finset R}
    (hA : (#A : ℝ) ≤ c * s / 2) (hB : (#B : ℝ) ≤ c * s / 2)
    (hAB : A ⊆ B ∪ neighbors C.Adj (C.support s B)) : C.support s A ⊆ C.support s B :=
  support_subset_support_slack hexp.isSlackExpander (by simpa using hA)
    (by simpa using hB) hAB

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
    restrictOn 𝕜 (C.vars v) b f = f :=
  funext fun x => (restrictOn_apply (C.vars v) b f x).trans <| hcomp u f hf _ _ fun _ hi =>
    Finset.piecewise_eq_of_notMem _ _ _ fun h => hv (hi (mem_vars.1 h))

omit [Fintype R] in
/-- A restriction of the cluster `v` maps the ideal of `J` into that of `J'` when it sets to zero
or keeps each background axiom, and each cluster of `J` is either set to zero or lies in `J'` and
is not adjacent to `v`. -/
private theorem restrictOn_mem_ideal (hcomp : C.IsCompatible) {J J' : Finset L} {v : R}
    {b : V → Bool}
    (hbg : ∀ g ∈ C.background, restrictOn 𝕜 (C.vars v) b g = 0 ∨ restrictOn 𝕜 (C.vars v) b g = g)
    (hJ : ∀ u ∈ J, (u ∈ J' ∧ v ∉ C.nbrs u) ∨ ∀ f ∈ C.axioms u, restrictOn 𝕜 (C.vars v) b f = 0)
    {f : (V → Bool) → 𝕜} (hf : f ∈ C.ideal J) : restrictOn 𝕜 (C.vars v) b f ∈ C.ideal J' :=
  (Ideal.span_le (I := (C.ideal J').comap (restrictOn 𝕜 (C.vars v) b)).2 <| Set.union_subset
    (fun g hg => (hbg g hg).elim (fun h => by simp [h]) fun h => by
      simpa [h] using span_background_le J' (Ideal.subset_span hg))
    (Set.iUnion₂_subset fun u hu g hg => (hJ u hu).elim
      (fun ⟨hu', hv⟩ => by simpa [restrictOn_axiom hcomp hg hv b] using axiom_mem_ideal hu' hg)
      fun h => by simp [h g hg])) hf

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

variable {C} {K : ℕ} {s c ξ : ℝ} (o : AdmissibleOrder V)

omit [DecidableEq L] in
/-- **Lemma 3.24** of [MiksaNordstrom2024]: the monomials of the normal form of `g` modulo the
ideal of `J` touch only clusters touched by `g` or adjacent to `J`. -/
theorem touched_subset_of_repr_normalForm (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    {J : Finset L} {A : Finset R} {g : (V → Bool) → 𝕜}
    (hg : ∀ T, (monomialBasis 𝕜 V).repr g T ≠ 0 → C.touched T ⊆ A) {T : Finset V}
    (hT : (monomialBasis 𝕜 V).repr (normalForm o (C.ideal J) g) T ≠ 0) :
    C.touched T ⊆ A ∪ neighbors C.Adj J := fun v hv => by_contra fun hvA =>
  let ⟨u, _, hu⟩ := mem_neighbors.1 (mem_inter.1 hv).2
  let ⟨_, _, hbg⟩ := hresp u v hu
  let ⟨_, hi, hiv⟩ := mem_biUnion.1 (mem_inter.1 hv).1
  disjoint_left.1 (normalForm_disjoint (fun _ hf => restrictOn_mem_ideal hcomp hbg
    (fun u' hu' => .inl ⟨hu', fun h => hvA (mem_union_right _ (mem_neighbors.2 ⟨u', hu', h⟩))⟩) hf)
    (fun T' hT' => disjoint_vars_of_touched_subset (hg T' hT') (mem_inter.1 hv).2
      fun h => hvA (mem_union_left _ h)) hT) hi (mem_vars.2 hiv)

variable {o}

omit [DecidableEq L] in
private theorem touched_subset_of_repr_normalForm_background (hcomp : C.IsCompatible)
    (hresp : C.IsRespectful) {A : Finset R} {g : (V → Bool) → 𝕜}
    (hg : ∀ T, (monomialBasis 𝕜 V).repr g T ≠ 0 → C.touched T ⊆ A) {T : Finset V}
    (hT : (monomialBasis 𝕜 V).repr (normalForm o (Ideal.span C.background) g) T ≠ 0) :
    C.touched T ⊆ A := by
  simpa only [neighbors_empty, union_empty] using
    touched_subset_of_repr_normalForm o hcomp hresp (J := ∅) hg (ideal_empty (C := C) ▸ hT)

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
  have hstd₀ := mem_standardSpan_iff.1 (normalForm_mem_standardSpan g) T hT
  have htouch := touched_subset_of_repr_normalForm o hcomp hresp hg hT
  induction hn : #U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hsub' : U ⊆ C.support s A
    · exact le_antisymm hsub' hsub ▸ hstd₀
    obtain ⟨v, hv, hvA⟩ := not_subset.1 fun h => hsub' (subset_support hU h)
    obtain ⟨F, hF, hadj, huniq⟩ := mem_uniqueNeighbors_iff.1 hv
    have hFJ₀ : F ∉ C.support s A := fun hF₀ => hvA (boundary_support_subset
      (mem_uniqueNeighbors_of_subset hsub hF₀ hadj huniq))
    obtain ⟨b, hbF, hbg⟩ := hresp F v hadj
    exact IsStandard.of_restrictOn
      (fun _ hf => restrictOn_mem_ideal hcomp hbg (fun u hu => if huF : u = F then
        .inr (huF ▸ hbF) else .inl ⟨mem_erase.2 ⟨huF, hu⟩, fun h => huF (huniq u hu h)⟩) hf)
      (disjoint_vars_of_touched_subset htouch (mem_neighbors.2 ⟨F, mem_univ F, hadj⟩) fun h =>
        (mem_union.1 h).elim hvA fun hN =>
          let ⟨w, hw, hadjw⟩ := mem_neighbors.1 hN
          hFJ₀ (huniq w (hsub hw) hadjw ▸ hw))
      (ih #(U.erase F) (hn ▸ card_erase_lt_of_mem hF)
        (subset_erase.2 ⟨hsub, hFJ₀⟩) (le_trans (by exact_mod_cast card_erase_le) hU) rfl)

/-! ### The operator on monomials -/

variable (C o) in
theorem reduction_monomial (s : ℝ) (S : Finset V) :
    C.reduction o s (monomial 𝕜 S) =
      normalForm o (C.ideal (C.support s (C.touched S))) (monomial 𝕜 S) := by
  simpa only [reduction, monomialBasis_apply] using (monomialBasis 𝕜 V).constr_basis 𝕜
    (fun S => normalForm o (C.ideal (C.support s (C.touched S))) (monomial 𝕜 S)) S

omit [Fintype V] [DecidableEq V] in
private theorem eq_on_lowDegree {D : ℕ} {f g : ((V → Bool) → 𝕜) →ₗ[𝕜] ((V → Bool) → 𝕜)}
    (h : ∀ S : Finset V, #S ≤ D → f (monomial 𝕜 S) = g (monomial 𝕜 S))
    {p : (V → Bool) → 𝕜} (hp : p ∈ lowDegree 𝕜 V D) : f p = g p :=
  sub_eq_zero.1 <| (Submodule.span_le.2 fun _ ⟨S, hS, hq⟩ => by
    simp [← hq, h S hS] : lowDegree 𝕜 V D ≤ LinearMap.ker (f - g)) hp

/-- The operator does not increase degree. -/
private theorem reduction_mem_lowDegree {D : ℕ} {g : (V → Bool) → 𝕜} (hg : g ∈ lowDegree 𝕜 V D) :
    C.reduction o s g ∈ lowDegree 𝕜 V D :=
  (Submodule.span_le.2 fun _ ⟨S, hS, hq⟩ =>
    hq ▸ show C.reduction o s (monomial 𝕜 S) ∈ _ from
      reduction_monomial C o s S ▸ normalForm_mem_lowDegree (monomial_mem_lowDegree hS) :
    lowDegree 𝕜 V D ≤ (lowDegree 𝕜 V D).comap (C.reduction o s)) hg

omit [DecidableEq V] [DecidableEq L] in
private theorem touched_subset_of_repr_monomial {S T : Finset V}
    (h : (monomialBasis 𝕜 V).repr (monomial 𝕜 S) T ≠ 0) : C.touched T ⊆ C.touched S := by
  classical
  rw [← monomialBasis_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
  exact Finset.subset_of_eq (congrArg C.touched (by_contra fun hTS => h (ite_eq_right hTS)))

omit [Field 𝕜] [Fintype V] [DecidableEq V] [DecidableEq L] in
/-- Monomials of degree at most `K + 1` touch at most `c s / 2 - ξ` clusters, when every variable
lies in at most `ℓ` right clusters and `ℓ (K + 1) + ξ ≤ c s / 2`. -/
private theorem card_touched_le_of_card_le {ℓ : ℕ} (hℓ : ∀ i, #(C.clusters i) ≤ ℓ)
    (hK : (ℓ : ℝ) * (K + 1) + ξ ≤ c * s / 2) {S : Finset V} (hS : #S ≤ K + 1) :
    (#(C.touched S) : ℝ) + ξ ≤ c * s / 2 := by
  cast_linarith [(card_touched_le hℓ S).trans (Nat.mul_le_mul_right ℓ hS)]

/-- **The operator as one normal form**: if the support of the clusters touched by each monomial
of `g` lies in a set `U₀` of at most `s` left vertices, the operator reduces `g` modulo the ideal of
`U₀` (Lemma 3.25). -/
private theorem reduction_eq_normalForm (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    {U₀ : Finset L} (hU₀ : (#U₀ : ℝ) ≤ s) {g : (V → Bool) → 𝕜}
    (hg : ∀ T, (monomialBasis 𝕜 V).repr g T ≠ 0 → C.support s (C.touched T) ⊆ U₀) :
    C.reduction o s g = normalForm o (C.ideal U₀) g := by
  nth_rw 1 2 [eq_sum_repr_smul_monomial g]
  simp only [map_sum, map_smul, reduction_monomial]
  exact sum_congr rfl fun T _ => by_cases
    (fun hT : (monomialBasis 𝕜 V).repr g T = 0 => by simp [hT]) fun hT =>
      congrArg _ (normalForm_ideal_eq (o := o) hcomp hresp (hg T hT) hU₀
        fun _ => touched_subset_of_repr_monomial).symm

/-- Reducing modulo the background first does not change the operator on functions of degree at
most `K + 1`: the monomials of the normal form of a monomial touch only its clusters
(Lemma 3.24), so their supports lie in its support. -/
private theorem reduction_normalForm {ℓ : ℕ} (hℓ : ∀ i, #(C.clusters i) ≤ ℓ)
    (hexp : C.IsSlackExpander s c ξ) (hc : 0 < c) (hξ : 0 ≤ ξ)
    (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (ℓ : ℝ) * (K + 1) + ξ ≤ c * s / 2)
    {g : (V → Bool) → 𝕜} (hg : g ∈ lowDegree 𝕜 V (K + 1)) :
    C.reduction o s (normalForm o (Ideal.span C.background) g) = C.reduction o s g :=
  eq_on_lowDegree (f := C.reduction o s ∘ₗ normalForm o (Ideal.span C.background))
    (g := C.reduction o s) (fun S hS => by
      simpa only [LinearMap.comp_apply, normalForm_normalForm_of_le (span_background_le _),
        ← reduction_monomial] using
        reduction_eq_normalForm (o := o) hcomp hresp
          (support_spec hexp hc hξ (card_touched_le_of_card_le (C := C) hℓ hK hS)).1
          fun _ hT => support_mono (touched_subset_of_repr_normalForm_background (o := o)
            hcomp hresp (fun _ => touched_subset_of_repr_monomial) hT)) hg

/-- **The operator vanishes on the axioms**: if the normal form `r` of an axiom of `F_u` modulo the
background has degree at most `K`, then `R(r) = 0`. The leading monomial of `r` touches every
neighbour of `u` (restricting a neighbour with a respectful assignment would otherwise keep it as
the leading monomial of a function in the background ideal that vanishes), so `u` has at most
`ℓ K` neighbours, and `r` lies in the ideal of `u` together with the support of its neighbours, a
set of at most `s` left vertices. -/
private theorem reduction_axiom {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ∀ i, #(C.clusters i) ≤ ℓ)
    (hexp : C.IsSlackExpander s c ξ) (hs : 1 ≤ s)
    (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (ℓ : ℝ) * (K + 1) + ξ ≤ c * s / 2)
    {u : L} {f : (V → Bool) → 𝕜} (hf : f ∈ C.axioms u)
    (hdeg : normalForm o (Ideal.span C.background) f ∈ lowDegree 𝕜 V K) :
    C.reduction o s (normalForm o (Ideal.span C.background) f) = 0 := by
  have hξ := hexp.nonneg (zero_le_one.trans hs)
  have hc := pos_of_card_le hℓ1 hs hξ hK
  by_cases hr0 : normalForm o (Ideal.span C.background) f = 0
  · rw [hr0, map_zero]
  obtain ⟨S, hS⟩ := exists_isLeading (o := o) hr0
  have hnbrs : C.nbrs u ⊆ S.biUnion C.clusters := fun v hv => by_contra fun hvS => by
    obtain ⟨b, hbf, hbg⟩ := hresp u v hv
    exact (hS.restrictOn (disjoint_left.2 fun i hi hiv =>
      hvS (mem_biUnion.2 ⟨i, hi, mem_vars.1 hiv⟩)) b).1 <| by
        simp [(normalForm_eq_self (restrictOn_mem_standardSpan (normalForm_mem_standardSpan f)
          _ b)).symm.trans <| normalForm_eq_zero_of_mem <| neg_mem_iff.1 <| by
            simpa [hbf f hf, ideal_empty] using restrictOn_mem_ideal hcomp hbg (J := ∅) (J' := ∅)
              (f := f - normalForm o (Ideal.span C.background) f) (by simp)
              (ideal_empty (C := C).symm ▸
                sub_normalForm_mem (o := o) (I := Ideal.span C.background) f)]
  have hU : (#(insert u (C.support s (C.nbrs u))) : ℝ) ≤ s := by
    have hJ₀ := (card_support_le_slack hexp hc hξ (by
      cast_linarith [((card_le_card hnbrs).trans
        (card_biUnion_le_card_mul _ _ _ fun i _ => hℓ i)).trans
          (Nat.mul_le_mul_right ℓ (mem_lowDegree_iff_repr.1 hdeg S hS.1)),
        Nat.zero_le ℓ] : (#(C.nbrs u) : ℝ) + ξ ≤ c * s / 2)).2
    rcases Nat.eq_zero_or_pos #(C.support s (C.nbrs u)) with h₀ | h₀ <;>
      cast_linarith [card_insert_le u (C.support s (C.nbrs u))]
  exact (reduction_eq_normalForm hcomp hresp hU fun _ hT =>
    (support_mono (touched_subset_of_repr_normalForm_background hcomp hresp (fun _ hT' _ hv =>
      let ⟨i, hi, hiv⟩ := mem_biUnion.1 (mem_inter.1 hv).1
      (mem_filter.1 (subset_of_repr_ne_zero (T := univ.filter (C.clusters · ⊆ C.nbrs u))
        (fun x y hxy => hcomp u f hf x y fun j hj => hxy j (mem_filter.2 ⟨mem_univ j, hj⟩))
        hT' hi)).2 hiv) hT)).trans (subset_insert _ _)).trans <|
    normalForm_eq_zero_of_mem <| sub_sub_cancel f (normalForm o (Ideal.span C.background) f) ▸
      sub_mem (axiom_mem_ideal (mem_insert_self _ _) hf)
        (span_background_le _ (sub_normalForm_mem (o := o) f))

/-- **With no variable in any cluster, the reduction is a normal form**: every monomial touches no
cluster, so the reduction is the normal form modulo the ideal of `Sup_s(∅)`. -/
private theorem reduction_eq_normalForm_of_clusters_empty (hempty : ∀ i, C.clusters i = ∅) :
    C.reduction o s = normalForm o (C.ideal (C.support s ∅)) :=
  (monomialBasis 𝕜 V).ext fun S => by
    have ht : C.touched S = ∅ := subset_empty.1 <| inter_subset_left.trans fun v hv => by
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hv
      simp [hempty] at hi
    rw [monomialBasis_apply, reduction_monomial, ht]

/-- **Multiplication by a variable** (Lemma 3.27 of [MiksaNordstrom2024]): on an
`(s, c, ξ)`-boundary expander with `ℓ (K + 1) + ξ ≤ c s / 2`, for a compatible and respectful
representation in which every variable lies in at most `ℓ` clusters, and a monomial `t` of degree
at most `K`, `R(x R(t)) = R(x t)`. The monomials of `R(t)` touch only clusters of `t` and
neighbours of its support, so the supports of the monomials of `x R(t)` lie in that of `x t`. For
`0 ≤ s` and `c ≤ 0` the hypothesis on `K` forces `ℓ = 0`, so no variable lies in a cluster. -/
theorem reduction_mul_reduction_monomial_slack {ℓ : ℕ} (hℓ : ∀ i, #(C.clusters i) ≤ ℓ)
    (hexp : C.IsSlackExpander s c ξ)
    (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (ℓ : ℝ) * (K + 1) + ξ ≤ c * s / 2) (i : V)
    {T : Finset V} (hT : #T ≤ K) :
    C.reduction o s (monomial 𝕜 {i} * C.reduction o s (monomial 𝕜 T)) =
      C.reduction o s (monomial 𝕜 {i} * monomial 𝕜 T) := by
  rcases lt_or_ge s 0 with hs | hs
  · have hR : C.reduction o s = normalForm o (C.ideal ∅) :=
      (monomialBasis 𝕜 V).ext fun S => by
        rw [monomialBasis_apply, reduction_monomial, support_eq_empty_of_neg hs]
    rw [hR]
    exact normalForm_mul_normalForm le_rfl _ _
  have hξ := hexp.nonneg hs
  rcases le_or_gt c 0 with hc | hc
  · have hcs : c * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hs
    have hℓ0 : (ℓ : ℝ) ≤ 0 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) (Nat.cast_nonneg (α := ℝ) K)]
    rw [reduction_eq_normalForm_of_clusters_empty fun i =>
      card_eq_zero.1 (Nat.le_zero.1 ((hℓ i).trans (by exact_mod_cast hℓ0)))]
    exact normalForm_mul_normalForm le_rfl _ _
  have hA' := card_touched_le_of_card_le (C := C) hℓ hK (show #({i} ∪ T) ≤ K + 1 from
    singleton_union i T ▸ (card_insert_le i T).trans (Nat.add_le_add_right hT 1))
  have hJJ' : C.support s (C.touched T) ⊆ C.support s (C.touched ({i} ∪ T)) :=
    support_mono (touched_mono subset_union_right)
  rw [reduction_monomial, reduction_eq_normalForm hcomp hresp (support_spec hexp hc hξ hA').1
      (fun U hU => by
        obtain ⟨U', hU', rfl⟩ := exists_of_repr_monomial_mul_ne_zero hU
        refine support_subset_support_slack hexp
          (card_touched_le_of_card_le (C := C) hℓ hK (singleton_union i U' ▸
            (card_insert_le i U').trans (Nat.add_le_add_right
              ((o.card_le_of_key_le (repr_normalForm_monomial hU').2).trans hT) 1)))
          hA' <| touched_union (C := C) {i} U' ▸
            union_subset ((touched_mono subset_union_left).trans subset_union_left)
              ((touched_subset_of_repr_normalForm o hcomp hresp
                (fun _ => touched_subset_of_repr_monomial) hU').trans
                (union_subset_union (touched_mono subset_union_right) (neighbors_mono hJJ')))),
    normalForm_mul_normalForm (ideal_mono hJJ'), monomial_mul, reduction_monomial]

/-- **Multiplication by a variable** (Lemma 3.27 of [MiksaNordstrom2024]) on an `(s, c)`-boundary
expander: the case `ξ = 0` of `reduction_mul_reduction_monomial_slack`. -/
theorem reduction_mul_reduction_monomial {ℓ : ℕ} (hℓ : ∀ i, #(C.clusters i) ≤ ℓ)
    (hexp : C.IsBoundaryExpander s c)
    (hcomp : C.IsCompatible) (hresp : C.IsRespectful) (hK : (ℓ : ℝ) * (K + 1) ≤ c * s / 2) (i : V)
    {T : Finset V} (hT : #T ≤ K) :
    C.reduction o s (monomial 𝕜 {i} * C.reduction o s (monomial 𝕜 T)) =
      C.reduction o s (monomial 𝕜 {i} * monomial 𝕜 T) :=
  reduction_mul_reduction_monomial_slack hℓ hexp.isSlackExpander hcomp hresp
    (by simpa using hK) i hT

/-! ### Lemma 5.3 -/

theorem expansionOperator_apply (K : ℕ) (p : lowDegree 𝕜 V K) :
    C.expansionOperator o s K p =
      C.reduction o s (normalForm o (Ideal.span C.background) (p : (V → Bool) → 𝕜)) := by rfl

/-- **With no variable in any cluster, the operator is a normal form**: every monomial touches no
cluster, so the operator reduces modulo the ideal of `Sup_s(∅)`. -/
private theorem expansionOperator_eq_normalForm_of_clusters_empty
    (hempty : ∀ i, C.clusters i = ∅) (p : lowDegree 𝕜 V K) :
    C.expansionOperator o s K p =
      normalForm o (C.ideal (C.support s ∅)) (p : (V → Bool) → 𝕜) := by
  rw [expansionOperator_apply, reduction_eq_normalForm_of_clusters_empty hempty,
    normalForm_normalForm_of_le (span_background_le _)]

/-- **With no variable in any cluster, every axiom lies in the ideal of `Sup_s(∅)`**: an axiom of
`F_u` with a neighbour `v` is set to zero by a respectful assignment to the empty cluster `V_v`, so
it is `0`; one without neighbours has empty boundary, so `u` lies in `Sup_s(∅)`. -/
private theorem axiom_mem_ideal_support_empty (hempty : ∀ i, C.clusters i = ∅) (hs : 1 ≤ s)
    (hresp : C.IsRespectful) {u : L} {f : (V → Bool) → 𝕜} (hf : f ∈ C.axioms u) :
    f ∈ C.ideal (C.support s ∅) := by
  by_cases hn : C.nbrs u = ∅
  · refine axiom_mem_ideal (subset_support (J := {u}) (by simpa using hs) ?_
      (mem_singleton_self u)) hf
    intro v hv
    have hv' : v ∈ uniqueNeighbors C.Adj {u} := hv
    obtain ⟨w, hw, hadj⟩ := mem_neighbors.1 (uniqueNeighbors_subset_neighbors _ hv')
    obtain rfl := mem_singleton.1 hw
    simp [hn] at hadj
  · obtain ⟨v, hv⟩ := ne_empty_iff_nonempty.1 hn
    obtain ⟨b, hbf, -⟩ := hresp u v hv
    have hvars : C.vars v = ∅ := eq_empty_of_forall_notMem fun i hi => by
      simp [mem_vars, hempty] at hi
    have hf0 := hbf f hf
    rw [hvars] at hf0
    have : f = 0 := funext fun x => by simpa [restrictOn_apply] using congr_fun hf0 x
    exact this ▸ zero_mem _

/-- **Lemma 5.3 when no variable lies in a cluster** (`ℓ = 0`): the operator is a normal form
modulo the ideal of `Sup_s(∅)`, which contains every axiom, so it is a pseudo-reduction operator
with no hypothesis on `c`. -/
private theorem isPseudoReduction_expansionOperator_of_clusters_empty
    (hempty : ∀ i, C.clusters i = ∅) (hs : 1 ≤ s) (hresp : C.IsRespectful) :
    IsPseudoReduction (Ideal.span C.background) (C.background ∪ ⋃ u, C.axioms u)
      (C.expansionOperator o s K) := by
  have hker : ∀ q : lowDegree 𝕜 V K, (q : (V → Bool) → 𝕜) ∈ C.ideal (C.support s ∅) →
      C.expansionOperator o s K q = 0 := fun q hq => by
    rw [expansionOperator_eq_normalForm_of_clusters_empty hempty]
    exact normalForm_eq_zero_of_mem hq
  constructor
  · intro f hf q hq
    refine hker q ?_
    have hf' : f ∈ C.ideal (C.support s ∅) := by
      rcases hf with rfl | hf | hf
      · exact zero_mem _
      · exact span_background_le _ (Ideal.subset_span hf)
      · obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hf
        exact axiom_mem_ideal_support_empty hempty hs hresp hu
    simpa using add_mem (span_background_le _ hq) hf'
  · intro p q i hq hp
    refine hker q ?_
    rw [expansionOperator_eq_normalForm_of_clusters_empty hempty] at hp
    have hp' : (p : (V → Bool) → 𝕜) ∈ C.ideal (C.support s ∅) := by
      simpa [hp] using sub_normalForm_mem (o := o) (I := C.ideal (C.support s ∅))
        (p : (V → Bool) → 𝕜)
    simpa using
      add_mem (span_background_le _ hq) (Ideal.mul_mem_left _ (fun x => bitVal 𝕜 (x i)) hp')

/-- **Lemma 5.3 with slack** [Alekseev et al.][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
after [Mikša, Nordström, Theorem 3.8 and Definition 4.8][MiksaNordstrom2024]: on an
`(s, c, ξ)`-boundary expander with `s ≥ 1` (so `ξ ≥ 0`, `IsSlackExpander.nonneg`) and
`ℓ (K + 1) + ξ ≤ c s / 2`, for a compatible and respectful representation in which every variable
lies in at most `ℓ` right clusters, the expansion operator is a degree-`K` pseudo-reduction
operator for all the axioms, background and clusters, modulo the background. For `ℓ = 0`, no
variable lies in a cluster, and `c` need not be positive. -/
theorem isPseudoReduction_expansionOperator_slack {ℓ : ℕ}
    (hℓ : ∀ i, #(C.clusters i) ≤ ℓ) (hexp : C.IsSlackExpander s c ξ)
    (hs : 1 ≤ s) (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (ℓ : ℝ) * (K + 1) + ξ ≤ c * s / 2) :
    IsPseudoReduction (Ideal.span C.background) (C.background ∪ ⋃ u, C.axioms u)
      (C.expansionOperator o s K) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
  · exact isPseudoReduction_expansionOperator_of_clusters_empty
      (fun i => card_eq_zero.1 (Nat.le_zero.1 (hℓ i))) hs hresp
  have hξ := hexp.nonneg (zero_le_one.trans hs)
  constructor
  · intro f hf q hq
    rw [expansionOperator_apply, normalForm_congr hq]
    rcases hf with rfl | hf | hf
    · simp
    · simp [normalForm_eq_zero_of_mem (Ideal.subset_span hf)]
    · exact reduction_axiom hℓ1 hℓ hexp hs hcomp hresp hK (Set.mem_iUnion.1 hf).choose_spec
        (normalForm_congr hq ▸ normalForm_mem_lowDegree q.property)
  · intro p q i hq hp
    have hc := pos_of_card_le hℓ1 hs hξ hK
    rw [expansionOperator_apply] at hp ⊢
    rw [normalForm_congr (monomial_singleton (R := 𝕜) i ▸ hq), ← normalForm_mul_normalForm le_rfl,
      reduction_normalForm hℓ hexp hc hξ hcomp hresp hK
        (add_comm K 1 ▸ mul_mem_lowDegree (monomial_mem_lowDegree (D := 1) (by simp))
          (normalForm_mem_lowDegree p.property))]
    simpa [hp] using (eq_on_lowDegree
      (f := C.reduction o s ∘ₗ LinearMap.mulLeft 𝕜 (monomial 𝕜 {i}) ∘ₗ C.reduction o s)
      (g := C.reduction o s ∘ₗ LinearMap.mulLeft 𝕜 (monomial 𝕜 {i}))
      (fun _ => reduction_mul_reduction_monomial_slack hℓ hexp hcomp hresp hK i)
      (normalForm_mem_lowDegree (o := o) (I := Ideal.span C.background) p.property)).symm

/-- **Lemma 5.3** [Alekseev et al.][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], after
[Mikša, Nordström, Theorem 3.8][MiksaNordstrom2024]: on an `(s, c)`-boundary expander with
`s ≥ 1` and `ℓ (K + 1) ≤ c s / 2`, for a compatible and respectful representation in which every
variable lies in at most `ℓ` right clusters, the expansion operator is a degree-`K`
pseudo-reduction operator for all the axioms, background and clusters, modulo the background. The
report has `ℓ = 1`, one cluster for each variable; larger `ℓ` is the overlap of
[Mikša and Nordström, Definition 4.9][MiksaNordstrom2024]. For `ℓ = 0`, no variable lies in a
cluster, and `c` need not be positive. -/
theorem isPseudoReduction_expansionOperator {ℓ : ℕ}
    (hℓ : ∀ i, #(C.clusters i) ≤ ℓ) (hexp : C.IsBoundaryExpander s c)
    (hs : 1 ≤ s) (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (ℓ : ℝ) * (K + 1) ≤ c * s / 2) :
    IsPseudoReduction (Ideal.span C.background) (C.background ∪ ⋃ u, C.axioms u)
      (C.expansionOperator o s K) :=
  isPseudoReduction_expansionOperator_slack hℓ hexp.isSlackExpander hs hcomp hresp
    (by simpa using hK)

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
      normalForm o (C.ideal (C.support s (C.touched S))) (monomial 𝕜 S) := by
  rw [expansionOperator_apply, normalForm_eq_self (monomial_mem_standardSpan hstd),
    reduction_monomial]

/-- **Equation (13)**: a standard monomial modulo the background whose support is empty is fixed
by the operator. -/
theorem expansionOperator_monomial_eq_self {K : ℕ} {S : Finset V} (hS : #S ≤ K)
    (hstd : IsStandard o (Ideal.span C.background) S)
    (hsupp : C.support s (C.touched S) = ∅) :
    C.expansionOperator o s K ⟨monomial 𝕜 S, monomial_mem_lowDegree hS⟩ = monomial 𝕜 S := by
  rw [expansionOperator_monomial hS hstd, hsupp, ideal_empty,
    normalForm_eq_self (monomial_mem_standardSpan hstd)]

/-- The operator fixes the constant `1` when `1` is not in the ideal of the support of the empty set
(with slack, that support need not be empty). -/
theorem expansionOperator_one_slack (K : ℕ)
    (h1 : (1 : (V → Bool) → 𝕜) ∉ C.ideal (C.support s ∅)) :
    C.expansionOperator o s K ⟨1, one_mem_lowDegree K⟩ = 1 := by
  have hbg : (1 : (V → Bool) → 𝕜) ∉ Ideal.span C.background := fun h =>
    h1 (span_background_le _ h)
  have h := expansionOperator_monomial (C := C) (o := o) (s := s) (K := K) (S := ∅) (by simp)
    (isStandard_empty hbg)
  rw [show C.touched ∅ = ∅ by simp [touched],
    normalForm_eq_self (monomial_mem_standardSpan (isStandard_empty h1))] at h
  simpa [monomial_empty] using h

/-- The operator fixes the constant `1` when the background does not refute itself: the empty
monomial is standard and has empty support. -/
theorem expansionOperator_one (hexp : C.IsBoundaryExpander s c) (hc : 0 < c) (K : ℕ)
    (h1 : (1 : (V → Bool) → 𝕜) ∉ Ideal.span C.background) :
    C.expansionOperator o s K ⟨1, one_mem_lowDegree K⟩ = 1 :=
  expansionOperator_one_slack K (by rw [support_empty hexp hc, ideal_empty]; exact h1)

/-- **The degree bound from the support ideal**: if `1` lies outside the ideal of the support of
the empty set, the operator fixes `1` and so `1` is not derivable on the cube in degree `K`. The
two degree bounds below differ in how they obtain that premise. -/
private theorem one_notMem_cubeDerivableModulo_of_support {ℓ : ℕ}
    (hℓ : ∀ i, #(C.clusters i) ≤ ℓ) (hexp : C.IsSlackExpander s c ξ)
    (hs : 1 ≤ s) (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (ℓ : ℝ) * (K + 1) + ξ ≤ c * s / 2)
    (h1 : (1 : (V → Bool) → 𝕜) ∉ C.ideal (C.support s ∅)) :
    (1 : (V → Bool) → 𝕜) ∉
      cubeDerivableModulo (Ideal.span C.background) (C.background ∪ ⋃ u, C.axioms u) K :=
  (isPseudoReduction_expansionOperator_slack (o := AdmissibleOrder.graded V) hℓ hexp hs hcomp
    hresp hK).one_notMem_cubeDerivableModulo fun h => one_ne_zero <|
      (expansionOperator_one_slack K h1).symm.trans
        (LinearMap.congr_fun h ⟨1, one_mem_lowDegree K⟩)

omit [Fintype L] [DecidableEq L] in
/-- **The degree lower bound**: on an `(s, c)`-boundary expander with `s ≥ 1` and
`ℓ (K + 1) ≤ c s / 2`, a compatible and respectful representation in which every variable lies in
at most `ℓ ≥ 1` right clusters, and whose background does not refute itself, has no polynomial
calculus refutation of degree at most `K` modulo the background. This is one degree weaker than
[MiksaNordstrom2024, Corollary 4.14] (degree `> c s / (2 ℓ)`); see the implementation notes. -/
theorem one_notMem_cubeDerivableModulo [Finite L] {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : ∀ i, #(C.clusters i) ≤ ℓ) (hexp : C.IsBoundaryExpander s c)
    (hs : 1 ≤ s) (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (ℓ : ℝ) * (K + 1) ≤ c * s / 2)
    (h1 : (1 : (V → Bool) → 𝕜) ∉ Ideal.span C.background) :
    (1 : (V → Bool) → 𝕜) ∉
      cubeDerivableModulo (Ideal.span C.background) (C.background ∪ ⋃ u, C.axioms u) K :=
  letI := Fintype.ofFinite L
  letI := Classical.decEq L
  one_notMem_cubeDerivableModulo_of_support hℓ hexp.isSlackExpander hs hcomp hresp
    (by simpa using hK) (by
      rw [support_empty hexp (pos_of_card_le hℓ1 hs le_rfl (by simpa using hK)), ideal_empty]
      exact h1)

omit [Fintype L] [DecidableEq L] in
/-- **A degree lower bound with slack**, after [Mikša and Nordström, Theorem
4.11][MiksaNordstrom2024]: on an `(s, c, ξ)`-boundary expander with `s ≥ 1` (so `ξ ≥ 0`) and
`ℓ (K + 1) + ξ ≤ c s / 2`, a compatible and respectful representation in which every variable lies
in at most `ℓ ≥ 1` right clusters, and in which no set of at most `s` left clusters refutes itself
together with the background (`1` is outside the ideal of every such set), has no polynomial
calculus refutation of degree at most `K` modulo the background.

This is an independent weaker step, with the source as background; it does not cover Theorem 4.11.
The bound excludes degree at most `K`, one degree weaker than the source's `>`
`(c s - 2 ξ) / (2 ℓ)` (see the implementation notes), and its exact endpoint stays open. The
expansion hypothesis counts the ordinary boundary, with respectfulness of every edge as a separate
hypothesis, where Definition 4.8 counts the respectful boundary; the premise on the sets of at most
`s` left clusters is the source's common-zero premise in the form `1 ∉ ideal`, equivalent to it
over a field on a finite cube. -/
theorem one_notMem_cubeDerivableModulo_slack [Finite L] {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : ∀ i, #(C.clusters i) ≤ ℓ) (hexp : C.IsSlackExpander s c ξ)
    (hs : 1 ≤ s) (hcomp : C.IsCompatible) (hresp : C.IsRespectful)
    (hK : (ℓ : ℝ) * (K + 1) + ξ ≤ c * s / 2)
    (h1 : ∀ J : Finset L, (#J : ℝ) ≤ s → (1 : (V → Bool) → 𝕜) ∉ C.ideal J) :
    (1 : (V → Bool) → 𝕜) ∉
      cubeDerivableModulo (Ideal.span C.background) (C.background ∪ ⋃ u, C.axioms u) K :=
  letI := Fintype.ofFinite L
  letI := Classical.decEq L
  have hξ := hexp.nonneg (zero_le_one.trans hs)
  one_notMem_cubeDerivableModulo_of_support hℓ hexp hs hcomp hresp hK
    (h1 _ (support_spec hexp (pos_of_card_le hℓ1 hs hξ hK) hξ (A := ∅) (by
      have : (0 : ℝ) ≤ ℓ * (K + 1) := by positivity
      simpa using (by linarith : ξ ≤ c * s / 2))).1)

/-! ### Non-vacuity witness: a single clause -/

section ClauseWitness

private def clause : ClusteredAxioms ℚ (Fin 2) (Fin 1) (Fin 2) where
  axioms _ := {monomial ℚ univ}
  background := ∅
  clusters i := {i}
  nbrs _ := univ

private theorem clause_boundary_zero : clause.boundary {0} = univ :=
  Finset.ext fun _ => by
    simp only [mem_univ, iff_true, boundary, mem_uniqueNeighbors_iff]
    simp [clause]

private theorem clause_subsets_fin_one (J : Finset (Fin 1)) : J = ∅ ∨ J = {0} := by
  fin_cases J <;> decide

private theorem clause_expander : clause.IsBoundaryExpander 3 2 := fun J _ =>
  (clause_subsets_fin_one J).elim (fun h => by simp [h, boundary]) fun h => by
    norm_num [h, clause_boundary_zero]

private theorem clause_clusters_card (i : Fin 2) : #(clause.clusters i) ≤ 1 := by
  simp [clause]

private theorem clause_isCompatible : clause.IsCompatible := fun _ _ _ _ _ hxy =>
  congrArg _ (funext fun i => hxy i (subset_univ _))

private theorem clause_isRespectful : clause.IsRespectful := fun _ v _ =>
  ⟨fun _ => false, fun _ hf => by
    rw [Set.mem_singleton_iff.1 hf, restrictOn_monomial, ite_eq_right]
    exact fun h => Bool.false_ne_true
      (h v (mem_inter.2 ⟨mem_univ _, mem_vars.2 (by simp [clause])⟩)),
    fun g hg => absurd hg (Set.notMem_empty g)⟩

private theorem clause_one_notMem : (1 : (Fin 2 → Bool) → ℚ) ∉ Ideal.span clause.background :=
  clause.one_notMem_span_background (x := fun _ => true) fun g hg => absurd hg (Set.notMem_empty g)

private theorem clause_isStandard_bot (S : Finset (Fin 2)) :
    IsStandard (AdmissibleOrder.graded (Fin 2)) (⊥ : Ideal ((Fin 2 → Bool) → ℚ)) S :=
  fun _ hg hlead => hlead.1 (by simp [Ideal.mem_bot.1 hg])

example : ∀ g : (Fin 2 → Bool) → ℚ, normalForm (AdmissibleOrder.graded (Fin 2)) ⊥ g = g :=
  fun _ => normalForm_eq_self (mem_standardSpan_iff.2 fun S _ => clause_isStandard_bot S)

example : IsPseudoReduction (Ideal.span clause.background)
    (clause.background ∪ ⋃ u, clause.axioms u)
    (clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2) :=
  clause.isPseudoReduction_expansionOperator clause_clusters_card clause_expander
    (by norm_num) clause_isCompatible clause_isRespectful (by norm_num)

example : (1 : (Fin 2 → Bool) → ℚ) ∉
    cubeDerivableModulo (Ideal.span clause.background)
      (clause.background ∪ ⋃ u, clause.axioms u) 2 :=
  clause.one_notMem_cubeDerivableModulo le_rfl clause_clusters_card clause_expander (by norm_num)
    clause_isCompatible clause_isRespectful (by norm_num) clause_one_notMem

example : clause.support 3 univ = {0} :=
  subset_antisymm (fun w _ => mem_singleton.2 (Subsingleton.elim w 0))
    (subset_support (by norm_num) (subset_univ _))

private theorem clause_touched_zero : clause.touched {0} = {0} :=
  Finset.ext fun v => by simp [mem_touched, clause]

example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨1, one_mem_lowDegree 2⟩ = 1 :=
  clause.expansionOperator_one clause_expander (by norm_num) 2 clause_one_notMem

example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨monomial ℚ {0}, monomial_mem_lowDegree (by simp)⟩ = monomial ℚ {0} :=
  expansionOperator_monomial_eq_self (by simp)
    (by simpa [clause, Ideal.span_empty] using clause_isStandard_bot {0})
    (clause_touched_zero ▸ (clause_subsets_fin_one _).resolve_right
      fun h' => absurd ((h' ▸ boundary_support_subset (C := clause) (s := 3) (A := {0}) :
        clause.boundary {0} ⊆ {0}) (clause_boundary_zero ▸ mem_univ 1)) (by decide))

example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨monomial ℚ univ, monomial_mem_lowDegree (by simp)⟩ = 0 :=
  (clause.isPseudoReduction_expansionOperator clause_clusters_card clause_expander
    (by norm_num) clause_isCompatible clause_isRespectful (by norm_num)).map_axiom _
    (Set.mem_insert_of_mem _ (Or.inr (Set.mem_iUnion.2 ⟨0, Set.mem_singleton _⟩))) _ (by simp)

/-! ### Non-vacuity witness with positive slack: two twin clauses

Two left vertices with the same two right neighbours have an empty boundary together, so the
expansion holds only with slack `ξ = 2` and fails with slack `0`, and the support of the empty set
is all of `L`. -/

private def twin : ClusteredAxioms ℚ (Fin 2) (Fin 2) (Fin 2) where
  axioms _ := {monomial ℚ univ}
  background := ∅
  clusters i := {i}
  nbrs _ := univ

private theorem twin_boundary_univ : twin.boundary univ = ∅ :=
  eq_empty_of_forall_notMem fun v hv => by
    obtain ⟨w, -, -, hw⟩ := mem_uniqueNeighbors_iff.1 hv
    exact absurd ((hw 0 (mem_univ _) (by simp [twin])).trans
      (hw 1 (mem_univ _) (by simp [twin])).symm) (by decide)

private theorem twin_expander : twin.IsSlackExpander 10 1 2 := fun J _ => by
  have h : #J ≤ 2 := (card_le_univ J).trans (by simp)
  cast_linarith [Nat.zero_le #(twin.boundary J)]

example : ¬ twin.IsBoundaryExpander 10 1 := fun h => by
  have := h univ (by norm_num)
  norm_num [twin_boundary_univ] at this

example : twin.support 10 ∅ = univ :=
  subset_antisymm (subset_univ _)
    (subset_support (by norm_num) (twin_boundary_univ ▸ subset_rfl))

private theorem twin_clusters_card (i : Fin 2) : #(twin.clusters i) ≤ 1 := by
  simp [twin]

private theorem twin_isCompatible : twin.IsCompatible := fun _ _ _ _ _ hxy =>
  congrArg _ (funext fun i => hxy i (subset_univ _))

private theorem twin_isRespectful : twin.IsRespectful := fun _ v _ =>
  ⟨fun _ => false, fun _ hf => by
    rw [Set.mem_singleton_iff.1 hf, restrictOn_monomial, ite_eq_right]
    exact fun h => Bool.false_ne_true
      (h v (mem_inter.2 ⟨mem_univ _, mem_vars.2 (by simp [twin])⟩)),
    fun g hg => absurd hg (Set.notMem_empty g)⟩

private theorem twin_one_notMem_ideal (J : Finset (Fin 2)) :
    (1 : (Fin 2 → Bool) → ℚ) ∉ twin.ideal J :=
  twin.one_notMem_ideal (x := fun _ => false) (fun g hg => absurd hg (Set.notMem_empty g))
    fun u _ f hf => by
      rw [show f = monomial ℚ univ from hf, monomial_apply]
      simp

example : (1 : (Fin 2 → Bool) → ℚ) ∉
    cubeDerivableModulo (Ideal.span twin.background)
      (twin.background ∪ ⋃ u, twin.axioms u) 2 :=
  twin.one_notMem_cubeDerivableModulo_slack le_rfl twin_clusters_card twin_expander
    (by norm_num) twin_isCompatible twin_isRespectful (by norm_num)
    fun J _ => twin_one_notMem_ideal J

example : twin.expansionOperator (AdmissibleOrder.graded (Fin 2)) 10 2
    ⟨1, one_mem_lowDegree 2⟩ = 1 :=
  twin.expansionOperator_one_slack 2 (twin_one_notMem_ideal _)

end ClauseWitness

end NormalForms

end ClusteredAxioms

end Cslib.Logic.PL.PC
