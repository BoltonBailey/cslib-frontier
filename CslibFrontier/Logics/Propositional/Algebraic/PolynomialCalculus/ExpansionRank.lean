/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.ConnectedSetCount
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The rank of the expansion pseudo-reduction operator

Theorem 5.4 of the ECCC preprint TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
bounds the rank of the expansion operator of Definition 5.2
(`Cslib.Logic.PL.PC.ClusteredAxioms.expansionOperator`) from below. Let the graph of a clustered
representation be an `(s, c)`-boundary expander with `m` left and `n` right vertices. Suppose that
every right cluster has at least `D` variables and that every monomial with at most one variable
from each cluster is standard modulo the background. Let `κ` bound the degree of the graph on the
left vertices that joins two of them when they have a common right neighbour
(`Cslib.Logic.PL.PC.ClusteredAxioms.leftGraph`). For `1 ≤ k ≤ min(K, n)` put `p = k / n`. If
`4 κ p ^ c < 1`, then the operator on the functions of degree at most `k` has rank at least
`(1 - m p ^ c / (1 - 4 κ p ^ c)) C(n, k) D ^ k`.

A set `A` of right vertices is *`s`-boundary-avoiding* if it contains the boundary of no nonempty
set of at most `s` left vertices; equivalently, its `s`-support is empty. A standard monomial whose
clusters lie in a boundary-avoiding set is fixed by the operator (equation (13)), and choosing one
variable in each cluster of a boundary-avoiding `k`-set gives `D ^ k` such monomials. The `k`-sets
that are not boundary-avoiding contain the boundary of a nonempty set `J` of at most `s` left
vertices, and a smallest such `J` is connected in the left graph. There are at most `m (4 κ) ^ (j -
1)` connected sets of `j` left vertices
(`Cslib.ForMathlib.SimpleGraph.card_le_of_forall_connected_induce`), and at
most `C(n, k) p ^ |∂J| ≤ C(n, k) p ^ (c j)` of the `k`-sets contain the boundary of one of them.
Summing the geometric series bounds the number of these `k`-sets by `m p ^ c / (1 - 4 κ p ^ c) C(n,
k)`.

## Main definitions

* `Cslib.Logic.PL.PC.ClusteredAxioms.leftGraph`: the graph on the left vertices.
* `Cslib.Logic.PL.PC.ClusteredAxioms.IsBoundaryAvoiding`: `s`-boundary-avoiding sets.

## Main results

* `Cslib.Logic.PL.PC.ClusteredAxioms.le_finrank_range_expansionOperator`: Theorem 5.4.
* `Cslib.Logic.PL.PC.ClusteredAxioms.degree_leftGraph_le`: if the left and right degrees are at
  most `Δ_L` and `Δ_R`, one may take `κ = Δ_L (Δ_R - 1)`.
* `Cslib.Logic.PL.PC.ClusteredAxioms.support_eq_empty_iff`: a set is boundary-avoiding exactly
  when its support is empty.
* `Cslib.Logic.PL.PC.ClusteredAxioms.card_mul_pow_le_finrank`: boundary-avoiding sets give fixed
  monomials.
* `Cslib.Logic.PL.PC.ClusteredAxioms.card_le_of_forall_not_isBoundaryAvoiding`: the union bound.

## Implementation notes

* The report draws the `k`-set `A` uniformly at random and bounds probabilities; here the same
  bounds are counts of `k`-sets.
* The report asks that every right cluster have the same positive size `D` and that `κ ≥ 1`; here
  every cluster has at least `D` variables, and any `κ` bounding the degrees may be used. The
  report's `κ = max(1, Δ_L (Δ_R - 1))` is at least the `κ = Δ_L (Δ_R - 1)` of
  `degree_leftGraph_le`.
* Only the definition of the operator is used, so the bound holds for every `s`, `K` and admissible
  order, without the hypotheses of Lemma 5.3.
* The rank bounds are for the partition case of `ClusteredAxioms`, in which each variable lies in
  exactly one right cluster, `clusters i = {cl i}` (`hcluster`); they are not claimed for
  overlapping clusters.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 5.2
-/

public section

namespace Cslib.Logic.PL.PC.ClusteredAxioms

open Finset Cslib.BitString Module
open Cslib.ForMathlib.SimpleGraph
  (card_le_of_forall_connected_induce connected_induce_of_forall_exists_adj)

variable {𝕜 V L R : Type*} (C : ClusteredAxioms 𝕜 V L R)

/-! ### The graph on the left vertices -/

/-- The graph on the left vertices in which two vertices are adjacent when they have a common
right neighbour. -/
def leftGraph : SimpleGraph L where
  Adj u u' := u ≠ u' ∧ ∃ v ∈ C.nbrs u, v ∈ C.nbrs u'
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hv => ⟨hv.2, hv.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem leftGraph_adj {u u' : L} :
    C.leftGraph.Adj u u' ↔ u ≠ u' ∧ ∃ v ∈ C.nbrs u, v ∈ C.nbrs u' :=
  Iff.rfl

instance [DecidableEq L] [DecidableEq R] : DecidableRel C.leftGraph.Adj := fun _ _ =>
  decidable_of_iff _ C.leftGraph_adj.symm

/-- **Degrees of the left graph** (Theorem 5.4): if every left vertex has at most `Δ_L` right
neighbours and every right vertex at most `Δ_R` left neighbours, the left graph has maximum degree
at most `Δ_L (Δ_R - 1)`. -/
theorem degree_leftGraph_le [Fintype L] [DecidableEq L] [DecidableEq R] {ΔL ΔR : ℕ}
    (hL : ∀ u, #(C.nbrs u) ≤ ΔL) (hR : ∀ v, #({u | v ∈ C.nbrs u} : Finset L) ≤ ΔR) (u : L) :
    C.leftGraph.degree u ≤ ΔL * (ΔR - 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc #(C.leftGraph.neighborFinset u)
      ≤ #((C.nbrs u).biUnion fun v => ({u' | v ∈ C.nbrs u'} : Finset L).erase u) :=
        card_le_card fun u' hu' => by
          obtain ⟨hne, v, hv, hv'⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hu'
          exact mem_biUnion.2 ⟨v, hv, mem_erase.2 ⟨hne.symm, mem_filter.2 ⟨mem_univ _, hv'⟩⟩⟩
    _ ≤ ∑ v ∈ C.nbrs u, #(({u' | v ∈ C.nbrs u'} : Finset L).erase u) := card_biUnion_le
    _ ≤ ∑ _v ∈ C.nbrs u, (ΔR - 1) := sum_le_sum fun v hv => by
        rw [card_erase_of_mem (s := ({u' | v ∈ C.nbrs u'} : Finset L))
          (mem_filter.2 ⟨mem_univ _, hv⟩)]
        exact Nat.sub_le_sub_right (hR v) 1
    _ ≤ ΔL * (ΔR - 1) := by
        simpa only [sum_const, smul_eq_mul] using Nat.mul_le_mul_right _ (hL u)

/-! ### Boundary-avoiding sets -/

section Avoiding

variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- A set `A` of right vertices is **`s`-boundary-avoiding** if it contains the boundary of no
nonempty set of at most `s` left vertices. -/
@[expose] def IsBoundaryAvoiding (s : ℝ) (A : Finset R) : Prop :=
  ∀ J : Finset L, J.Nonempty → (#J : ℝ) ≤ s → ¬C.boundary J ⊆ A

/-- A set is boundary-avoiding exactly when its support is empty (Section 5.2). -/
theorem support_eq_empty_iff {s : ℝ} {A : Finset R} :
    C.support s A = ∅ ↔ C.IsBoundaryAvoiding s A := by
  rw [← subset_empty, support_subset_iff]
  exact ⟨fun h J hJ hs hA => hJ.ne_empty (subset_empty.1 (h J hs hA)),
    fun h J hs hA => subset_empty.2 (Classical.byContradiction fun hne =>
      h J (ne_empty_iff_nonempty.1 hne) hs hA)⟩

omit [Fintype L] [DecidableEq L] [Fintype R] in
open Classical in
/-- Choosing one variable in each cluster of a set `A` of right vertices, each of at least `D`
variables, gives at least `D ^ |A|` sets of variables with one variable in each cluster of `A`. -/
private theorem pow_le_card_filter_image_eq [Fintype V] {cl : V → R}
    (hcluster : ∀ i, C.clusters i = {cl i}) {D : ℕ} (hD : ∀ v, D ≤ #(C.vars v))
    (A : Finset R) :
    D ^ #A ≤ #({S : Finset V | S.image cl = A ∧ Set.InjOn cl S} :
      Finset (Finset V)) := by
  have hcl {f : (v : R) → v ∈ A → V} (hf : f ∈ A.pi C.vars) (v : R) (hv : v ∈ A) :
      cl (f v hv) = v := by
    have := mem_vars.1 (mem_pi.1 hf v hv)
    rw [hcluster, mem_singleton] at this
    exact this.symm
  have himage {f : (v : R) → v ∈ A → V} (hf : f ∈ A.pi C.vars) :
      (A.attach.image fun v => f v.val v.property).image cl = A := by
    rw [image_image, image_congr fun v _ => hcl hf v.val v.property, attach_image_val]
  calc D ^ #A ≤ ∏ v ∈ A, #(C.vars v) := pow_card_le_prod _ _ _ fun v _ => hD v
    _ = #(A.pi C.vars) := (card_pi _ _).symm
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun f => A.attach.image fun v => f v.val v.property)
        (fun f hf => ?_) fun f hf f' hf' h => ?_
      · have hcard : #(A.attach.image fun v => f v.val v.property) = #A :=
          le_antisymm (card_image_le.trans_eq card_attach) <| by
            simpa only [himage (mem_coe.1 hf)] using
              card_image_le (s := A.attach.image fun v => f v.val v.property) (f := cl)
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, himage (mem_coe.1 hf),
          card_image_iff.1 (by rw [himage (mem_coe.1 hf), hcard])⟩)
      · funext v hv
        have hmem : f v hv ∈ A.attach.image fun v => f' v.val v.property := by
          simpa only [← h] using mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
        obtain ⟨⟨w, hw⟩, -, hw'⟩ := mem_image.1 hmem
        obtain rfl : w = v := by rw [← hcl (mem_coe.1 hf') w hw, hw', hcl (mem_coe.1 hf) v hv]
        exact hw'.symm

variable [Field 𝕜] [Fintype V] [DecidableEq V] (o : AdmissibleOrder V)

/-- **Equation (13) for boundary-avoiding sets**: a standard monomial whose touched clusters
lie in a boundary-avoiding set is fixed by the operator. -/
theorem expansionOperator_monomial_eq_self_of_isBoundaryAvoiding {s : ℝ} {K : ℕ}
    {A : Finset R} (hA : C.IsBoundaryAvoiding s A) {S : Finset V} (hSA : C.touched S ⊆ A)
    (hS : #S ≤ K) (hstd : IsStandard o (Ideal.span C.background) S) :
    C.expansionOperator o s K ⟨monomial 𝕜 S, monomial_mem_lowDegree hS⟩ = monomial 𝕜 S :=
  expansionOperator_monomial_eq_self hS hstd
    (subset_empty.1 ((C.support_eq_empty_iff (s := s)).2 hA ▸ support_mono hSA))

/-- **Fixed monomials** (proof of Theorem 5.4). Suppose each variable lies in exactly one right
cluster, `clusters i = {cl i}`, every right cluster has at least `D` variables and every monomial
with at most one variable in each cluster is standard. Choosing one
variable in each cluster of a boundary-avoiding `k`-set gives `D ^ k` monomials fixed by the
operator, and all of these are linearly independent. So a family `𝒜` of boundary-avoiding `k`-sets
gives rank at least `|𝒜| D ^ k` on the functions of degree at most `k`. -/
theorem card_mul_pow_le_finrank {s : ℝ} {K k D : ℕ} {cl : V → R}
    (hcluster : ∀ i, C.clusters i = {cl i}) (hkK : k ≤ K) (hD : ∀ v, D ≤ #(C.vars v))
    (hstd : ∀ S : Finset V, Set.InjOn cl S → IsStandard o (Ideal.span C.background) S)
    {𝒜 : Finset (Finset R)} (h𝒜 : ∀ A ∈ 𝒜, #A = k ∧ C.IsBoundaryAvoiding s A) :
    #𝒜 * D ^ k ≤ finrank 𝕜 (LinearMap.range
      (C.expansionOperator o s K ∘ₗ Submodule.inclusion (lowDegree_mono hkK))) := by
  classical
  -- the monomials with one variable in each cluster of a set of `𝒜`
  let 𝒮 : Finset (Finset V) := {S | S.image cl ∈ 𝒜 ∧ Set.InjOn cl S}
  have hcard : #𝒜 * D ^ k ≤ #𝒮 := by
    rw [card_eq_sum_card_fiberwise (f := fun S => S.image cl) (s := 𝒮) (t := 𝒜)
      fun S hS => (mem_filter.1 (mem_coe.1 hS)).2.1, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun A hA => (h𝒜 A hA).1 ▸ (C.pow_le_card_filter_image_eq hcluster hD A).trans
      (card_le_card fun S hS => ?_)
    obtain ⟨-, himage, hinj⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, himage ▸ hA, hinj⟩, himage⟩
  have hli : LinearIndependent 𝕜 fun S : 𝒮 => monomial 𝕜 S.val := by
    simpa only [Function.comp_def, monomialBasis_apply] using
      (monomialBasis 𝕜 V).linearIndependent.comp (Subtype.val : 𝒮 → Finset V) Subtype.val_injective
  calc #𝒜 * D ^ k ≤ #𝒮 := hcard
    _ = finrank 𝕜 (Submodule.span 𝕜 (Set.range fun S : 𝒮 => monomial 𝕜 S.val)) := by
        rw [finrank_span_eq_card hli, Fintype.card_coe]
    _ ≤ _ := Submodule.finrank_mono <| Submodule.span_le.2 <| by
        rintro _ ⟨⟨S, hS⟩, rfl⟩
        obtain ⟨-, hS𝒜, hSinj⟩ := mem_filter.1 hS
        have hSk : #S = k := (card_image_of_injOn hSinj).symm.trans (h𝒜 _ hS𝒜).1
        exact ⟨⟨monomial 𝕜 S, monomial_mem_lowDegree hSk.le⟩,
          C.expansionOperator_monomial_eq_self_of_isBoundaryAvoiding o (h𝒜 _ hS𝒜).2
            ((touched_eq_of_clusters_eq hcluster S).subset.trans inter_subset_left)
            (hSk.trans_le hkK) (hstd S hSinj)⟩

end Avoiding

/-! ### The union bound -/

/-- **Lowering a binomial coefficient**: a `b`-set lies in at most a `(k / n) ^ b` fraction of the
`k`-subsets of an `n`-set. -/
private theorem choose_sub_le {n k b : ℕ} (hb : b ≤ k) (hkn : k ≤ n) (hn : 0 < n) :
    ((n - b).choose (k - b) : ℝ) ≤ n.choose k * ((k : ℝ) / n) ^ b := by
  have h : (n - b).choose (k - b) * n ^ b ≤ n.choose k * k ^ b := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos (hb.trans hkn))
    calc n.choose b * ((n - b).choose (k - b) * n ^ b) = n.choose k * (k.choose b * n ^ b) := by
          rw [← mul_assoc, ← Nat.choose_mul hb, mul_assoc]
      _ ≤ n.choose k * (n.choose b * k ^ b) := Nat.mul_le_mul_left _ (Nat.choose_mul_pow_le hkn b)
      _ = n.choose b * (n.choose k * k ^ b) := by ring
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  exact_mod_cast h

section Union

variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

omit [Fintype L] [DecidableEq L] in
/-- **Connected witnesses** (proof of Theorem 5.4): a set that is not boundary-avoiding contains
the boundary of a nonempty set of at most `s` left vertices that is connected in the left graph.
A smallest such set is connected: a part with no neighbours in the rest has a smaller boundary,
inside the boundary of the whole. -/
theorem exists_connected_of_not_isBoundaryAvoiding {s : ℝ} {A : Finset R}
    (hA : ¬C.IsBoundaryAvoiding s A) :
    ∃ J : Finset L, J.Nonempty ∧ (#J : ℝ) ≤ s ∧ (C.leftGraph.induce (J : Set L)).Connected ∧
      C.boundary J ⊆ A := by
  classical
  have hex : ∃ n : ℕ, ∃ J : Finset L, #J = n ∧ J.Nonempty ∧ (#J : ℝ) ≤ s ∧ C.boundary J ⊆ A := by
    obtain ⟨J, hJ, hJs, hJA⟩ := by simpa only [IsBoundaryAvoiding, not_forall, not_not] using hA
    exact ⟨#J, J, rfl, hJ, hJs, hJA⟩
  obtain ⟨J, hJcard, hJne, hJs, hJA⟩ := Nat.find_spec hex
  refine ⟨J, hJne, hJs, connected_induce_of_forall_exists_adj C.leftGraph hJne
    fun P hPJ hP hPne => ?_, hJA⟩
  by_contra! hno
  have hsub : C.boundary P ⊆ C.boundary J := fun v hv => by
    obtain ⟨w, hwP, hwv, huniq⟩ := Bipartite.mem_uniqueNeighbors_iff.1 hv
    exact Bipartite.mem_uniqueNeighbors_iff.2 ⟨w, hPJ hwP, hwv, fun w' hw' hw'v =>
      if hw'P : w' ∈ P then huniq w' hw'P hw'v
      else absurd (C.leftGraph_adj.2 ⟨fun h : w = w' => hw'P (h ▸ hwP), v, adj_iff.1 hwv,
        adj_iff.1 hw'v⟩) (hno w hwP w' hw' hw'P)⟩
  have hlt : #P < #J := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hPJ, hPne⟩)
  exact absurd (hJcard ▸ hlt) (not_lt.2 (Nat.find_min' (m := #P) hex
    ⟨P, rfl, hP, le_trans (by exact_mod_cast card_le_card hPJ) hJs, hsub.trans hJA⟩))

omit [Fintype L] [DecidableEq L] in
/-- On an `(s, c)`-boundary expander, the boundary of a set `J` of at most `s` left vertices lies in
at most `C(n, k) ((k / n) ^ c) ^ |J|` of the `k`-sets of right vertices. -/
private theorem card_filter_boundary_subset_le {s c : ℝ} (hexp : C.IsBoundaryExpander s c)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card R) {J : Finset L} (hJs : (#J : ℝ) ≤ s) :
    (#({A ∈ powersetCard k univ | C.boundary J ⊆ A} : Finset (Finset R)) : ℝ) ≤
      (Fintype.card R).choose k * (((k : ℝ) / Fintype.card R) ^ c) ^ #J := by
  have hn : 0 < Fintype.card R := by omega
  have hp0 : (0 : ℝ) < k / Fintype.card R := by positivity
  have hp1 : (k : ℝ) / Fintype.card R ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hkn) (by positivity)
  by_cases hb : #(C.boundary J) ≤ k
  · have hpow : ((k : ℝ) / Fintype.card R) ^ #(C.boundary J) ≤
        (((k : ℝ) / Fintype.card R) ^ c) ^ #J := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (hexp J hJs)
    rw [card_powersetCard_filter_subset (subset_univ _) hb, card_univ]
    exact (choose_sub_le hb hkn hn).trans (by gcongr)
  · rw [filter_eq_empty_iff.2 fun A hA hsub =>
        hb ((card_le_card hsub).trans (mem_powersetCard.1 hA).2.le), card_empty, Nat.cast_zero]
    positivity

/-- **The union bound** (proof of Theorem 5.4). Let `κ` bound the degrees of the left graph, let
`1 ≤ k ≤ n` and `p = k / n`, and suppose `4 κ p ^ c < 1`. Then at most
`m p ^ c / (1 - 4 κ p ^ c) C(n, k)` of the `k`-sets of right vertices are not boundary-avoiding. -/
theorem card_le_of_forall_not_isBoundaryAvoiding {s c : ℝ} (hexp : C.IsBoundaryExpander s c)
    {k κ : ℕ} (hκ : ∀ u, C.leftGraph.degree u ≤ κ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card R)
    (hp : 4 * κ * ((k : ℝ) / Fintype.card R) ^ c < 1) {𝒜 : Finset (Finset R)}
    (h𝒜 : ∀ A ∈ 𝒜, #A = k ∧ ¬C.IsBoundaryAvoiding s A) :
    (#𝒜 : ℝ) ≤ Fintype.card L * ((k : ℝ) / Fintype.card R) ^ c /
      (1 - 4 * κ * ((k : ℝ) / Fintype.card R) ^ c) * (Fintype.card R).choose k := by
  classical
  have hn : 0 < Fintype.card R := by omega
  set n := Fintype.card R
  set m := Fintype.card L
  set q : ℝ := ((k : ℝ) / n) ^ c with hq_def
  have hq0 : 0 ≤ q := by positivity
  -- the nonempty sets of at most `s` left vertices that are connected in the left graph
  let 𝒥 : Finset (Finset L) :=
    {J | J.Nonempty ∧ (#J : ℝ) ≤ s ∧ (C.leftGraph.induce (J : Set L)).Connected}
  -- every set of `𝒜` contains the boundary of a set of `𝒥`
  have hcover : 𝒜 ⊆ 𝒥.biUnion fun J => {A ∈ powersetCard k univ | C.boundary J ⊆ A} :=
    fun A hA => by
    obtain ⟨J, hJne, hJs, hJc, hJA⟩ := C.exists_connected_of_not_isBoundaryAvoiding (h𝒜 A hA).2
    exact mem_biUnion.2 ⟨J, mem_filter.2 ⟨mem_univ _, hJne, hJs, hJc⟩,
      mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (h𝒜 A hA).1⟩, hJA⟩⟩
  have hfib (i : ℕ) : (#({J ∈ 𝒥 | #J = i + 1} : Finset (Finset L)) : ℝ) ≤ m * (4 * κ) ^ i := by
    have h := card_le_of_forall_connected_induce C.leftGraph hκ
      (𝒮 := {J ∈ 𝒥 | #J = i + 1}) fun J hJ =>
        ⟨(mem_filter.1 hJ).2, (mem_filter.1 (mem_filter.1 hJ).1).2.2.2⟩
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have h0 : ({J ∈ 𝒥 | #J = 0} : Finset (Finset L)) = ∅ :=
    filter_eq_empty_iff.2 fun J hJ h => (mem_filter.1 hJ).2.1.ne_empty (card_eq_zero.1 h)
  calc (#𝒜 : ℝ)
      ≤ ∑ J ∈ 𝒥, (n.choose k * q ^ #J : ℝ) :=
        (by exact_mod_cast (card_le_card hcover).trans card_biUnion_le : (#𝒜 : ℝ) ≤ _).trans <|
          sum_le_sum fun J hJ =>
            C.card_filter_boundary_subset_le hexp hk hkn (mem_filter.1 hJ).2.2.1
    _ = ∑ j ∈ range (m + 1), (#({J ∈ 𝒥 | #J = j} : Finset (Finset L)) : ℝ) *
          (n.choose k * q ^ j) := by
        rw [← sum_fiberwise_of_maps_to
          (fun J _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ J)))]
        exact sum_congr rfl fun j _ => by
          rw [sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range m, (m * (4 * κ) ^ i : ℝ) * (n.choose k * q ^ (i + 1)) := by
        rw [sum_range_succ', h0, card_empty, Nat.cast_zero, zero_mul, add_zero]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hfib i) (by positivity)
    _ = m * q * n.choose k * ∑ i ∈ range m, (4 * κ * q) ^ i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ m * q * n.choose k * (1 / (1 - 4 * κ * q)) := mul_le_mul_of_nonneg_left
        (by simpa only [← range_eq_Ico, pow_zero] using
          geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (by positivity) hp) (by positivity)
    _ = m * q / (1 - 4 * κ * q) * n.choose k := by ring

end Union

/-! ### Theorem 5.4 -/

variable [Field 𝕜] [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype R]
  [DecidableEq R] (o : AdmissibleOrder V)

/-- **Theorem 5.4** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (rank from boundary
expansion). Let the graph be an `(s, c)`-boundary expander with `m` left and `n` right vertices.
Let every right cluster have at least `D` variables, and let every monomial with at most one
variable from each cluster be standard modulo the background. Let `κ` bound the degrees of the
left graph, let `1 ≤ k ≤ min(K, n)` and `p = k / n`, and suppose `4 κ p ^ c < 1`. Then the
expansion operator, defined up to degree `K`, has rank at least
`(1 - m p ^ c / (1 - 4 κ p ^ c)) C(n, k) D ^ k` on the functions of degree at most `k`. As in the
report, each variable lies in exactly one right cluster (`hcluster : ∀ i, clusters i = {cl i}`). -/
theorem le_finrank_range_expansionOperator {s c : ℝ} (hexp : C.IsBoundaryExpander s c)
    {K k D κ : ℕ} {cl : V → R} (hcluster : ∀ i, C.clusters i = {cl i})
    (hD : ∀ v, D ≤ #(C.vars v))
    (hstd : ∀ S : Finset V, Set.InjOn cl S → IsStandard o (Ideal.span C.background) S)
    (hκ : ∀ u, C.leftGraph.degree u ≤ κ) (hk : 1 ≤ k) (hkK : k ≤ K) (hkn : k ≤ Fintype.card R)
    (hp : 4 * κ * ((k : ℝ) / Fintype.card R) ^ c < 1) :
    (1 - Fintype.card L * ((k : ℝ) / Fintype.card R) ^ c /
        (1 - 4 * κ * ((k : ℝ) / Fintype.card R) ^ c)) * (Fintype.card R).choose k * D ^ k ≤
      finrank 𝕜 (LinearMap.range
        (C.expansionOperator o s K ∘ₗ Submodule.inclusion (lowDegree_mono hkK))) := by
  classical
  let 𝒦 : Finset (Finset R) := powersetCard k univ
  have hsplit : (#(𝒦.filter (C.IsBoundaryAvoiding s)) : ℝ) +
      #(𝒦.filter (¬C.IsBoundaryAvoiding s ·)) = (Fintype.card R).choose k := by
    exact_mod_cast (card_filter_add_card_filter_not _).trans (by simp [𝒦])
  have hbad := C.card_le_of_forall_not_isBoundaryAvoiding hexp hκ hk hkn hp
    (𝒜 := 𝒦.filter (¬C.IsBoundaryAvoiding s ·)) fun A hA =>
      ⟨(mem_powersetCard.1 (mem_filter.1 hA).1).2, (mem_filter.1 hA).2⟩
  have hgood : (#(𝒦.filter (C.IsBoundaryAvoiding s)) : ℝ) * D ^ k ≤ finrank 𝕜 (LinearMap.range
      (C.expansionOperator o s K ∘ₗ Submodule.inclusion (lowDegree_mono hkK))) := by
    exact_mod_cast C.card_mul_pow_le_finrank o hcluster hkK hD hstd fun A hA =>
      ⟨(mem_powersetCard.1 (mem_filter.1 hA).1).2, (mem_filter.1 hA).2⟩
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hgood

/-! ### Non-vacuity witness: a single clause -/

section RankWitness

/-- The clause `¬x₀ ∨ ¬x₁` as the monomial `x₀ x₁`, with each variable its own right cluster and
the one left vertex adjacent to both. -/
private def clause : ClusteredAxioms ℚ (Fin 2) (Fin 1) (Fin 2) where
  axioms _ := {monomial ℚ univ}
  background := ∅
  clusters i := {i}
  nbrs _ := univ

private theorem clause_boundary_zero : clause.boundary {0} = univ := by
  ext v
  simp only [boundary, Cslib.Bipartite.mem_uniqueNeighbors_iff, adj_iff, mem_singleton, mem_univ,
    iff_true]
  exact ⟨0, rfl, mem_univ v, fun _ hw' _ => hw'⟩

private theorem clause_expander : clause.IsBoundaryExpander 3 2 := fun J _ => by
  rcases (by decide : ∀ J : Finset (Fin 1), J = ∅ ∨ J = {0}) J with rfl | rfl
  · simp
  · rw [clause_boundary_zero]
    norm_num

/-- The left graph of one clause has maximum degree at most `2 (1 - 1) = 0`. -/
private theorem clause_degree_le (u : Fin 1) : clause.leftGraph.degree u ≤ 0 :=
  (clause.degree_leftGraph_le (ΔL := 2) (ΔR := 1) (fun _ => by simp [clause])
    (fun _ => (card_le_univ _).trans (by simp)) u).trans (by norm_num)

/-- The cluster of `x₀` is `3`-boundary-avoiding: the clause has both clusters on its boundary. -/
example : clause.IsBoundaryAvoiding 3 {0} := fun J hJ _ hsub => by
  rcases (by decide : ∀ J : Finset (Fin 1), J = ∅ ∨ J = {0}) J with rfl | rfl
  · exact not_nonempty_empty hJ
  · exact absurd (clause_boundary_zero ▸ hsub <| mem_univ 1) (by decide)

/-- **Theorem 5.4** with `k = 1`, `D = 1`, `κ = 0`, `m = 1`, `n = 2`, `c = 2`: the rank on the
functions of degree at most `1` is at least `(1 - (1 / 2) ^ 2) C(2, 1) = 3 / 2`, so at least `2`. -/
example : 1 < finrank ℚ (LinearMap.range
    (clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2 ∘ₗ
      Submodule.inclusion (lowDegree_mono (show 1 ≤ 2 by norm_num)))) := by
  have h := clause.le_finrank_range_expansionOperator (AdmissibleOrder.graded (Fin 2))
    clause_expander (K := 2) (k := 1) (D := 1) (κ := 0) (cl := id) (fun _ => rfl)
    (fun v => card_pos.2 ⟨v, mem_vars.2 (by simp [clause])⟩)
    (fun _ _ g hg hlead => hlead.1 (by simp [show g = 0 by simpa [clause] using hg]))
    clause_degree_le le_rfl (by norm_num) (by simp) (by simp)
  exact_mod_cast lt_of_lt_of_le (a := (1 : ℝ)) (by norm_num [Real.rpow_two]) h

end RankWitness

end Cslib.Logic.PL.PC.ClusteredAxioms
