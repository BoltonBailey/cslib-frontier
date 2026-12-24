/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.DualBoolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.SubsetCardinality
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Combinatorics.Expander.LargeGirth
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.DualEncoding
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphPigeonholeDegree
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SizeDegree
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SubsetCardinalityRestriction
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.TotalDegree

/-!
# Lower bounds for subset cardinality formulas

Theorem 5.7 of Mikša and Nordström [MiksaNordstrom2024]: let `G` be a `4`-regular bipartite graph
on `n + n` vertices in which every set `S` of at most `s` left vertices has at least
`(5 / 2 + δ) |S|` neighbours, and let `G'` be `G` with one more edge. Then every polynomial
calculus refutation of the subset cardinality formula `SC(G')` has degree at least about `δ s`,
and every `PC` or `PCR` refutation has size `exp(Ω((δ s)² / n))`. For `s = κ n` this is degree
`Ω(n)` and size `exp(Ω(n))`.

## Proof

As in the source, fix a perfect matching of `G`, set its edges and the new edge `(u₀, v₀)` to
true, and set the other edges at `v₀` to false. A refutation of degree `d ≥ 3` of `SC(G')` gives
one of the graph pigeonhole formula `PHP(H)` of the remaining graph `H`
(`Cslib.Logic.PL.PC.refutableInDegree_dropMatching`, in `SubsetCardinalityRestriction`). Every set
`J` of at most `s` pigeons has at least `2 δ |J| - 1` unique neighbours in `H` and can be matched
into the holes (`Cslib.Bipartite.card_uniqueNeighbors_le_dropMatching`,
`Cslib.Bipartite.exists_injOn_dropMatching`), so the degree bound of
`Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole` applies with slack `1`. The size bounds
follow from the size–degree tradeoff (`Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size`).

## Main results

* `Cslib.Logic.PL.PC.not_refutableInDegree_subsetCardinality`: no `PC` refutation of degree at most
  `K` when `max K 3 + 2 ≤ δ s`; the same for the encoding of the source (`_dual`) and for `PCR`
  (`_pcr`).
* `Cslib.Logic.PL.PC.exp_le_size_of_isProof_subsetCardinality`,
  `Cslib.Logic.PL.PC.exp_le_size_of_isProof_subsetCardinality_pcr`: the size bounds.
* `Cslib.Logic.PL.PC.exp_le_size_of_isProof_subsetCardinality_linear`: size `exp(Ω(n))` when the
  expansion holds up to sets of size `κ n`.
* The example at the end of the module: a graph satisfying the hypotheses exists, so no refutation
  of its formula over `ZMod 2` has degree at most `3`, the clause width.

## Implementation notes

* The degree bound is that of `not_refutableInDegree_graphPigeonhole`, which is one degree weaker
  than the source's Theorem 4.11; the source states Theorem 5.7 asymptotically, so this only
  changes constants.
* The hypotheses have `max K 3` because the weakened hole clauses, of width three, are derived from
  the hole clauses in degree `3`.
* The source asks for constants `κ, δ > 0` and `s = κ n`. The statements here take any `s` and `δ`
  and give explicit bounds.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, Definition 5.5 and Theorem 5.7
-/

public section

namespace Cslib.Logic.PL.PC

open Finset MvPolynomial Cslib.BitString Cslib.Bipartite Cslib.Logic.PL.CNF
open Cslib.Logic.PL.Algebraic

variable {m n : ℕ} {𝕜 : Type*}

section Degree

variable [Field 𝕜] {G : Fin n → Fin n → Bool} {u₀ v₀ : Fin n} {s K : ℕ} {δ : ℝ}

/-- **Theorem 5.7 of [MiksaNordstrom2024], degree.** Let `G` be a `4`-regular bipartite graph in
which every set `S` of at most `s` left vertices has at least `(5 / 2 + δ) |S|` neighbours, and add
the missing edge `(u₀, v₀)`. If `max K 3 + 2 ≤ δ s`, the subset cardinality formula of the
resulting graph has no polynomial calculus refutation of degree at most `K`. -/
theorem not_refutableInDegree_subsetCardinality
    (hG : IsBiregular (fun u v => G u v = true) 4 4) (h₀ : G u₀ v₀ = false)
    (hexp : IsVertexExpander (fun u v => G u v = true) s (5 / 2 + δ))
    (hK : (max K 3 : ℕ) + 2 ≤ δ * s) :
    ¬ RefutableInDegree ((subsetCardinality (addEdge G u₀ v₀)).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} 𝕜) K := by
  classical
  intro h
  have h5 : (5 : ℝ) ≤ δ * s := by
    refine le_trans ?_ hK
    cast_linarith [le_max_right K 3]
  have hs : 1 ≤ s := by
    refine Nat.one_le_iff_ne_zero.2 fun h => ?_
    rw [h, Nat.cast_zero, mul_zero] at h5
    norm_num at h5
  have hδ : 0 < δ := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h5) (Nat.cast_nonneg s)
  have hleft : ∀ u, #{v | G u v = true} = 4 := fun u => by
    simpa [bipartiteAbove] using hG.1 u
  have hright : ∀ v, #{u | G u v = true} = 4 := fun v => by
    simpa [bipartiteBelow] using hG.2 v
  obtain ⟨M, hMinj, hM⟩ := exists_matching_of_isBiregular (by norm_num : 0 < 4) hG
  have hPHP := refutableInDegree_dropMatching hleft hright hM hMinj h₀ (le_max_right K 3)
    (h.mono (List.Subset.refl _) (le_max_left K 3))
  refine not_refutableInDegree_graphPigeonhole (𝕜 := 𝕜) (G := dropMatching G M v₀) (s := s)
    (c := 2 * δ) (ξ := 1) (K := max K 3) (fun J hJ => ?_) (fun J hJ => ?_) (by exact_mod_cast hs)
    (by linarith) hPHP
  · have hJs : #J ≤ s := by exact_mod_cast hJ
    have hU := hexp.le_card_uniqueNeighbors hG.isLeftBounded hJs
    have h' := card_uniqueNeighbors_le_dropMatching (G := G) (M := M) (v₀ := v₀) J
    cast_linarith [h']
  · exact exists_injOn_dropMatching hexp (by linarith) (by exact_mod_cast hJ)

/-- **Theorem 5.7 of [MiksaNordstrom2024], degree, in the encoding of the source**, where `1` is
read as false (equation `(2.2)`). -/
theorem not_refutableInDegree_subsetCardinality_dual
    (hG : IsBiregular (fun u v => G u v = true) 4 4) (h₀ : G u₀ v₀ = false)
    (hexp : IsVertexExpander (fun u v => G u v = true) s (5 / 2 + δ))
    (hK : (max K 3 : ℕ) + 2 ≤ δ * s) :
    ¬ RefutableInDegree ((subsetCardinality (addEdge G u₀ v₀)).toDualBoolPolys 𝕜 ++
      boolAxioms {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} 𝕜) K := fun h =>
  not_refutableInDegree_subsetCardinality hG h₀ hexp hK
    (refutableInDegree_toDualBoolPolys_iff.1 h)

/-- **Theorem 5.7 of [MiksaNordstrom2024], degree, for `PCR`.** -/
theorem not_refutableInDegree_subsetCardinality_pcr
    (hG : IsBiregular (fun u v => G u v = true) 4 4) (h₀ : G u₀ v₀ = false)
    (hexp : IsVertexExpander (fun u v => G u v = true) s (5 / 2 + δ))
    (hK : (max K 3 : ℕ) + 2 ≤ δ * s) :
    ¬ RefutableInDegree ((subsetCardinality (addEdge G u₀ v₀)).toPCRPolys 𝕜) K := fun h =>
  not_refutableInDegree_subsetCardinality hG h₀ hexp hK
    (h.of_pcr fun _ hc => nodup_of_mem_subsetCardinality hc)

end Degree

section Size

variable [Field 𝕜] {G : Fin n → Fin n → Bool} {u₀ v₀ : Fin n} {s D : ℕ} {δ : ℝ}

/-- The graph with one extra edge has `4 n + 1` edges. -/
private theorem card_edges_addEdge (hG : IsBiregular (fun u v => G u v = true) 4 4)
    (h₀ : G u₀ v₀ = false) :
    Fintype.card {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} = 4 * n + 1 := by
  have hleft : ∀ u, #{v | G u v = true} = 4 := fun u => by
    simpa [bipartiteAbove] using hG.1 u
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, card_addEdge_left h₀, hleft, sum_add_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Every clause of `SC(G')` has at most three literals. -/
private theorem length_le_of_mem_subsetCardinality_addEdge
    (hG : IsBiregular (fun u v => G u v = true) 4 4) (h₀ : G u₀ v₀ = false)
    {c : Clause {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true}}
    (hc : c ∈ subsetCardinality (addEdge G u₀ v₀)) : c.length ≤ 3 := by
  have hleft : ∀ u, #{v | G u v = true} = 4 := fun u => by
    simpa [bipartiteAbove] using hG.1 u
  have hright : ∀ v, #{u | G u v = true} = 4 := fun v => by
    simpa [bipartiteBelow] using hG.2 v
  rcases mem_subsetCardinality.1 hc with ⟨u, S, -, hlen, rfl⟩ | ⟨v, T, -, hlen, rfl⟩
  · refine (List.length_filterMap_le _ _).trans ?_
    rw [List.length_map, hlen, length_leftNeighbors, card_addEdge_left h₀, hleft]
    split_ifs <;> omega
  · refine (List.length_filterMap_le _ _).trans ?_
    rw [List.length_map, hlen, length_rightNeighbors, card_addEdge_right h₀, hright]
    split_ifs <;> omega

/-- A system with no refutation of degree at most `K` whenever `max K 3 + 2 ≤ δ s` has only
refutations of degree at least `D`, when `5 ≤ D` and `D + 1 ≤ δ s`. -/
private theorem le_of_not_refutableInDegree {V : Type*} {P : List (MvPolynomial V 𝕜)}
    (hnot : ∀ K : ℕ, (max K 3 : ℕ) + 2 ≤ δ * s → ¬ RefutableInDegree P K)
    (h5 : 5 ≤ D) (hD : (D : ℝ) + 1 ≤ δ * s) {e : ℕ} (he : RefutableInDegree P e) : D ≤ e := by
  by_contra hlt
  refine hnot (D - 1) ?_ (he.mono (List.Subset.refl _) (by omega))
  rw [show max (D - 1) 3 = D - 1 by omega, Nat.cast_sub (by omega : 1 ≤ D)]
  cast_linarith

/-- **Theorem 5.7 of [MiksaNordstrom2024], size, for `PC`.** Under the hypotheses of
`not_refutableInDegree_subsetCardinality`, if `5 ≤ D` and `D + 1 ≤ δ s`, every polynomial calculus
refutation of `SC(G')` has at least `exp ((D - 5) ^ 2 / (4 (4 n + 1)))` monomials. -/
theorem exp_le_size_of_isProof_subsetCardinality
    (hG : IsBiregular (fun u v => G u v = true) 4 4) (h₀ : G u₀ v₀ = false)
    (hexp : IsVertexExpander (fun u v => G u v = true) s (5 / 2 + δ))
    (h5 : 5 ≤ D) (hD : (D : ℝ) + 1 ≤ δ * s)
    {ls : List (MvPolynomial {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} 𝕜)}
    (h : IsProof ((subsetCardinality (addEdge G u₀ v₀)).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} 𝕜) ls) (h1 : 1 ∈ ls) :
    Real.exp (((D : ℝ) - 5) ^ 2 / (4 * (4 * n + 1))) ≤ size ls := by
  classical
  have hdeg : ∀ e, RefutableInDegree ((subsetCardinality (addEdge G u₀ v₀)).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} 𝕜) e → D ≤ e :=
    fun e he => le_of_not_refutableInDegree
      (fun K => not_refutableInDegree_subsetCardinality (K := K) hG h₀ hexp) h5 hD he
  have key := h.exp_sq_div_le_size h1 (d₀ := 3) (D := D)
    (fun x => List.mem_append_right _ (boolAxiom_mem_boolAxioms x)) (fun f hf => by
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
        exact (Clause.totalDegree_toBoolPoly_le c).trans
          (length_le_of_mem_subsetCardinality_addEdge hG h₀ hc)
      · obtain ⟨x, rfl⟩ := mem_boolAxioms.1 hf
        total_degree [boolAxiom]) hdeg h5
  rw [card_edges_addEdge hG h₀] at key
  refine le_trans (le_of_eq ?_) key
  push_cast
  ring_nf

/-- **Theorem 5.7 of [MiksaNordstrom2024], size, for `PCR`.** The same with twin variables: every
refutation has at least `exp ((D - 5) ^ 2 / (4 (8 n + 2)))` monomials. -/
theorem exp_le_size_of_isProof_subsetCardinality_pcr
    (hG : IsBiregular (fun u v => G u v = true) 4 4) (h₀ : G u₀ v₀ = false)
    (hexp : IsVertexExpander (fun u v => G u v = true) s (5 / 2 + δ))
    (h5 : 5 ≤ D) (hD : (D : ℝ) + 1 ≤ δ * s)
    {ls : List (MvPolynomial
      (Literal {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true}) 𝕜)}
    (h : IsProof ((subsetCardinality (addEdge G u₀ v₀)).toPCRPolys 𝕜) ls) (h1 : 1 ∈ ls) :
    Real.exp (((D : ℝ) - 5) ^ 2 / (4 * (8 * n + 2))) ≤ size ls := by
  classical
  have hdeg : ∀ e, RefutableInDegree ((subsetCardinality (addEdge G u₀ v₀)).toPCRPolys 𝕜) e →
      D ≤ e :=
    fun e he => le_of_not_refutableInDegree
      (fun K => not_refutableInDegree_subsetCardinality_pcr (K := K) hG h₀ hexp) h5 hD he
  have key := h.exp_sq_div_le_size h1 (d₀ := 3) (D := D)
    (fun x => (subsetCardinality (addEdge G u₀ v₀)).axioms_subset_toPCRPolys
      (PCR.boolAxiom_mem_axioms x)) (fun f hf => by
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
        exact (Clause.totalDegree_toPCRPoly_le c).trans ((List.dedup_sublist c).length_le.trans
          (length_le_of_mem_subsetCardinality_addEdge hG h₀ hc))
      · rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hf
          exact (PCR.totalDegree_complementAxiom_le x).trans (by omega)
        · obtain ⟨x, rfl⟩ := mem_boolAxioms.1 hf
          total_degree [boolAxiom]) hdeg h5
  have hcard : Fintype.card (Literal {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true}) =
      8 * n + 2 := by
    rw [show Fintype.card (Literal {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true}) =
      Fintype.card {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} * 2 from
        (Fintype.card_prod _ _).trans (by rw [Fintype.card_bool]), card_edges_addEdge hG h₀]
    ring
  rw [hcard] at key
  refine le_trans (le_of_eq ?_) key
  push_cast
  ring_nf

/-- **Theorem 5.7 of [MiksaNordstrom2024], size `exp(Ω(n))`.** Let `G` be a `4`-regular bipartite
graph on `n + n` vertices in which every set `S` of at most `κ n` left vertices has at least
`(5 / 2 + δ) |S|` neighbours, with `1 ≤ κ n` and `17 ≤ δ κ n`. Then every `PCR` refutation of
`SC(G')` has at least `exp ((δ κ) ^ 2 n / 160)` monomials. -/
theorem exp_le_size_of_isProof_subsetCardinality_linear {κ : ℝ}
    (hG : IsBiregular (fun u v => G u v = true) 4 4) (h₀ : G u₀ v₀ = false)
    (hexp : IsVertexExpander (fun u v => G u v = true) ⌊κ * n⌋₊ (5 / 2 + δ))
    (hκ : 1 ≤ κ * n) (hδκ : 17 ≤ δ * κ * n)
    {ls : List (MvPolynomial
      (Literal {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true}) 𝕜)}
    (h : IsProof ((subsetCardinality (addEdge G u₀ v₀)).toPCRPolys 𝕜) ls) (h1 : 1 ∈ ls) :
    Real.exp ((δ * κ) ^ 2 * n / 160) ≤ size ls := by
  set s := ⌊κ * n⌋₊ with hs
  have hs1 : 1 ≤ s := Nat.le_floor (by simpa using hκ)
  have hsκ : κ * n - 1 ≤ s := by
    have := Nat.lt_floor_add_one (κ * n)
    rw [← hs] at this
    linarith
  -- one left vertex already shows `δ ≤ 3 / 2`
  have hδ : δ ≤ 3 / 2 := by
    have hle := hexp {u₀} (by simpa using hs1)
    have h4 := card_neighbors_le hG.isLeftBounded {u₀}
    rw [card_singleton, mul_one] at h4
    simp only [card_singleton, Nat.cast_one, mul_one] at hle
    cast_linarith [h4]
  have hδ0 : 0 ≤ δ := by
    by_contra hneg
    have : δ * κ * n ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg) (by linarith)
    linarith
  have hδs : δ * κ * n - 3 / 2 ≤ δ * s := by
    nlinarith [mul_le_mul_of_nonneg_left hsκ hδ0]
  set D := ⌊δ * s⌋₊ - 1 with hD
  have hfloor : 15 ≤ ⌊δ * s⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl1 := Nat.floor_le (show 0 ≤ δ * s from mul_nonneg hδ0 (Nat.cast_nonneg _))
  have hfl2 := Nat.lt_floor_add_one (δ * s)
  have hDr : (D : ℝ) = ⌊δ * s⌋₊ - 1 := by
    rw [hD, Nat.cast_sub (by omega)]
    norm_num
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_size_of_isProof_subsetCardinality_pcr (D := D) hG
    h₀ hexp (by omega) (by rw [hDr]; linarith) h h1)
  have hn : (1 : ℝ) ≤ n := by
    have : n ≠ 0 := by
      rintro rfl
      simp at hκ
      linarith
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hhalf : δ * κ * n / 2 ≤ (D : ℝ) - 5 := by
    rw [hDr]
    linarith
  have hsq : (δ * κ * n / 2) ^ 2 ≤ ((D : ℝ) - 5) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hhalf 2
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show (8 : ℝ) * n + 2 ≤ 10 * n by linarith)
    (show (0 : ℝ) ≤ (δ * κ) ^ 2 * n by positivity)]

end Size

section Examples

/-- A `4`-regular bipartite graph with `3`-fold expansion on sets of at most `34` vertices exists
(`Cslib.Bipartite.exists_isBiregular_isVertexExpander`), so the hypotheses hold with `δ = 1 / 2`
and `s = 34`, hence `δ s = 17`. At this one graph the degree bound applies with `K = 3`, the
clause width; the size bounds apply with `D = 6`, for `PC` and for `PCR`, and with `κ = 34 / n`,
for the linear form. The first two lower bounds are above one monomial (the exponential of a
positive number), and the linear form is `exp (289 / (160 n))`, also above one. The example does
not provide a family of such graphs with linear expansion. -/
example : ∃ (n : ℕ) (G : Fin n → Fin n → Bool) (u₀ v₀ : Fin n), G u₀ v₀ = false ∧
    IsBiregular (fun u v => G u v = true) 4 4 ∧
    IsVertexExpander (fun u v => G u v = true) 34 (5 / 2 + 1 / 2) ∧
    ¬ RefutableInDegree ((subsetCardinality (addEdge G u₀ v₀)).toBoolPolys (ZMod 2) ++
      boolAxioms {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} (ZMod 2)) 3 ∧
    (∀ ls : List (MvPolynomial {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} (ZMod 2)),
      IsProof ((subsetCardinality (addEdge G u₀ v₀)).toBoolPolys (ZMod 2) ++
        boolAxioms {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} (ZMod 2)) ls →
      1 ∈ ls → (1 : ℝ) < size ls) ∧
    (∀ ls : List (MvPolynomial (Literal {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true})
        (ZMod 2)),
      IsProof ((subsetCardinality (addEdge G u₀ v₀)).toPCRPolys (ZMod 2)) ls →
      1 ∈ ls → (1 : ℝ) < size ls) ∧
    (∀ ls : List (MvPolynomial (Literal {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true})
        (ZMod 2)),
      IsProof ((subsetCardinality (addEdge G u₀ v₀)).toPCRPolys (ZMod 2)) ls →
      1 ∈ ls → Real.exp (289 / (160 * n)) ≤ size ls) := by
  classical
  obtain ⟨n, hn, G, hG, hexp⟩ := exists_isBiregular_isVertexExpander 4 34
  have hexp' : IsVertexExpander (fun u v => G u v = true) 34 (5 / 2 + 1 / 2) := by
    rw [show (5 : ℝ) / 2 + 1 / 2 = (4 : ℕ) - 1 by norm_num]
    exact hexp
  have hfour : ∀ u, #(neighbors (fun u v => G u v = true) {u}) = 4 := fun u => by
    refine (congrArg card (Finset.ext fun v => ?_)).trans (hG.1 u)
    simp [mem_bipartiteAbove]
  have h4 : 4 ≤ n := by
    refine (hfour ⟨0, hn⟩).ge.trans ((card_le_univ _).trans ?_)
    simp
  -- two left vertices have at least six neighbours, so each misses some right vertex
  have h6 : 6 ≤ n := by
    have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have h := hexp' {⟨0, hn⟩, ⟨1, by omega⟩} (by rw [card_pair hne]; omega)
    rw [card_pair hne] at h
    have h' : (6 : ℝ) ≤ #(neighbors (fun u v => G u v = true) {⟨0, hn⟩, ⟨1, by omega⟩}) := by
      refine le_trans (le_of_eq ?_) h
      norm_num
    have h'' := (show 6 ≤ #(neighbors (fun u v => G u v = true) {⟨0, hn⟩, ⟨1, by omega⟩}) by
      exact_mod_cast h').trans (card_le_univ _)
    simpa using h''
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, G ⟨0, hn⟩ v₀ = false := by
    by_contra hall
    simp only [not_exists, Bool.not_eq_false] at hall
    have : neighbors (fun u v => G u v = true) {(⟨0, hn⟩ : Fin n)} = univ :=
      eq_univ_of_forall fun v => mem_neighbors.2 ⟨_, mem_singleton_self _, hall v⟩
    have h := hfour ⟨0, hn⟩
    rw [this, card_univ, Fintype.card_fin] at h
    omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hκn : (34 / n : ℝ) * n = 34 := div_mul_cancel₀ _ hnr.ne'
  have hexpκ : IsVertexExpander (fun u v => G u v = true) ⌊(34 / n : ℝ) * n⌋₊ (5 / 2 + 1 / 2) := by
    rw [hκn]
    simpa using hexp'
  refine ⟨n, G, ⟨0, hn⟩, v₀, hv₀, hG, hexp', not_refutableInDegree_subsetCardinality
    (δ := 1 / 2) hG hv₀ hexp' (by norm_num), fun ls h h1 => ?_, fun ls h h1 => ?_,
    fun ls h h1 => ?_⟩
  · refine lt_of_lt_of_le (Real.one_lt_exp_iff.2 (div_pos (by norm_num) (by positivity)))
      (exp_le_size_of_isProof_subsetCardinality (δ := 1 / 2) (D := 6) hG hv₀ hexp'
        (by norm_num) (by norm_num) h h1)
  · refine lt_of_lt_of_le (Real.one_lt_exp_iff.2 (div_pos (by norm_num) (by positivity)))
      (exp_le_size_of_isProof_subsetCardinality_pcr (δ := 1 / 2) (D := 6) hG hv₀ hexp'
        (by norm_num) (by norm_num) h h1)
  · have key := exp_le_size_of_isProof_subsetCardinality_linear (δ := 1 / 2) (κ := 34 / n) hG hv₀
      hexpκ (by rw [hκn]; norm_num) (by rw [mul_assoc, hκn]; norm_num) h h1
    rwa [show (1 / 2 * (34 / n : ℝ)) ^ 2 * n / 160 = 289 / (160 * n) by
      field_simp; ring] at key

end Examples

end Cslib.Logic.PL.PC
