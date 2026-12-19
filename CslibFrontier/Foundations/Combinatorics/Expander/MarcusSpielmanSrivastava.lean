/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.Basic
public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.MatchingPolynomial
public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.MixedCharpoly
public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.SpectralTwoLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interlacing families and bipartite Ramanujan graphs of all degrees

This module formalizes Marcus, Spielman, and Srivastava's proof of the existence of infinite
families of `d`-regular bipartite Ramanujan graphs for every degree `d ≥ 3`
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]. It re-exports the four
submodules `Basic` (core definitions), `MixedCharpoly` (convex real-rootedness and real-stable
mixed characteristic polynomials), `MatchingPolynomial` (Godsil–Gutman [GodsilGutman1981] and
Heilmann–Lieb [HeilmannLieb1972]), and `SpectralTwoLift` (signed spectrum symmetry, Rayleigh
bounds, `2`-lift transfer, and connectedness), and proves the three headline theorems assembling
the full construction.

## Scope

This module proves existence of infinite families of bipartite `d`-regular Ramanujan simple graphs
for all `d ≥ 3` via iterated 2-lifts (`|V_k| = 2 ^ (k + 1) * d`), formulated with the sharp
bipartite Rayleigh-quotient Ramanujan condition (`IsRamanujanBipartite G d`, which certifies both
`|μ| ≤ 2 √(d - 1)` on the orthogonal complement of the two trivial bipartition eigenvectors and
simplicity of `± d` / connectedness for `d ≥ 3`). Non-bipartite Ramanujan graphs and polynomial-time
algorithms for finding the signing `s` are outside the scope of this file.

## Main definitions

* `Cslib.Ramanujan.matchingPoly`: the matching polynomial `∑_M (-1)^|M| X^{|V| - 2|M|}` of a
  finite simple graph.
* `Cslib.Ramanujan.signedAdjMatrix`: the signed adjacency matrix `A_s` of a simple graph under an
  edge signing `s : Sym2 V → Bool` (`false ↦ +1`, `true ↦ -1`).
* `Cslib.Ramanujan.twoLift`: the 2-lift `G_s` of a simple graph `G` on `V × Fin 2` determined by an
  edge signing `s`.
* `Cslib.Ramanujan.IsRamanujanBipartite`: a `d`-regular bipartite simple graph whose adjacency
  quadratic form satisfies `|f ⬝ᵥ (A *ᵥ f)| ≤ 2 √(d - 1) * (f ⬝ᵥ f)` on the orthogonal complement
  of the two trivial bipartition eigenvectors `1` and `(-1)^{c(v)}`.

## Main results

* `Cslib.Ramanujan.exists_roots_le_of_convex_splits`: convex real-rooted max-root principle.
* `Cslib.Ramanujan.expected_charpoly_signedAdj_eq_matchingPoly`: Godsil–Gutman theorem.
* `Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le`:
  Heilmann–Lieb matching-polynomial bound (`0 < (matchingPoly G).eval x` for `x ≥ 2 √(d - 1)`).
* `Cslib.Ramanujan.weighted_signedAdj_charpoly_roots_card`: regularity-free real-rootedness of
  product-weighted signed adjacency characteristic polynomials.
* `Cslib.Ramanujan.exists_signing_charpoly_roots_le`: existence of an edge signing with all
  characteristic roots `≤ 2 √(d - 1)` for every graph of maximum degree `≤ d`.
* `Cslib.Ramanujan.isRamanujanBipartite_twoLift`,
  `Cslib.Ramanujan.connected_of_isRamanujanBipartite`, and
  `Cslib.Ramanujan.exists_bipartite_ramanujan_family`: Marcus–Spielman–Srivastava Theorem 5.5.

## References

* [C. D. Godsil and I. Gutman, *On the Theory of the Matching Polynomial*][GodsilGutman1981]
* [O. J. Heilmann and E. H. Lieb, *Theory of Monomer-Dimer Systems*][HeilmannLieb1972]
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

namespace Cslib.Ramanujan

open Matrix Polynomial Finset
open scoped BigOperators

/-- **Marcus–Spielman–Srivastava signing theorem**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
every finite simple graph of maximum degree at most `d` (`2 ≤ d`) admits an edge signing
`s : Sym2 V → Bool` such that every real root of `(signedAdjMatrix G s).charpoly` is at most
`2 √(d - 1)`. -/
public theorem exists_signing_charpoly_roots_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ∃ s : Sym2 V → Bool,
      ∀ r ∈ (signedAdjMatrix G s).charpoly.roots, r ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  classical
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let extSign (s : E → Bool) (e : Sym2 V) : Bool :=
    if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
  let W (t : E → ℝ) : Polynomial ℝ :=
    ∑ s : E → Bool, Polynomial.C (∏ e : E, if s e then t e else 1 - t e) *
      (signedAdjMatrix G (extSign s)).charpoly
  let B : ℝ := 2 * Real.sqrt ((d : ℝ) - 1)
  have hW_update (t : E → ℝ) (ej : E) (τ : ℝ) :
      W (Function.update t ej τ) =
        Polynomial.C (1 - τ) * W (Function.update t ej 0) +
        Polynomial.C τ * W (Function.update t ej 1) := by
    have hprod (s : E → Bool) (r : ℝ) :
        (∏ e : E, if s e then Function.update t ej r e else 1 - Function.update t ej r e) =
          (if s ej then r else 1 - r) *
            ∏ e ∈ Finset.univ.erase ej, if s e then t e else 1 - t e := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ej), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun e he => by
        simp [Function.update_of_ne (Finset.mem_erase.mp he).1])
    simp only [W, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add, hprod, hprod, hprod]
    cases s ej <;> simp
  have hwalk (U : Finset E) : ∀ t : E → ℝ, (∀ e, 0 ≤ t e ∧ t e ≤ 1) →
      (∀ e ∉ U, t e = 0 ∨ t e = 1) → (∀ r ∈ (W t).roots, r ≤ B) →
      ∃ t' : E → ℝ, (∀ e, t' e = 0 ∨ t' e = 1) ∧ ∀ r ∈ (W t').roots, r ≤ B := by
    induction U using Finset.induction_on with
    | empty => exact fun t _ hbin hB => ⟨t, fun e => hbin e (Finset.notMem_empty e), hB⟩
    | @insert ej U _ ih =>
      intro t ht hbin hB
      have ht_upd {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (e : E) :
          0 ≤ Function.update t ej τ e ∧ Function.update t ej τ e ≤ 1 := by
        by_cases he : e = ej <;> simp [Function.update, he, h0, h1, ht e]
      have hcard {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :=
        weighted_signedAdj_charpoly_roots_card G (Function.update t ej τ)
          (fun e => (ht_upd h0 h1 e).1) (fun e => (ht_upd h0 h1 e).2)
      have hstep {b : ℝ} (hb : b = 0 ∨ b = 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :=
        ih (Function.update t ej b) (ht_upd hb0 hb1) fun e heU => by
          by_cases he : e = ej
          · exact he ▸ by simpa using hb
          · exact Function.update_of_ne he b t ▸ hbin e (by simp [he, heU])
      exact (exists_roots_le_of_convex_splits (hcard le_rfl zero_le_one).1
        (hcard zero_le_one le_rfl).1 (hcard le_rfl zero_le_one).2.1
        (hcard zero_le_one le_rfl).2.1
        (fun τ h0 h1 => (hW_update t ej τ).symm ▸ (hcard h0 h1).2.2)
        (ht ej).1 (ht ej).2
        (by rwa [← hW_update t ej (t ej), Function.update_eq_self])).elim
        (hstep (Or.inl rfl) le_rfl zero_le_one) (hstep (Or.inr rfl) zero_le_one le_rfl)
  have hhalf_eq : W (fun _ => 1 / 2) = matchingPoly G := by
    have hprod (s : E → Bool) : (∏ e : E, if s e then (1 / 2 : ℝ) else 1 - 1 / 2) =
        (1 / 2 : ℝ) ^ G.edgeFinset.card := by
      rw [Finset.prod_congr rfl fun e _ =>
        show (if s e then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 by cases s e <;> norm_num]
      simp [E]
    simpa only [W, hprod, ← Finset.mul_sum] using expected_charpoly_signedAdj_eq_matchingPoly G
  obtain ⟨t, ht_bin, ht_B⟩ := hwalk Finset.univ (fun _ => 1 / 2)
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ h => absurd (Finset.mem_univ _) h) fun r hr => by
      rw [hhalf_eq] at hr
      by_contra hgt
      have hpos := matchingPoly_pos_of_two_mul_sqrt_le G hd2 hdeg (not_le.mp hgt).le
      have hroot : (matchingPoly G).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      linarith
  let s₀ : E → Bool := fun e => decide (t e = 1)
  refine ⟨extSign s₀, ?_⟩
  rwa [show W t = (signedAdjMatrix G (extSign s₀)).charpoly by
    simp only [W]
    rw [Finset.sum_eq_single_of_mem s₀ (Finset.mem_univ _) fun s _ hne => by
      obtain ⟨e, he⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by
        rcases ht_bin e with h | h <;> cases hs : s e <;> simp_all [s₀]), map_zero, zero_mul],
      Finset.prod_eq_one fun e _ => by rcases ht_bin e with h | h <;> simp [s₀, h],
      map_one, one_mul]] at ht_B

/-- **Ramanujan 2-lift preservation**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
if `G` is a `d`-regular bipartite Ramanujan graph (`2 ≤ d`), then there exists an edge signing
`s : Sym2 V → Bool` such that its 2-lift `twoLift G s` is also `d`-regular bipartite Ramanujan. -/
public theorem isRamanujanBipartite_twoLift {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hR : IsRamanujanBipartite G d) :
    ∃ s : Sym2 V → Bool, ∀ [DecidableRel (twoLift G s).Adj],
      IsRamanujanBipartite (twoLift G s) d := by
  classical
  obtain ⟨hreg, c, hquad⟩ := hR
  obtain ⟨s, hs⟩ := exists_signing_charpoly_roots_le G hd2 fun v => (hreg v).le
  refine ⟨s, fun {_} => twoLift_bipartite_rayleigh_bound G hreg c hquad s
    (abs_dotProduct_mulVec_le_of_charpoly_roots (signedAdjMatrix_isSymm G s) fun r hr =>
      abs_le.mpr ⟨by linarith [hs (-r) (neg_mem_roots_signedAdj_of_coloring G s c hr)], hs r hr⟩)⟩

/-- `K_{d, d}` is `d`-regular bipartite Ramanujan for every `d : ℕ`. -/
private theorem isRamanujanBipartite_completeBipartite (d : ℕ) :
    ∀ [DecidableRel (completeBipartiteGraph (Fin d) (Fin d)).Adj],
      IsRamanujanBipartite (completeBipartiteGraph (Fin d) (Fin d)) d := by
  intro _
  have hreg : (completeBipartiteGraph (Fin d) (Fin d)).IsRegularOfDegree d := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases u with
    | inl i =>
      rw [show (completeBipartiteGraph (Fin d) (Fin d)).neighborFinset (Sum.inl i) =
          Finset.univ.image Sum.inr from Finset.ext fun v => by
            cases v <;> simp [SimpleGraph.mem_neighborFinset],
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    | inr i =>
      rw [show (completeBipartiteGraph (Fin d) (Fin d)).neighborFinset (Sum.inr i) =
          Finset.univ.image Sum.inl from Finset.ext fun v => by
            cases v <;> simp [SimpleGraph.mem_neighborFinset],
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨hreg, SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin d) (Fin d), fun f hf1 hf2 => ?_⟩
  have h1 : (∑ i : Fin d, f (Sum.inl i)) + (∑ i : Fin d, f (Sum.inr i)) = 0 := by
    simpa [Fintype.sum_sum_type] using hf1
  have h2 : -(∑ i : Fin d, f (Sum.inl i)) + (∑ i : Fin d, f (Sum.inr i)) = 0 := by
    have h : ∑ u : Fin d ⊕ Fin d, (if u.isRight then (1 : ℝ) else -1) * f u = 0 := hf2
    simpa [Fintype.sum_sum_type, Finset.sum_neg_distrib] using h
  rw [show (completeBipartiteGraph (Fin d) (Fin d)).adjMatrix ℝ *ᵥ f = 0 by
      ext u
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.zero_apply,
        Fintype.sum_sum_type]
      cases u <;> simp <;> linarith,
    dotProduct_zero, abs_zero]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- Transport `IsRamanujanBipartite` along a vertex bijection `e : V ≃ W`. -/
private theorem isRamanujanBipartite_map {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W)
    {d : ℕ} (hR : IsRamanujanBipartite G d) :
    ∀ [DecidableRel (G.map e.toEmbedding).Adj], IsRamanujanBipartite (G.map e.toEmbedding) d := by
  classical
  intro _
  obtain ⟨hreg, c, hquad⟩ := hR
  have hadj_iff (u v : W) : (G.map e.toEmbedding).Adj u v ↔ G.Adj (e.symm u) (e.symm v) := by
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, _, hab, ha, hb⟩ => by simpa [← ha, ← hb] using hab,
      fun h => ⟨e.symm u, e.symm v, h, e.apply_symm_apply u, e.apply_symm_apply v⟩⟩
  refine ⟨fun w => by
      rw [← e.apply_symm_apply w, ← Equiv.toEmbedding_apply, SimpleGraph.degree_map_apply,
        hreg (e.symm w)],
    SimpleGraph.Coloring.mk (fun w => c (e.symm w)) fun h => c.valid ((hadj_iff _ _).mp h),
    fun f hf1 hf2 => ?_⟩
  let g : V → ℝ := f ∘ e
  have hqf : f ⬝ᵥ ((G.map e.toEmbedding).adjMatrix ℝ *ᵥ f) = g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) := by
    refine (Fintype.sum_equiv e _ _ fun v => ?_).symm
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, g, Function.comp_apply]
    exact congrArg _ (Fintype.sum_equiv e _ _ fun v' => by
      simp only [show (G.map e.toEmbedding).Adj (e v) (e v') ↔ G.Adj v v' by
        simpa using hadj_iff (e v) (e v')])
  rw [hqf, show f ⬝ᵥ f = g ⬝ᵥ g from
    (Fintype.sum_equiv e (fun v => g v * g v) (fun w => f w * f w) fun _ => rfl).symm]
  exact hquad g ((Fintype.sum_equiv e g f fun _ => rfl).trans hf1)
    ((Fintype.sum_equiv e _ _ fun v => by
      change (if c v then (1 : ℝ) else -1) * f (e v) =
        (if c (e.symm (e v)) then (1 : ℝ) else -1) * f (e v)
      simp).trans hf2)

/-- **Marcus–Spielman–Srivastava Ramanujan existence theorem**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
for every degree `d ≥ 3` and every `k : ℕ`, there exists a connected, `d`-regular bipartite
Ramanujan simple graph `G` on `2 ^ (k + 1) * d` vertices. -/
public theorem exists_bipartite_ramanujan_family {d : ℕ} (hd3 : 3 ≤ d) (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * d))) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsRamanujanBipartite G d := by
  classical
  have hiter : ∀ k : ℕ, ∃ (G : SimpleGraph (Fin (2 ^ (k + 1) * d))) (_ : DecidableRel G.Adj),
      IsRamanujanBipartite G d := fun k => by
    induction k with
    | zero =>
      let e : (Fin d ⊕ Fin d) ≃ Fin (2 ^ (0 + 1) * d) :=
        (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sum, two_mul]))
      exact ⟨(completeBipartiteGraph (Fin d) (Fin d)).map e.toEmbedding, inferInstance,
        isRamanujanBipartite_map _ e (isRamanujanBipartite_completeBipartite d)⟩
    | succ j ih =>
      obtain ⟨G, _, hR⟩ := ih
      obtain ⟨s, hs⟩ := isRamanujanBipartite_twoLift G (by omega) hR
      let e : (Fin (2 ^ (j + 1) * d) × Fin 2) ≃ Fin (2 ^ (j + 2) * d) :=
        (Fintype.equivFin _).trans (finCongr (by
          simp [Fintype.card_prod, pow_succ]
          ring))
      exact ⟨(twoLift G s).map e.toEmbedding, inferInstance,
        isRamanujanBipartite_map (twoLift G s) e hs⟩
  obtain ⟨G, _, hR⟩ := hiter k
  have : Nonempty (Fin (2 ^ (k + 1) * d)) :=
    Fin.pos_iff_nonempty.mp (mul_pos (pow_pos (by norm_num) _) (by omega))
  exact ⟨G, inferInstance, connected_of_isRamanujanBipartite G hd3 hR, hR⟩

end Cslib.Ramanujan
