/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.StandardMonomials
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphPigeonholeSize
public import CslibFrontier.Logics.Propositional.Pigeonhole.Graph
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.LinarithCast

/-!
# Sparsification and depth-four semantic PC lower bounds for `PHP^{2n}_n`

Lemma 7.13 and Theorem 7.14 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (not peer reviewed).

Given a semantic `ΣΠΣΠ`-PC refutation `π` of the complete weak pigeonhole principle
`PHP^{2n}_n` (`Cslib.Logic.PL.CNF.pigeonhole (2 * n) n`), we measure its size by the two
quantities:

* `(topProductTerms π).ncard`, the number of distinct non-zero functions computed by top product
  gates (`Cslib.Logic.PL.SemanticPC.topProductTerms`); and
* `(bottomMonomials π).ncard`, the number of distinct multilinear monomials occurring with non-zero
  coefficient in the bottom `ΣΠ` gates of `π` (`Cslib.Logic.PL.SemanticPC.bottomMonomials`).

Setting all variables outside a random sparse bipartite graph `G ~ bipartiteRandomGraph (2 * n) n p`
with `p = Δ / n` and `Δ = ⌈24 ln (2 n)⌉` to `false` restricts `π` to a semantic `ΣΠΣΠ`-PC
refutation of `PHP(G)` (`restrictSigmaPiSigmaPi`, `isSemanticRefutation_restrictSigmaPiSigmaPi`)
without increasing the number of top product terms (`ncard_topProductTerms_restrict_le`). Each
monomial of degree strictly greater than `w` survives with probability at most `(Δ / n) ^ (w + 1)`
(`prob_forall_edge_of_finset`), so a union bound with Lemma 7.4
(`prob_not_isSparseBoundaryExpander_le`) gives **Lemma 7.13** (`prob_sparsification_ge` and
`exists_sparse_expander_and_lowDegree`): with probability at least
`1 - (bottomMonomials π).ncard * (Δ / n) ^ (w + 1) - 1 / (2 n)`, the sampled graph `G` is a sparse
boundary expander and every bottom gate of the restricted refutation has degree at most `w`.

Combining Lemma 7.13 with the explicit form of Theorem 7.5
(`exp_le_ncard_topProductTerms_graphPigeonhole`) yields **Theorem 7.14**
(`eventually_exp_le_max_sigmaPiSigmaPi_pigeonhole`): for every `0 < γ < 1` and all sufficiently
large `n`, every semantic `ΣΠΣΠ`-PC refutation `π` of `PHP^{2n}_n` satisfies
`max (topProductTerms π).ncard (bottomMonomials π).ncard ≥ exp (γ (ln n) ^ 2 / ln ln n)`.

## Implementation notes

* **Bottom monomial count vs. circuit DAG size.** In TR26-316, lines are depth-four `ΣΠΣΠ`
  circuits (DAGs) with total circuit size `size(π)` / `|π|_4` / `M` counting DAG vertices
  (including the monomials in bottom `ΣΠ` gates, while reserving `S(π)` for distinct non-zero top
  product terms). Here, matching `SigmaPiSigmaPiSize.lean`, a `ΣΠΣΠ` circuit records each bottom
  gate by the Boolean function `(V → Bool) → ZMod 2` it computes rather than a DAG syntax tree, and
  `max (topProductTerms π).ncard (bottomMonomials π).ncard` counts the distinct top product terms
  and distinct multilinear bottom monomials. Any `ΣΠΣΠ` circuit DAG whose bottom `Π` gates are
  products of variables (monomials) computing those bottom gates has size at least this maximum;
  arbitrary circuit DAGs or bottom gates allowing negated literals can represent a `2 ^ k`-monomial
  polynomial in `O(k)` size and are not covered by this count alone.
* **Sharper exponent range.** In TR26-316, the printed statement of Theorem 7.5 on p. 53 has linear
  base `w Δ (C₀ Δ) ^ w`, whereas the estimates at the end of its proof on p. 54 and the invocation
  in Theorem 7.14 on p. 59 use the weaker square base `w Δ (C₀ Δ ^ 2) ^ w` (yielding `0 < γ < 1/2`).
  Because `exp_le_ncard_topProductTerms_graphPigeonhole` proves the linear-base bound
  `n / (2048 w (4096 Δ) ^ w)` (matching p. 53 and dropping the outer `Δ` factor), Theorem 7.14 here
  holds for every `0 < γ < 1` (strictly covering p. 59's `0 < γ < 1 / 2`).

## Main definitions

* `Cslib.Logic.PL.SemanticPC.bottomMonomials`: distinct multilinear monomials occurring in the
  bottom gates of a family of `ΣΠΣΠ` circuits.
* `Cslib.Logic.PL.SemanticPC.restrictSigmaPiSigmaPi`: restricting a `ΣΠΣΠ` circuit on
  `Fin m × Fin n` to the edges of a bipartite graph `G` by setting non-edges to `false`.

## Main results

* `Cslib.Logic.PL.SemanticPC.isSemanticRefutation_restrictSigmaPiSigmaPi`: restricting a semantic
  `ΣΠΣΠ`-PC refutation of `PHP^m_n` to `G` yields a semantic `ΣΠΣΠ`-PC refutation of `PHP(G)`.
* `Cslib.Logic.PL.SemanticPC.prob_sparsification_ge`,
  `Cslib.Logic.PL.SemanticPC.exists_sparse_expander_and_lowDegree`,
  `Cslib.Logic.PL.SemanticPC.eventually_exists_sparse_expander_and_lowDegree`: **Lemma 7.13**
  (sparsification to a boundary expander killing all bottom monomials of degree `> w`).
* `Cslib.Logic.PL.SemanticPC.eventually_exp_le_max_sigmaPiSigmaPi_pigeonhole`: **Theorem 7.14**
  (quasi-polynomial lower bound for semantic `ΣΠΣΠ`-PC refutations of `PHP^{2n}_n`).

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Lemma 7.13 (p. 58) and
  Theorem 7.14 (p. 59)
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Filter Cslib.BitString Cslib.Logic.PL.PC Cslib.Probability.PMF

/-! ### Bottom monomials and graph restrictions of `ΣΠΣΠ` circuits -/

/-- The distinct squarefree monomials occurring with non-zero coefficient in the bottom gates of a
family `π` of `ΣΠΣΠ` circuits over `V`. -/
@[expose] noncomputable def bottomMonomials {V ι : Type*} [Fintype V]
    (π : ι → SigmaPiSigmaPi V) : Set (Finset V) :=
  {S | ∃ i, ∃ T ∈ π i, ∃ p ∈ T, (monomialBasis (ZMod 2) V).repr p S ≠ 0}

/-- Restrict a `ΣΠΣΠ` circuit on `Fin m × Fin n` to the edges of `G` by setting non-edges to
`false`. -/
@[expose] def restrictSigmaPiSigmaPi {m n : ℕ} (G : Fin m → Fin n → Bool)
    (g : SigmaPiSigmaPi (Fin m × Fin n)) :
    SigmaPiSigmaPi {e : Fin m × Fin n // G e.fst e.snd = true} :=
  pullbackSigmaPiSigmaPi (CNF.extendByFalse G) g

/-- Evaluating `restrictSigmaPiSigmaPi G g` on `σ` agrees with evaluating `g` on
`CNF.extendByFalse G σ`. -/
theorem eval_restrictSigmaPiSigmaPi {m n : ℕ} (G : Fin m → Fin n → Bool)
    (g : SigmaPiSigmaPi (Fin m × Fin n))
    (σ : {e : Fin m × Fin n // G e.fst e.snd = true} → Bool) :
    (restrictSigmaPiSigmaPi G g).eval σ = g.eval (CNF.extendByFalse G σ) :=
  eval_pullbackSigmaPiSigmaPi (CNF.extendByFalse G) g σ

/-- Restricting along `CNF.extendByFalse G` does not increase the number of distinct non-zero top
product terms. -/
theorem ncard_topProductTerms_restrict_le {m n : ℕ} (G : Fin m → Fin n → Bool) {ι : Type*}
    [Finite ι] (π : ι → SigmaPiSigmaPi (Fin m × Fin n)) :
    (topProductTerms fun j => restrictSigmaPiSigmaPi G (π j)).ncard ≤
      (topProductTerms π).ncard :=
  ncard_topProductTerms_pullback_le (CNF.extendByFalse G) π

/-- Restricting a semantic `ΣΠΣΠ`-PC refutation of `PHP^m_n` along `CNF.extendByFalse G` yields a
semantic `ΣΠΣΠ`-PC refutation of `PHP(G)`. -/
theorem isSemanticRefutation_restrictSigmaPiSigmaPi {m n t : ℕ} (G : Fin m → Fin n → Bool)
    {π : Fin t → SigmaPiSigmaPi (Fin m × Fin n)}
    (hπ : IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom _ (ZMod 2) '' {p | p ∈ (CNF.pigeonhole m n).toBoolPolys (ZMod 2)}))
        fun j => {x | (π j).eval x = 0}) :
    IsSemanticRefutation
      ((fun g => {x | g x = 0}) ''
        (evalCubeHom _ (ZMod 2) '' {p | p ∈ (CNF.graphPigeonhole G).toBoolPolys (ZMod 2)}))
      fun j => {x | (restrictSigmaPiSigmaPi G (π j)).eval x = 0} := by
  refine isSemanticRefutation_pullback id (CNF.extendByFalse G) hπ ?_
  rintro _ ⟨_, ⟨_, hp, rfl⟩, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  rcases CNF.mem_pigeonhole.1 hc with ⟨u, rfl⟩ | ⟨u, u', v, hlt, rfl⟩
  · refine Or.inl ⟨evalCubeHom _ (ZMod 2)
        (Clause.toBoolPoly (ZMod 2) (CNF.graphPigeonClause G u)),
      ⟨Clause.toBoolPoly (ZMod 2) (CNF.graphPigeonClause G u),
        List.mem_map.2 ⟨_, CNF.mem_graphPigeonhole.2 (.inl ⟨u, rfl⟩), rfl⟩, rfl⟩, ?_⟩
    ext σ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, id_eq, evalCubeHom_apply,
      Clause.eval_toBoolPoly, CNF.eval_pigeonClause_extendByFalse]
  · by_cases hG : G u v = true ∧ G u' v = true
    · refine Or.inl ⟨evalCubeHom _ (ZMod 2)
          (Clause.toBoolPoly (ZMod 2) (CNF.graphHoleClause G u u' v hG.1 hG.2)),
        ⟨Clause.toBoolPoly (ZMod 2) (CNF.graphHoleClause G u u' v hG.1 hG.2),
          List.mem_map.2 ⟨_, CNF.mem_graphPigeonhole.2
            (.inr ⟨u, u', v, hG.1, hG.2, hlt, rfl⟩), rfl⟩, rfl⟩, ?_⟩
      ext σ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, id_eq, evalCubeHom_apply,
        Clause.eval_toBoolPoly, CNF.eval_holeClause_extendByFalse, dite_eq_left hG]
    · refine Or.inr ?_
      ext σ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, id_eq, Set.mem_univ,
        evalCubeHom_apply, Clause.eval_toBoolPoly, CNF.eval_holeClause_extendByFalse,
        dite_eq_right hG, ↓reduceIte]

/-- If every monomial of degree `> w` in the support of `p` contains a non-edge of `G`, then
restricting `p` along `CNF.extendByFalse G` has degree at most `w`. -/
theorem mem_lowDegree_restrict_of_forall_not_edges {m n w : ℕ} (G : Fin m → Fin n → Bool)
    {p : (Fin m × Fin n → Bool) → ZMod 2}
    (hp : ∀ S, (monomialBasis (ZMod 2) (Fin m × Fin n)).repr p S ≠ 0 → w < #S →
      ∃ e ∈ S, G e.fst e.snd = false) :
    p ∘ CNF.extendByFalse G ∈
      lowDegree (ZMod 2) {e : Fin m × Fin n // G e.fst e.snd = true} w := by
  have hexp : p ∘ CNF.extendByFalse G =
      ∑ S : Finset (Fin m × Fin n),
        (monomialBasis (ZMod 2) (Fin m × Fin n)).repr p S •
          (monomial (ZMod 2) S ∘ CNF.extendByFalse G) := by
    funext σ
    conv_lhs => rw [Function.comp_apply, eq_sum_repr_smul_monomial p]
    simp [Finset.sum_apply]
  rw [hexp]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases hcoeff : (monomialBasis (ZMod 2) (Fin m × Fin n)).repr p S = 0
  · rw [hcoeff, zero_smul]
    exact zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    by_cases hall : ∀ e ∈ S, G e.fst e.snd = true
    · have hcard : #S ≤ w := not_lt.1 fun hlt => by
        obtain ⟨e, heS, hfalse⟩ := hp S hcoeff hlt
        exact absurd (hall e heS) (by simp [hfalse])
      let S' : Finset {e : Fin m × Fin n // G e.fst e.snd = true} :=
        univ.filter fun e => e.val ∈ S
      have hmon : monomial (ZMod 2) S ∘ CNF.extendByFalse G = monomial (ZMod 2) S' := by
        funext σ
        simp only [Function.comp_apply, monomial_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso
          apply h2
          intro e he
          have := h1 e.val (mem_filter.1 he).2
          simpa [CNF.extendByFalse, e.property] using this
        · exfalso
          apply h1
          intro e he
          have heG := hall e he
          have := h2 ⟨e, heG⟩ (mem_filter.2 ⟨mem_univ _, he⟩)
          simpa [CNF.extendByFalse, heG] using this
        · rfl
      have hS' : #S' ≤ w := by
        have hle : #S' ≤ #S := Finset.card_le_card_of_injOn Subtype.val
          (fun e he => (mem_filter.1 he).2) (fun _ _ _ _ h => Subtype.ext h)
        exact hle.trans hcard
      rw [hmon]
      exact monomial_mem_lowDegree hS'
    · have hzero : monomial (ZMod 2) S ∘ CNF.extendByFalse G = 0 := by
        funext σ
        simp only [Function.comp_apply, monomial_apply, Pi.zero_apply]
        rw [ite_eq_right]
        intro h
        apply hall
        intro e he
        have he1 := h e he
        simp only [CNF.extendByFalse] at he1
        split_ifs at he1 with hG
        exact hG
      rw [hzero]
      exact zero_mem _

/-! ### Sparsification to an expander (Lemma 7.13) -/

/-- **Lemma 7.13** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: sampling
`G ~ bipartiteRandomGraph (2 * n) n (Δ / n)` and restricting a `ΣΠΣΠ` refutation `π` along
`CNF.extendByFalse G` simultaneously produces a sparse boundary expander and reduces all bottom
gates to degree at most `w`, with probability at least
`1 - (bottomMonomials π).ncard * (Δ / n) ^ (w + 1) - 1 / (2 n)`. -/
theorem prob_sparsification_ge {n Δ w t : ℕ} (hn : 2 ≤ n) (hΔn : Δ ≤ n)
    (hΔlog : 24 * Real.log (2 * (n : ℝ)) ≤ Δ)
    (π : Fin t → SigmaPiSigmaPi (Fin (2 * n) × Fin n)) :
    let p : unitInterval := ⟨(Δ : ℝ) / n, by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hΔn) (by positivity)⟩
    1 - ((bottomMonomials π).ncard : ℝ) * ((Δ : ℝ) / n) ^ (w + 1) - 1 / (2 * (n : ℝ)) ≤
      ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
        {G | IsSparseBoundaryExpander G Δ ∧
          ∀ j, ∀ T ∈ restrictSigmaPiSigmaPi G (π j), ∀ q ∈ T,
            q ∈ lowDegree (ZMod 2) _ w}).toReal := by
  intro p
  let μ := bipartiteRandomGraph (2 * n) n p
  let Good : Set (Fin (2 * n) → Fin n → Bool) :=
    {G | IsSparseBoundaryExpander G Δ ∧
      ∀ j, ∀ T ∈ restrictSigmaPiSigmaPi G (π j), ∀ q ∈ T, q ∈ lowDegree (ZMod 2) _ w}
  let badMon : Finset (Finset (Fin (2 * n) × Fin n)) :=
    (Set.toFinite (bottomMonomials π)).toFinset.filter fun S => w < #S
  have hcompl_sub : Goodᶜ ⊆ {G | ¬ IsSparseBoundaryExpander G Δ} ∪
      ⋃ S ∈ badMon, {G | ∀ e ∈ S, G e.fst e.snd = true} := by
    intro G hG
    by_cases hExp : IsSparseBoundaryExpander G Δ
    · refine Or.inr (Set.mem_iUnion₂.2 ?_)
      by_contra hnone
      push Not at hnone
      apply hG
      refine ⟨hExp, fun j T' hT' q' hq' => ?_⟩
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      refine mem_lowDegree_restrict_of_forall_not_edges G fun S hrepr hcard => ?_
      have hSbad : S ∈ badMon :=
        mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨j, T, hT, q, hq, hrepr⟩, hcard⟩
      have hnot : ¬ ∀ e ∈ S, G e.fst e.snd = true := hnone S hSbad
      push Not at hnot
      obtain ⟨e, heS, hne⟩ := hnot
      exact ⟨e, heS, Bool.eq_false_iff.2 hne⟩
    · exact Or.inl hExp
  have hunion : (μ.toOuterMeasure Goodᶜ).toReal ≤
      (μ.toOuterMeasure {G | ¬ IsSparseBoundaryExpander G Δ}).toReal +
        (μ.toOuterMeasure (⋃ S ∈ badMon, {G | ∀ e ∈ S, G e.fst e.snd = true})).toReal :=
    toOuterMeasure_toReal_le_add μ hcompl_sub
  have hbi : (μ.toOuterMeasure (⋃ S ∈ badMon, {G | ∀ e ∈ S, G e.fst e.snd = true})).toReal ≤
      ∑ S ∈ badMon, (μ.toOuterMeasure {G | ∀ e ∈ S, G e.fst e.snd = true}).toReal :=
    toOuterMeasure_toReal_biUnion_finset_le μ badMon _
  have hmon_sum : ∑ S ∈ badMon, (μ.toOuterMeasure {G | ∀ e ∈ S, G e.fst e.snd = true}).toReal ≤
      ((bottomMonomials π).ncard : ℝ) * ((Δ : ℝ) / n) ^ (w + 1) := by
    have heach (S : Finset (Fin (2 * n) × Fin n)) (hS : S ∈ badMon) :
        (μ.toOuterMeasure {G | ∀ e ∈ S, G e.fst e.snd = true}).toReal ≤
          ((Δ : ℝ) / n) ^ (w + 1) := by
      rw [prob_forall_edge_of_finset]
      exact pow_le_pow_of_le_one p.property.1 p.property.2 (mem_filter.1 hS).2
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hle : #badMon ≤ #(Set.toFinite (bottomMonomials π)).toFinset :=
      Finset.card_filter_le _ _
    have hnc : #(Set.toFinite (bottomMonomials π)).toFinset = (bottomMonomials π).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact_mod_cast hnc ▸ hle
  have hexp_err := prob_not_isSparseBoundaryExpander_le hn hΔn hΔlog
  have hcomp := toOuterMeasure_toReal_add_compl μ Good
  linarith

/-- Existential form of **Lemma 7.13**: whenever the union-bound failure probability is strictly
less than `1`, there exists a sparse boundary expander `G` whose restriction sends every bottom
gate of `π` into `lowDegree (ZMod 2) _ w`. -/
theorem exists_sparse_expander_and_lowDegree {n Δ w t : ℕ} (hn : 2 ≤ n) (hΔn : Δ ≤ n)
    (hΔlog : 24 * Real.log (2 * (n : ℝ)) ≤ Δ)
    (π : Fin t → SigmaPiSigmaPi (Fin (2 * n) × Fin n))
    (hsmall : ((bottomMonomials π).ncard : ℝ) * ((Δ : ℝ) / n) ^ (w + 1) + 1 / (2 * (n : ℝ)) < 1) :
    ∃ G : Fin (2 * n) → Fin n → Bool, IsSparseBoundaryExpander G Δ ∧
      ∀ j, ∀ T ∈ restrictSigmaPiSigmaPi G (π j), ∀ q ∈ T, q ∈ lowDegree (ZMod 2) _ w := by
  let p : unitInterval := ⟨(Δ : ℝ) / n, by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hΔn) (by positivity)⟩
  have hpos : 0 < ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
      {G | IsSparseBoundaryExpander G Δ ∧
        ∀ j, ∀ T ∈ restrictSigmaPiSigmaPi G (π j), ∀ q ∈ T,
          q ∈ lowDegree (ZMod 2) _ w}).toReal := by
    have hge := prob_sparsification_ge (w := w) hn hΔn hΔlog π
    linarith
  obtain ⟨G, hG, -⟩ := (toOuterMeasure_toReal_pos_iff _ _).1 hpos
  exact ⟨G, hG⟩

/-! ### Asymptotic bounds for Theorem 7.14 -/

private theorem eventually_const_le_mul_log {C c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C ≤ c * Real.log (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ => c * Real.log (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  exact hlog.eventually (eventually_ge_atTop C)

private theorem eventually_const_le_mul_log_log {C c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C ≤ c * Real.log (Real.log (n : ℝ)) := by
  have hll : Tendsto (fun n : ℕ => c * Real.log (Real.log (n : ℝ))) atTop atTop :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc
  exact hll.eventually (eventually_ge_atTop C)

private theorem eventually_ceil_log_le_mul_log :
    ∀ᶠ n : ℕ in atTop, (⌈24 * Real.log (2 * (n : ℝ))⌉₊ : ℝ) ≤ 49 * Real.log (n : ℝ) := by
  filter_upwards [eventually_const_le_mul_log (C := 1) zero_lt_one, eventually_ge_atTop 2]
    with n h1 h2
  have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by cast_linarith [h2]
  have h2n : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast h2]
  have hlog : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    have := Real.log_le_log (by positivity) h2n
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 * Real.log (2 * (n : ℝ)) by
    exact mul_nonneg (by norm_num) (Real.log_nonneg hn1))
  linarith

private theorem eventually_wphp_params {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop,
      let ε := (1 - γ) / 2
      let Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
      let w := ⌊(1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌋₊
      2 ≤ n ∧ 0 < Real.log (n : ℝ) ∧ 1 ≤ Real.log (Real.log (n : ℝ)) ∧
        Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) ∧
        (0 : ℝ) < Δ ∧ (Δ : ℝ) ≤ 49 * Real.log (n : ℝ) ∧
        1 ≤ w ∧ w ≤ Δ ∧ (w : ℝ) ≤ Real.log (n : ℝ) ∧
        (w : ℝ) ≤ (1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  set ε := (1 - γ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have h1ε : 0 < 1 - ε := by rw [hε]; linarith
  have h1ε : 0 < 1 - ε := by rw [hε]; linarith
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ceil_log_le_mul_log,
    eventually_const_le_mul_log_log (C := 1) zero_lt_one,
    hlog_atTop.eventually (Real.eventually_log_le_mul_rpow zero_lt_one h1ε),
    eventually_ge_atTop 2] with n hΔ49 hll1 hll_w hn2
  dsimp only
  rw [Real.rpow_one] at hll_w
  set Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
  set w := ⌊(1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌋₊
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by cast_linarith [hn2])
  have hlllog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hΔ_pos : (0 : ℝ) < Δ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.log_pos (by cast_linarith [hn2]))) (Nat.le_ceil _)
  have hw_le : (w : ℝ) ≤ (1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
    Nat.floor_le (by positivity)
  have hw_log : (w : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 := hw_le.trans (div_le_self (by positivity) (by linarith))
    nlinarith [hε0, hlog_pos]
  have hwΔ : w ≤ Δ := by
    have h2 : Real.log (n : ℝ) ≤ 24 * Real.log (2 * (n : ℝ)) := by
      have := Real.log_le_log (by positivity) (show (n : ℝ) ≤ 2 * (n : ℝ) by linarith)
      linarith
    have h3 : (w : ℝ) ≤ Δ := hw_log.trans (h2.trans (Nat.le_ceil _))
    exact_mod_cast h3
  refine ⟨hn2, hlog_pos, by linarith, by linarith, hΔ_pos, hΔ49,
    Nat.le_floor (by rw [Nat.cast_one, one_le_div hll_pos]; linarith), hwΔ, hw_log, hw_le⟩

private theorem eventually_sparsification_factor_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop,
      let ε := (1 - γ) / 2
      let Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
      let w := ⌊(1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌋₊
      Real.exp (γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) *
        ((Δ : ℝ) / n) ^ (w + 1) ≤ 1 / 2 := by
  set ε := (1 - γ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have h1ε : 0 < 1 - ε := by rw [hε]; linarith
  have h1ε2 : 0 ≤ 1 - ε / 2 := by rw [hε]; linarith
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_wphp_params hγ0 hγ1,
    eventually_const_le_mul_log (C := Real.log 49) (show 0 < ε / 4 by positivity),
    hlog_atTop.eventually
      (Real.eventually_log_le_mul_rpow zero_lt_one (show 0 < ε / 4 by positivity)),
    eventually_const_le_mul_log (C := Real.log 2) (show 0 < ε / 2 by positivity)]
    with n hp h49 hllε hlog2
  rw [Real.rpow_one] at hllε
  obtain ⟨hn2, hlog_pos, hll1, hlllog, hΔ_pos, hΔ49, -, -, -, -⟩ := hp
  dsimp only
  set Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
  set w := ⌊(1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌋₊
  have hlogΔ : Real.log (Δ : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log hΔ_pos hΔ49
    rw [Real.log_mul (by norm_num) hlog_pos.ne'] at h1
    linarith
  have hprod : ((1 - ε) * (1 - ε / 2)) * ((Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) ≤
      ((w : ℝ) + 1) * (Real.log (n : ℝ) - Real.log (Δ : ℝ)) :=
    (mul_le_mul (show (1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (w : ℝ) + 1 from
      (Nat.lt_floor_add_one _).le)
      (by linarith : (1 - ε / 2) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (Δ : ℝ))
      (mul_nonneg h1ε2 hlog_pos.le) (by positivity)).trans_eq' (by ring)
  have hfrac : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) :=
    (le_div_iff₀ (by linarith)).2 (by nlinarith [hlllog, hlog_pos])
  have hgap : Real.log 2 ≤ ((w : ℝ) + 1) * (Real.log (n : ℝ) - Real.log (Δ : ℝ)) -
      γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) := by
    have hγeq : (1 - ε) * (1 - ε / 2) - γ = ε / 2 + ε ^ 2 / 2 := by rw [hε]; ring
    rw [mul_div_assoc]
    nlinarith [hprod, hγeq, show 0 ≤ (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) by
      positivity, hfrac, hlog2]
  rw [show ((Δ : ℝ) / n) ^ (w + 1) =
        Real.exp (-(((w : ℝ) + 1) * (Real.log (n : ℝ) - Real.log (Δ : ℝ)))) by
      rw [show -(((w : ℝ) + 1) * (Real.log (n : ℝ) - Real.log (Δ : ℝ))) =
          ((w + 1 : ℕ) : ℝ) * Real.log ((Δ : ℝ) / n) by
        rw [Real.log_div hΔ_pos.ne' (by positivity), Nat.cast_add, Nat.cast_one]; ring]
      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)],
    ← Real.exp_add]
  exact (Real.exp_le_exp.2 (show γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) +
      -(((w : ℝ) + 1) * (Real.log (n : ℝ) - Real.log (Δ : ℝ))) ≤ -Real.log 2 by linarith)).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])

private theorem eventually_graph_lower_ge_target {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop,
      let ε := (1 - γ) / 2
      let Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
      let w := ⌊(1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌋₊
      Real.exp (γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) ≤
        (1 / 4 : ℝ) * Real.exp ((n : ℝ) / (2048 * (w : ℝ) * (4096 * (Δ : ℝ)) ^ w)) := by
  set ε := (1 - γ) / 2
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have h1ε : 0 < 1 - ε := by dsimp only [ε]; linarith
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_wphp_params hγ0 hγ1,
    eventually_const_le_mul_log_log (C := Real.log 200704) (show 0 < ε / 2 by positivity),
    eventually_const_le_mul_log (C := Real.log 2048) (show 0 < ε / 8 by positivity),
    hlog_atTop.eventually
      (Real.eventually_log_le_mul_rpow zero_lt_one (show 0 < ε / 8 by positivity)),
    tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_mul_log_rpow_le_rpow 4 2 (show 0 < ε / 4 by positivity)),
    ((tendsto_rpow_atTop (show 0 < ε / 4 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 * Real.log 4))]
    with n hp h4096 h2048 hll8 hlog_sq hrpow4
  rw [Real.rpow_one] at hll8
  rw [Real.rpow_two] at hlog_sq
  obtain ⟨hn2, hlog_pos, hll1, -, hΔ_pos, hΔ49, hw1, -, hw_log, hw_le⟩ := hp
  dsimp only [Function.comp_apply] at hrpow4 ⊢
  set Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
  set w := ⌊(1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌋₊
  have hn_pos : (0 : ℝ) < n := by positivity
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hw_pos : (0 : ℝ) < w := by positivity
  have hlog_4096Δ : Real.log (4096 * (Δ : ℝ)) ≤ (1 + ε / 2) * Real.log (Real.log (n : ℝ)) := by
    have h2 := Real.log_le_log (by positivity) (by linarith : 4096 * (Δ : ℝ) ≤ 200704 * Real.log n)
    rw [Real.log_mul (by norm_num) hlog_pos.ne'] at h2
    linarith [h2, h4096]
  have hlog_2048w : Real.log (2048 * (w : ℝ)) ≤ (ε / 4) * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hw_log (by norm_num : (0 : ℝ) ≤ 2048))
    rw [Real.log_mul (by norm_num) hlog_pos.ne'] at h1
    linarith
  have hw_term : (w : ℝ) * Real.log (4096 * (Δ : ℝ)) ≤ (1 - ε / 2) * Real.log (n : ℝ) := by
    have hΔ1 : (1 : ℝ) ≤ Δ := Nat.one_le_cast.2 (Nat.cast_pos.1 hΔ_pos)
    have h1 := mul_le_mul hw_le hlog_4096Δ (Real.log_nonneg (by linarith)) (by positivity)
    rw [show (1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) *
        ((1 + ε / 2) * Real.log (Real.log (n : ℝ))) = ((1 - ε) * (1 + ε / 2)) * Real.log n by
      field_simp [hll_pos.ne']] at h1
    nlinarith [hε0, hlog_pos]
  have hquot : (n : ℝ) ^ (ε / 4) ≤ (n : ℝ) / (2048 * (w : ℝ) * (4096 * (Δ : ℝ)) ^ w) := by
    have hdenom : 2048 * (w : ℝ) * (4096 * (Δ : ℝ)) ^ w ≤ (n : ℝ) ^ (1 - ε / 4) := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log (show (0 : ℝ) < 2048 * (w : ℝ) *
        (4096 * (Δ : ℝ)) ^ w by positivity)]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      linarith
    rw [show (n : ℝ) ^ (ε / 4) = (n : ℝ) / (n : ℝ) ^ (1 - ε / 4) by
      rw [eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos,
        add_sub_cancel, Real.rpow_one]]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
  have hγq : γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 2 :=
    (div_le_self (by positivity) hll1).trans (by nlinarith)
  rw [show Real.exp (γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) =
      (1 / 4 : ℝ) * Real.exp (Real.log 4 +
        γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (le_trans (by linarith [hγq, hlog_sq, hrpow4, Real.rpow_nonneg hn_pos.le (ε / 4)]) hquot))
    (by norm_num)

/-! ### Main lower bound for semantic `ΣΠΣΠ`-PC on `PHP^{2n}_n` (Theorem 7.14) -/

/-- Asymptotic form of **Lemma 7.13** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]:
for every `0 < γ < 1` and all sufficiently large `n`, setting `ε = (1 - γ) / 2`,
`Δ = ⌈24 ln (2 n)⌉`, and `w = ⌊(1 - ε) ln n / ln ln n⌋`, any family `π` of `ΣΠΣΠ` circuits with
fewer than `exp (γ (ln n) ^ 2 / ln ln n)` distinct bottom monomials admits a sparse boundary
expander `G` whose restriction sends every bottom gate of `π` into `lowDegree (ZMod 2) _ w`. -/
theorem eventually_exists_sparse_expander_and_lowDegree {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop,
      let ε := (1 - γ) / 2
      let Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
      let w := ⌊(1 - ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))⌋₊
      ∀ (t : ℕ) (π : Fin t → SigmaPiSigmaPi (Fin (2 * n) × Fin n)),
        ((bottomMonomials π).ncard : ℝ) <
          Real.exp (γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) →
        ∃ G : Fin (2 * n) → Fin n → Bool, IsSparseBoundaryExpander G Δ ∧
          ∀ j, ∀ T ∈ restrictSigmaPiSigmaPi G (π j), ∀ q ∈ T,
            q ∈ lowDegree (ZMod 2) _ w := by
  set ε := (1 - γ) / 2
  filter_upwards [eventually_mul_ceil_log_le 1, eventually_wphp_params hγ0 hγ1,
    eventually_sparsification_factor_le hγ0 hγ1] with n hΔn hp hsp
  obtain ⟨hn2, -, -, -, hΔ_pos, -, -, -, -, -⟩ := hp
  dsimp only at hsp ⊢
  intro t π hbot_lt
  have h1 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hbot_lt (by positivity)) hsp
  have h2 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by cast_linarith [hn2])
  exact exists_sparse_expander_and_lowDegree hn2 (by omega) (Nat.le_ceil _) π (by linarith)

/-- **Theorem 7.14** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: for every fixed
`0 < γ < 1` (strictly covering `0 < γ < 1 / 2`) and all sufficiently large `n`, every semantic
`ΣΠΣΠ`-PC refutation `π` of the weak pigeonhole principle `PHP^{2n}_n` satisfies
`exp (γ (ln n) ^ 2 / ln ln n) ≤ max (topProductTerms π).ncard (bottomMonomials π).ncard`. -/
theorem eventually_exp_le_max_sigmaPiSigmaPi_pigeonhole {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (t : ℕ) (π : Fin t → SigmaPiSigmaPi (Fin (2 * n) × Fin n)),
        IsSemanticRefutation
          ((fun g => {x | g x = 0}) ''
            (evalCubeHom _ (ZMod 2) '' {p | p ∈ (CNF.pigeonhole (2 * n) n).toBoolPolys (ZMod 2)}))
          (fun j => {x | (π j).eval x = 0}) →
        Real.exp (γ * (Real.log (n : ℝ)) ^ 2 / Real.log (Real.log (n : ℝ))) ≤
          ((max (topProductTerms π).ncard (bottomMonomials π).ncard : ℕ) : ℝ) := by
  filter_upwards [eventually_mul_ceil_log_le 512, eventually_wphp_params hγ0 hγ1,
    eventually_exists_sparse_expander_and_lowDegree hγ0 hγ1,
    eventually_graph_lower_ge_target hγ0 hγ1] with n hΔn hp hex hgl
  obtain ⟨-, -, -, -, -, -, hw1, hwΔ, -, -⟩ := hp
  dsimp only at hex hgl
  intro t π hπ
  by_contra! hlt
  have hbot_lt : ((bottomMonomials π).ncard : ℝ) < _ :=
    lt_of_le_of_lt (Nat.cast_le.2 (le_max_right _ _)) hlt
  have htop_lt : ((topProductTerms π).ncard : ℝ) < _ :=
    lt_of_le_of_lt (Nat.cast_le.2 (le_max_left _ _)) hlt
  obtain ⟨G, hG, hlow⟩ := hex t π hbot_lt
  have hlb := exp_le_ncard_topProductTerms_graphPigeonhole hG hΔn (Nat.le_ceil _) hw1 (by omega)
    hlow (isSemanticRefutation_restrictSigmaPiSigmaPi G hπ)
  have hrest : ((topProductTerms fun j => restrictSigmaPiSigmaPi G (π j)).ncard : ℝ) ≤
      (topProductTerms π).ncard := Nat.cast_le.2 (ncard_topProductTerms_restrict_le G π)
  linarith [hgl, hlb, hrest, htop_lt]

/-! ### Non-vacuity witness -/

/-- Restricting a degree-2 monomial along a graph that drops edge `(1, 0)` kills it into
`lowDegree (ZMod 2) _ 1`. -/
private example :
    let G : Fin 2 → Fin 1 → Bool := fun u _ => decide (u = 0)
    let p : (Fin 2 × Fin 1 → Bool) → ZMod 2 :=
      monomial (ZMod 2) ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 1))
    p ∘ CNF.extendByFalse G ∈ lowDegree (ZMod 2) {e : Fin 2 × Fin 1 // G e.fst e.snd = true} 1 := by
  intro G p
  refine mem_lowDegree_restrict_of_forall_not_edges G fun S hrepr _ => ?_
  have hS : S = {(0, 0), (1, 0)} := by
    by_contra hne
    apply hrepr
    dsimp only [p]
    rw [← monomialBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right hne]
  subst hS
  exact ⟨(1, 0), by simp, by simp [G]⟩

end Cslib.Logic.PL.SemanticPC
