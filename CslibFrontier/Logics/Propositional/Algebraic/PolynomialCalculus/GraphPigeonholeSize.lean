/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.StandardMonomials
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaPiSize
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.WeakPigeonholeExpander
public import CslibFrontier.Logics.Propositional.Pigeonhole.Graph
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionRank
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Size of semantic `ΣΠΣΠ[w]` refutations of the graph pigeonhole principle

Theorem 7.5 of the ECCC preprint TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
establishes an exponential lower bound on the number of top product terms `S(π)` of any semantic
`ΣΠΣΠ[w]`-PC refutation of the graph pigeonhole formula `PHP(G)`
(`Cslib.Logic.PL.CNF.graphPigeonhole`) when `G` satisfies the boundary-expansion and degree bounds
of Lemma 7.4 (`Cslib.Logic.PL.SemanticPC.IsSparseBoundaryExpander`).

To apply the `n`-division size-from-rank bound (Theorem 4.5,
`Cslib.Logic.PL.SemanticPC.finrank_range_le_exp_mul_ncard_topProductClasses`) together with the
expansion-operator rank bound (Theorem 5.4,
`Cslib.Logic.PL.PC.ClusteredAxioms.le_finrank_range_expansionOperator`), each hole `v : Fin n` is
padded to a right cluster `{v} × Fin (4 Δ)` of size `h = 4 Δ`, embedding the at most `4 Δ` edges
incident to `v` into distinct slots while keeping unused slots as dummy variables. The hole axioms
become the `n`-division background `nDivisionIdeal (Fin n) (Fin (4 Δ))`, each pigeon `u` forms a
left cluster with its single pigeon axiom of degree at most `2 Δ`, and partial transversals are
standard modulo the `n`-division ideal.

With `s = n / (4 Δ)` and `c = Δ / 4`, we have `c s / 2 = n / 32`, independent of `Δ`. Choosing
`B = ⌊n / 32⌋ - 1`, `k = ⌊n / 256⌋`, and `r = ⌊n / (256 w)⌋` yields the explicit linear-base bound
`S(π) ≥ (1 / 4) exp (n / (2048 w (4096 Δ) ^ w))`
(`Cslib.Logic.PL.SemanticPC.exp_le_ncard_topProductTerms_graphPigeonhole`). In TR26-316, the
printed statement of Theorem 7.5 on p. 53 has denominator `w Δ (C₀ Δ) ^ w`, whereas the estimates
at the end of its proof on p. 54 (and its invocation in Theorem 7.14 on p. 59) give the weaker
square-base denominator `w Δ (C₀ Δ ^ 2) ^ w` from choosing `B₀ = ⌊s / 32⌋` and `k = ⌊s / 512⌋`.
Our explicit bound drops the outer `Δ` factor and directly implies the printed p. 53 linear-base
asymptotic statement (`eventually_exp_le_ncard_topProductTerms_graphPigeonhole`, and a fortiori
the p. 54 / p. 59 square-base estimate).

## Main definitions

* `Cslib.Logic.PL.SemanticPC.pullbackSigmaPiSigmaPi`: pulling back a `ΣΠΣΠ` circuit along a map
  between Boolean cubes (shared with `WeakPigeonholeSize.lean`).
* `Cslib.Logic.PL.SemanticPC.graphPHPCluster`: clustered axiom presentation of `PHP(G)` on the
  padded `n`-division `Fin n × Fin (4 * Δ)`.

## Main results

* `Cslib.Logic.PL.PC.isStandard_nDivisionIdeal`: every partial transversal is standard
  modulo `nDivisionIdeal` under any admissible order.
* `Cslib.Logic.PL.SemanticPC.eval_pullbackSigmaPiSigmaPi`,
  `Cslib.Logic.PL.SemanticPC.ncard_topProductClasses_pullback_le`,
  `Cslib.Logic.PL.SemanticPC.ncard_topProductTerms_pullback_le`,
  `Cslib.Logic.PL.SemanticPC.isSemanticRefutation_pullback`: general pullback API for `ΣΠΣΠ`
  circuits and semantic refutations.
* `Cslib.Logic.PL.SemanticPC.finrank_range_expansionOperator_graphPHPCluster_ge`: Theorem 5.4
  expansion-operator rank lower bound instantiated for `PHP(G)`.
* `Cslib.Logic.PL.SemanticPC.exp_le_ncard_topProductTerms_graphPigeonhole`: explicit form of
  Theorem 7.5 with linear-base `(4096 Δ) ^ w` denominator (dropping the outer `Δ` factor).
* `Cslib.Logic.PL.SemanticPC.eventually_exp_le_ncard_topProductTerms_graphPigeonhole`: asymptotic
  form matching the printed p. 53 statement of Theorem 7.5 for `1 ≤ w ≤ ln n / ln ln n`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 7.2, Theorem 7.5
  (pp. 53–54)
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Module Cslib.BitString

/-- Every partial transversal (set meeting each cluster at most once) is a standard monomial modulo
the `n`-division ideal, for every admissible order. -/
theorem isStandard_nDivisionIdeal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (o : AdmissibleOrder (ι × κ))
    {S : Finset (ι × κ)} (hS : Set.InjOn Prod.fst (S : Set (ι × κ))) :
    IsStandard o (nDivisionIdeal ι κ) S := by
  classical
  intro g hg hlead
  have hPT : IsPartialTransversal S := fun a ha b hb hab => hS ha hb hab
  have hzero : nDivisionIndicator ι κ * g = 0 := nDivisionIndicator_mul_eq_zero_iff.2 hg
  have hexp : nDivisionIndicator ι κ * g =
      ∑ T : {T : Finset (ι × κ) // IsPartialTransversal T},
        (monomialBasis (ZMod 2) (ι × κ)).repr g T.val •
          (nDivisionIndicator ι κ * monomial (ZMod 2) T.val) := by
    conv_lhs => rw [eq_sum_repr_smul_monomial g]
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun T _ => mul_smul_comm _ _ _]
    symm
    calc ∑ T : {T : Finset (ι × κ) // IsPartialTransversal T},
          (monomialBasis (ZMod 2) (ι × κ)).repr g T.val •
            (nDivisionIndicator ι κ * monomial (ZMod 2) T.val)
        = ∑ T ∈ univ.filter IsPartialTransversal,
            (monomialBasis (ZMod 2) (ι × κ)).repr g T •
              (nDivisionIndicator ι κ * monomial (ZMod 2) T) :=
          (Finset.sum_subtype (univ.filter IsPartialTransversal) (fun _ => by simp)
            (fun T => (monomialBasis (ZMod 2) (ι × κ)).repr g T •
              (nDivisionIndicator ι κ * monomial (ZMod 2) T))).symm
      _ = ∑ T, (monomialBasis (ZMod 2) (ι × κ)).repr g T •
            (nDivisionIndicator ι κ * monomial (ZMod 2) T) := by
          refine Finset.sum_subset (subset_univ _) fun T _ hT => ?_
          rw [mem_filter, not_and] at hT
          have hnot : ¬ IsPartialTransversal T := hT (mem_univ T)
          have hmon : nDivisionIndicator ι κ * monomial (ZMod 2) T = 0 := by
            rw [nDivisionIndicator_mul_eq_zero_iff, mem_nDivisionIdeal_iff]
            intro x hx
            rw [monomial_apply]
            split_ifs with hall
            swap
            · rfl
            exfalso
            refine hnot fun a ha b hb hab => ?_
            rcases a with ⟨i, t⟩
            rcases b with ⟨i', t'⟩
            obtain rfl : i = i' := hab
            rw [hx i t t' (hall _ ha) (hall _ hb)]
          rw [hmon, smul_zero]
  rw [hzero] at hexp
  have hcoeff := (linearIndependent_iff'.1
    (linearIndependent_nDivisionIndicator_mul_monomial (ι := ι) (κ := κ)))
    univ (fun T => (monomialBasis (ZMod 2) (ι × κ)).repr g T.val) hexp.symm ⟨S, hPT⟩ (mem_univ _)
  exact hlead.1 hcoeff

end Cslib.Logic.PL.PC

namespace Cslib.Logic.PL.SemanticPC

open Finset Filter Module Cslib.BitString Cslib.Bipartite Cslib.Logic.PL Cslib.Logic.PL.PC

/-! ### Pullback of `ΣΠΣΠ` circuits along Boolean-cube maps -/

/-- Pull back a `ΣΠΣΠ` circuit along a map `φ : (W → Bool) → (V → Bool)` by precomposing every
bottom gate with `φ`. -/
@[expose] def pullbackSigmaPiSigmaPi {V W : Type*} (φ : (W → Bool) → (V → Bool))
    (g : SigmaPiSigmaPi V) : SigmaPiSigmaPi W :=
  g.map fun T => T.map fun p => p ∘ φ

private theorem eval_map_comp {V W : Type*} (φ : (W → Bool) → (V → Bool)) (T : PiSigmaPi V) :
    PiSigmaPi.eval (T.map fun p => p ∘ φ) = T.eval ∘ φ := by
  funext y
  induction T with
  | nil => rfl
  | cons p T ih =>
    simp only [PiSigmaPi.eval, List.map_cons, List.prod_cons, Pi.mul_apply,
      Function.comp_apply] at ih ⊢
    rw [ih]

/-- Evaluating `pullbackSigmaPiSigmaPi φ g` on `y` agrees with evaluating `g` on `φ y`. -/
theorem eval_pullbackSigmaPiSigmaPi {V W : Type*} (φ : (W → Bool) → (V → Bool))
    (g : SigmaPiSigmaPi V) (y : W → Bool) :
    (pullbackSigmaPiSigmaPi φ g).eval y = g.eval (φ y) := by
  induction g with
  | nil => rfl
  | cons T g ih =>
    simp only [pullbackSigmaPiSigmaPi, List.map_cons, SigmaPiSigmaPi.eval_cons, Pi.add_apply]
      at ih ⊢
    rw [ih, eval_map_comp, Function.comp_apply]

private theorem finite_topProductTerms {V ι : Type*} [Finite ι] (π : ι → SigmaPiSigmaPi V) :
    (topProductTerms π).Finite := by
  have h : (⋃ i, {T | T ∈ π i}).Finite := Set.finite_iUnion fun i => (π i).finite_toSet
  refine (h.image PiSigmaPi.eval).subset fun g hg => ?_
  obtain ⟨-, i, T, hT, rfl⟩ := hg
  exact ⟨T, Set.mem_iUnion.2 ⟨i, hT⟩, rfl⟩

/-- Pulling back a family of `ΣΠΣΠ` circuits along `φ` does not increase the number of distinct
non-zero top product classes modulo any ideal `I`. -/
theorem ncard_topProductClasses_pullback_le {V W ι : Type*} [Finite ι]
    (I : Ideal ((W → Bool) → ZMod 2)) (φ : (W → Bool) → (V → Bool)) (π : ι → SigmaPiSigmaPi V) :
    (topProductClasses I fun j => pullbackSigmaPiSigmaPi φ (π j)).ncard ≤
      (topProductTerms π).ncard := by
  have hfin := finite_topProductTerms π
  let q : ((V → Bool) → ZMod 2) → (((W → Bool) → ZMod 2) ⧸ I) :=
    fun g => Ideal.Quotient.mk I (g ∘ φ)
  have hsub : topProductClasses I (fun j => pullbackSigmaPiSigmaPi φ (π j)) ⊆
      q '' topProductTerms π := by
    rintro c ⟨hc, j, T', hT', rfl⟩
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    have heval := eval_map_comp φ T
    refine ⟨T.eval, ⟨fun h0 => hc ?_, j, T, hT, rfl⟩, ?_⟩
    · rw [heval, h0]
      exact map_zero _
    · simp only [q, heval]
  exact (Set.ncard_le_ncard hsub (hfin.image q)).trans (Set.ncard_image_le hfin)

/-- Pulling back a family of `ΣΠΣΠ` circuits along `φ` does not increase the number of distinct
non-zero top product terms. -/
theorem ncard_topProductTerms_pullback_le {V W ι : Type*} [Finite ι]
    (φ : (W → Bool) → (V → Bool)) (π : ι → SigmaPiSigmaPi V) :
    (topProductTerms fun j => pullbackSigmaPiSigmaPi φ (π j)).ncard ≤
      (topProductTerms π).ncard := by
  have hfin := finite_topProductTerms π
  have hsub : topProductTerms (fun j => pullbackSigmaPiSigmaPi φ (π j)) ⊆
      (fun g => g ∘ φ) '' topProductTerms π := by
    rintro g' ⟨hg', j, T', hT', rfl⟩
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
    have heval := eval_map_comp φ T
    refine ⟨T.eval, ⟨fun h0 => hg' ?_, j, T, hT, rfl⟩, heval.symm⟩
    rw [heval, h0]
    rfl
  exact (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)

/-- Pulling back a semantic `ΣΠΣΠ`-PC refutation along `φ ∘ ψ` yields a semantic refutation on `Ω`
whenever the preimage of every initial axiom is either a target axiom or `Set.univ`. -/
theorem isSemanticRefutation_pullback {V W Ω : Type*} {t : ℕ}
    (ψ : Ω → W → Bool) (φ : (W → Bool) → (V → Bool))
    {F : Set (Set (V → Bool))} {F' : Set (Set Ω)} {π : Fin t → SigmaPiSigmaPi V}
    (hπ : IsSemanticRefutation F fun j => {x | (π j).eval x = 0})
    (hF : ∀ S ∈ F, (φ ∘ ψ) ⁻¹' S ∈ F' ∨ (φ ∘ ψ) ⁻¹' S = Set.univ) :
    IsSemanticRefutation F' fun j => {ω | (pullbackSigmaPiSigmaPi φ (π j)).eval (ψ ω) = 0} := by
  have hpre := hπ.preimage (φ ∘ ψ)
  have hlines : (fun j => (φ ∘ ψ) ⁻¹' {x | (π j).eval x = 0}) =
      fun j => {ω | (pullbackSigmaPiSigmaPi φ (π j)).eval (ψ ω) = 0} := by
    funext j
    ext ω
    simp [eval_pullbackSigmaPiSigmaPi]
  rw [hlines] at hpre
  refine ⟨fun j => ?_, hpre.2⟩
  rcases hpre.1 j with ⟨S, hSF, hS⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
  · rw [← hS]
    exact (hF S hSF).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inl huniv)
  · exact Or.inr (Or.inr ⟨i₁, i₂, h₁, h₂, hsub⟩)

/-! ### Embedding `PHP(G)` into the padded `n`-division clustered axioms -/

section ClusteredGraphPHP

variable {n Δ : ℕ} {G : Fin (2 * n) → Fin n → Bool}

/-- For each hole `v` of degree at most `4 Δ`, choose an injection from its adjacent pigeons into
`Fin (4 * Δ)`. -/
private noncomputable def holeSlot (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ)
    (v : Fin n) : {u : Fin (2 * n) // G u v = true} ↪ Fin (4 * Δ) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_subtype] using hR v))

/-- Project an assignment on the padded `n`-division `Fin n × Fin (4 * Δ)` to the edges of `G`. -/
private noncomputable def edgeProj (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ)
    (y : Fin n × Fin (4 * Δ) → Bool) (e : {e : Fin (2 * n) × Fin n // G e.1 e.2 = true}) : Bool :=
  y (e.val.snd, holeSlot hR e.val.snd ⟨e.val.fst, e.property⟩)

/-- The polynomial of pigeon `u`'s clause on the padded `n`-division:
`∏_{v ∈ N_G(u)} (1 + y_{v, slot(u, v)})`. -/
private noncomputable def pigeonPoly (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ)
    (u : Fin (2 * n)) (y : Fin n × Fin (4 * Δ) → Bool) : ZMod 2 :=
  ∏ v : {v : Fin n // G u v = true},
    (1 + bitVal (ZMod 2) (y (v.val, holeSlot hR v.val ⟨u, v.property⟩)))

private theorem pigeonPoly_eq_zero_iff
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ)
    (u : Fin (2 * n)) (y : Fin n × Fin (4 * Δ) → Bool) :
    pigeonPoly hR u y = 0 ↔ (CNF.graphPigeonClause G u).eval (edgeProj hR y) = true := by
  rw [pigeonPoly, Finset.prod_eq_zero_iff, CNF.eval_graphPigeonClause]
  constructor
  · rintro ⟨⟨v, hv⟩, -, hzero⟩
    refine ⟨v, hv, ?_⟩
    cases hb : y (v, holeSlot hR v ⟨u, hv⟩)
    · simp [hb, bitVal] at hzero
    · simpa [edgeProj] using hb
  · rintro ⟨v, hv, hy⟩
    refine ⟨⟨v, hv⟩, mem_univ _, ?_⟩
    simp only [edgeProj] at hy
    rw [hy, bitVal_true]
    rfl

private theorem pigeonPoly_mem_lowDegree
    (hL : ∀ u : Fin (2 * n), #{v : Fin n | G u v = true} ≤ 2 * Δ)
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) (u : Fin (2 * n)) :
    pigeonPoly hR u ∈ lowDegree (ZMod 2) (Fin n × Fin (4 * Δ)) (2 * Δ) := by
  have hprod : pigeonPoly hR u = ∏ v : {v : Fin n // G u v = true},
      (1 + fun y : Fin n × Fin (4 * Δ) → Bool =>
        bitVal (ZMod 2) (y (v.val, holeSlot hR v.val ⟨u, v.property⟩))) := by
    funext y
    simp [pigeonPoly, Finset.prod_apply]
  rw [hprod]
  refine lowDegree_mono ?_ (prod_mem_lowDegree univ fun v _ =>
    add_mem (one_mem_lowDegree 1) (bitVal_mem_lowDegree _))
  simpa [Fintype.card_subtype] using hL u

/-- The clustered axiom system of `PHP(G)` on the padded `n`-division `Fin n × Fin (4 * Δ)`. -/
noncomputable def graphPHPCluster
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) :
    ClusteredAxioms (ZMod 2) (Fin n × Fin (4 * Δ)) (Fin (2 * n)) (Fin n) where
  axioms u := {pigeonPoly hR u}
  background := nDivisionAxioms (Fin n) (Fin (4 * Δ))
  cluster := Prod.fst
  nbrs u := {v : Fin n | G u v = true}

/-- The background axioms of `graphPHPCluster hR` are `nDivisionAxioms (Fin n) (Fin (4 * Δ))`. -/
@[simp] theorem graphPHPCluster_background
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) :
    (graphPHPCluster hR).background = nDivisionAxioms (Fin n) (Fin (4 * Δ)) := by rfl

/-- The cluster map of `graphPHPCluster hR` is the first projection `Prod.fst`. -/
@[simp] theorem graphPHPCluster_cluster
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) :
    (graphPHPCluster hR).cluster = Prod.fst := by rfl

/-- The neighbours of pigeon `u` in `graphPHPCluster hR` are its neighbours in `G`. -/
@[simp] theorem graphPHPCluster_nbrs
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) (u : Fin (2 * n)) :
    (graphPHPCluster hR).nbrs u = univ.filter (fun v : Fin n => G u v = true) := by rfl

/-- Every pigeon axiom in `graphPHPCluster hR` has degree at most `2 Δ`. -/
theorem graphPHPCluster_axioms_mem_lowDegree
    (hL : ∀ u : Fin (2 * n), #{v : Fin n | G u v = true} ≤ 2 * Δ)
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ)
    (u : Fin (2 * n)) {f : (Fin n × Fin (4 * Δ) → Bool) → ZMod 2}
    (hf : f ∈ (graphPHPCluster hR).axioms u) :
    f ∈ lowDegree (ZMod 2) (Fin n × Fin (4 * Δ)) (2 * Δ) := by
  rw [show (graphPHPCluster hR).axioms u = {pigeonPoly hR u} from rfl, Set.mem_singleton_iff] at hf
  exact hf ▸ pigeonPoly_mem_lowDegree hL hR u

/-- Specification of the pigeon axioms of `graphPHPCluster hR`: there is a coordinate projection
`φ` from the padded `n`-division `Fin n × Fin (4 * Δ)` to the edges of `G` whose coordinates have
degree at most `1`, such that each pigeon `u` has a clustered axiom whose zero set matches
`CNF.graphPigeonClause G u` along `φ`, and every graph hole clause holds on `nDivisionPoints`. -/
theorem exists_edgeProj_graphPHPCluster
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) :
    ∃ φ : (Fin n × Fin (4 * Δ) → Bool) → ({e : Fin (2 * n) × Fin n // G e.1 e.2 = true} → Bool),
      (∀ e, (fun y => bitVal (ZMod 2) (φ y e)) ∈ lowDegree (ZMod 2) (Fin n × Fin (4 * Δ)) 1) ∧
      (∀ u, ∃ f ∈ (graphPHPCluster hR).axioms u,
        ∀ y, f y = 0 ↔ (CNF.graphPigeonClause G u).eval (φ y) = true) ∧
      (∀ u u' v hu hu', u < u' → ∀ y : nDivisionPoints (Fin n) (Fin (4 * Δ)),
        (CNF.graphHoleClause G u u' v hu hu').eval (φ y.val) = true) := by
  refine ⟨edgeProj hR, fun _ => bitVal_mem_lowDegree _,
    fun u => ⟨pigeonPoly hR u, Set.mem_singleton _, pigeonPoly_eq_zero_iff hR u⟩,
    fun u u' v hu hu' hlt y => ?_⟩
  rw [CNF.eval_graphHoleClause]
  by_contra! hboth
  have h1 : y.val (v, holeSlot hR v ⟨u, hu⟩) = true := by simpa [edgeProj] using hboth.1
  have h2 : y.val (v, holeSlot hR v ⟨u', hu'⟩) = true := by simpa [edgeProj] using hboth.2
  exact hlt.ne (congrArg Subtype.val ((holeSlot hR v).injective (y.property v _ _ h1 h2)))

/-- Each pigeon axiom in `graphPHPCluster hR` depends only on the clusters of its neighbouring
holes. -/
theorem graphPHPCluster_isCompatible
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) :
    (graphPHPCluster hR).IsCompatible := by
  intro u f hf x y hxy
  rw [Set.mem_singleton_iff.1 hf]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hv : (graphPHPCluster hR).cluster (v.val, holeSlot hR v.val ⟨u, v.property⟩) ∈
      (graphPHPCluster hR).nbrs u := mem_filter.2 ⟨mem_univ _, v.property⟩
  rw [hxy _ hv]

/-- Setting a hole cluster `v` to the unique slot of pigeon `u` satisfies `u`'s pigeon axiom and
respects the `n`-division background axioms. -/
theorem graphPHPCluster_isRespectful
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) :
    (graphPHPCluster hR).IsRespectful := by
  intro u v hv
  have huv : G u v = true := (mem_filter.1 hv).2
  let t₀ : Fin (4 * Δ) := holeSlot hR v ⟨u, huv⟩
  let b : Fin n × Fin (4 * Δ) → Bool := fun p => decide (p = (v, t₀))
  refine ⟨b, fun f hf => ?_, fun g hg => ?_⟩
  · rw [Set.mem_singleton_iff.1 hf]
    funext x
    rw [restrictOn_apply, pigeonPoly, Pi.zero_apply]
    refine Finset.prod_eq_zero (mem_univ (⟨v, huv⟩ : {v' : Fin n // G u v' = true})) ?_
    have hmem : (v, t₀) ∈ (graphPHPCluster hR).vars v := ClusteredAxioms.mem_vars.2 rfl
    rw [Finset.piecewise_eq_of_mem _ _ _ hmem]
    simp only [b, decide_true, bitVal_true]
    rfl
  · obtain ⟨v', t₁, t₂, hne, rfl⟩ := hg
    rw [restrictOn_monomial]
    by_cases hv' : v' = v
    · subst hv'
      left
      rw [ite_eq_right]
      intro hall
      have h1 : b (v', t₁) = true :=
        hall (v', t₁) (mem_inter.2 ⟨by simp, ClusteredAxioms.mem_vars.2 rfl⟩)
      have h2 : b (v', t₂) = true :=
        hall (v', t₂) (mem_inter.2 ⟨by simp, ClusteredAxioms.mem_vars.2 rfl⟩)
      simp only [b, decide_eq_true_eq, Prod.mk.injEq] at h1 h2
      exact hne (h1.2.trans h2.2.symm)
    · right
      have hdisj : ({(v', t₁), (v', t₂)} : Finset (Fin n × Fin (4 * Δ))) ∩
          (graphPHPCluster hR).vars v = ∅ := by
        ext p
        simp only [mem_inter, mem_insert, mem_singleton, ClusteredAxioms.mem_vars, notMem_empty,
          iff_false, not_and]
        rintro (rfl | rfl) h
        · exact hv' h
        · exact hv' h
      rw [hdisj]
      simp [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.2 hdisj)]

/-- If `G` satisfies `IsSparseBoundaryExpander G Δ`, then `graphPHPCluster` is an
`(n / (4 Δ), Δ / 4)`-boundary expander. -/
theorem graphPHPCluster_isBoundaryExpander (hG : IsSparseBoundaryExpander G Δ) :
    (graphPHPCluster hG.2.2).IsBoundaryExpander ((n : ℝ) / (4 * Δ)) ((Δ : ℝ) / 4) := by
  intro J hJ
  have hbd : (graphPHPCluster hG.2.2).boundary J =
      uniqueNeighbors (fun u v => G u v = true) J := by
    ext v
    rw [ClusteredAxioms.boundary, mem_uniqueNeighbors_iff, mem_uniqueNeighbors_iff]
    simp [ClusteredAxioms.adj_iff, graphPHPCluster]
  rw [hbd]
  exact hG.1 J hJ

/-- Pullback of a semantic refutation of `PHP(G)` to `nDivisionPoints (Fin n) (Fin (4 * Δ))` for
the clustered axioms `graphPHPCluster hR`. -/
private theorem isSemanticRefutation_lift
    (hR : ∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ) {t : ℕ}
    {φ : (Fin n × Fin (4 * Δ) → Bool) → ({e : Fin (2 * n) × Fin n // G e.1 e.2 = true} → Bool)}
    (hpig : ∀ u, ∃ f ∈ (graphPHPCluster hR).axioms u,
      ∀ y, f y = 0 ↔ (CNF.graphPigeonClause G u).eval (φ y) = true)
    (hhole : ∀ u u' v hu hu', u < u' → ∀ y : nDivisionPoints (Fin n) (Fin (4 * Δ)),
      (CNF.graphHoleClause G u u' v hu hu').eval (φ y.val) = true)
    {π : Fin t → SigmaPiSigmaPi {e : Fin (2 * n) × Fin n // G e.1 e.2 = true}}
    (hπ : IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom _ (ZMod 2) '' {p | p ∈ (CNF.graphPigeonhole G).toBoolPolys (ZMod 2)}))
        fun j => {x | (π j).eval x = 0}) :
    IsSemanticRefutation
      ((fun g => {x : nDivisionPoints (Fin n) (Fin (4 * Δ)) | g x = 0}) ''
        ((graphPHPCluster hR).background ∪ ⋃ u, (graphPHPCluster hR).axioms u))
      fun j => {x : nDivisionPoints (Fin n) (Fin (4 * Δ)) |
        (pullbackSigmaPiSigmaPi φ (π j)).eval x = 0} := by
  refine isSemanticRefutation_pullback Subtype.val φ hπ ?_
  rintro _ ⟨_, ⟨_, hp, rfl⟩, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  rcases CNF.mem_graphPigeonhole.1 hc with ⟨u, rfl⟩ | ⟨u, u', v, hu, hu', hlt, rfl⟩
  · obtain ⟨f, hf, hfeq⟩ := hpig u
    refine Or.inl ⟨f, Or.inr (Set.mem_iUnion.2 ⟨u, hf⟩), ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, evalCubeHom_apply,
      Clause.eval_toBoolPoly, hfeq]
    cases (CNF.graphPigeonClause G u).eval (φ y.val) <;> simp
  · refine Or.inr (Set.eq_univ_of_forall fun y => ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, evalCubeHom_apply,
      Clause.eval_toBoolPoly, hhole u u' v hu hu' hlt y, ↓reduceIte]

end ClusteredGraphPHP

/-! ### Parameter arithmetic and Theorem 7.5 -/

/-- When `n ≥ 2` and `24 ln (2 n) ≤ Δ ≤ n / 512`, the expansion-rank error terms for `k = n / 256`,
`κ = 8 Δ ^ 2`, and `c = Δ / 4` satisfy `4 κ p ^ c < 1` and `(2 n) p ^ c / (1 - 4 κ p ^ c) ≤ 1 / 2`.
-/
private theorem rank_error_bounds {n Δ : ℕ} (hn2 : 2 ≤ n) (hΔn : 512 * Δ ≤ n)
    (hΔlog : 24 * Real.log (2 * (n : ℝ)) ≤ Δ) :
    let k := n / 256
    let p : ℝ := (k : ℝ) / n
    let c : ℝ := (Δ : ℝ) / 4
    let κ : ℕ := 8 * Δ ^ 2
    4 * (κ : ℝ) * p ^ c < 1 ∧
      (1 / 2 : ℝ) ≤ 1 - (2 * n : ℝ) * p ^ c / (1 - 4 * (κ : ℝ) * p ^ c) := by
  intro k p c κ
  have hΔpos : 0 < Δ := Nat.cast_pos.1 <|
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by cast_linarith [hn2]))) hΔlog
  have hn512 : 512 ≤ n := by omega
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have hp_pos : 0 < p :=
    div_pos (Nat.cast_pos.2 (Nat.div_pos (by omega) (by norm_num))) (by positivity)
  have hp_le : p ≤ Real.exp (-2) := by
    have hp1 : p ≤ 1 / 256 := by
      rw [show p = (k : ℝ) / n from rfl, div_le_iff₀ (by positivity)]
      have hdiv := Nat.div_mul_le_self n 256
      cast_linarith [hdiv]
    have hexp2 : Real.exp 2 ≤ 256 := by
      have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul h1 h1 (Real.exp_pos 1).le (by norm_num)
        _ ≤ 256 := by norm_num
    rw [Real.exp_neg, ← one_div]
    exact hp1.trans (one_div_le_one_div_of_le (Real.exp_pos 2) hexp2)
  have hpc : p ^ c ≤ ((2 * n : ℝ) ^ 12)⁻¹ := by
    have h1 : p ^ c ≤ Real.exp (-2 * c) :=
      (Real.rpow_le_rpow hp_pos.le hp_le (by positivity)).trans_eq (Real.exp_mul (-2) c).symm
    refine h1.trans ((Real.exp_le_exp.2 (show -2 * c ≤ -(12 * Real.log (2 * n)) by
      dsimp only [c]; linarith)).trans_eq ?_)
    rw [Real.exp_neg, show (12 : ℝ) * Real.log (2 * n) = ((12 : ℕ) : ℝ) * Real.log (2 * n)
      by norm_num, Real.exp_natCast_mul, Real.exp_log h2n_pos]
  have h4κ : 4 * (κ : ℝ) * p ^ c ≤ 1 / 2 := by
    have hκn : 4 * (κ : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
      have hΔle : (Δ : ℝ) ≤ n := by cast_linarith [hΔn]
      have hn4 : (4 : ℝ) ≤ n := by cast_linarith [hn512]
      have h1 : 4 * (κ : ℝ) = 32 * (Δ : ℝ) ^ 2 := by simp [κ]; ring
      rw [h1]
      nlinarith [sq_nonneg (Δ : ℝ), sq_nonneg (n : ℝ)]
    have hpow9 : (2 : ℝ) ≤ (2 * (n : ℝ)) ^ 9 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
        (show (2 : ℝ) ≤ 2 * n by cast_linarith [hn512]) 9)
    calc 4 * (κ : ℝ) * p ^ c ≤ (2 * (n : ℝ)) ^ 3 * ((2 * n : ℝ) ^ 12)⁻¹ :=
          mul_le_mul hκn hpc (Real.rpow_nonneg hp_pos.le c) (by positivity)
      _ = 1 / (2 * (n : ℝ)) ^ 9 := by field_simp [h2n_pos.ne']
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow9
  have hm : (2 * (n : ℝ)) * p ^ c ≤ 1 / 4 := by
    have hpow11 : (4 : ℝ) ≤ (2 * (n : ℝ)) ^ 11 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
        (show (2 : ℝ) ≤ 2 * n by cast_linarith [hn512]) 11)
    calc (2 * (n : ℝ)) * p ^ c ≤ (2 * (n : ℝ)) * ((2 * n : ℝ) ^ 12)⁻¹ :=
          mul_le_mul_of_nonneg_left hpc (by positivity)
      _ = 1 / (2 * (n : ℝ)) ^ 11 := by field_simp [h2n_pos.ne']
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow11
  refine ⟨by linarith, ?_⟩
  have hdiv : (2 * (n : ℝ)) * p ^ c / (1 - 4 * (κ : ℝ) * p ^ c) ≤ 1 / 2 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  linarith

/-- Lower bound on the exponent obtained after cancelling `C(n, k) (4 Δ) ^ k` between Theorems 5.4
and 4.5. -/
private theorem exp_lower_of_rank_ineq {n Δ w : ℕ} (hΔ : 0 < Δ) (hw1 : 1 ≤ w) (hwn : 512 * w ≤ n)
    {S : ℝ} (hS : (1 / 2 : ℝ) * n.choose (n / 256) * (4 * Δ : ℝ) ^ (n / 256) ≤
      2 * n.choose (n / 256) * (4 * Δ : ℝ) ^ (n / 256) *
        Real.exp (-((n / (256 * w) : ℕ) / 4 *
          ((n / 256 : ℕ) / (2 * ((n : ℝ) * (4 * Δ)))) ^ w)) * S) :
    (1 / 4 : ℝ) * Real.exp ((n : ℝ) / (2048 * (w : ℝ) * (4096 * (Δ : ℝ)) ^ w)) ≤ S := by
  set k := n / 256
  set r := n / (256 * w)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hΔ0 : (0 : ℝ) < Δ := Nat.cast_pos.2 hΔ
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) * (4 * Δ : ℝ) ^ k :=
    mul_pos (Nat.cast_pos.2 (Nat.choose_pos (Nat.div_le_self n 256))) (by positivity)
  set E : ℝ := (r : ℝ) / 4 * ((k : ℝ) / (2 * (n * (4 * Δ)))) ^ w
  have hS_raw : (1 / 4 : ℝ) * Real.exp E ≤ S := by
    have h1 : (1 / 4 : ℝ) ≤ Real.exp (-E) * S :=
      le_of_mul_le_mul_right (by linarith [hS] :
        (1 / 4 : ℝ) * (2 * ((n.choose k : ℝ) * (4 * Δ : ℝ) ^ k)) ≤ _) (by positivity)
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos E)] at h1
    exact h1
  refine le_trans ?_ hS_raw
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hr_lo : (n : ℝ) / (512 * w) ≤ r := by
    have hlt : n < r * (256 * w) + 256 * w := Nat.lt_div_mul_add (by positivity)
    have h2 : 1 ≤ r := Nat.div_pos (by omega) (by positivity)
    have h3 : n ≤ 2 * r * (256 * w) := (by linarith : n ≤ (r + 1) * (256 * w)).trans
      (Nat.mul_le_mul_right _ (by omega))
    rw [div_le_iff₀ (by positivity)]
    cast_linarith [h3]
  have hk_lo : (n : ℝ) / 512 ≤ k := by
    have hlt : n < k * 256 + 256 := Nat.lt_div_mul_add (by norm_num)
    have h2 : 1 ≤ k := Nat.div_pos (by omega) (by norm_num)
    have h3 : n ≤ 512 * k := by omega
    rw [div_le_iff₀ (by norm_num)]
    cast_linarith [h3]
  have hbase : (1 : ℝ) / (4096 * Δ) ≤ (k : ℝ) / (2 * (n * (4 * Δ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hk_lo, hn0, hΔ0]
  calc (n : ℝ) / (2048 * (w : ℝ) * (4096 * (Δ : ℝ)) ^ w)
      = ((n : ℝ) / (512 * w)) / 4 * ((1 : ℝ) / (4096 * Δ)) ^ w := by rw [one_div, inv_pow]; ring
    _ ≤ (r : ℝ) / 4 * ((k : ℝ) / (2 * (n * (4 * Δ)))) ^ w := by gcongr

/-- **Expansion-operator rank lower bound for `PHP(G)`** (instantiating Theorem 5.4 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026]): for any sparse boundary expander `G` with
`24 ln (2 n) ≤ Δ ≤ n / 512`, the expansion operator of `graphPHPCluster` of degree `B = n / 32 - 1`
has rank at least `(1 / 2) C(n, n / 256) (4 Δ) ^ (n / 256)` on degree-`(n / 256)` functions. -/
theorem finrank_range_expansionOperator_graphPHPCluster_ge {n Δ : ℕ}
    {G : Fin (2 * n) → Fin n → Bool} (hG : IsSparseBoundaryExpander G Δ)
    (hn2 : 2 ≤ n) (hΔn : 512 * Δ ≤ n) (hΔlog : 24 * Real.log (2 * (n : ℝ)) ≤ Δ)
    (o : AdmissibleOrder (Fin n × Fin (4 * Δ))) :
    (1 / 2 : ℝ) * n.choose (n / 256) * (4 * Δ : ℝ) ^ (n / 256) ≤
      finrank (ZMod 2) (LinearMap.range
        ((graphPHPCluster hG.2.2).expansionOperator o ((n : ℝ) / (4 * Δ)) (n / 32 - 1) ∘ₗ
          Submodule.inclusion (lowDegree_mono (show n / 256 ≤ n / 32 - 1 by omega)))) := by
  have hΔpos : 0 < Δ := Nat.cast_pos.1 <|
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by cast_linarith [hn2]))) hΔlog
  let C := graphPHPCluster hG.2.2
  have hexp := graphPHPCluster_isBoundaryExpander hG
  have hκ_deg : ∀ u, C.leftGraph.degree u ≤ 8 * Δ ^ 2 := fun u =>
    (C.degree_leftGraph_le (ΔL := 2 * Δ) (ΔR := 4 * Δ) hG.2.1
      (fun v => by simpa [C, graphPHPCluster] using hG.2.2 v) u).trans
      ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  have ⟨hp_lt, herr⟩ := rank_error_bounds hn2 hΔn hΔlog
  have hvars (v : Fin n) : 4 * Δ ≤ #(C.vars v) := by
    have : C.vars v = ({v} : Finset (Fin n)) ×ˢ (univ : Finset (Fin (4 * Δ))) := by
      ext ⟨v', t⟩
      simp only [C, graphPHPCluster, ClusteredAxioms.mem_vars, mem_product, mem_singleton,
        mem_univ, and_true]
    rw [this, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
  have h54 := C.le_finrank_range_expansionOperator o (s := (n : ℝ) / (4 * Δ)) (c := (Δ : ℝ) / 4)
    hexp (K := n / 32 - 1) (k := n / 256) (D := 4 * Δ) (κ := 8 * Δ ^ 2) hvars
    (fun S hSinj => isStandard_nDivisionIdeal o hSinj) hκ_deg
    (Nat.div_pos (by omega) (by norm_num)) (by omega) (by simpa using Nat.div_le_self n 256)
    (by simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using hp_lt)
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h54
  have hpos : (0 : ℝ) ≤ (n.choose (n / 256) : ℝ) * (4 * (Δ : ℝ)) ^ (n / 256) := by positivity
  cast_nlinarith [herr, h54, hpos]

/-- **Theorem 7.5** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (explicit form).
For any graph `G` satisfying `IsSparseBoundaryExpander G Δ` with `24 ln (2 n) ≤ Δ ≤ n / 512`,
and any `1 ≤ w ≤ n / 512`, every semantic `ΣΠΣΠ[w]`-PC refutation `π` of `PHP(G)` has
`S(π) ≥ (1 / 4) exp (n / (2048 w (4096 Δ) ^ w))`. -/
theorem exp_le_ncard_topProductTerms_graphPigeonhole {n Δ w t : ℕ}
    {G : Fin (2 * n) → Fin n → Bool} (hG : IsSparseBoundaryExpander G Δ)
    (hΔn : 512 * Δ ≤ n) (hΔlog : 24 * Real.log (2 * (n : ℝ)) ≤ Δ)
    (hw1 : 1 ≤ w) (hwn : 512 * w ≤ n)
    {π : Fin t → SigmaPiSigmaPi {e : Fin (2 * n) × Fin n // G e.1 e.2 = true}}
    (hw : ∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree (ZMod 2) _ w)
    (hπ : IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom _ (ZMod 2) '' {p | p ∈ (CNF.graphPigeonhole G).toBoolPolys (ZMod 2)}))
        fun j => {x | (π j).eval x = 0}) :
    (1 / 4 : ℝ) * Real.exp ((n : ℝ) / (2048 * (w : ℝ) * (4096 * (Δ : ℝ)) ^ w)) ≤
      (topProductTerms π).ncard := by
  have hΔpos : 0 < Δ := Nat.cast_pos.1 <|
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by cast_linarith [hwn, hw1]))) hΔlog
  let C := graphPHPCluster hG.2.2
  let o := AdmissibleOrder.graded (Fin n × Fin (4 * Δ))
  set B : ℕ := n / 32 - 1
  set k : ℕ := n / 256
  set r : ℕ := n / (256 * w)
  have hB_exp : (B : ℝ) + 1 ≤ ((Δ : ℝ) / 4) * ((n : ℝ) / (4 * Δ)) / 2 := by
    have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hΔpos.ne'
    have hBn : 32 * (B + 1) ≤ n := by
      rw [Nat.sub_add_cancel (Nat.div_pos (by omega) (by norm_num)), mul_comm]
      exact Nat.div_mul_le_self n 32
    rw [show ((Δ : ℝ) / 4) * ((n : ℝ) / (4 * Δ)) / 2 = (n : ℝ) / 32 by field_simp [hΔ0]; ring]
    cast_linarith [hBn]
  have hR_pr : IsPseudoReduction (nDivisionIdeal (Fin n) (Fin (4 * Δ)))
      (C.background ∪ ⋃ u, C.axioms u) (C.expansionOperator o ((n : ℝ) / (4 * Δ)) B) :=
    C.isPseudoReduction_expansionOperator (o := o) (s := (n : ℝ) / (4 * Δ)) (c := (Δ : ℝ) / 4)
      (K := B) (graphPHPCluster_isBoundaryExpander hG)
      (by rw [le_div_iff₀ (by positivity), one_mul]; cast_linarith [hΔn])
      (graphPHPCluster_isCompatible hG.2.2) (graphPHPCluster_isRespectful hG.2.2) hB_exp
  have hrank_lo := finrank_range_expansionOperator_graphPHPCluster_ge hG (by omega) hΔn hΔlog o
  have hF_deg : ∀ g ∈ C.background ∪ ⋃ u, C.axioms u,
      ∃ g' ∈ lowDegree (ZMod 2) (Fin n × Fin (4 * Δ)) (2 * Δ),
        g' - g ∈ nDivisionIdeal (Fin n) (Fin (4 * Δ)) := by
    rintro g (hg | hg)
    · rw [graphPHPCluster_background] at hg
      exact ⟨0, zero_mem _, by simpa using (nDivisionIdeal _ _).neg_mem (Ideal.subset_span hg)⟩
    · obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hg
      exact ⟨g, graphPHPCluster_axioms_mem_lowDegree hG.2.1 hG.2.2 u hu, by simp⟩
  have hB_45 : 3 * (k + max (2 * Δ) (r * w)) ≤ B := by
    have hdiv : r * (256 * w) ≤ n := Nat.div_mul_le_self n (256 * w)
    have hrw : r * w ≤ n / 256 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
    have h2Δ : 2 * Δ ≤ n / 256 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
    omega
  obtain ⟨φ, hφ_deg, hφ_pig, hφ_hole⟩ := exists_edgeProj_graphPHPCluster hG.2.2
  have hrank_hi := finrank_range_le_exp_mul_ncard_topProductClasses (ι := Fin n) (κ := Fin (4 * Δ))
    hF_deg hB_45 hR_pr (π := fun j => pullbackSigmaPiSigmaPi φ (π j))
    (fun j T' hT' p' hp' => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hT'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      exact comp_mem_lowDegree (φ := φ) hφ_deg (hw j T hT p hp))
    (isSemanticRefutation_lift hG.2.2 hφ_pig hφ_hole hπ)
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hrank_hi
  exact exp_lower_of_rank_ineq hΔpos hw1 hwn (hrank_lo.trans (hrank_hi.trans
    (mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (ncard_topProductClasses_pullback_le _ φ π))
      (by positivity))))

/-- **Theorem 7.5** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (printed p. 53
asymptotic statement). There are absolute constants `c₀, C₀ > 0` such that for all sufficiently
large `n`, every graph `G` satisfying Lemma 7.4 (`IsSparseBoundaryExpander G ⌈24 ln (2 n)⌉`), and
every integer `1 ≤ w ≤ ln n / ln ln n`, every semantic `ΣΠΣΠ[w]`-PC refutation `π` of `PHP(G)`
satisfies `S(π) ≥ (1 / 4) exp (c₀ n / (w Δ (C₀ Δ) ^ w))` (which also implies the square-base
estimate `(1 / 4) exp (c₀ n / (w Δ (C₀ Δ ^ 2) ^ w))` obtained at the end of the report's proof on
p. 54 and invoked on p. 59). -/
theorem eventually_exp_le_ncard_topProductTerms_graphPigeonhole :
    ∃ c₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
      ∀ G : Fin (2 * n) → Fin n → Bool, IsSparseBoundaryExpander G Δ →
        ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ Real.log n / Real.log (Real.log n) →
          ∀ (t : ℕ) (π : Fin t → SigmaPiSigmaPi {e : Fin (2 * n) × Fin n // G e.1 e.2 = true}),
            (∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree (ZMod 2) _ w) →
            IsSemanticRefutation
              ((fun g => {x | g x = 0}) ''
                (evalCubeHom _ (ZMod 2) '' {p | p ∈ (CNF.graphPigeonhole G).toBoolPolys (ZMod 2)}))
              (fun j => {x | (π j).eval x = 0}) →
            (1 / 4 : ℝ) * Real.exp (c₀ * n / (w * Δ * (C₀ * Δ) ^ w)) ≤
              (topProductTerms π).ncard := by
  refine ⟨1 / 2048, by norm_num, 4096, by norm_num, ?_⟩
  have hloglog : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_mul_ceil_log_le 512, hloglog, eventually_ge_atTop 2]
    with n hΔn hll hn2
  dsimp only
  set Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
  intro G hG w hw1 hwl t π hw hπ
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by cast_linarith [hn2])
  have hwΔ : w ≤ Δ := by
    have h1 : (w : ℝ) ≤ Real.log n := hwl.trans (div_le_self hlog_pos.le hll)
    have h2 : Real.log (n : ℝ) ≤ 24 * Real.log (2 * (n : ℝ)) := by
      have : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by cast_linarith [hn2])
      linarith
    have h3 : (w : ℝ) ≤ Δ := h1.trans (h2.trans (Nat.le_ceil _))
    exact_mod_cast h3
  have hsharp := exp_le_ncard_topProductTerms_graphPigeonhole hG hΔn (Nat.le_ceil _) hw1
    (by omega) hw hπ
  refine le_trans ?_ hsharp
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hΔ1 : (1 : ℝ) ≤ Δ := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    exact this.trans (by exact_mod_cast hwΔ)
  rw [show (1 / 2048 : ℝ) * n / (w * Δ * (4096 * (Δ : ℝ)) ^ w) =
      (n : ℝ) / (2048 * (w : ℝ) * (Δ * (4096 * (Δ : ℝ)) ^ w)) by ring]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have hmul : (4096 * (Δ : ℝ)) ^ w ≤ (Δ : ℝ) * (4096 * (Δ : ℝ)) ^ w :=
    le_mul_of_one_le_left (by positivity) hΔ1
  nlinarith [hmul, show (0 : ℝ) ≤ 2048 * (w : ℝ) by positivity]

end Cslib.Logic.PL.SemanticPC
