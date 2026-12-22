/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.DualBoolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction
public import CslibFrontier.Logics.Propositional.Pigeonhole.GraphFunctional
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.DualEncoding
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SizeDegree

/-!
# Polynomial calculus degree lower bound for the functional pigeonhole principle on graphs

[Mikša and Nordström, Theorem 5.8][MiksaNordstrom2024]: if `G` is a bipartite graph between `m`
pigeons and `n` holes in which every pigeon has at most `d` neighbouring holes and every set of at
most `s` pigeons has at least `c` unique-neighbour holes per pigeon, then every polynomial calculus
refutation of the functional pigeonhole formula `FPHP(G)`
(`Cslib.Logic.PL.CNF.graphFunctionalPigeonhole`) has degree about `c s / (2 d)`.

## Proof

Following the source, the variables `x_{u,v}` of the edges of `G` are grouped into the right
clusters `V_v = {x_{u',v'} | u' ∈ N(v)}` of the holes `v`, so a variable `x_{u,v'}` lies in the
`#N(u) ≤ d` clusters of the neighbours of `u`: the clusters overlap at most `d` times
(`Cslib.Logic.PL.PC.ClusteredAxioms`, `ExpansionReduction.lean`). The left cluster of a pigeon
`u` is its pigeon axiom `∏_{v ∈ N(u)} (1 - x_{u,v})`; the hole and functionality axioms are the
background. The assignment that puts `u` in `v` and puts every other edge variable of the cluster
`V_v` to `false` satisfies the pigeon clause of `u` (its violation polynomial is zero) and either
satisfies or leaves unchanged every background clause, so the representation is respectful
(equation (5.2) of the source). The expansion operator of
`ExpansionReduction.lean` then shows that the pigeon axioms have no refutation of low degree
modulo the background; a polynomial calculus refutation of `FPHP(G)` is one of these.

## Main results

* `Cslib.Logic.PL.PC.graphFPHPCluster`: the clustered representation of `FPHP(G)`, with its
  compatibility (`graphFPHPCluster_isCompatible`), respectfulness
  (`graphFPHPCluster_isRespectful`, equation (5.2) of the source) and boundary expansion
  (`graphFPHPCluster_isBoundaryExpander`).
* `Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole`: no polynomial calculus
  refutation of degree at most `K` when `d (K + 1) ≤ c s / 2` (Theorem 5.8, degree).
* `Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole_pcr`: the same for `PCR`.
* `Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole`,
  `Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_graphFunctionalPigeonhole`: the size bound
  `exp ((D - max d 2 - 2) ^ 2 / (4 N))` for `PC` (`8 N` for `PCR`), by the size–degree tradeoff
  of [ImpagliazzoPudlakSgall1999]. The `PC` statements above are for the clauses encoded with `1`
  read as true (`CNF.toBoolPolys`); the source encodes them with `1` read as false (`(2.2)`,
  `CNF.toDualBoolPolys`). The degree bound is the same in both (`DualEncoding.lean`), and the size
  bound is proved for each encoding from its own inputs; the statements in the encoding of the
  source are the last bullet. With `d`, `c` and `s / n` constants, `N ≤ d m` and `m = O (n)`, it is
  `exp (Ω (n))`; with `N = d m` the bound is `exp (Θ (s ^ 2 / m))` in general, an arithmetic
  statement about the formula: boundary expansion with fixed `c`, `d` and `s / n` is not available
  for `m = n ^ 2` and large `n`.
* `Cslib.Logic.PL.PC.not_refutableInDegree_graphFunctionalPigeonhole_dual`,
  `Cslib.Logic.PL.PC.le_of_refutableInDegree_graphFunctionalPigeonhole_dual`,
  `Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole_dual`: Theorem 5.8 for
  `PC` with the clauses encoded as in `(2.2)` of the source (`1` read as false): the degree bound
  carried along `X v ↦ 1 - X v` (`Cslib.Logic.PL.PC.refutableInDegree_toDualBoolPolys_iff`), and
  the size bound by the size–degree tradeoff applied to the inputs of this encoding, which have
  degree at most `max d 2` (`totalDegree_le_of_mem_graphFunctionalPigeonhole_dual`).

## Implementation notes

* **One degree weaker than the source (a stated deviation).** The source (Theorem 5.8, via
  Corollary 4.14) excludes every degree `≤ c s / (2 d)`, i.e. proves degree `> c s / (2 d)`. Here
  `d (K + 1) ≤ c s / 2` excludes degree `K`, so refutations have degree `≥ ⌊c s / (2 d)⌋`; for an
  integer degree this is one degree less, not a rounding of the same statement. It is the gap of
  `Cslib.Logic.PL.PC.ClusteredAxioms.one_notMem_cubeDerivableModulo` for overlap `d`, which comes
  from derivability on the cube (`cubeDerivableModulo`, `IsPseudoReduction`) working with degree
  `K + 1` where the source's operator needs degree `K`; see the implementation notes of
  `ExpansionReduction.lean`. The same gap is in the library's own `d = 1` hypothesis. It does not
  affect the size theorems, whose constants are not optimised.
* The background contains each hole axiom and functionality axiom once for every pair of distinct
  pigeons or holes, not only for `a < a'` and `w < w'`; the clauses of the formula are among them
  and all are satisfied by the assignment with every variable false.
* The size bounds count monomials in `PC.size`, as `Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size`
  does.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 3.3 (clauses (3.7a)–(3.7c)) and Section 5, Theorem 5.8
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Cslib.BitString Cslib.Bipartite Cslib.Logic.PL.CNF Cslib.Logic.PL.Algebraic

variable {m n : ℕ} {𝕜 : Type*}

section Cluster

variable [CommRing 𝕜]

/-- The clustered representation of the functional pigeonhole formula `FPHP(G)` of a bipartite
graph `G` [Mikša and Nordström, Theorem 5.8][MiksaNordstrom2024]. The variables are the edges of
`G`. The left cluster of a pigeon `u` is its pigeon axiom; the background is the hole and
functionality axioms; the variable `x_{u,v}` lies in the clusters of the neighbours of `u`, which
is `V_v = {x_{u',v'} | u' ∈ N(v)}` for each hole `v`. Axioms are functions on the cube. -/
@[expose] noncomputable def graphFPHPCluster (G : Fin m → Fin n → Bool) (𝕜 : Type*) [CommRing 𝕜] :
    ClusteredAxioms 𝕜 {e : Fin m × Fin n // G e.1 e.2 = true} (Fin m) (Fin n) where
  axioms u := {evalCubeHom _ 𝕜 ((graphPigeonClause G u).toBoolPoly 𝕜)}
  background :=
    {f | ∃ (a a' : Fin m) (w : Fin n) (ha : G a w = true) (ha' : G a' w = true), a ≠ a' ∧
        f = evalCubeHom _ 𝕜 ((graphHoleClause G a a' w ha ha').toBoolPoly 𝕜)} ∪
    {f | ∃ (a : Fin m) (w w' : Fin n) (hw : G a w = true) (hw' : G a w' = true), w ≠ w' ∧
        f = evalCubeHom _ 𝕜 ((graphFunctionalClause G a w w' hw hw').toBoolPoly 𝕜)}
  clusters e := {v | G e.val.1 v = true}
  nbrs u := {v | G u v = true}

variable {G : Fin m → Fin n → Bool}

@[simp] theorem mem_nbrs_graphFPHPCluster (u : Fin m) (v : Fin n) :
    v ∈ (graphFPHPCluster G 𝕜).nbrs u ↔ G u v = true := by
  simp [graphFPHPCluster]

@[simp] theorem mem_vars_graphFPHPCluster (v : Fin n)
    (e : {e : Fin m × Fin n // G e.1 e.2 = true}) :
    e ∈ (graphFPHPCluster G 𝕜).vars v ↔ G e.val.1 v = true := by
  simp [ClusteredAxioms.mem_vars, graphFPHPCluster]

/-- The function of a clause on the cube is `0` where the clause holds and `1` where it fails. -/
private theorem evalCubeHom_toBoolPoly_apply {V : Type*} (c : Clause V) (x : V → Bool) :
    evalCubeHom V 𝕜 (c.toBoolPoly 𝕜) x = if c.eval x then 0 else 1 := by
  simp [Clause.eval_toBoolPoly]

/-- The functions of the clauses of the formula lie among the axioms and the background. -/
theorem graphFPHPCluster_subset :
    evalCubeHom _ 𝕜 '' {g | g ∈ (graphFunctionalPigeonhole G).toBoolPolys 𝕜} ⊆
      (graphFPHPCluster G 𝕜).background ∪ ⋃ u, (graphFPHPCluster G 𝕜).axioms u := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
  rcases mem_graphFunctionalPigeonhole.1 hc with h | ⟨u, v, v', hv, hv', hlt, rfl⟩
  · rcases mem_graphPigeonhole.1 h with ⟨u, rfl⟩ | ⟨u, u', v, hu, hu', hlt, rfl⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨u, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, u', v, hu, hu', hlt.ne, rfl⟩)
  · exact Or.inl (Or.inr ⟨u, v, v', hv, hv', hlt.ne, rfl⟩)

/-- The pigeon axioms depend only on the variables of their own pigeon. -/
theorem graphFPHPCluster_isCompatible : (graphFPHPCluster G 𝕜).IsCompatible := by
  intro u f hf x y hxy
  obtain rfl := Set.mem_singleton_iff.1 hf
  have key : ∀ v (h : G u v = true), x ⟨(u, v), h⟩ = y ⟨(u, v), h⟩ := fun v h =>
    hxy ⟨(u, v), h⟩ (by simp [graphFPHPCluster])
  have : (graphPigeonClause G u).eval x = (graphPigeonClause G u).eval y := by
    rw [Bool.eq_iff_iff, eval_graphPigeonClause, eval_graphPigeonClause]
    simp only [key]
  rw [evalCubeHom_toBoolPoly_apply, evalCubeHom_toBoolPoly_apply, this]

/-- Boundary expansion of the graph `G` is boundary expansion of the clustered representation. -/
theorem graphFPHPCluster_isBoundaryExpander {s c : ℝ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J)) :
    (graphFPHPCluster G 𝕜).IsBoundaryExpander s c := by
  intro J hJ
  have hbd : (graphFPHPCluster G 𝕜).boundary J =
      uniqueNeighbors (fun u v => G u v = true) J := by
    ext v
    rw [ClusteredAxioms.boundary, mem_uniqueNeighbors_iff, mem_uniqueNeighbors_iff]
    simp
  rw [hbd]
  exact hexp J hJ

/-- Every variable lies in at most `d` clusters when every pigeon has at most `d` neighbours. -/
theorem card_clusters_graphFPHPCluster_le {d : ℕ} (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (e : {e : Fin m × Fin n // G e.1 e.2 = true}) : #((graphFPHPCluster G 𝕜).clusters e) ≤ d :=
  hdeg e.val.1

/-- The background has a common zero, the assignment putting no pigeon in a hole. -/
theorem graphFPHPCluster_one_notMem_span [Nontrivial 𝕜] :
    (1 : ({e : Fin m × Fin n // G e.1 e.2 = true} → Bool) → 𝕜) ∉
      Ideal.span (graphFPHPCluster G 𝕜).background :=
  ClusteredAxioms.one_notMem_span_background (x := fun _ => false) fun g hg => by
    rcases hg with ⟨a, a', w, ha, ha', _, rfl⟩ | ⟨a, w, w', hw, hw', _, rfl⟩ <;>
      rw [evalCubeHom_toBoolPoly_apply] <;>
      simp [graphHoleClause, graphFunctionalClause, Clause.eval, Literal.eval]

end Cluster

section Respectful

variable [Field 𝕜] {V : Type*} [DecidableEq V]

/-- A restriction that sets a variable of a two-literal negative clause to `false` makes the
clause hold, so its violation polynomial is zero. -/
private theorem restrictOn_negPair_eq_zero {D : Finset V} {b : V → Bool} {e₁ e₂ : V}
    (h : (e₁ ∈ D ∧ b e₁ = false) ∨ (e₂ ∈ D ∧ b e₂ = false)) :
    restrictOn 𝕜 D b
        (evalCubeHom V 𝕜 (Clause.toBoolPoly 𝕜 ([(e₁, false), (e₂, false)] : Clause V))) =
      0 := by
  funext x
  rw [restrictOn_apply, evalCubeHom_toBoolPoly_apply]
  have : Clause.eval (D.piecewise b x) ([(e₁, false), (e₂, false)] : Clause V) = true := by
    rw [Clause.eval_eq_true_iff]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(e₁, false), by simp, by simp [Finset.piecewise_eq_of_mem _ _ _ h1, h2]⟩
    · exact ⟨(e₂, false), by simp, by simp [Finset.piecewise_eq_of_mem _ _ _ h1, h2]⟩
  simp [this]

/-- A restriction of variables outside a two-literal clause leaves it unchanged. -/
private theorem restrictOn_negPair_eq_self {D : Finset V} {b : V → Bool} {e₁ e₂ : V}
    (h₁ : e₁ ∉ D) (h₂ : e₂ ∉ D) :
    restrictOn 𝕜 D b
        (evalCubeHom V 𝕜 (Clause.toBoolPoly 𝕜 ([(e₁, false), (e₂, false)] : Clause V))) =
      evalCubeHom V 𝕜 (Clause.toBoolPoly 𝕜 ([(e₁, false), (e₂, false)] : Clause V)) := by
  funext x
  rw [restrictOn_apply, evalCubeHom_toBoolPoly_apply, evalCubeHom_toBoolPoly_apply]
  have : Clause.eval (D.piecewise b x) ([(e₁, false), (e₂, false)] : Clause V) =
      Clause.eval x ([(e₁, false), (e₂, false)] : Clause V) := by
    simp [Clause.eval, Literal.eval, Finset.piecewise_eq_of_notMem _ _ _ h₁,
      Finset.piecewise_eq_of_notMem _ _ _ h₂]
  rw [this]

variable {G : Fin m → Fin n → Bool}

/-- **Equation (5.2) of the source**: for every edge `(u, v)`, putting `u` in `v` and no other
pigeon of `N(v)` in a hole satisfies the pigeon clause of `u` (zeroes its violation polynomial) and
satisfies or does not touch every hole and functionality clause; the other edge variables of
`V_v`, among them those of `u`, are set to `false`. -/
theorem graphFPHPCluster_isRespectful : (graphFPHPCluster G 𝕜).IsRespectful := by
  intro u v hv
  have hGv : G u v = true := by simpa [graphFPHPCluster] using hv
  refine ⟨fun e => decide (e.val = (u, v)), ?_, ?_⟩
  · rintro f rfl
    funext x
    rw [restrictOn_apply, evalCubeHom_toBoolPoly_apply]
    have : (graphPigeonClause G u).eval ((graphFPHPCluster G 𝕜).vars v |>.piecewise
        (fun e => decide (e.val = (u, v))) x) = true := by
      refine (eval_graphPigeonClause G _ u).2 ⟨v, hGv, ?_⟩
      rw [Finset.piecewise_eq_of_mem _ _ _ (by simpa using hGv)]
      simp
    simp [this]
  · rintro g (⟨a, a', w, ha, ha', hne, rfl⟩ | ⟨a, w, w', hw, hw', hne, rfl⟩)
    · unfold graphHoleClause
      by_cases hwv : w = v
      · have hav : G a v = true := hwv ▸ ha
        have hav' : G a' v = true := hwv ▸ ha'
        refine Or.inl (restrictOn_negPair_eq_zero ?_)
        by_cases hau : a = u
        · have hau' : a' ≠ u := fun h => hne (hau.trans h.symm)
          exact Or.inr ⟨by simpa using hav', by simp [hwv, hau']⟩
        · exact Or.inl ⟨by simpa using hav, by simp [hwv, hau]⟩
      · by_cases hm1 : (⟨(a, w), ha⟩ : {e : Fin m × Fin n // G e.1 e.2 = true}) ∈
            (graphFPHPCluster G 𝕜).vars v
        · exact Or.inl (restrictOn_negPair_eq_zero (Or.inl ⟨hm1, by simp [hwv]⟩))
        · by_cases hm2 : (⟨(a', w), ha'⟩ : {e : Fin m × Fin n // G e.1 e.2 = true}) ∈
              (graphFPHPCluster G 𝕜).vars v
          · exact Or.inl (restrictOn_negPair_eq_zero (Or.inr ⟨hm2, by simp [hwv]⟩))
          · exact Or.inr (restrictOn_negPair_eq_self hm1 hm2)
    · unfold graphFunctionalClause
      by_cases hav : G a v = true
      · refine Or.inl (restrictOn_negPair_eq_zero ?_)
        by_cases hwv : w = v
        · have hw'v : w' ≠ v := fun h => hne (hwv.trans h.symm)
          exact Or.inr ⟨by simpa using hav, by simp [hw'v]⟩
        · exact Or.inl ⟨by simpa using hav, by simp [hwv]⟩
      · exact Or.inr (restrictOn_negPair_eq_self (by simpa using hav) (by simpa using hav))

end Respectful

section DualDegree

variable [CommRing 𝕜] {G : Fin m → Fin n → Bool}

/-- The polynomials of `FPHP(G)` with `1` read as false, with the Boolean axioms, have degree at
most `max d 2`. -/
theorem totalDegree_le_of_mem_graphFunctionalPigeonhole_dual {d : ℕ}
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    {f : MvPolynomial {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜}
    (hf : f ∈ (graphFunctionalPigeonhole G).toDualBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) : f.totalDegree ≤ max d 2 := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact (Clause.totalDegree_toDualBoolPoly_le c).trans
      (length_le_of_mem_graphFunctionalPigeonhole hdeg hc)
  · obtain ⟨l, rfl⟩ := mem_boolAxioms.1 hf
    exact (totalDegree_boolAxiom_le l).trans (le_max_right _ _)

end DualDegree

section Degree

variable [Field 𝕜] {G : Fin m → Fin n → Bool}

/-- Derivability on the cube from some axioms implies derivability modulo any ideal from more. -/
theorem cubeDerivable_le_cubeDerivableModulo {V : Type*} {I : Ideal ((V → Bool) → 𝕜)}
    {F F' : Set ((V → Bool) → 𝕜)} {k : ℕ} (h : F ⊆ F') :
    cubeDerivable F k ≤ cubeDerivableModulo I F' k := by
  rw [← cubeDerivableModulo_bot]
  refine cubeDerivableModulo_le (fun f hf q hq hqf => ?_) fun _ p hp q hq hqp => ?_
  · obtain rfl := sub_eq_zero.1 (Ideal.mem_bot.1 hqf)
    exact mem_cubeDerivableModulo_of_sub_mem (Set.insert_subset_insert h hf) hq
      (by rw [sub_self]; exact I.zero_mem)
  · obtain rfl := sub_eq_zero.1 (Ideal.mem_bot.1 hqp)
    exact mem_cubeDerivableModulo_of_sub_bitVal_mul_mem hp hq (by rw [sub_self]; exact I.zero_mem)

/-- **Theorem 5.8 of [MiksaNordstrom2024], degree.** Let `G` be a bipartite graph between `m`
pigeons and `n` holes in which every pigeon has at most `d ≥ 1` neighbours, and every set of at
most `s ≥ 1` pigeons has at least `c` unique neighbours per pigeon. If `d (K + 1) ≤ c s / 2`, no
polynomial calculus refutation of `FPHP(G)` has degree at most `K`.

The clauses are encoded with `1` read as true (`CNF.toBoolPolys`), not as in `(2.2)` of the source,
which reads `1` as false (`CNF.toDualBoolPolys`). The substitution `X v ↦ 1 - X v` exchanges the
two systems and preserves degrees; the statement in the encoding of the source is
`not_refutableInDegree_graphFunctionalPigeonhole_dual`.

**Deviation from the source:** the source's bound is `> c s / (2 d)`; this one is
`≥ ⌊c s / (2 d)⌋`, one degree weaker (the gap of `one_notMem_cubeDerivableModulo`; see the module
documentation). -/
theorem not_refutableInDegree_graphFunctionalPigeonhole {s c : ℝ} {d K : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hK : (d : ℝ) * (K + 1) ≤ c * s / 2) :
    ¬ RefutableInDegree
      ((graphFunctionalPigeonhole G).toBoolPolys 𝕜 ++
        boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K := by
  intro h
  exact (graphFPHPCluster G 𝕜).one_notMem_cubeDerivableModulo hd1
    (card_clusters_graphFPHPCluster_le hdeg) (graphFPHPCluster_isBoundaryExpander hexp) hs
    graphFPHPCluster_isCompatible graphFPHPCluster_isRespectful hK graphFPHPCluster_one_notMem_span
    (cubeDerivable_le_cubeDerivableModulo graphFPHPCluster_subset h.one_mem_cubeDerivable)

/-- **Theorem 5.8 of [MiksaNordstrom2024], degree, for `PCR`.** The same degree bound holds for
polynomial calculus resolution refutations of `FPHP(G)`. -/
theorem not_refutableInDegree_graphFunctionalPigeonhole_pcr {s c : ℝ} {d K : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hK : (d : ℝ) * (K + 1) ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphFunctionalPigeonhole G).toPCRPolys 𝕜) K := fun h =>
  not_refutableInDegree_graphFunctionalPigeonhole hd1 hdeg hexp hs hK
    (h.of_pcr fun _ hc => nodup_of_mem_graphFunctionalPigeonhole hc)

/-- **Theorem 5.8 of [MiksaNordstrom2024], degree, as a lower bound.** Under the hypotheses of
`not_refutableInDegree_graphFunctionalPigeonhole`, every polynomial calculus refutation of
`FPHP(G)` has degree at least `D` when `d D ≤ c s / 2`. -/
theorem le_of_refutableInDegree_graphFunctionalPigeonhole {s c : ℝ} {d D e : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2)
    (he : RefutableInDegree ((graphFunctionalPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) e) : D ≤ e := by
  by_contra! hlt
  refine not_refutableInDegree_graphFunctionalPigeonhole hd1 hdeg hexp hs (K := e) ?_ he
  calc (d : ℝ) * (e + 1) ≤ d * D := by gcongr; exact_mod_cast hlt
    _ ≤ _ := hD

/-- The degree lower bound of `le_of_refutableInDegree_graphFunctionalPigeonhole` for `PCR`. -/
theorem le_of_refutableInDegree_graphFunctionalPigeonhole_pcr {s c : ℝ} {d D e : ℕ}
    (hd1 : 1 ≤ d) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2)
    (he : RefutableInDegree ((graphFunctionalPigeonhole G).toPCRPolys 𝕜) e) : D ≤ e :=
  le_of_refutableInDegree_graphFunctionalPigeonhole hd1 hdeg hexp hs hD
    (he.of_pcr fun _ hc => nodup_of_mem_graphFunctionalPigeonhole hc)

/-- The graph `G` has an edge when some set of at most `s ≥ 1` pigeons expands by a factor
`c > 0`. -/
theorem card_edges_pos {s c : ℝ} (hm : 0 < m)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hc : 0 < c) : 0 < Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} := by
  have h := hexp {⟨0, hm⟩} (by simpa using hs)
  simp only [card_singleton, Nat.cast_one, mul_one] at h
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by exact_mod_cast hc.trans_le h)
  obtain ⟨i, -, hi, -⟩ := mem_uniqueNeighbors_iff.1 hv
  exact Fintype.card_pos_iff.2 ⟨⟨(i, v), hi⟩⟩

/-- The polynomials of `FPHP(G)` with the Boolean axioms have degree at most `max d 2`. -/
theorem totalDegree_le_of_mem_graphFunctionalPigeonhole {d : ℕ}
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    {f : MvPolynomial {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜}
    (hf : f ∈ (graphFunctionalPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) : f.totalDegree ≤ max d 2 := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact (Clause.totalDegree_toBoolPoly_le c).trans
      (length_le_of_mem_graphFunctionalPigeonhole hdeg hc)
  · obtain ⟨l, rfl⟩ := mem_boolAxioms.1 hf
    exact (totalDegree_boolAxiom_le l).trans (le_max_right _ _)

/-- The `PCR` polynomials of `FPHP(G)` have degree at most `max d 2`. -/
theorem totalDegree_le_of_mem_graphFunctionalPigeonhole_pcr {d : ℕ}
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    {f : MvPolynomial (Literal {e : Fin m × Fin n // G e.1 e.2 = true}) 𝕜}
    (hf : f ∈ (graphFunctionalPigeonhole G).toPCRPolys 𝕜) : f.totalDegree ≤ max d 2 := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact c.totalDegree_toPCRPoly_le.trans
      ((List.toFinset_card_le c).trans (length_le_of_mem_graphFunctionalPigeonhole hdeg hc))
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
    exact (PCR.totalDegree_complementAxiom_le v).trans (one_le_two.trans (le_max_right _ _))
  · obtain ⟨l, rfl⟩ := mem_boolAxioms.1 hf
    exact (totalDegree_boolAxiom_le l).trans (le_max_right _ _)

/-- The graph has an edge when a nonempty degree gap `0 < D` is allowed by the expansion. -/
theorem card_edges_pos_of_size {s c : ℝ} {d D : ℕ} (hd1 : 1 ≤ d) (hm : 0 < m)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2) (hD0 : 0 < D) :
    0 < Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} := by
  have hDpos : (0 : ℝ) < d * D := mul_pos (by exact_mod_cast hd1) (by exact_mod_cast hD0)
  have hc : 0 < c := by
    by_contra! hc
    nlinarith
  exact card_edges_pos hm hexp hs hc

/-- **Size bound for `PC` with the clauses encoded with `1` read as true.** Under the hypotheses of
the degree bound with `d D ≤ c s / 2` and `max d 2 + 2 ≤ D`, every polynomial calculus refutation of
`CNF.toBoolPolys` of `FPHP(G)` with the Boolean axioms has at least
`exp ((D - max d 2 - 2) ^ 2 / (4 N))` monomials, where `N ≥` the number of edges of `G`.

This is not the statement of Theorem 5.8, which encodes the clauses as in `(2.2)` of the source
with `1` read as false: the substitution `X v ↦ 1 - X v` preserves degrees but not the number of
monomials of a line, so neither size bound follows from the other. The size bound of the source is
`exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole_dual`. -/
theorem exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole {s c : ℝ} {d D N S : ℕ}
    (hd1 : 1 ≤ d) (hm : 0 < m) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2) (hgap : max d 2 + 2 ≤ D)
    (hN : Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ N)
    (hS : RefutableInSize ((graphFunctionalPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) S) :
    Real.exp ((((D : ℝ) - (max d 2 : ℕ) - 2) ^ 2) / (4 * N)) ≤ S := by
  obtain ⟨ls, hls, h1, hlen⟩ := hS
  have hE := card_edges_pos_of_size hd1 hm hexp hs hD (by omega)
  have hD' : ∀ e, RefutableInDegree ((graphFunctionalPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) e → D ≤ e := fun e he =>
    le_of_refutableInDegree_graphFunctionalPigeonhole hd1 hdeg hexp hs hD he
  have hF : ∀ f ∈ (graphFunctionalPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜, f.totalDegree ≤ max d 2 :=
    fun f hf => totalDegree_le_of_mem_graphFunctionalPigeonhole hdeg hf
  refine le_trans ?_ ((hls.exp_sq_div_le_size h1
    (fun v => List.mem_append_right _ (boolAxiom_mem_boolAxioms v)) hF hD' hgap).trans
      (Nat.cast_le.2 hlen))
  gcongr

/-- **Theorem 5.8 of [MiksaNordstrom2024], size, for `PCR`.** The same with twin variables: every
refutation has at least `exp ((D - max d 2 - 2) ^ 2 / (8 N))` monomials. -/
theorem exp_le_of_pcr_refutableInSize_graphFunctionalPigeonhole {s c : ℝ} {d D N S : ℕ}
    (hd1 : 1 ≤ d) (hm : 0 < m) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2) (hgap : max d 2 + 2 ≤ D)
    (hN : Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ N)
    (hS : RefutableInSize ((graphFunctionalPigeonhole G).toPCRPolys 𝕜) S) :
    Real.exp ((((D : ℝ) - (max d 2 : ℕ) - 2) ^ 2) / (8 * N)) ≤ S := by
  obtain ⟨ls, hls, h1, hlen⟩ := hS
  have hE := card_edges_pos_of_size hd1 hm hexp hs hD (by omega)
  have hD' : ∀ e, RefutableInDegree ((graphFunctionalPigeonhole G).toPCRPolys 𝕜) e → D ≤ e :=
    fun e he => le_of_refutableInDegree_graphFunctionalPigeonhole_pcr hd1 hdeg hexp hs hD he
  have hF : ∀ f ∈ (graphFunctionalPigeonhole G).toPCRPolys 𝕜, f.totalDegree ≤ max d 2 :=
    fun f hf => totalDegree_le_of_mem_graphFunctionalPigeonhole_pcr hdeg hf
  refine le_trans ?_ ((hls.exp_sq_div_le_size h1
    (fun l => (graphFunctionalPigeonhole G).axioms_subset_toPCRPolys (PCR.boolAxiom_mem_axioms l))
    hF hD' hgap).trans (Nat.cast_le.2 hlen))
  have hcard : (4 : ℝ) * Fintype.card (Literal {e : Fin m × Fin n // G e.1 e.2 = true}) =
      8 * Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} := by
    simp only [Literal, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcard]
  gcongr

/-- **Theorem 5.8 of [MiksaNordstrom2024], degree, for `PC` in the encoding of the source.** The
clauses of `FPHP(G)` are encoded as in `(2.2)`, with `1` read as false
(`Cslib.Logic.PL.CNF.toDualBoolPolys`). The statement is that of
`not_refutableInDegree_graphFunctionalPigeonhole`, which has `toBoolPolys`: the two systems are
exchanged by `X v ↦ 1 - X v`, which preserves degrees. -/
theorem not_refutableInDegree_graphFunctionalPigeonhole_dual {s c : ℝ} {d K : ℕ} (hd1 : 1 ≤ d)
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hK : (d : ℝ) * (K + 1) ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphFunctionalPigeonhole G).toDualBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K := fun h =>
  not_refutableInDegree_graphFunctionalPigeonhole hd1 hdeg hexp hs hK
    (refutableInDegree_toDualBoolPolys_iff.1 h)

/-- **Theorem 5.8 of [MiksaNordstrom2024], degree, as a lower bound, for `PC` in the encoding of the
source.** Under the hypotheses of `not_refutableInDegree_graphFunctionalPigeonhole_dual`, every
refutation of `FPHP(G)` has degree at least `D` when `d D ≤ c s / 2`. -/
theorem le_of_refutableInDegree_graphFunctionalPigeonhole_dual {s c : ℝ} {d D e : ℕ}
    (hd1 : 1 ≤ d) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2)
    (he : RefutableInDegree ((graphFunctionalPigeonhole G).toDualBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) e) : D ≤ e :=
  le_of_refutableInDegree_graphFunctionalPigeonhole hd1 hdeg hexp hs hD
    (refutableInDegree_toDualBoolPolys_iff.1 he)

/-- **Theorem 5.8 of [MiksaNordstrom2024], size, for `PC` in the encoding of the source.** Let `G`
be a bipartite graph between `m` pigeons and `n` holes in which every pigeon has at most
`d ≥ 1` neighbours and every set of at most `s ≥ 1` pigeons has at least `c` unique neighbours per
pigeon. If `d D ≤ c s / 2` and `max d 2 + 2 ≤ D`, every polynomial calculus refutation of `FPHP(G)`
with the clauses encoded as in `(2.2)` of the source has at least
`exp ((D - max d 2 - 2) ^ 2 / (4 N))` monomials, where `N` bounds the number of edges of `G`.

The inputs of this encoding, with the Boolean axioms, have degree at most `max d 2`
(`Cslib.Logic.PL.Clause.totalDegree_toDualBoolPoly_le`), and the refutation has degree at least `D`
by `le_of_refutableInDegree_graphFunctionalPigeonhole_dual`, so the size–degree tradeoff applies to
this encoding directly. It does not follow from
`exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole`, which counts the monomials of a
refutation of the polynomials of `toBoolPolys`. -/
theorem exp_le_of_pc_refutableInSize_graphFunctionalPigeonhole_dual {s c : ℝ} {d D N S : ℕ}
    (hd1 : 1 ≤ d) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2) (hgap : max d 2 + 2 ≤ D)
    (hN : Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ N)
    (hS : RefutableInSize ((graphFunctionalPigeonhole G).toDualBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) S) :
    Real.exp ((((D : ℝ) - (max d 2 : ℕ) - 2) ^ 2) / (4 * N)) ≤ S := by
  obtain ⟨ls, hls, h1, hlen⟩ := hS
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    have hnil : (graphFunctionalPigeonhole G).toDualBoolPolys 𝕜 ++
        boolAxioms {e : Fin 0 × Fin n // G e.1 e.2 = true} 𝕜 = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun f hf => ?_
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨c, hc, -⟩ := List.mem_map.1 hf
        simp [graphFunctionalPigeonhole, graphPigeonhole] at hc
      · obtain ⟨y, -⟩ := mem_boolAxioms.1 hf
        exact y.val.1.elim0
    rw [hnil] at hls
    simp [hls.eq_nil_of_nil] at h1
  have hE := card_edges_pos_of_size hd1 hm hexp hs hD (by omega)
  refine le_trans ?_ ((hls.exp_sq_div_le_size h1
    (fun v => List.mem_append_right _ (boolAxiom_mem_boolAxioms v))
    (fun f hf => totalDegree_le_of_mem_graphFunctionalPigeonhole_dual hdeg hf)
    (fun e he => le_of_refutableInDegree_graphFunctionalPigeonhole_dual hd1 hdeg hexp hs hD he)
    hgap).trans (Nat.cast_le.2 hlen))
  gcongr

end Degree

end Cslib.Logic.PL.PC
