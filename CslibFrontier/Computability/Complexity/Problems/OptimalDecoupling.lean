/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Decoupling
public import CslibFrontier.Computability.Complexity.Problems.SmallestTemporalNetwork
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-! # Finding the best temporal decoupling is NP-hard

A decoupling of a simple temporal network gives each agent its own constraints, so that the agents
can schedule their time-points independently (`Algorithms.TemporalNetworks.IsDecoupling`). There can
be many, and a score says how good each one is. This module proves that it is NP-hard to decide
whether some decoupling reaches a given score, for two agents and quadratic scores
([Planken, de Weerdt and Witteveen][PlankenEtAl2010], Theorem 2).

## Main definitions

* `Cslib.Complexity.OptimalDecoupling.Instance`: a network with time-points for two agents, a score
  and a bound. The score is a polynomial in the shortest distances of the decoupling, with integer
  coefficients, given by its list of monomials.
* `Cslib.Complexity.OptimalDecoupling.HasDecouplingWithScore`: some decoupling reaches the bound.

## Main results

* `Cslib.Complexity.OptimalDecoupling.hasDecouplingWithScore_npHard`: this is NP-hard.
* `Cslib.Complexity.OptimalDecoupling.hasDecouplingWithScore_nonneg_quadratic_npHard`: it
  stays NP-hard when the score has degree at most two and no negative coefficient. This is not in
  the source. As long as the distances in it are not negative, such a score never gets worse when
  they grow, so the hardness does not come from a penalty on freedom. In the instances of the
  reduction they are not negative.

## Differences from the source

* **Reduction.** The source reduces from vertex cover, with negative terms in the score that rule
  out values strictly between `0` and `1` and edges without a vertex in the cover. Here the problem
  is independent set, and no term is negative. For each vertex `v` the two agents share a room of
  `1`: if `f v` is the distance from the first agent's time-point to the reference point, and `g v`
  the distance from there to the second agent's, then `f v + g v ≤ 1`. The score is the sum of all
  `f v`, plus `g u + f u * g v` for each edge `(u, v)`, which is at most `1 - f u * f v`. Values
  strictly between `0` and `1` can be rounded one by one, since this estimate is linear in each.
* **Scores.** The source allows any function of the network and its decoupling as a metric, and does
  not say how it is given as input. Here it is a polynomial. It is evaluated at the shortest
  distances of the decoupling, so it does not depend on how the constraints are written. The metric
  in the source's proof is evaluated at the bounds of the constraints.
* **Missing limits.** The distances in the score have to be finite. A network without limits still
  has decouplings that reach any bound with, say, a single distance as the score, since a
  decoupling can add limits as loose as needed.
* **Numbers.** The bounds of the network and the score to reach are integers. The bounds of the
  decoupling lie in any linearly ordered commutative ring, such as the integers or the real numbers.
  The source has real numbers.

In the first theorem the score can have any degree, so that problem may be much harder than NP. The
second theorem says more about the difficulty. Membership in NP is not covered, and neither is the
polynomial-time algorithm of the source for linear metrics.

## References

* [L. R. Planken, M. M. de Weerdt and C. Witteveen, *Optimal Temporal Decoupling in Multiagent
  Systems*][PlankenEtAl2010], Theorem 2
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Algorithms.ShortestPaths Algorithms.TemporalNetworks

namespace OptimalDecoupling

/-- A coefficient times a product of distances. -/
structure Monomial where
  /-- The coefficient. -/
  coeff : ℤ
  /-- The pairs of time-points whose distances are multiplied. -/
  factors : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- The coefficient in signed binary, and the list of pairs. -/
enc_structure encMonomial : Monomial where
  coeff : encIntBin, factors : (encList (encProd encNat encNat))

attribute [local fun_prop] encMonomial_mk_polyTime

/-- An instance: a network, its time-points split between two agents, and a score to reach. -/
structure Instance where
  /-- The network. -/
  network : TemporalNetwork
  /-- The reference time-point, which both agents know. -/
  ref : ℕ
  /-- The time-points of the first agent. The others belong to the second one. -/
  first : List ℕ
  /-- The score of a decoupling, as a polynomial in its shortest distances. -/
  score : List Monomial
  /-- The score to reach. -/
  bound : ℤ
  deriving DecidableEq, Repr

/-- All numbers are in binary. -/
enc_structure enc : Instance where
  network : TemporalNetwork.enc, ref : encNat, first : (encList encNat),
  score : (encList encMonomial), bound : encIntBin

attribute [local fun_prop] enc_mk_polyTime TemporalNetwork.enc_mk_polyTime
  encTemporalConstraint_mk_polyTime

/-- The value of a score for the distances `w`. -/
@[expose] def value {K : Type*} [CommRing K] (p : List Monomial) (w : ℕ → ℕ → K) : K :=
  (p.map fun m => (m.coeff : K) * (m.factors.map fun e => w e.1 e.2).prod).sum

/-- Some decoupling `C` reaches the bound: its shortest distances `c` that occur in the score are
finite, and their values `w` give at least the bound. The reference point and the time-points in the
score have to be listed. -/
@[expose] def HasDecouplingWithScore (K : Type*) [CommRing K] [LinearOrder K]
    (I : Instance) : Prop :=
  ∃ (hz : I.ref ∈ I.network.points)
    (C c : {v // v ∈ I.network.points} → {v // v ∈ I.network.points} → WithTop K)
    (w : ℕ → ℕ → K),
    IsDecoupling ⟨I.ref, hz⟩ (fun v => decide (v.val ∈ I.first)) (I.network.matrix K) C ∧
      IsShortestDistanceMatrix C c ∧
      (∀ m ∈ I.score, ∀ e ∈ m.factors, ∃ hi hj, c ⟨e.1, hi⟩ ⟨e.2, hj⟩ = w e.1 e.2) ∧
      I.bound ≤ value I.score w

/-! ### Rounding -/

section Rounding

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  {V : Finset ℕ} {L : List (ℕ × ℕ)}

/-- The values on `V`, less the products for the pairs in `L`. -/
private def gain (V : Finset ℕ) (L : List (ℕ × ℕ)) (f : ℕ → K) : K :=
  ∑ v ∈ V, f v - (L.map fun e => f e.1 * f e.2).sum

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The gain is linear in each value. -/
private theorem gain_eq (hL : ∀ e ∈ L, e.1 ≠ e.2) (f : ℕ → K) (v : ℕ) :
    gain V L f = (1 - f v) * gain V L (Function.update f v 0) +
      f v * gain V L (Function.update f v 1) := by
  have h₁ : ∀ u, f u = (1 - f v) * Function.update f v 0 u + f v * Function.update f v 1 u :=
    fun u => by by_cases h : u = v <;> simp [h, sub_mul]
  have h₂ : (L.map fun e => f e.1 * f e.2).sum =
      (1 - f v) * (L.map fun e => Function.update f v 0 e.1 * Function.update f v 0 e.2).sum +
        f v * (L.map fun e => Function.update f v 1 e.1 * Function.update f v 1 e.2).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun e he => ?_)
    have := hL e he
    by_cases h : e.1 = v <;> by_cases h' : e.2 = v <;> grind [Function.update_apply]
  unfold gain
  rw [h₂, Finset.sum_congr rfl fun u _ => h₁ u, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- Values between `0` and `1` can be rounded to `0` and `1`, one after the other, without a
loss. -/
private theorem exists_round (hL : ∀ e ∈ L, e.1 ≠ e.2) {f : ℕ → K} (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (T : Finset ℕ) : ∃ g : ℕ → K, (∀ v, 0 ≤ g v ∧ g v ≤ 1) ∧ (∀ v ∈ T, g v = 0 ∨ g v = 1) ∧
      gain V L f ≤ gain V L g := by
  induction T using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, le_rfl⟩
  | insert v T _ ih =>
    obtain ⟨g, hg, hT, h⟩ := ih
    obtain ⟨a, ha, hle⟩ : ∃ a : K, (a = 0 ∨ a = 1) ∧
        gain V L g ≤ gain V L (Function.update g v a) := by
      have := gain_eq hL g v (V := V)
      rcases le_total (gain V L (Function.update g v 0)) (gain V L (Function.update g v 1)) with
        h | h
      · exact ⟨1, .inr rfl, by nlinarith [mul_nonneg (sub_nonneg.mpr (hg v).2) (sub_nonneg.mpr h)]⟩
      · exact ⟨0, .inl rfl, by nlinarith [mul_nonneg (hg v).1 (sub_nonneg.mpr h)]⟩
    refine ⟨Function.update g v a, fun u => ?_, fun u hu => ?_, h.trans hle⟩
    · by_cases hu : u = v
      · subst hu; rcases ha with rfl | rfl <;> simp
      · simpa [hu] using hg u
    · by_cases huv : u = v
      · subst huv; simpa using ha
      · simpa [huv] using hT u (Finset.mem_of_mem_insert_of_ne hu huv)

/-- Some set of points without a pair in `L` has at least as many points as the gain. -/
private theorem exists_independent (hL : ∀ e ∈ L, e.1 ≠ e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V) {f : ℕ → K}
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) : ∃ S ⊆ V, (∀ e ∈ L, ¬ (e.1 ∈ S ∧ e.2 ∈ S)) ∧
      gain V L f ≤ S.card := by
  obtain ⟨g, -, hg, hle⟩ := exists_round (V := V) (fun e he => (hL e he).1) hf V
  let S := V.filter (g · = 1)
  let M := L.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
  have hS : ∀ v ∈ V, g v = if v ∈ S then 1 else 0 := fun v hv => by
    rcases hg v hv with h | h <;> simp [S, hv, h]
  refine ⟨S \ (M.map Prod.fst).toFinset, Finset.sdiff_subset.trans (Finset.filter_subset _ _),
    fun e he ⟨h₁, h₂⟩ => ?_, hle.trans ?_⟩
  · rw [Finset.mem_sdiff] at h₁ h₂
    exact h₁.2 (List.mem_toFinset.mpr (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨he, by simp [h₁.1, h₂.1]⟩)))
  · have h₁ : ∑ v ∈ V, g v = S.card := by
      rw [Finset.sum_congr rfl hS, Finset.sum_ite_mem, Finset.sum_const, nsmul_one,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    have h₂ : (L.map fun e => g e.1 * g e.2).sum = M.length := by
      rw [List.map_congr_left (g := fun e => if e.1 ∈ S ∧ e.2 ∈ S then (1 : K) else 0)
        fun e he => by
          rw [hS _ (hL e he).2.1, hS _ (hL e he).2.2]
          by_cases h : e.1 ∈ S <;> by_cases h' : e.2 ∈ S <;> simp [h, h']]
      simp [M, List.sum_map_ite]
    have h₃ : S.card ≤ (S \ (M.map Prod.fst).toFinset).card + M.length := by
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := (M.map Prod.fst).toFinset)
      have := (M.map Prod.fst).toFinset_card_le
      rw [List.length_map] at this
      omega
    rw [gain, h₁, h₂, sub_le_iff_le_add]
    exact_mod_cast h₃

end Rounding

/-! ### The matrix of a network -/

section Matrix

variable {K : Type*} [CommRing K] [LinearOrder K] {N : TemporalNetwork}
  {i j : {v // v ∈ N.points}}

private theorem le_add_matrix {a b : K}
    (h : ∀ c ∈ N.constraints, c.source = i.val → c.target = j.val → a ≤ b + c.bound) :
    (a : WithTop K) ≤ b + N.matrix K i j := by
  cases hm : N.matrix K i j with
  | top => simp
  | coe m =>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.minimum_mem hm)
    simp only [List.mem_filter, decide_eq_true_eq] at hc
    exact_mod_cast h c hc.1 hc.2.1 hc.2.2

end Matrix

/-! ### The reduction -/

/-- The time-point of the first agent for the vertex `v`. -/
private def fst (v : ℕ) : ℕ := 2 * v + 1

/-- The time-point of the second agent for the vertex `v`. -/
private def snd (v : ℕ) : ℕ := 2 * v + 2

@[simp]
private theorem fst_inj {u v : ℕ} : fst u = fst v ↔ u = v := by simp [fst]

@[simp]
private theorem snd_inj {u v : ℕ} : snd u = snd v ↔ u = v := by simp [snd]

@[simp]
private theorem fst_ne_snd {u v : ℕ} : fst u ≠ snd v := by unfold fst snd; omega

/-- For each vertex, `fst v` is not after `0`, `snd v` is not before `0`, and `snd v` comes at most
`1` after `fst v`. -/
private def net (G : Graph) : TemporalNetwork where
  points := 0 :: (G.distinctVertices.map fst ++ G.distinctVertices.map snd)
  constraints := G.distinctVertices.map (fun v => ⟨0, fst v, 0⟩) ++
    (G.distinctVertices.map (fun v => ⟨snd v, 0, 0⟩) ++
      G.distinctVertices.map fun v => ⟨fst v, snd v, 1⟩)

/-- The distances from `fst v` to `0`, and for each edge `(u, v)` the distance from `0` to `snd u`,
plus that from `fst u` to `0` times that from `0` to `snd v`. -/
private def scoreOf (G : Graph) : List Monomial :=
  G.distinctVertices.map (fun v => ⟨1, [(fst v, 0)]⟩) ++
    ((VertexCover.properEdges G).map (fun e => ⟨1, [(0, snd e.1)]⟩) ++
      (VertexCover.properEdges G).map fun e => ⟨1, [(fst e.1, 0), (0, snd e.2)]⟩)

private def reduce (x : IndependentSetInstance) : Instance where
  network := net x.graph
  ref := 0
  first := x.graph.distinctVertices.map fst
  score := scoreOf x.graph
  bound := (x.m + (VertexCover.properEdges x.graph).length : ℕ)

private theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encIndependentSetInstance enc := by
  have h₁ : ComputableInPolyTime fst encNat encNat := by unfold fst; fun_prop
  have h₂ : ComputableInPolyTime snd encNat encNat := by unfold snd; fun_prop
  have h₃ : ComputableInPolyTime net encGraph TemporalNetwork.enc := by
    unfold net
    fun_prop
  have h₄ : ComputableInPolyTime scoreOf encGraph (encList encMonomial) := by
    unfold scoreOf
    fun_prop
  unfold reduce
  fun_prop

section Correct

variable {K : Type*} [CommRing K] [LinearOrder K]

omit [LinearOrder K] in
private theorem value_scoreOf (G : Graph) (w : ℕ → ℕ → K) : value (scoreOf G) w =
    (G.distinctVertices.map fun v => w (fst v) 0).sum +
      ((VertexCover.properEdges G).map fun e =>
        w 0 (snd e.1) + w (fst e.1) 0 * w 0 (snd e.2)).sum := by
  simp [value, scoreOf, List.sum_map_add, Function.comp_def]

variable [IsStrictOrderedRing K] {G : Graph}

/-- What a decoupling can do for the vertex `v`: the two distances to and from `0` are not negative,
and together at most `1`. -/
private theorem exists_dist {hz : 0 ∈ (net G).points}
    {C c : {v // v ∈ (net G).points} → {v // v ∈ (net G).points} → WithTop K}
    (hd : IsDecoupling ⟨0, hz⟩ (fun v => decide (v.val ∈ G.distinctVertices.map fst))
      ((net G).matrix K) C) (hc : IsShortestDistanceMatrix C c) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ (hf : fst v ∈ (net G).points) (hs : snd v ∈ (net G).points) (f g : K),
      c ⟨_, hf⟩ ⟨0, hz⟩ = f ∧ c ⟨0, hz⟩ ⟨_, hs⟩ = g ∧ 0 ≤ f ∧ 0 ≤ g ∧ f + g ≤ 1 := by
  rw [← Graph.mem_distinctVertices] at hv
  have hf : fst v ∈ (net G).points := by simp [net, hv]
  have hs : snd v ∈ (net G).points := by simp [net, hv]
  have hks : ∀ p, p ∈ (net G).points.attach := fun p => List.mem_attach _ _
  obtain ⟨C', h⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp hd.consistent
  obtain rfl := hc.unique (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks h)
  obtain ⟨h₁, h₂⟩ := (isDecoupling_iff_of_close_eq_inr (fun i => by
    rw [TemporalNetwork.matrix_eq_top]
    · exact le_top
    · simp only [net, List.mem_append, List.mem_map]
      rintro _ (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) <;> simp [fst, snd] <;> omega)
    hd.isLocalPair hks h).mp hd
  have n₁ : (⟨0, hz⟩ : {v // v ∈ (net G).points}) ≠ ⟨_, hf⟩ := by simp [fst]
  have n₂ : (⟨_, hs⟩ : {v // v ∈ (net G).points}) ≠ ⟨0, hz⟩ := by simp [snd]
  have e₁ := (h₁ _ _ n₁ (.inl rfl)).trans
    (TemporalNetwork.matrix_le (c := ⟨0, fst v, 0⟩) (by simp [net, hv]) rfl rfl)
  have e₂ := (h₁ _ _ n₂ (.inr (.inl rfl))).trans
    (TemporalNetwork.matrix_le (c := ⟨snd v, 0, 0⟩) (by simp [net, hv]) rfl rfl)
  have e₃ := (h₂ ⟨_, hf⟩ ⟨_, hs⟩ (by simp [IsLocalPair, n₁.symm, n₂, hv])).trans
    (TemporalNetwork.matrix_le (c := ⟨fst v, snd v, 1⟩) (by simp [net, hv]) rfl rfl)
  rw [← zeroDiag_of_ne C' n₁] at e₁
  rw [← zeroDiag_of_ne C' n₂] at e₂
  rw [← zeroDiag_of_ne C' n₁.symm, ← zeroDiag_of_ne C' n₂.symm] at e₃
  obtain ⟨t₁, t₂⟩ := WithTop.add_ne_top.mp (ne_top_of_le_ne_top WithTop.coe_ne_top e₃)
  obtain ⟨f, ef⟩ := WithTop.ne_top_iff_exists.mp t₁
  obtain ⟨g, eg⟩ := WithTop.ne_top_iff_exists.mp t₂
  refine ⟨hf, hs, f, g, ef.symm, eg.symm, ?_, ?_, ?_⟩
  · simpa using hc.nonneg_add ef.ge e₁
  · simpa using hc.nonneg_add eg.ge e₂
  · rw [← ef, ← eg] at e₃
    simpa using WithTop.coe_le_coe.mp e₃

/-- A decoupling that reaches the bound gives an independent set. -/
private theorem mem_of_hasDecouplingWithScore {x : IndependentSetInstance}
    (h : HasDecouplingWithScore K (reduce x)) : x ∈ IndependentSet := by
  obtain ⟨hz, C, c, w, hd, hc, hw, hb⟩ := h
  obtain ⟨G, m⟩ := x
  have hv : ∀ v ∈ G.vertices, 0 ≤ w (fst v) 0 ∧ w (fst v) 0 ≤ 1 ∧
      ((∃ h₁ h₂, c ⟨0, h₁⟩ ⟨snd v, h₂⟩ = w 0 (snd v)) →
        w 0 (snd v) ≤ 1 - w (fst v) 0) := fun v hv => by
    obtain ⟨hf, hs, f, g, ef, eg, h₁, h₂, h₃⟩ := exists_dist hd hc hv
    obtain ⟨_, _, h⟩ := hw ⟨1, [(fst v, 0)]⟩ (by
      simp [reduce, scoreOf, Graph.mem_distinctVertices.mpr hv]) (fst v, 0) (by simp)
    obtain rfl : f = w (fst v) 0 := WithTop.coe_injective (ef.symm.trans h)
    refine ⟨h₁, by linarith, ?_⟩
    rintro ⟨_, _, h⟩
    obtain rfl : g = w 0 (snd v) := WithTop.coe_injective (eg.symm.trans h)
    linarith
  let L := VertexCover.properEdges G
  let f : ℕ → K := fun v => if v ∈ G.vertices then w (fst v) 0 else 0
  have hL : ∀ e ∈ L, e.1 ≠ e.2 ∧ e.1 ∈ G.distinctVertices.toFinset ∧
      e.2 ∈ G.distinctVertices.toFinset := fun e he => by
    obtain ⟨-, h₁, h₂, h₃⟩ := VertexCover.mem_properEdges.mp he
    simp [Graph.mem_distinctVertices, h₁, h₂, h₃]
  obtain ⟨S, hSV, hS, hle⟩ := exists_independent hL (f := f) fun v => by
    by_cases h : v ∈ G.vertices
    · simpa [f, h] using ⟨(hv v h).1, (hv v h).2.1⟩
    · simp [f, h]
  have hm : m ≤ S.card := by
    suffices ((m + L.length : ℕ) : K) ≤ S.card + L.length by
      push_cast at this
      exact_mod_cast le_of_add_le_add_right this
    have hb' : ((m + L.length : ℕ) : K) ≤ value (scoreOf G) w := by
      simpa [reduce, L] using hb
    refine hb'.trans ?_
    have h₁ : (G.distinctVertices.map fun v => w (fst v) 0).sum =
        ∑ v ∈ G.distinctVertices.toFinset, f v := by
      rw [List.sum_toFinset _ G.nodup_distinctVertices]
      exact congrArg _ (List.map_congr_left fun v h => by
        simp [f, Graph.mem_distinctVertices.mp h])
    have h₂ : (L.map fun e => w 0 (snd e.1) + w (fst e.1) 0 * w 0 (snd e.2)).sum ≤
        (L.map fun e => 1 - f e.1 * f e.2).sum := by
      refine List.sum_le_sum fun e he => ?_
      obtain ⟨-, v₁, v₂, -⟩ := VertexCover.mem_properEdges.mp he
      have g₁ := (hv _ v₁).2.2 (hw ⟨1, [(0, snd e.1)]⟩ (by
        simpa [reduce, scoreOf] using Or.inr ⟨e.2, he⟩) (0, snd e.1) (by simp))
      have g₂ := (hv _ v₂).2.2 (hw ⟨1, [(fst e.1, 0), (0, snd e.2)]⟩ (by
        simpa [reduce, scoreOf] using he) (0, snd e.2) (by simp))
      simp only [f, v₁, v₂, ite_true]
      nlinarith [mul_le_mul_of_nonneg_left g₂ (hv _ v₁).1]
    have h₃ : (L.map fun e => 1 - f e.1 * f e.2).sum =
        L.length - (L.map fun e => f e.1 * f e.2).sum := by
      rw [eq_sub_iff_add_eq, ← List.sum_map_add]
      simp
    rw [value_scoreOf, h₁]
    unfold gain at hle
    linarith
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hm
  refine mem_IndependentSet_iff.mpr ⟨T, fun v h => by
    simpa [Graph.mem_distinctVertices] using hSV (hTS h), ?_, hT⟩
  intro u hu v hv' _ hadj
  obtain ⟨hne, he⟩ := Graph.toSimpleGraph_adj.mp hadj
  have hu' : u ∈ G.vertices := by simpa [Graph.mem_distinctVertices] using hSV (hTS hu)
  have hv'' : v ∈ G.vertices := by simpa [Graph.mem_distinctVertices] using hSV (hTS hv')
  rcases he with he | he
  · exact hS (u, v) (VertexCover.mem_properEdges.mpr ⟨he, hu', hv'', hne⟩) ⟨hTS hu, hTS hv'⟩
  · exact hS (v, u) (VertexCover.mem_properEdges.mpr ⟨he, hv'', hu', hne.symm⟩)
      ⟨hTS hv', hTS hu⟩

/-- The distances of the decoupling for a set `S`: the first agent gets the whole room `1` for the
vertices in `S`, and the second agent for the others. -/
private def distOf (S : Finset ℕ) (a b : ℕ) : K :=
  if b = 0 then if a % 2 = 1 ∧ (a - 1) / 2 ∈ S then 1 else 0
  else if b % 2 = 0 ∧ (b - 1) / 2 ∉ S then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem distOf_fst (S : Finset ℕ) (v : ℕ) :
    distOf S (fst v) 0 = if v ∈ S then (1 : K) else 0 := by
  have h : (2 * v + 1) % 2 = 1 := by omega
  simp [distOf, fst, h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem distOf_snd (S : Finset ℕ) (v : ℕ) :
    distOf S 0 (snd v) = if v ∈ S then (0 : K) else 1 := by
  have h : (2 * v + 1) / 2 = v := by omega
  by_cases hv : v ∈ S <;> simp [distOf, snd, h, hv]

/-- An independent set gives a decoupling that reaches the bound. -/
private theorem hasDecouplingWithScore_of_mem {x : IndependentSetInstance}
    (h : x ∈ IndependentSet) : HasDecouplingWithScore K (reduce x) := by
  obtain ⟨G, m⟩ := x
  obtain ⟨S, hSV, hS, hm⟩ := mem_IndependentSet_iff.mp h
  have hz : 0 ∈ (net G).points := by simp [net]
  let C : {v // v ∈ (net G).points} → {v // v ∈ (net G).points} → WithTop K := fun i j =>
    if i.val = 0 ∨ j.val = 0 then ((distOf S i.val j.val : K) : WithTop K) else ⊤
  let s : {v // v ∈ (net G).points} → K := fun i => distOf S 0 i.val - distOf S i.val 0
  have h₀ : distOf S 0 0 = (0 : K) := by simp [distOf]
  have hC : ∀ {t : {v // v ∈ (net G).points} → K},
      (distanceGraph C).IsFeasiblePotential (fun _ => True) t ↔
        ∀ i, t ⟨0, hz⟩ ≤ t i + distOf S i.val 0 ∧ t i ≤ t ⟨0, hz⟩ + distOf S 0 i.val := by
    intro t
    rw [isFeasiblePotential_distanceGraph_iff]
    refine ⟨fun h i => ⟨?_, ?_⟩, fun h i j => ?_⟩
    · exact_mod_cast (by simpa [C] using h i ⟨0, hz⟩ :
        (t ⟨0, hz⟩ : WithTop K) ≤ t i + (distOf S i.val 0 : K))
    · exact_mod_cast (by simpa [C] using h ⟨0, hz⟩ i :
        (t i : WithTop K) ≤ t ⟨0, hz⟩ + (distOf S 0 i.val : K))
    · obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      by_cases h₁ : i = 0
      · subst h₁; simpa [C] using mod_cast (h ⟨j, hj⟩).2
      by_cases h₂ : j = 0
      · subst h₂; simpa [C] using mod_cast (h ⟨i, hi⟩).1
      · simp [C, h₁, h₂]
  have hs : (distanceGraph C).IsFeasiblePotential (fun _ => True) s := hC.mpr fun ⟨i, hi⟩ => by
    have h : ∀ a b, (0 : K) ≤ distOf S a b := fun a b => by unfold distOf; split_ifs <;> simp
    constructor <;> simp only [s, h₀] <;> linarith [h i 0, h 0 i]
  obtain ⟨c, hc⟩ := exists_isShortestDistanceMatrix_iff.mpr ⟨s, hs⟩
  have hs' := isFeasiblePotential_distanceGraph_iff.mp (hc.isFeasiblePotential_iff.mp hs)
  have hcd : ∀ i j, (i.val = 0 ∨ j.val = 0) → distOf S j.val i.val = (0 : K) →
      c i j = (distOf S i.val j.val : K) := fun i j h h' => by
    refine le_antisymm ((hc.le _ _).trans_eq (ite_eq_left h)) ?_
    have := hs' i j
    cases hw : c i j with
    | top => exact le_top
    | coe a =>
      rw [hw] at this
      norm_cast at this ⊢
      rcases h with h | h <;> simp only [s, h, h₀] at this h' ⊢ <;> linarith
  have hcf : ∀ v (hv : fst v ∈ (net G).points), c ⟨_, hv⟩ ⟨0, hz⟩ = (distOf S (fst v) 0 : K) :=
    fun v hv => hcd _ _ (.inr rfl) (by simp [distOf, fst])
  have hcs : ∀ v (hv : snd v ∈ (net G).points), c ⟨0, hz⟩ ⟨_, hv⟩ = (distOf S 0 (snd v) : K) :=
    fun v hv => hcd _ _ (.inl rfl) (by simp [distOf, snd])
  have hd : IsDecoupling (⟨0, hz⟩ : {v // v ∈ (net G).points})
      (fun v => decide (v.val ∈ G.distinctVertices.map fst)) ((net G).matrix K) C := by
    refine ⟨fun i j hij => ?_, ⟨s, hs⟩, fun t ht => ?_⟩
    · by_contra hl
      simp only [IsLocalPair, not_or, Subtype.ext_iff] at hl
      exact hij (by simpa [C, not_or] using ⟨hl.1, hl.2.1⟩)
    · have ht := hC.mp ht
      refine isFeasiblePotential_distanceGraph_iff.mpr fun ⟨i, hi'⟩ ⟨j, hj'⟩ =>
        le_add_matrix fun e he hi hj => ?_
      simp only at hi hj
      subst hi hj
      simp only [net, List.mem_append, List.mem_map] at he
      rcases he with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩
      · simpa [distOf, fst] using (ht ⟨_, hj'⟩).2
      · simpa [distOf, snd] using (ht ⟨_, hi'⟩).1
      · have h₁ := (ht ⟨_, hi'⟩).1
        have h₂ := (ht ⟨_, hj'⟩).2
        simp only [distOf_fst, distOf_snd] at h₁ h₂
        split_ifs at h₁ h₂ <;> push_cast <;> linarith
  refine ⟨hz, C, c, distOf S, hd, hc, ?_, ?_⟩
  · intro m hm e he
    simp only [reduce, scoreOf, List.mem_append, List.mem_map] at hm
    have hmem : ∀ v ∈ G.vertices, fst v ∈ (net G).points ∧ snd v ∈ (net G).points := fun v hv => by
      simp [net, Graph.mem_distinctVertices, hv]
    rcases hm with ⟨v, hv, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨(hmem v (Graph.mem_distinctVertices.mp hv)).1, hz, hcf _ _⟩
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨hz, (hmem _ (VertexCover.mem_properEdges.mp ha).2.1).2, hcs _ _⟩
    · obtain ⟨-, h₁, h₂, -⟩ := VertexCover.mem_properEdges.mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [⟨(hmem _ h₁).1, hz, hcf _ _⟩, ⟨hz, (hmem _ h₂).2, hcs _ _⟩]
  · refine le_of_eq ?_
    have h₁ : (G.distinctVertices.map fun v => distOf S (fst v) 0).sum = (m : K) := by
      simp only [distOf_fst]
      rw [← List.sum_toFinset _ G.nodup_distinctVertices, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr fun v hv => by
          simpa [Graph.mem_distinctVertices] using hSV v hv]
      simp [hm]
    have h₂ : ((VertexCover.properEdges G).map fun e =>
        distOf S 0 (snd e.1) + distOf S (fst e.1) 0 * distOf S 0 (snd e.2)).sum =
          ((VertexCover.properEdges G).length : K) := by
      rw [List.map_congr_left (g := fun _ => (1 : K)) fun e he => ?_]
      · simp
      · obtain ⟨he, -, -, hne⟩ := VertexCover.mem_properEdges.mp he
        have : ¬ (e.1 ∈ S ∧ e.2 ∈ S) := fun h =>
          hS h.1 h.2 hne (Graph.toSimpleGraph_adj.mpr ⟨hne, .inl he⟩)
        simp only [distOf_fst, distOf_snd]
        by_cases h : e.1 ∈ S <;> by_cases h' : e.2 ∈ S <;> simp_all
    change (((m + (VertexCover.properEdges G).length : ℕ) : ℤ) : K) = value (scoreOf G) _
    rw [value_scoreOf, h₁, h₂]
    push_cast
    rfl

end Correct

/-- **It is NP-hard to decide whether some decoupling reaches a given score** ([Planken,
de Weerdt and Witteveen][PlankenEtAl2010], Theorem 2, p. 793). -/
theorem hasDecouplingWithScore_npHard (K : Type*) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    NPHard enc {I : Instance | HasDecouplingWithScore K I} :=
  IndependentSet_npHard.trans ⟨reduce, computableInPolyTime_reduce, fun _ =>
    ⟨hasDecouplingWithScore_of_mem, mem_of_hasDecouplingWithScore⟩⟩

/-- **The problem stays NP-hard for quadratic scores without negative coefficients**. This is
not in the source, whose quadratic metric has negative coefficients. -/
theorem hasDecouplingWithScore_nonneg_quadratic_npHard (K : Type*) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    NPHard enc {I : Instance | (∀ m ∈ I.score, 0 ≤ m.coeff ∧ m.factors.length ≤ 2) ∧
      HasDecouplingWithScore K I} :=
  IndependentSet_npHard.trans ⟨reduce, computableInPolyTime_reduce, fun x =>
    ⟨fun h => ⟨by
      simp only [reduce, scoreOf, List.mem_append, List.mem_map]
      rintro _ (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) <;> simp, hasDecouplingWithScore_of_mem h⟩,
      fun h => mem_of_hasDecouplingWithScore h.2⟩⟩

/-! ### Boundary cases -/

section Examples

/-- Without the reference point there is no decoupling. -/
private example : ¬ HasDecouplingWithScore ℚ ⟨⟨[], []⟩, 0, [], [], 0⟩ := by
  rintro ⟨hz, -⟩
  simp at hz

/-- A score without monomials is `0`, so it does not reach `1`. -/
private example (N : TemporalNetwork) (z : ℕ) (l : List ℕ) :
    ¬ HasDecouplingWithScore ℚ ⟨N, z, l, [], 1⟩ := by
  rintro ⟨_, _, _, _, _, _, _, h⟩
  norm_num [value] at h

/-- Without constraints, the distance between the time-points of two agents can be as large as
needed, although the network has no limit on it. -/
private example (b : ℤ) : HasDecouplingWithScore ℚ ⟨⟨[0, 1], []⟩, 0, [1], [⟨1, [(0, 1)]⟩], b⟩ := by
  let d : {v : ℕ // v ∈ [0, 1]} → {v : ℕ // v ∈ [0, 1]} → WithTop ℚ := fun i j =>
    (((j.val : ℚ) * b - i.val * b : ℚ) : WithTop ℚ)
  have hd : IsDistanceMatrix d :=
    isDistanceMatrix_sub fun i : {v : ℕ // v ∈ [0, 1]} => i.val * (b : ℚ)
  refine ⟨by simp, d, d, fun i j => (j : ℚ) * b - i * b, ⟨fun i j _ => ?_,
    ⟨fun i => i.val * b, isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_⟩, fun s _ =>
      isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_⟩,
    ⟨hd, fun _ _ => le_rfl, fun i j w h => ?_⟩, by simp [d], by simp [value]⟩
  · obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [IsLocalPair]
  · simp only [d]; norm_cast; linarith
  · simp [TemporalNetwork.matrix]
  · refine ⟨[⟨(i, j), WithTop.coe_ne_top⟩], by simp [ArcGraph.IsWalk, distanceGraph], ?_⟩
    exact WithTop.coe_injective (by simp [ArcGraph.walkWeight, distanceGraph, ← h])

end Examples

end OptimalDecoupling

end Cslib.Complexity
