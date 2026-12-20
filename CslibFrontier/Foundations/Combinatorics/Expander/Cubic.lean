/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CubicEdgeColoring
import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import CslibFrontier.Tactic.LinarithCast

/-!
# Cubic edge-coloured expanders

A `K`-regular multigraph `G` on `V`, given by a rotation map with labels `Fin K`, becomes a simple
cubic graph with a proper `3`-edge-colouring (`Cslib.RotationMap.cubicReplacement`) on
`(Bool × V) × (Fin K × Bool)`, so on `4 K |V|` vertices. Take two copies `(false, v)` and
`(true, v)` of every vertex, its *sides*, and replace each copy by a *cloud*: a cycle of length
`2 K` through the points `(j, false)`, `(j, true)`, `(j + 1, false)`, …, `j ∈ Fin K`. The cycle is
even, so its edges alternate between two perfect matchings, colours `0` (`(j, false)`–`(j, true)`)
and `1` (`(j, true)`–`(j + 1, false)`). Colour `2` joins clouds on opposite sides:

* the *base* point `((b, v), (j, false))` is joined to `((!b, w), (i, false))` when
  `G.rot (v, j) = (w, i)`, which is the replacement product with a cycle
  [Hoory, Linial and Wigderson, §§9.3, 9.5][HooryLinialWigderson2006]
  of the bipartite double
  cover of `G`;
* the *vertical* point `((b, v), (j, true))` is joined to `((!b, v), (j, true))`.

Colour `2` always changes the side, so it creates neither self-loops nor parallel edges, even when
`G` has them. The vertical edges stop the bipartite double cover from falling apart when `G` is
(nearly) bipartite.

The construction keeps balanced-cut edge expansion with explicit constants
(`Cslib.RotationMap.isBalancedCutExpander_cubicReplacement`): if `G` has edge expansion at least
`h ≥ 0`, every cut of the cubic graph into parts of at least a third of its vertices is crossed by
at least `h |V| / (3 (h + K + 1))` edges. The proof is combinatorial. A cloud lying partly on
each side of the cut contributes a crossing edge of colour `0` or `1`. The vertices `v` with both
clouds on the same side of the cut form two sets `U` and `W`, which are both large when few clouds
are split; colour-`2` edges cross the cut along the vertical edges of the remaining vertices and
along the edges of `G` from `U` to `W`.

Applied to the explicit arithmetic expanders `Cslib.RotationMap.arithmeticExpander`, this gives
simple cubic graphs with proper `3`-edge-colourings on `8 ⋅ 257 ^ 12 ⋅ m` vertices for every
`m ≥ 2`, all balanced-cut `γ`-edge expanders for one `γ > 0`
(`Cslib.RotationMap.isBalancedCutExpander_cubicArithmeticExpander`). This is the part of
[ArenasBroadrickLiewVanDenBroeck2026, Proposition 5.2] used by their Theorem 1.1; the proposition
also asks for every even number of vertices `n ≥ 6` and a polynomial-time algorithm, both
tracked in [#4668](https://github.com/cslib-community/cslib-frontier/issues/4668).

## Main definitions

* `Cslib.RotationMap.cubicMate`: the three perfect matchings.
* `Cslib.RotationMap.cubicReplacement`: the cubic graph with its proper `3`-edge-colouring.
* `Cslib.RotationMap.cubicArithmeticExpander`: the construction applied to the arithmetic
  expanders, on `Fin (8 * 257 ^ 12 * m)`.

## Main results

* `Cslib.RotationMap.isBalancedCutExpander_cubicReplacement`: edge expansion of `G` gives
  balanced-cut edge expansion of the cubic graph.
* `Cslib.RotationMap.isBalancedCutExpander_cubicArithmeticExpander`: a family of cubic
  edge-coloured balanced-cut expanders.
* `Cslib.RotationMap.exists_cubicEdgeColoring_isBalancedCutExpander`: such graphs exist on
  unboundedly many vertex counts.

## References

* [M. Arenas, O. Broadrick, V. Liew, G. Van den Broeck, *d-DNNF is not polynomially closed under
  negation*][ArenasBroadrickLiewVanDenBroeck2026]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

public section

namespace Cslib.RotationMap

open Finset

variable {V : Type*} {K : ℕ} [NeZero K] (G : RotationMap V (Fin K))

/-- The three perfect matchings of the cubic replacement of `G`: colour `0` joins `(j, false)` to
`(j, true)` and colour `1` joins `(j, true)` to `(j + 1, false)` inside a cloud; colour `2` joins a
base point `((b, v), (j, false))` to `((!b, w), (i, false))` when `G.rot (v, j) = (w, i)`, and a
vertical point `((b, v), (j, true))` to `((!b, v), (j, true))`. -/
@[expose] def cubicMate (c : Fin 3) : (Bool × V) × (Fin K × Bool) → (Bool × V) × (Fin K × Bool) :=
  ![fun ⟨q, j, s⟩ => (q, j, !s),
    fun ⟨q, j, s⟩ => (q, bif s then (j + 1, false) else (j - 1, true)),
    fun ⟨⟨b, v⟩, j, s⟩ =>
      bif s then ((!b, v), j, s) else Prod.map (Prod.mk !b) (·, false) (G.rot (v, j))] c

@[simp]
theorem cubicMate_zero (q : Bool × V) (j : Fin K) (s : Bool) :
    G.cubicMate 0 (q, j, s) = (q, j, !s) :=
  rfl

@[simp]
theorem cubicMate_one_true (q : Bool × V) (j : Fin K) :
    G.cubicMate 1 (q, j, true) = (q, j + 1, false) :=
  rfl

@[simp]
theorem cubicMate_one_false (q : Bool × V) (j : Fin K) :
    G.cubicMate 1 (q, j, false) = (q, j - 1, true) :=
  rfl

@[simp]
theorem cubicMate_two_true (b : Bool) (v : V) (j : Fin K) :
    G.cubicMate 2 ((b, v), j, true) = ((!b, v), j, true) :=
  rfl

@[simp]
theorem cubicMate_two_false (b : Bool) (v : V) (j : Fin K) :
    G.cubicMate 2 ((b, v), j, false) = ((!b, G.neighbor v j), (G.rot (v, j)).2, false) :=
  rfl

theorem cubicMate_cubicMate (c : Fin 3) (x : (Bool × V) × (Fin K × Bool)) :
    G.cubicMate c (G.cubicMate c x) = x := by
  obtain ⟨⟨b, v⟩, j, s⟩ := x
  fin_cases c <;> cases s <;> simp [neighbor]

theorem cubicMate_ne (c : Fin 3) (x : (Bool × V) × (Fin K × Bool)) : G.cubicMate c x ≠ x := by
  obtain ⟨⟨b, v⟩, j, s⟩ := x
  fin_cases c <;> cases s <;> simp

theorem cubicMate_injective (hK : 1 < K) (x : (Bool × V) × (Fin K × Bool)) :
    Function.Injective fun c => G.cubicMate c x := by
  have h1 : (1 : Fin K) ≠ 0 := by simp [Fin.ext_iff, Nat.mod_eq_of_lt hK]
  obtain ⟨⟨b, v⟩, j, s⟩ := x
  intro c c' h
  fin_cases c <;> fin_cases c' <;> cases s <;> simp_all [eq_comm (a := j)]

/-- **The cubic replacement** of a `K`-regular multigraph `G`, for `K ≥ 2`: the simple cubic graph
on `(Bool × V) × (Fin K × Bool)` whose colour classes are the three matchings `G.cubicMate`. -/
@[expose] def cubicReplacement (hK : 1 < K) : CubicEdgeColoring ((Bool × V) × (Fin K × Bool)) where
  mate := G.cubicMate
  mate_mate := G.cubicMate_cubicMate
  mate_ne := G.cubicMate_ne
  mate_injective := G.cubicMate_injective hK

@[simp]
theorem cubicReplacement_mate (hK : 1 < K) : (G.cubicReplacement hK).mate = G.cubicMate :=
  rfl

/-! ### Balanced-cut expansion -/

variable [Fintype V] [DecidableEq V]

/-- The cloud of `q` lies inside `T`. -/
private def CloudIn (T : Finset ((Bool × V) × (Fin K × Bool))) (q : Bool × V) : Prop :=
  ∀ ℓ, (q, ℓ) ∈ T

private instance (T : Finset ((Bool × V) × (Fin K × Bool))) : DecidablePred (CloudIn T) :=
  fun q => inferInstanceAs (Decidable (∀ ℓ, (q, ℓ) ∈ T))

open Fin.NatCast in
/-- **A split cloud has a crossing cycle edge.** A cloud meeting both `T` and its complement has a
point of `T` whose colour-`0` or colour-`1` partner is outside `T`. -/
private theorem exists_cubicMate_notMem (T : Finset ((Bool × V) × (Fin K × Bool)))
    {q : Bool × V} (h₀ : ¬CloudIn Tᶜ q) (h₁ : ¬CloudIn T q) :
    ∃ ℓ, (q, ℓ) ∈ T ∧ (G.cubicMate 0 (q, ℓ) ∉ T ∨ G.cubicMate 1 (q, ℓ) ∉ T) := by
  simp only [CloudIn, mem_compl, not_forall, not_not] at h₀ h₁
  obtain ⟨⟨⟨j₀, s₀⟩, h₀⟩, ⟨⟨j₁, s₁⟩, h₁⟩⟩ := And.intro h₀ h₁
  by_contra! h
  have h0 : (q, j₀, false) ∈ T := by cases s₀ <;> [exact h₀; simpa using (h _ h₀).1]
  have hall : ∀ k : ℕ, (q, j₀ + (k : Fin K), false) ∈ T :=
    Nat.rec (by simpa using h0) fun k ih => by
      simpa [Nat.cast_succ, add_assoc] using (h (j₀ + k, true) (by simpa using (h _ ih).1)).2
  have hj₁ : (q, j₁, false) ∈ T := by simpa [Fin.cast_val_eq_self] using hall (j₁ - j₀).val
  exact h₁ (by cases s₁ <;> [exact hj₁; simpa using (h _ hj₁).1])

omit [NeZero K] [DecidableEq V] in
private theorem card_cubicVertex :
    Fintype.card ((Bool × V) × (Fin K × Bool)) = 4 * K * Fintype.card V := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

omit [NeZero K] in
/-- Points of `T` lie in clouds not inside `Tᶜ`; those are the clouds of vertices with both clouds
inside `T`, of vertices with one cloud inside `T` and the other inside `Tᶜ`, and the split clouds
and their partners. -/
private theorem card_le_cloudIn (T : Finset ((Bool × V) × (Fin K × Bool))) :
    #T ≤ 2 * K * (2 * #{v | CloudIn T (false, v) ∧ CloudIn T (true, v)} +
      #{v | CloudIn T (false, v) ∧ CloudIn Tᶜ (true, v)} +
      #{v | CloudIn Tᶜ (false, v) ∧ CloudIn T (true, v)} +
      2 * #{q | ¬CloudIn T q ∧ ¬CloudIn Tᶜ q}) := by
  refine (card_le_card (t := ({q | ¬CloudIn Tᶜ q} : Finset _) ×ˢ
    (univ : Finset (Fin K × Bool))) fun x hx =>
      mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun h => mem_compl.1 (h x.2) hx⟩, mem_univ _⟩
    ).trans ?_
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm,
    mul_comm K 2]
  gcongr
  simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun v _ => by grind

/-- **Balanced-cut expansion of the cubic replacement.** If the `K`-regular multigraph `G`, with
`K ≥ 2`, has edge expansion at least `h ≥ 0`, then its cubic replacement, on `4 K |V|` vertices,
is a balanced-cut `h / (12 K (h + K + 1))`-edge expander: every cut into two parts of at least a
third of the vertices is crossed by at least `h |V| / (3 (h + K + 1))` edges. -/
theorem isBalancedCutExpander_cubicReplacement (hK : 1 < K) {h : ℝ} (h₀ : 0 ≤ h)
    (hG : h ≤ G.edgeExpansion) :
    IsBalancedCutExpander (G.cubicReplacement hK).toSimpleGraph (h / (12 * K * (h + K + 1))) := by
  intro T hT hTc
  rw [CubicEdgeColoring.card_interedges, Fin.sum_univ_three, cubicReplacement_mate]
  rw [card_cubicVertex] at hT hTc ⊢
  set m := Fintype.card V
  set U : Finset V := {v | CloudIn T (false, v) ∧ CloudIn T (true, v)}
  set W : Finset V := {v | CloudIn Tᶜ (false, v) ∧ CloudIn Tᶜ (true, v)}
  set Q₁ : Finset V := {v | CloudIn T (false, v) ∧ CloudIn Tᶜ (true, v)}
  set Q₂ : Finset V := {v | CloudIn Tᶜ (false, v) ∧ CloudIn T (true, v)}
  set P : Finset (Bool × V) := {q | ¬CloudIn T q ∧ ¬CloudIn Tᶜ q}
  have hcard {α : Type _} [Fintype α] [DecidableEq α] (s : Finset α) :
      #s = ∑ x, if x ∈ s then 1 else 0 := by simp
  have hKmul {α : Type _} [Fintype α] [DecidableEq α] (s : Finset α) :
      K * #s = ∑ x, ∑ _ : Fin K, if x ∈ s then 1 else 0 := by simp [mul_comm]
  -- Split clouds cross the cut along cycle edges.
  have hA : #P ≤ #{x ∈ T | G.cubicMate 0 x ∉ T} + #{x ∈ T | G.cubicMate 1 x ∉ T} := by
    refine (card_le_card (t := ({x ∈ T | G.cubicMate 0 x ∉ T} ∪
      {x ∈ T | G.cubicMate 1 x ∉ T}).image Prod.fst) fun q hq => ?_).trans
      (card_image_le.trans (card_union_le _ _))
    obtain ⟨ℓ, hℓ, hc⟩ := G.exists_cubicMate_notMem T (mem_filter.1 hq).2.2 (mem_filter.1 hq).2.1
    exact mem_image.2 ⟨(q, ℓ), mem_union.2 (hc.imp (mem_filter.2 ⟨hℓ, ·⟩) (mem_filter.2 ⟨hℓ, ·⟩)),
      rfl⟩
  -- Colour `2` crosses the cut along vertical edges and along the edges of `G` from `U` to `W`.
  have hB : #(G.interedges U W) + K * #Q₁ + K * #Q₂ ≤ #{x ∈ T | G.cubicMate 2 x ∉ T} := by
    rw [hcard (G.interedges U W), hcard {x ∈ T | G.cubicMate 2 x ∉ T}, hKmul Q₁, hKmul Q₂]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, mem_interedges,
      mem_filter, mem_univ, true_and, U, W, Q₁, Q₂, CloudIn, mem_compl,
      cubicMate_two_false, cubicMate_two_true, Bool.not_false, Bool.not_true]
    exact sum_le_sum fun v _ => sum_le_sum fun j _ => by grind
  -- Counting points by clouds: both `U` and `W` are large unless many clouds are split.
  have hTU : #T ≤ 2 * K * (2 * #U + #Q₁ + #Q₂ + 2 * #P) := card_le_cloudIn T
  have hTW : #Tᶜ ≤ 2 * K * (2 * #W + #Q₂ + #Q₁ + 2 * #P) := by
    simpa only [compl_compl,
      show ∀ a b : Prop, (¬a ∧ ¬b) ↔ (¬b ∧ ¬a) from fun _ _ => and_comm] using card_le_cloudIn Tᶜ
  -- The edges of `G` leaving `U` either reach `W` or a vertex with a mixed or split cloud.
  have hI : #(G.interedges U Uᶜ) ≤ #(G.interedges U W) + K * (#Q₁ + #Q₂ + #P) := by
    rw [G.card_interedges_comm U Uᶜ, G.card_interedges_comm U W, mul_add, mul_add,
      hcard (G.interedges Uᶜ U), hcard (G.interedges W U), hKmul Q₁, hKmul Q₂, hKmul P]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, mem_interedges,
      mem_compl, mem_filter, mem_univ, true_and, U, W, Q₁, Q₂, P]
    exact sum_le_sum fun v _ => sum_le_sum fun j _ => by grind
  -- Edge expansion of `G` across the smaller of `U` and `Uᶜ ⊇ W`.
  have hWU : #W ≤ #Uᶜ := card_le_card fun v hv =>
    mem_compl.2 fun hU => mem_compl.1 ((mem_filter.1 hv).2.1 (0, false))
      ((mem_filter.1 hU).2.1 (0, false))
  have hE : h * #U ≤ #(G.interedges U Uᶜ) ∨ h * #W ≤ #(G.interedges U Uᶜ) := by
    have := card_add_card_compl U
    rcases le_total (2 * #U) m with hU | hU
    · exact Or.inl (by cast_nlinarith only [hG, G.edgeExpansion_mul_card_le hU])
    · have hUc := G.edgeExpansion_mul_card_le (S := Uᶜ) (by omega)
      rw [compl_compl, card_interedges_comm] at hUc
      exact Or.inr (by cast_nlinarith only [h₀, hG, hWU, hUc])
  -- The arithmetic.
  set C := #{x ∈ T | G.cubicMate 0 x ∉ T} + #{x ∈ T | G.cubicMate 1 x ∉ T} +
    #{x ∈ T | G.cubicMate 2 x ∉ T} with hC
  have ht : #Q₁ + #Q₂ + #P ≤ C := by nlinarith only [hC, hK, hA, hB]
  have hIC : #(G.interedges U Uᶜ) ≤ K * C := by nlinarith only [hC, hK, hA, hB, hI]
  have hmU : m ≤ 3 * (#U + #Q₁ + #Q₂ + #P) :=
    Nat.le_of_mul_le_mul_left (by nlinarith only [hT, hTU]) (show 0 < 4 * K by omega)
  have hmW : m ≤ 3 * (#W + #Q₁ + #Q₂ + #P) :=
    Nat.le_of_mul_le_mul_left (by nlinarith only [hTc, hTW]) (show 0 < 4 * K by omega)
  have hmain : h * m ≤ 3 * (h + K + 1) * C := by
    rcases hE with hE | hE <;> cast_nlinarith only [h₀, hE, hmU, hmW, ht, hIC]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  cast_nlinarith only [hC, hmain]

/-! ### Explicit cubic expanders -/

omit [Fintype V] [DecidableEq V] in
/-- The arithmetic expanders have degree `2 ⋅ 257 ^ 12`. -/
private theorem card_arithmeticExpanderLabel :
    Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) = 2 * 257 ^ 12 :=
  card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm

/-- The cubic replacement (`cubicReplacement`) of the explicit arithmetic expander
`arithmeticExpander m`, with its labels numbered, on `Fin (8 ⋅ 257 ^ 12 ⋅ m)`. The relabellings use
`Fintype.equivFinOfCardEq`, making this definition noncomputable. -/
noncomputable def cubicArithmeticExpander (m : ℕ) : CubicEdgeColoring (Fin (8 * 257 ^ 12 * m)) :=
  (((arithmeticExpander m).relabel (Fintype.equivFinOfCardEq card_arithmeticExpanderLabel)
    ).cubicReplacement (by norm_num)).map (Fintype.equivFinOfCardEq (by
      rw [card_cubicVertex, Fintype.card_fin]; ring))

/-- **Explicit cubic edge-coloured expanders.** There is `γ > 0` such that for every `m ≥ 2` the
simple cubic graph `cubicArithmeticExpander m` on `8 ⋅ 257 ^ 12 ⋅ m` vertices, which comes with a
proper `3`-edge-colouring, is a balanced-cut `γ`-edge expander. One can take
`γ = h / (12 K (h + K + 1))` with `K = 2 ⋅ 257 ^ 12` and `h = 3 / (20 ⋅ 257 ^ 8)`. -/
theorem isBalancedCutExpander_cubicArithmeticExpander :
    ∃ γ : ℝ, 0 < γ ∧ ∀ m, 2 ≤ m →
      IsBalancedCutExpander (cubicArithmeticExpander m).toSimpleGraph γ := by
  set K : ℕ := 2 * 257 ^ 12
  set h : ℝ := 3 / (20 * 257 ^ 8)
  refine ⟨h / (12 * K * (h + K + 1)), by positivity, fun m hm => ?_⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  set G := (arithmeticExpander m).relabel (Fintype.equivFinOfCardEq card_arithmeticExpanderLabel)
  exact (G.isBalancedCutExpander_cubicReplacement (by norm_num) (by positivity)
    (le_trans (by norm_num [h]) (le_edgeExpansion_of_spectralExpansion_le
      ((spectralExpansion_relabel _ _).trans_le (spectralExpansion_arithmeticExpander_le m))))).map
    _

/-- **Cubic edge-coloured expanders on unboundedly many vertex counts**: the part of
[ArenasBroadrickLiewVanDenBroeck2026, Proposition 5.2] used by their Theorem 1.1. There is
`γ > 0` such that for every `m` there are `n ≥ m` and a simple cubic graph on `Fin n` with a
proper `3`-edge-colouring that is a balanced-cut `γ`-edge expander. The graphs are
`cubicArithmeticExpander`; the proposition's polynomial-time construction for every even
`n ≥ 6` remains open under [#4668](https://github.com/cslib-community/cslib-frontier/issues/4668). -/
theorem exists_cubicEdgeColoring_isBalancedCutExpander :
    ∃ γ : ℝ, 0 < γ ∧ ∀ m, ∃ n ≥ m, ∃ M : CubicEdgeColoring (Fin n),
      IsBalancedCutExpander M.toSimpleGraph γ := by
  obtain ⟨γ, hγ, h⟩ := isBalancedCutExpander_cubicArithmeticExpander
  refine ⟨γ, hγ, fun m => ⟨8 * 257 ^ 12 * (m + 2), by nlinarith, _, h _ (by omega)⟩⟩

end Cslib.RotationMap
