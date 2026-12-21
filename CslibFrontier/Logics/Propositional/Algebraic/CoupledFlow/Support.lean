/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.GramVectors

/-!
# Strong SDP+AIP from joint support

The moments of a joint witness give vectors with consistent marginals on every
small set of variables. Each nonzero vector indexes a family of signed integer
marginals pinned to its pattern, supported where the vectors are nonzero. This is a
level-`d` solution of strong SDP+AIP [ChanNg2025, Section 3.2, p. 10].

## Main results

* `Joint.strong` realizes joint support by Euclidean vectors and signed weights.

## References

* [S. O. Chan and H. T. Ng, *How Random CSPs Fool Hierarchies: II*][ChanNg2025]
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {d n : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d} {g : Pair I d → ℤ}

open scoped Classical in
omit [Fintype I] in
/-- A pattern representing the assignment on `S`. Coordinates outside `S` are ignored. -/
@[expose] public noncomputable def onScope (S : Finset I) (hs : #S ≤ d) (b : S → Bool) :
    Pattern I d :=
  ⟨S, hs, fun i => if h : i ∈ S then b ⟨i, h⟩ else false⟩

open scoped Classical in
omit [Fintype I] in
/-- Projection from every larger scope up to the width bound. This also equates
pattern representatives differing only off their scope. -/
@[expose] public def Marginals {A : Type} [AddCommMonoid A] (f : Pattern I d → A) :=
  ∀ (i : Pattern I d) (S : Finset I) (hs : #S ≤ d), i.vars ⊆ S →
    f i = ∑ b : S → Bool, if matchesOn i (onScope S hs b).bits then f (onScope S hs b) else 0

open scoped Classical in
/-- Strong SDP+AIP at level `d` [ChanNg2025, Section 3.2, p. 10] for exact-one rows, with vectors
and integer weights indexed by patterns of width at most `d`.

The SDP part [ChanNg2025, Section 3.1, p. 8]: the vectors are consistent under projection, the
empty pattern has a unit vector, a nonzero vector sits on a pattern that satisfies every exact-one
row inside its scope, and patterns that disagree on a shared variable have orthogonal vectors.
Rows enter only through scopes that contain them, so for `Cubic` instances they matter only when
`d ≥ 3`.

The conditioned AIP part: for every pattern `a` with `v a ≠ 0` there are integer weights `w`,
consistent under projection with total weight one, equal to the indicator of `a` on `a.vars`
(`r(S, b)(S) = 1_b`), and nonzero only where `0 < ⟪v a, v i⟫`, hence only where `v i ≠ 0`
(the support condition).

Beyond that definition, inner products are nonnegative, and two pairs of patterns with the same
scope and the same joint indicator `table` have the same inner product. -/
@[expose] public def Strong (H : I → Finset J) (d : ℕ) :=
  ∃ v : Pattern I d → EuclideanSpace ℝ (Pattern I d),
    Marginals v ∧ inner ℝ (v (empty I d)) (v (empty I d)) = 1 ∧
    (∀ i, v i ≠ 0 → Allowed H ∅ (empty I d) i.vars i.bits) ∧
    (∀ i j x, x ∈ i.vars → x ∈ j.vars → i.bits x ≠ j.bits x → inner ℝ (v i) (v j) = 0) ∧
    (∀ i j, 0 ≤ inner ℝ (v i) (v j)) ∧
    (∀ i j i' j', scope (i, j) = scope (i', j') → (∀ x, table x (i, j) = table x (i', j')) →
      inner ℝ (v i) (v j) = inner ℝ (v i') (v j')) ∧
    ∀ a, v a ≠ 0 → ∃ w : Pattern I d → ℤ,
      Marginals w ∧ w (empty I d) = 1 ∧
      (∀ i, i.vars = a.vars → w i = if matchesOn a i.bits then 1 else 0) ∧
      ∀ i, w i ≠ 0 → 0 < inner ℝ (v a) (v i)

open scoped Classical in
omit [Fintype I] in
private theorem table_marginal (x : I → Bool) (j : Pattern I d) :
    Marginals (fun i => table x (i, j)) := fun i S hs h => by
  rw [sum_eq_single (fun u : S => x u)]
  · have hb : matchesOn (onScope S hs fun u => x u) x :=
      fun u hu => by simp [onScope, show u ∈ S from hu]
    have eq : matchesOn i (onScope S hs fun u => x u).bits ↔ matchesOn i x :=
      forall₂_congr fun u hu => by simp [onScope, h hu]
    by_cases hm : matchesOn i x <;> simp [eq, table, both, hb, hm]
  · exact fun c _ hne => by
      simp [table, both, show ¬ matchesOn (onScope S hs c) x from fun hc =>
        hne (funext fun u => by simpa [onScope, u.property] using (hc u u.property).symm)]
  · simp

open scoped Classical in
private theorem matrix_marginal (h : Solves H F a n g) (j : Pattern I d) :
    Marginals (fun i => g (i, j)) := fun i S hs hi => by
  let Fb := univ.filter fun b : S → Bool => matchesOn i (onScope S hs b).bits
  let D : (Pair I d → ℤ) →+ ℤ :=
    { toFun m := m (i, j) - ∑ b ∈ Fb, m (onScope S hs b, j)
      map_zero' := by simp
      map_add' _ _ := by simp [sum_add_distrib, add_sub_add_comm] }
  simpa [D, Fb, sum_filter, sub_eq_zero] using h ⟨D, 0, S ∪ j.vars,
    ((card_union_le _ _).trans (Nat.add_le_add hs j.small)).trans (by omega),
    fun _ _ eq => congrArg₂ (· - ·) (eq (i, j) (union_subset_union hi Subset.rfl))
      (sum_congr rfl fun b _ => eq (onScope S hs b, j) Subset.rfl),
    fun x _ => by simpa [D, Fb, sum_filter, sub_eq_zero] using table_marginal x j i S hs hi⟩

open scoped Classical in
private theorem vector_marginal {v : Pattern I d → EuclideanSpace ℝ (Pattern I d)}
    (h : ∀ j, Marginals (fun i => inner ℝ (v i) (v j))) : Marginals v := fun i S hs hi => by
  rw [← sum_filter]
  have he (j) : inner ℝ (v i - ∑ b ∈ univ.filter fun b : S → Bool =>
      matchesOn i (onScope S hs b).bits, v (onScope S hs b)) (v j) = 0 := by
    rw [inner_sub_left, sum_inner, sub_eq_zero]
    simpa [sum_filter] using h j i S hs hi
  exact sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
    simp only [inner_sub_right, inner_sum, he, sum_const_zero, sub_zero]

open scoped Classical in
private theorem signed_marginal (h : Solves H F a 1 g) :
    Marginals (fun i => g (i, i)) ∧ g (empty I d, empty I d) = 1 ∧
      ∀ i, i.vars = a.vars → g (i, i) = if matchesOn a i.bits then 1 else 0 :=
  ⟨(funext fun i => (h.anchor i).trans (h.symm a i)) ▸ matrix_marginal h a,
    by simpa using (h.forget (Set.empty_subset F)).normalize,
    fun i he => by
      simpa using h.spec (i, i) _ fun x hx => by
        have hm : matchesOn i x ↔ matchesOn a i.bits := by
          simp only [matchesOn, he]
          exact forall₂_congr fun u hu => by rw [hx.1 u hu, eq_comm]
        simp [table, both, hm]⟩

open scoped Classical in
/-- Entries of a solution agree on two pairs with the same scope and the same table. -/
private theorem table_law (h : Solves H F a n g) {u u' : Pair I d}
    (hs : scope u = scope u') (ht : ∀ x, table x u = table x u') : g u = g u' :=
  h.equal u u' (by simpa [hs] using scope_le u') fun x _ => by
    simpa [table] using congrArg (· = (1 : ℤ)) (ht x)

open scoped Classical in
private theorem vectors (hp : Positive (fun i j => g (i, j)))
    (h : Solves H F a n g) :
    ∃ v : Pattern I d → EuclideanSpace ℝ (Pattern I d), Marginals v ∧
      ∀ i j, inner ℝ (v i) (v j) = (g (i, j) : ℝ) / n := by
  obtain ⟨v, hv⟩ := Cslib.exists_gram_vectors (fun i j => (g (i, j) : ℝ) / n)
    (fun i j => by simp [h.symm]) fun x => by
      simpa only [← mul_div_assoc, ← sum_div] using div_nonneg (hp x) (Nat.cast_nonneg _)
  refine ⟨v, vector_marginal fun j i S hs hi => ?_, fun i j => (hv i j).symm⟩
  have eq := matrix_marginal h j i S hs hi
  simp only [← hv, ← sum_filter] at eq ⊢
  rw [eq, Int.cast_sum, sum_div]

open scoped Classical in
/-- Original consequence of the joint support conditions, including all
projections and a separate signed integer solution for every supported pin. -/
public theorem Joint.strong (h : Joint H d) : Strong H d := by
  obtain ⟨F, n, G, ⟨hn, hp, hnn, hG⟩, _, signed⟩ := h
  obtain ⟨v, hm, hv⟩ := vectors hp hG
  have vanish {i} (hz : G (i, i) = 0) : v i = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (by simp only [hv, hz, Int.cast_zero, zero_div])
  exact ⟨v, hm,
    by rw [hv, hG.normalize, Int.cast_natCast, div_self (by exact_mod_cast hn.ne')],
    fun i hi => by_contra fun hbad => hi <| vanish <| by
      simpa using hG.spec (i, i) 0 fun x hx =>
        show (if both (i, i) x then (1 : ℤ) else 0) = 0 from
          ite_eq_right fun hmatch => hbad ⟨by simp [matchesOn, empty], fun l hl hsub => by
            rw [← hx.2.1 l hl (hsub.trans subset_union_left)]
            exact congrArg card (filter_congr fun j hj => by rw [hmatch.1 j (hsub hj)]),
            by simp⟩,
    fun i j x hi hj hx => by simp [hv, hG.incompatible hi hj hx],
    fun i j => hv i j ▸ div_nonneg (by exact_mod_cast hnn (i, j)) (Nat.cast_nonneg _),
    fun i j i' j' hs ht => by rw [hv, hv, table_law hG hs ht],
    fun a ha =>
      let ⟨z, hz, hz'⟩ := signed a fun hmem => ha (vanish (hG.zero hmem))
      let ⟨hproj, hmass, hpin⟩ := signed_marginal hz
      ⟨fun i => z (i, i), hproj, hmass, hpin, fun i hi =>
        hv a i ▸ div_pos (by exact_mod_cast hz' i hi) (by exact_mod_cast hn)⟩⟩

end Cslib.Logic.PL.CoupledFlow
