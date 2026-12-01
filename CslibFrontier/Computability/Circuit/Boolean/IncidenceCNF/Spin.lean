/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF

/-!
# Spin sums from the incidence-graph 2-CNF

A *spin sum* on a finite set `V` of vertices sums over the sets `x` of marked vertices the product
of a weight `α v` for each marked vertex, a weight `β v` for each unmarked one, and a weight `w p`
for each edge `e p` of a family whose endpoints are both marked
(`Cslib.Circuits.IncidenceCNF.spinSum`). The manuscript of #8623
[Anonymous, Section 3.1][Anonymous2026MonotoneCNF] obtains its reductions by specializing the
multilinear representative `P` of the incidence-graph 2-CNF, and each specialization it uses is a
spin sum.

Add one *pin* vertex to `V`, marked at every point of the sum. Give vertex `v` the value `a v`,
the edge from the pin to `v` the value `t v`, the edge `e p` the value `u p` with `u p w p = 1`, and
every other bit the value one. Then `P` is `∏ p, u p` times the spin sum with weights `a v` and
`(1 - a v) t v` (`Cslib.Circuits.IncidenceCNF.eval_P_spinPoint`). An edge bit is the value of the
edge when it is not inside the marked set, and the pin edge is inside exactly when `v` is marked.

When the vertices split into two parts and every edge between the parts has weight in a product
form, summing over the second part leaves one factor `β b + α b ∏ a ∈ x, w a b` per vertex `b` of
it (`Cslib.Circuits.IncidenceCNF.spinSum_sum`). The selectors of the manuscript are vertices of the
second part.

## Main definitions

* `Cslib.Circuits.IncidenceCNF.spinSum`: the spin sum.
* `Cslib.Circuits.IncidenceCNF.spinPoint`: the point of `P` realizing it.

## Main results

* `Cslib.Circuits.IncidenceCNF.eval_P_spinPoint`: `P` at the point is a multiple of the spin sum.
* `Cslib.Circuits.IncidenceCNF.spinSum_sum`: summing out a part with no internal edges.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 3.1][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open MvPolynomial Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Type*} [CommRing S]
variable {ι : Type*} [Fintype ι]

/-- The *spin sum* with marked weights `α`, unmarked weights `β`, and weight `w p` on the edge
`e p` when both of its endpoints are marked. -/
@[expose] noncomputable def spinSum (α β : V → S) (e : ι → Edge V) (w : ι → S) : S :=
  ∑ x : V → Bool, (∏ v, if x v then α v else β v) * ∏ p, if Inside x (e p) then w p else 1

/-! ### Realization by the incidence-graph 2-CNF -/

/-- The edge from the pin to `v`. -/
@[expose] def pinEdge (v : V) : Edge (Option V) := ⟨s(none, some v), by simp⟩

/-- The edges of `Option V`: those of the family, on the vertices `some v`, and the pin edges. -/
@[expose] def spinEdge (e : ι → Edge V) : ι ⊕ V → Edge (Option V) :=
  Sum.elim (fun p => Edge.map (Function.Embedding.some) (e p)) pinEdge

omit [Fintype V] [DecidableEq V] [Fintype ι] in
/-- The edges of `Option V` from an injective family are injective. -/
theorem spinEdge_injective {e : ι → Edge V} (he : Function.Injective e) :
    Function.Injective (spinEdge e) := by
  rintro (p | v) (q | w) h
  · exact congrArg Sum.inl (he (Edge.map_injective _ h))
  · exfalso
    have : (none : Option V) ∈ (spinEdge e (.inr w)).val := Sym2.mem_mk_left _ _
    rw [← h] at this
    simp [spinEdge, Edge.map, Sym2.mem_map] at this
  · exfalso
    have : (none : Option V) ∈ (spinEdge e (.inr v)).val := Sym2.mem_mk_left _ _
    rw [h] at this
    simp [spinEdge, Edge.map, Sym2.mem_map] at this
  · simpa [spinEdge, pinEdge] using h

/-- The point of `P` on `Option V` realizing a spin sum on `V`: the pin `none` has value `1`,
vertex `v` the value `a v`, its pin edge the value `t v`, the edge `e p` the value `u p`, and
every other edge the value `1`. -/
@[expose] noncomputable def spinPoint (a t : V → S) (e : ι → Edge V) (u : ι → S) :
    Var (Option V) → S
  | .inl none => 1
  | .inl (some v) => a v
  | .inr f => Function.extend (spinEdge e) (Sum.elim u t) (fun _ => 1) f

/-- **Spin sums from the incidence-graph 2-CNF.** For an injective family of edges with
`u p w p = 1`, `P` on `Option V` at the spin point is `∏ p, u p` times the spin sum with marked
weights `a v` and unmarked weights `(1 - a v) t v`. -/
theorem eval_P_spinPoint (a t : V → S) {e : ι → Edge V} (he : Function.Injective e)
    (w u : ι → S) (hu : ∀ p, u p * w p = 1) :
    eval (spinPoint a t e u) (P (Option V) S) =
      (∏ p, u p) * spinSum a (fun v => (1 - a v) * t v) e w := by
  classical
  rw [eval_P, ← (Equiv.piOptionEquivProd (β := fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool, spinSum, mul_sum]
  -- The pin is marked.
  have h0 : ∀ x : V → Bool, (∏ v : Option V,
      if (Equiv.piOptionEquivProd (β := fun _ => Bool)).symm (false, x) v then
        spinPoint a t e u (.inl v) else 1 - spinPoint a t e u (.inl v)) = 0 := fun x =>
    prod_eq_zero (mem_univ none) (by simp [Equiv.piOptionEquivProd, spinPoint])
  simp only [h0, zero_mul, sum_const_zero, add_zero]
  refine Fintype.sum_congr _ _ fun x => ?_
  set y : Option V → Bool := (Equiv.piOptionEquivProd (β := fun _ => Bool)).symm (true, x)
  have hy0 : y none = true := rfl
  have hy (v : V) : y (some v) = x v := rfl
  -- The edge values.
  have hρ (q : ι ⊕ V) : spinPoint a t e u (.inr (spinEdge e q)) = Sum.elim u t q := by
    simp only [spinPoint]; exact (spinEdge_injective he).extend_apply _ _ q
  have hρ' (f : Edge (Option V)) (hf : ¬∃ q, spinEdge e q = f) :
      spinPoint a t e u (.inr f) = 1 := by
    simp only [spinPoint]; exact Function.extend_apply' _ _ _ hf
  rw [← Fintype.prod_of_injective (spinEdge e) (spinEdge_injective he)
    (fun q => if Inside y (spinEdge e q) then 1 else spinPoint a t e u (.inr (spinEdge e q)))
    (fun f => if Inside y f then 1 else spinPoint a t e u (.inr f))
    (fun f hf => by simp [hρ' f fun ⟨q, hq⟩ => hf ⟨q, hq⟩]) fun q => rfl]
  have hp0 : spinPoint a t e u (.inl none) = 1 := rfl
  have hpv (v : V) : spinPoint a t e u (.inl (some v)) = a v := rfl
  rw [Fintype.prod_sum_type, Fintype.prod_option]
  simp only [hy0, hy, hp0, hpv, hρ, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, one_mul]
  have hin (p : ι) : Inside y (spinEdge e (.inl p)) ↔ Inside x (e p) :=
    inside_map_iff _ y (e p)
  have hpin (v : V) : Inside y (spinEdge e (.inr v)) ↔ x v = true := by
    simp only [spinEdge, Sum.elim_inr, pinEdge, Inside, Sym2.mem_iff]
    exact ⟨fun h => h _ (.inr rfl), fun h c hc => by rcases hc with rfl | rfl; exacts [hy0, h]⟩
  have hvert : (∏ v, if x v then a v else 1 - a v) *
      ∏ v, (if Inside y (spinEdge e (.inr v)) then 1 else t v) =
        ∏ v, if x v then a v else (1 - a v) * t v := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    by_cases hv : x v = true
    · rw [ite_eq_left hv, ite_eq_left ((hpin v).mpr hv), mul_one, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right fun h => hv ((hpin v).mp h), ite_eq_right hv]
  have hedge : (∏ p, if Inside y (spinEdge e (.inl p)) then 1 else u p) =
      (∏ p, u p) * ∏ p, if Inside x (e p) then w p else 1 := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : Inside x (e p)
    · rw [ite_eq_left ((hin p).mpr hp), ite_eq_left hp, hu]
    · rw [ite_eq_right fun h => hp ((hin p).mp h), ite_eq_right hp, mul_one]
  rw [hedge, ← hvert]
  ring

/-! ### Summing out a part without internal edges -/

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The edge between `a` in the first part and `b` in the second. -/
@[expose] def crossEdge (q : A × B) : Edge (A ⊕ B) := ⟨s(.inl q.1, .inr q.2), by simp⟩

/-- The edges of `A ⊕ B`: a family of edges inside `A`, and every edge between the parts. -/
@[expose] def splitEdge (e : ι → Edge A) : ι ⊕ (A × B) → Edge (A ⊕ B) :=
  Sum.elim (fun p => Edge.map (Function.Embedding.inl) (e p)) crossEdge

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype ι] in
/-- The edges of `A ⊕ B` from an injective family are injective. -/
theorem splitEdge_injective {e : ι → Edge A} (he : Function.Injective e) :
    Function.Injective (splitEdge (B := B) e) := by
  rintro (p | q) (p' | q') h
  · exact congrArg Sum.inl (he (Edge.map_injective _ h))
  · exfalso
    have : (.inr q'.2 : A ⊕ B) ∈ (splitEdge e (.inr q')).val := Sym2.mem_mk_right _ _
    rw [← h] at this
    simp [splitEdge, Edge.map, Sym2.mem_map] at this
  · exfalso
    have : (.inr q.2 : A ⊕ B) ∈ (splitEdge e (.inr q)).val := Sym2.mem_mk_right _ _
    rw [h] at this
    simp [splitEdge, Edge.map, Sym2.mem_map] at this
  · have h' := congrArg Subtype.val h
    simp only [splitEdge, Sum.elim_inr, crossEdge, Sym2.eq_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact congrArg Sum.inr (Prod.ext (Sum.inl_injective h1) (Sum.inr_injective h2))
    · exact absurd h1 Sum.inl_ne_inr

/-- **Summing out a part without internal edges.** In a spin sum on `A ⊕ B` whose edges are a
family inside `A` and the edges `(a, b)` with weights `c a b`, summing over the marks of `B`
leaves the factor `β b + α b ∏ a, (c a b if a is marked)` for each `b`. -/
theorem spinSum_sum (αA βA : A → S) (αB βB : B → S) (e : ι → Edge A) (w : ι → S)
    (c : A → B → S) :
    spinSum (Sum.elim αA αB) (Sum.elim βA βB) (splitEdge e) (Sum.elim w fun q => c q.1 q.2) =
      ∑ x : A → Bool, (∏ a, if x a then αA a else βA a) *
        (∏ p, if Inside x (e p) then w p else 1) *
          ∏ b, (βB b + αB b * ∏ a, if x a then c a b else 1) := by
  rw [spinSum, ← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun x => ?_
  set g : B → Bool → S := fun b yb => if yb then αB b * ∏ a, (if x a then c a b else 1) else βB b
  have hterm (y : B → Bool) :
      (∏ v, if (Equiv.sumArrowEquivProdArrow A B Bool).symm (x, y) v then Sum.elim αA αB v
        else Sum.elim βA βB v) *
        (∏ q, if Inside ((Equiv.sumArrowEquivProdArrow A B Bool).symm (x, y)) (splitEdge e q)
          then Sum.elim w (fun q => c q.1 q.2) q else 1) =
      ((∏ a, if x a then αA a else βA a) * ∏ p, if Inside x (e p) then w p else 1) *
        ∏ b, g b (y b) := by
    have hz : (Equiv.sumArrowEquivProdArrow A B Bool).symm (x, y) = Sum.elim x y := by
      ext (a | b) <;> rfl
    have hin (p : ι) :
        Inside (Sum.elim x y) (Edge.map Function.Embedding.inl (e p)) ↔ Inside x (e p) := by
      rw [inside_map_iff]; exact Iff.rfl
    have hcross (q : A × B) :
        Inside (Sum.elim x y) (crossEdge q) ↔ x q.1 = true ∧ y q.2 = true := by
      simp only [crossEdge, Inside, Sym2.mem_iff]
      exact ⟨fun h => ⟨h _ (.inl rfl), h _ (.inr rfl)⟩,
        fun h c hc => by rcases hc with rfl | rfl <;> simp [h.1, h.2]⟩
    have hB : (∏ b, if y b then αB b else βB b) *
        (∏ q : A × B, if x q.1 = true ∧ y q.2 = true then c q.1 q.2 else 1) =
          ∏ b, g b (y b) := by
      rw [Fintype.prod_prod_type, Finset.prod_comm, ← prod_mul_distrib]
      refine prod_congr rfl fun b _ => ?_
      cases hyb : y b <;> simp [g, hyb]
    have hP1 : (∏ p, if Inside (Sum.elim x y) (splitEdge (B := B) e (.inl p)) then w p else 1) =
        ∏ p, if Inside x (e p) then w p else 1 :=
      prod_congr rfl fun p _ => if_congr (hin p) rfl rfl
    have hP2 : (∏ q : A × B, if Inside (Sum.elim x y) (splitEdge e (.inr q)) then c q.1 q.2
        else 1) = ∏ q : A × B, if x q.1 = true ∧ y q.2 = true then c q.1 q.2 else 1 :=
      prod_congr rfl fun q _ => if_congr (hcross q) rfl rfl
    have hV : (∏ v, if Sum.elim x y v then Sum.elim αA αB v else Sum.elim βA βB v) =
        (∏ a, if x a then αA a else βA a) * ∏ b, if y b then αB b else βB b := by
      rw [Fintype.prod_sum_type]; rfl
    have hE : (∏ q, if Inside (Sum.elim x y) (splitEdge e q) then
        Sum.elim w (fun q => c q.1 q.2) q else 1) =
          (∏ p, if Inside x (e p) then w p else 1) *
            ∏ q : A × B, if x q.1 = true ∧ y q.2 = true then c q.1 q.2 else 1 := by
      rw [Fintype.prod_sum_type, ← hP1, ← hP2]; rfl
    rw [hz, hV, hE, ← hB]
    ring
  rw [Fintype.sum_congr _ _ hterm, ← mul_sum, ← Fintype.prod_sum]
  congr 1
  refine prod_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp [g, add_comm]

end Cslib.Circuits.IncidenceCNF
