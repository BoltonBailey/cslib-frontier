/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Data.Sym.Card

/-!
# The incidence-graph 2-CNF

Mark the vertices and edges of the complete graph on a finite set `V`. The *incidence-graph 2-CNF*
`H_V` accepts when every unmarked edge has both endpoints marked: it has a clause `x_v ∨ y_e` for
each vertex `v` of each edge `e`, so it accepts exactly the vertex covers of the incidence graph of
the complete graph. On `V = Fin n` it has `N = n + n (n - 1) / 2` inputs
(`Cslib.Circuits.IncidenceCNF.card_var`). The manuscript of #8623
[Anonymous, Section 1][Anonymous2026MonotoneCNF] proves its lower bounds for this function.

`P_V` is its multilinear representative over a commutative ring `R`
(`Cslib.Circuits.IncidenceCNF.P`). Fixing the vertex bits to the indicator of a set `I` leaves the
product of the edge bits outside `I` [Anonymous, Equation (3.1)][Anonymous2026MonotoneCNF]. By
multilinearity this gives `P_V` at every point (`Cslib.Circuits.IncidenceCNF.eval_P`):
`P_V(ρ) = ∑ x, ∏ v, (ρ_v or 1 - ρ_v) · ∏ e ⊄ x, ρ_e`, the sum over the vertex sets `x`. All the
reductions of the manuscript are specializations of this formula. Pinning the vertex and edge bits
outside a subset to one restricts `P_W` to `P_V`, so `P_V` is an affine projection of `P_W` for
every embedding `V ↪ W` (`Cslib.Circuits.IncidenceCNF.isProjection_P`).

## Main definitions

* `Cslib.Circuits.IncidenceCNF.Edge`, `Cslib.Circuits.IncidenceCNF.Var`: the edges of the complete
  graph and the variables.
* `Cslib.Circuits.IncidenceCNF.H`: the incidence-graph 2-CNF.
* `Cslib.Circuits.IncidenceCNF.P`: its multilinear representative.

## Main results

* `Cslib.Circuits.IncidenceCNF.H_eq_true_iff`: `H` accepts when every edge is marked or has both
  endpoints marked.
* `Cslib.Circuits.IncidenceCNF.eval_P`, `Cslib.Circuits.IncidenceCNF.aeval_P`: the value of `P` at
  every point.
* `Cslib.Circuits.IncidenceCNF.aeval_restrict_P`, `Cslib.Circuits.IncidenceCNF.isProjection_P`,
  `Cslib.Circuits.IncidenceCNF.isAffineProjection_P`,
  `Cslib.Circuits.IncidenceCNF.computedWithin_P_of_embedding`: restriction to a subset of the
  vertices.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 1 and Equation (3.1)][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open MvPolynomial Finset BitString

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- The edges of the complete graph on `V`: the unordered pairs of distinct vertices. -/
abbrev Edge := {e : Sym2 V // ¬e.IsDiag}

/-- The variables of the incidence-graph 2-CNF: a bit for each vertex and a bit for each edge. -/
abbrev Var := V ⊕ Edge V

/-- An edge lies inside a set `x` of vertices when both of its endpoints are in `x`. -/
abbrev Inside {V : Type*} (x : V → Bool) (e : Edge V) : Prop := ∀ v ∈ e.val, x v = true

/-- The *incidence-graph 2-CNF*: the clause `x_v ∨ y_e` for each vertex `v` of each edge `e`. -/
@[expose] def H (z : Var V → Bool) : Bool :=
  decide (∀ e : Edge V, ∀ v : V, v ∈ e.val → z (.inl v) = true ∨ z (.inr e) = true)

variable {V}

/-- The incidence-graph 2-CNF accepts exactly when every edge is marked or has both endpoints
marked: the marked vertices and edges form a vertex cover of the incidence graph. -/
theorem H_eq_true_iff (z : Var V → Bool) :
    H V z = true ↔ ∀ e : Edge V, z (.inr e) = true ∨ Inside (fun v => z (.inl v)) e := by
  simp only [H, decide_eq_true_eq, Inside]
  refine ⟨fun h e => ?_, fun h e v hv => ?_⟩
  · by_cases he : z (.inr e) = true
    · exact .inl he
    · exact .inr fun v hv => (h e v hv).resolve_right he
  · rcases h e with he | he
    · exact .inr he
    · exact .inl (he v hv)

variable (V)

/-- The multilinear representative of the incidence-graph 2-CNF over `R`. -/
@[expose] noncomputable def P (R : Type*) [CommRing R] : MvPolynomial (Var V) R :=
  multilinearExtension fun z => bitVal R (H V z)

variable {V}

/-- The variables of the incidence-graph 2-CNF on `Fin n`: `n` vertex bits and `n (n - 1) / 2`
edge bits. -/
theorem card_var (n : ℕ) : Fintype.card (Var (Fin n)) = n + n.choose 2 := by
  rw [Fintype.card_sum, Sym2.card_subtype_not_diag, Fintype.card_fin]

/-! ### The value at every point -/

/-- The edge sum: for fixed vertex bits, summing over the edge bits leaves the product of the edge
values outside the marked vertices. -/
private theorem sum_edges {R : Type*} [CommRing R] (x : V → Bool) (ρ : Edge V → R) :
    ∑ y : Edge V → Bool, (if ∀ e, y e = true ∨ Inside x e then (1 : R) else 0) *
        ∏ e, (if y e then ρ e else 1 - ρ e) =
      ∏ e, if Inside x e then 1 else ρ e := by
  classical
  have h (y : Edge V → Bool) : (if ∀ e, y e = true ∨ Inside x e then (1 : R) else 0) *
      ∏ e, (if y e then ρ e else 1 - ρ e) =
        ∏ e, (if y e = true ∨ Inside x e then (1 : R) else 0) *
          (if y e then ρ e else 1 - ρ e) := by
    rw [prod_mul_distrib, Fintype.prod_boole]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun e b => (if b = true ∨ Inside x e then (1 : R) else 0) *
    (if b then ρ e else 1 - ρ e))]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [true_or, Bool.false_eq_true, false_or, ↓reduceIte, one_mul]
  by_cases he : Inside x e
  · rw [ite_eq_left he, ite_eq_left he, one_mul]
    ring
  · rw [ite_eq_right he, ite_eq_right he, zero_mul, add_zero]

/-- **The value of `P` at every point.** It is the sum, over the sets `x` of marked vertices, of
the product of `ρ_v` over the marked vertices, of `1 - ρ_v` over the others, and of `ρ_e` over the
edges not inside `x`. -/
theorem eval_P {R : Type*} [CommRing R] (ρ : Var V → R) :
    eval ρ (P V R) = ∑ x : V → Bool,
      (∏ v, if x v then ρ (.inl v) else 1 - ρ (.inl v)) *
        ∏ e : Edge V, if Inside x e then 1 else ρ (.inr e) := by
  classical
  rw [P, eval_multilinearExtension_eq_sum]
  simp_rw [eval_indicatorPoly_apply]
  rw [← (Equiv.sumArrowEquivProdArrow V (Edge V) Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, Fintype.prod_sum_type]
  rw [← sum_edges x fun e => ρ (.inr e), mul_sum]
  refine Fintype.sum_congr _ _ fun y => ?_
  have hz : (Equiv.sumArrowEquivProdArrow V (Edge V) Bool).symm (x, y) = Sum.elim x y := by
    ext (a | a) <;> rfl
  simp only [hz]
  have hH : bitVal R (H V (Sum.elim x y)) =
      if ∀ e, y e = true ∨ Inside x e then (1 : R) else 0 := by
    have := H_eq_true_iff (Sum.elim x y)
    simp only [Sum.elim_inl, Sum.elim_inr] at this
    by_cases h : ∀ e, y e = true ∨ Inside x e
    · simp [h, this.mpr h]
    · have h' : H V (Sum.elim x y) = false :=
        Bool.eq_false_iff.mpr fun h'' => h (this.mp h'')
      rw [h', bitVal_false, ite_eq_right h]
  rw [hH, mul_left_comm]
  congr

/-- `P` over `R` maps to `P` over `S` under every ring homomorphism. -/
theorem map_P {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (P V R) = P V S := by
  classical
  simp only [P, multilinearExtension, map_sum, map_mul, map_C, indicatorPoly, map_prod,
    apply_ite (map f), map_X, map_sub, map_one]
  refine Fintype.sum_congr _ _ fun z => ?_
  congr 2
  cases H V z <;> simp [bitVal]

/-- **The value of `P` at every point of an algebra**, by `Cslib.Circuits.IncidenceCNF.eval_P`. -/
theorem aeval_P {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (ρ : Var V → S) :
    aeval ρ (P V R) = ∑ x : V → Bool,
      (∏ v, if x v then ρ (.inl v) else 1 - ρ (.inl v)) *
        ∏ e : Edge V, if Inside x e then 1 else ρ (.inr e) := by
  rw [aeval_def, eval₂_eq_eval_map, map_P, eval_P]

/-! ### Restriction to a subset of the vertices -/

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The edge of `W` given by an edge of `V` along an embedding. -/
@[expose] def Edge.map (f : V ↪ W) (e : Edge V) : Edge W :=
  ⟨e.val.map f, by simpa [Sym2.isDiag_map f.injective] using e.property⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- Mapping edges along an embedding is injective. -/
theorem Edge.map_injective (f : V ↪ W) : Function.Injective (Edge.map f) := fun _ _ h =>
  Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h))

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- An edge lies inside a vertex set of `W` exactly when its preimage lies inside the pulled-back
set. -/
theorem inside_map_iff (f : V ↪ W) (y : W → Bool) (e : Edge V) :
    Inside y (Edge.map f e) ↔ Inside (fun v => y (f v)) e := by
  simp only [Inside, Edge.map, Sym2.mem_map]
  exact ⟨fun h v hv => h _ ⟨v, hv, rfl⟩, fun h w ⟨v, hv, hw⟩ => hw ▸ h v hv⟩

/-- The projection restricting `P_W` to `P_V` along an embedding `f`: the bits of `V` go to their
variables, every other bit to the constant one. -/
@[expose] noncomputable def restrictMap (R : Type*) (f : V ↪ W) [One R] : Var W → Var V ⊕ R
  | .inl w => Function.extend f (fun v => .inl (.inl v)) (fun _ => .inr 1) w
  | .inr e => Function.extend (Edge.map f) (fun e' => .inl (.inr e')) (fun _ => .inr 1) e

/-- The substitution of `Cslib.Circuits.IncidenceCNF.restrictMap`. -/
@[expose] noncomputable def restrict (R : Type*) [CommRing R] (f : V ↪ W) (y : Var W) :
    MvPolynomial (Var V) R :=
  Sum.elim X (fun a => C a) (restrictMap R f y)

variable {R : Type*} [CommRing R]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The restriction keeps the vertex bits of `V`. -/
@[simp] theorem restrict_inl (f : V ↪ W) (v : V) : restrict R f (.inl (f v)) = X (.inl v) := by
  simp [restrict, restrictMap, f.injective.extend_apply]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The restriction sets the vertex bits outside `V` to one. -/
theorem restrict_inl_of_notMem (f : V ↪ W) {w : W} (h : ¬∃ v, f v = w) :
    restrict R f (.inl w) = 1 := by
  simp [restrict, restrictMap, Function.extend_apply' _ _ _ h]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The restriction keeps the edge bits of `V`. -/
@[simp] theorem restrict_inr (f : V ↪ W) (e : Edge V) :
    restrict R f (.inr (Edge.map f e)) = X (.inr e) := by
  simp [restrict, restrictMap, (Edge.map_injective f).extend_apply]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The restriction sets the edge bits outside `V` to one. -/
theorem restrict_inr_of_notMem (f : V ↪ W) {e : Edge W} (h : ¬∃ e', Edge.map f e' = e) :
    restrict R f (.inr e) = 1 := by
  simp [restrict, restrictMap, Function.extend_apply' _ _ _ h]

/-- Summing over the vertex sets of `W` that contain every vertex outside the image of `f` is
summing over the vertex sets of `V`. -/
private theorem sum_extend {R : Type*} [AddCommMonoid R] (f : V ↪ W) (G : (W → Bool) → R)
    (hG : ∀ x : W → Bool, ∀ w, (¬∃ v, f v = w) → x w = false → G x = 0) :
    ∑ x : W → Bool, G x = ∑ x : V → Bool, G (Function.extend f x fun _ => true) := by
  classical
  have hinj : Function.Injective fun x : V → Bool => Function.extend f x fun _ => true :=
    fun x x' h => funext fun v => by
      simpa [f.injective.extend_apply] using congrFun h (f v)
  rw [← Finset.sum_image (s := univ) fun x _ y _ h => hinj h]
  refine (Finset.sum_subset (subset_univ _) fun x _ hx => ?_).symm
  by_contra hne
  refine hx (mem_image.mpr ⟨fun v => x (f v), mem_univ _, funext fun w => ?_⟩)
  by_cases h : ∃ v, f v = w
  · obtain ⟨v, rfl⟩ := h
    simp [f.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    cases hxw : x w
    · exact absurd (hG x w h hxw) hne
    · rfl

/-- **Restriction to a subset of the vertices.** For an embedding `f : V ↪ W`, setting the vertex
and edge bits of `P_W` outside the image of `f` to one gives `P_V`. -/
theorem aeval_restrict_P (R : Type*) [CommRing R] (f : V ↪ W) :
    aeval (restrict R f) (P W R) = P V R := by
  classical
  have hv (v : V) : restrict R f (.inl (f v)) = X (.inl v) := restrict_inl f v
  have hv' (w : W) (h : ¬∃ v, f v = w) : restrict R f (.inl w) = 1 := restrict_inl_of_notMem f h
  have he (e : Edge V) : restrict R f (.inr (Edge.map f e)) = X (.inr e) := restrict_inr f e
  have he' (e : Edge W) (h : ¬∃ e', Edge.map f e' = e) : restrict R f (.inr e) = 1 :=
    restrict_inr_of_notMem f h
  have hP : P V R = aeval X (P V R) := (aeval_X_left_apply _).symm
  rw [hP, aeval_P, aeval_P]
  refine (sum_extend f _ fun x w hw hx => ?_).trans (Fintype.sum_congr _ _ fun x => ?_)
  · refine mul_eq_zero_of_left (prod_eq_zero (mem_univ w) ?_) _
    simp [hx, hv' w hw]
  · set y : W → Bool := Function.extend f x fun _ => true
    have hy (v : V) : y (f v) = x v := f.injective.extend_apply _ _ v
    congr 1
    · refine (Fintype.prod_of_injective f f.injective _ _ (fun w hw => ?_) fun v => ?_).symm
      · have hw' : ¬∃ v, f v = w := fun ⟨v, hv⟩ => hw ⟨v, hv⟩
        simp [y, Function.extend_apply' _ _ _ hw', hv' w hw']
      · simp only [hy, hv]
    · refine (Fintype.prod_of_injective (Edge.map f) (Edge.map_injective f) _ _
        (fun e he₀ => ?_) fun e => ?_).symm
      · have h : ¬∃ e', Edge.map f e' = e := fun ⟨e', h⟩ => he₀ ⟨e', h⟩
        simp [he' e h]
      · simp only [he, inside_map_iff, hy]

/-- `P_V` is a projection of `P_W` for every embedding `V ↪ W`: the variables of `V` stay, every
other variable is set to one. -/
theorem isProjection_P {K : Type*} [CommRing K] (f : V ↪ W) :
    Arithmetic.IsProjection (P V K) (P W K) :=
  ⟨restrictMap K f, aeval_restrict_P K f⟩

/-- `P_V` is an affine projection of `P_W` for every embedding `V ↪ W`. -/
theorem isAffineProjection_P {K : Type} [Field K] (f : V ↪ W) :
    Arithmetic.IsAffineProjection (P V K) (P W K) :=
  (isProjection_P f).isAffineProjection

/-- A circuit for `P_W` gives one for `P_V`, for every embedding `V ↪ W`, with at most five times
as many nodes. This is the model of `Cslib.Circuits.Arithmetic.ComputedWithin`: arbitrary arithmetic
circuits, counting nodes. The manuscript's Theorem 1 concerns syntactically multilinear circuits and
counts wires; the specializations of later steps are applied to such circuits directly. -/
theorem computedWithin_P_of_embedding {K : Type} [Field K] (f : V ↪ W) {s : ℕ}
    (h : Arithmetic.ComputedWithin (P W K) s) : Arithmetic.ComputedWithin (P V K) (5 * s) :=
  h.of_isAffineProjection (isAffineProjection_P f)

end Cslib.Circuits.IncidenceCNF
