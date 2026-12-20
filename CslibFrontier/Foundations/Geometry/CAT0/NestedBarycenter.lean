/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit

/-!
# Nested barycenters

For a weighting `q` of a finite set of layouts and a function `F` of charts `θ : Fin P → ι` with
values in a complete CAT(0) space, `nest q F a b θ` averages the coordinates `a ≤ c < b` of the
chart by successive barycenters, the coordinate `b - 1` first and the coordinate `a` last
(`Cslib.CAT0.nest`), as in the proof of [OpenAI2026HamiltonianPermanent, Lemma 7.2]. The matching
average of real functions is `Cslib.CAT0.nestEx`.

* The result does not depend on the averaged coordinates (`Cslib.CAT0.nest_congr`).
* Nesting splits at any intermediate coordinate (`Cslib.CAT0.nest_split`).
* **Contraction**: two nested barycenters are at most the nested root-mean-square distance apart,
  `|nest F, nest G|² ≤ nestEx |F, G|²` (`Cslib.CAT0.dist_nest_sq_le`), from the contraction of
  barycenters under couplings (`Cslib.CAT0.IsBarycenter.dist_sq_le_of_coupling`) with the identity
  coupling.

In a complete CAT(0) space, the barycenters of two finitely supported distributions are at most
the root-mean-square distance of any coupling apart: if `π` is a coupling of the weights of the
points `x_i` and `y_k`, with barycenters `b` and `b'`, then
`(∑ π) |b b'|² ≤ ∑_{i,k} π_{ik} |x_i y_k|²`
(`Cslib.CAT0.IsBarycenter.dist_sq_le_of_coupling`). This is the root-mean-square form of the
contraction of barycenters under couplings [Sturm2003], which the proof of
[OpenAI2026HamiltonianPermanent, Lemma 7.2] uses for its successive barycenters.

Sturm's Theorem 6.3, equation (6.1), bounds the mean distance. Lifting both families to the
coupling and applying weighted Cauchy–Schwarz yields the squared bound.

## Main definitions

* `Cslib.CAT0.nest`, `Cslib.CAT0.nestEx`.

## Main results

* `Cslib.CAT0.dist_nest_sq_le`.
* `Cslib.CAT0.IsBarycenter.dist_sq_le_of_coupling`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
* [K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*][Sturm2003]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 7.2][OpenAI2026HamiltonianPermanent]
-/

public section

section

open Finset

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- **Barycenters contract couplings.** If `π ≥ 0` is a coupling of the weights of the points
`x_i` and `y_k` (the weights are its marginals), and `b`, `b'` are their barycenters, then
`(∑ π) |b b'|² ≤ ∑_{i,k} π_{ik} |x_i y_k|²`. -/
theorem IsBarycenter.dist_sq_le_of_coupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι → κ → ℝ) (hπ : ∀ i k, 0 ≤ π i k) {x : ι → Y} {y : κ → Y} {b b' : Y}
    (hb : IsBarycenter (fun i => ∑ k, π i k) x b) (hb' : IsBarycenter (fun k => ∑ i, π i k) y b') :
    (∑ i, ∑ k, π i k) * dist b b' ^ 2 ≤ ∑ i, ∑ k, π i k * dist (x i) (y k) ^ 2 := by
  let w (t : ι × κ) := π t.1 t.2
  have h₁ : IsBarycenter w (fun t => x t.1) b := fun z => by
    simpa only [Fintype.sum_prod_type, w, sum_mul] using hb z
  have h₂ : IsBarycenter w (fun t => y t.2) b' := fun z => by
    simpa only [Fintype.sum_prod_type_right, w, sum_mul] using hb' z
  simpa only [Fintype.sum_prod_type, w] using
    IsBarycenter.mul_dist_sq_le (fun t : ι × κ => hπ t.1 t.2) h₁ h₂

end Cslib.CAT0

end

/-! ### Nested barycenters -/

section

open Finset
open scoped BigOperators

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty Y] {ι : Type*} [Fintype ι]
  (q : ι → ℝ) (hq : ∀ ℓ, 0 ≤ q ℓ)

variable {P : ℕ}

/-- **Nested barycenters**: average the chart coordinates `a ≤ c < b` by successive barycenters,
the last first. -/
@[expose] noncomputable def nest (F : (Fin P → ι) → Y) (a b : ℕ) (θ : Fin P → ι) : Y :=
  if h : a < b ∧ a < P then
    bary q hq fun ℓ => nest F (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ)
  else F θ
termination_by b - a

/-- The nested average of a real function, with the same weights. -/
@[expose] noncomputable def nestEx (φ : (Fin P → ι) → ℝ) (a b : ℕ) (θ : Fin P → ι) : ℝ :=
  if h : a < b ∧ a < P then
    ∑ ℓ, q ℓ * nestEx φ (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ)
  else φ θ
termination_by b - a

private theorem nest_ind (b P : ℕ) {motive : ℕ → Prop}
    (hbase : ∀ a, ¬(a < b ∧ a < P) → motive a)
    (hstep : ∀ a, a < b ∧ a < P → motive (a + 1) → motive a) (a : ℕ) : motive a := by
  by_cases h : a < b ∧ a < P
  · exact hstep a h (nest_ind b P hbase hstep (a + 1))
  · exact hbase a h
termination_by b - a

theorem nest_of_lt {F : (Fin P → ι) → Y} {a b : ℕ} (h : a < b ∧ a < P) (θ : Fin P → ι) :
    nest q hq F a b θ =
      bary q hq fun ℓ => nest q hq F (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ) := by
  rw [nest, dite_eq_left h]

theorem nest_of_not_lt {F : (Fin P → ι) → Y} {a b : ℕ} (h : ¬(a < b ∧ a < P)) (θ : Fin P → ι) :
    nest q hq F a b θ = F θ := by
  rw [nest, dite_eq_right h]

omit [CompleteCAT0Space Y] [Nonempty Y] in
theorem nestEx_of_lt {φ : (Fin P → ι) → ℝ} {a b : ℕ} (h : a < b ∧ a < P) (θ : Fin P → ι) :
    nestEx q φ a b θ = ∑ ℓ, q ℓ * nestEx q φ (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ) := by
  rw [nestEx, dite_eq_left h]

omit [CompleteCAT0Space Y] [Nonempty Y] in
theorem nestEx_of_not_lt {φ : (Fin P → ι) → ℝ} {a b : ℕ} (h : ¬(a < b ∧ a < P))
    (θ : Fin P → ι) : nestEx q φ a b θ = φ θ := by
  rw [nestEx, dite_eq_right h]

/-- Two charts agree outside the coordinates `a ≤ c < b`. -/
@[expose] def AgreeOutside (a b : ℕ) (θ θ' : Fin P → ι) : Prop :=
  Set.EqOn θ θ' {c | (c : ℕ) < a ∨ b ≤ c}

omit [Fintype ι] in
private theorem AgreeOutside.update {a b : ℕ} {θ θ' : Fin P → ι} (h : AgreeOutside a b θ θ')
    (ha : a < P) (ℓ : ι) :
    AgreeOutside (a + 1) b (Function.update θ ⟨a, ha⟩ ℓ) (Function.update θ' ⟨a, ha⟩ ℓ) := by
  intro c hc
  by_cases hca : c = ⟨a, ha⟩
  · subst hca
    simp
  · rw [Function.update_of_ne hca, Function.update_of_ne hca]
    have hne : (c : ℕ) ≠ a := fun e => hca (Fin.ext e)
    exact h (hc.imp (fun h' => by omega) id)

omit [Fintype ι] in
private theorem AgreeOutside.of_update {a b : ℕ} {θ θ'' : Fin P → ι}
    (ha : a < P) (hab : a < b) {ℓ : ι}
    (h : AgreeOutside (a + 1) b (Function.update θ ⟨a, ha⟩ ℓ) θ'') : AgreeOutside a b θ θ'' := by
  intro c hc
  have hca : c ≠ ⟨a, ha⟩ := fun e => by
    subst e
    exact lt_irrefl a (hc.elim id fun h' => lt_of_lt_of_le hab h')
  rw [← h (hc.imp (fun h' => by omega) id), Function.update_of_ne hca]

omit [Fintype ι] in
private theorem AgreeOutside.eq {a b : ℕ} {θ θ' : Fin P → ι} (hab : ¬(a < b ∧ a < P))
    (h : AgreeOutside a b θ θ') : θ = θ' :=
  funext fun c => h (by grind [c.isLt])

/-- **Congruence**: the nested barycenter depends only on the coordinates outside the averaged
ones, and on the values of `F` at charts agreeing with them there. -/
theorem nest_congr {F G : (Fin P → ι) → Y} {b : ℕ} (a : ℕ) :
    ∀ {θ θ' : Fin P → ι}, AgreeOutside a b θ θ' →
      (∀ θ'', AgreeOutside a b θ θ'' → F θ'' = G θ'') →
        nest q hq F a b θ = nest q hq G a b θ' := by
  induction a using nest_ind b P with
  | hbase a h =>
    intro θ θ' hθ hF
    rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h, ← hθ.eq h]
    exact hF θ fun _ _ => rfl
  | hstep a h ih =>
    intro θ θ' hθ hF
    rw [nest_of_lt q hq h, nest_of_lt q hq h]
    exact congrArg _ (funext fun ℓ => ih (hθ.update h.2 ℓ) fun θ'' h'' =>
      hF θ'' (h''.of_update h.2 h.1))

/-- The nested barycenter does not depend on the averaged coordinates. -/
theorem nest_congr_chart (F : (Fin P → ι) → Y) {a b : ℕ} {θ θ' : Fin P → ι}
    (h : AgreeOutside a b θ θ') : nest q hq F a b θ = nest q hq F a b θ' :=
  nest_congr q hq a h fun _ _ => rfl

/-- **A coordinate below the averaged ones** can be set inside the function: for `a < c`,
`nest F c b (θ with coordinate a set to ℓ) = nest (F ∘ (set coordinate a to ℓ)) c b θ`. -/
theorem nest_update_below (F : (Fin P → ι) → Y) {a' : Fin P} (ℓ' : ι) {b : ℕ} (c : ℕ) :
    (a' : ℕ) < c → ∀ θ : Fin P → ι,
      nest q hq F c b (Function.update θ a' ℓ') =
        nest q hq (fun θ'' => F (Function.update θ'' a' ℓ')) c b θ := by
  induction c using nest_ind b P with
  | hbase c h =>
    intro _ θ
    rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h]
  | hstep c h ih =>
    intro hac θ
    rw [nest_of_lt q hq h, nest_of_lt q hq h]
    refine congrArg _ (funext fun ℓ => ?_)
    rw [← Function.update_comm (fun e => Nat.ne_of_gt hac (congrArg Fin.val e))]
    exact ih (by omega) _

/-! ### Contraction -/

variable {q hq}

/-- **Contraction of nested barycenters**: their squared distance is at most the nested mean of
the squared distances. -/
theorem dist_nest_sq_le (hq1 : ∑ ℓ, q ℓ = 1) (F G : (Fin P → ι) → Y) (a b : ℕ) :
    ∀ θ : Fin P → ι, dist (nest q hq F a b θ) (nest q hq G a b θ) ^ 2 ≤
      nestEx q (fun θ' => dist (F θ') (G θ') ^ 2) a b θ := by
  induction a using nest_ind b P with
  | hbase a h =>
    intro θ
    rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h, nestEx_of_not_lt q h]
  | hstep a h ih =>
    intro θ
    rw [nest_of_lt q hq h, nest_of_lt q hq h, nestEx_of_lt q h]
    have hc := IsBarycenter.mul_dist_sq_le hq
      (isBarycenter_bary q hq fun ℓ => nest q hq F (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ))
      (isBarycenter_bary q hq fun ℓ => nest q hq G (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ))
    rw [hq1, one_mul] at hc
    exact hc.trans (Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (ih _) (hq ℓ))

variable (q hq)

/-- **Splitting**: averaging the coordinates `a ≤ c' < b` is averaging those from `c` on, then
those below `c`. -/
theorem nest_split (F : (Fin P → ι) → Y) {b : ℕ} (a c : ℕ) :
    a ≤ c → c ≤ b → ∀ θ : Fin P → ι,
      nest q hq F a b θ = nest q hq (fun θ' => nest q hq F c b θ') a c θ := by
  induction a using nest_ind c P with
  | hbase a h =>
    intro hac hcb θ
    by_cases hca : a < c
    · have hP : ¬a < P := fun hP => h ⟨hca, hP⟩
      rw [nest_of_not_lt q hq (fun h' => hP h'.2), nest_of_not_lt q hq h,
        nest_of_not_lt q hq (fun h' => hP (by omega))]
    · have hca : c = a := by omega
      subst hca
      rw [nest_of_not_lt q hq h]
  | hstep a h ih =>
    intro hac hcb θ
    rw [nest_of_lt q hq ⟨by omega, h.2⟩, nest_of_lt q hq h]
    exact congrArg _ (funext fun ℓ => ih (by omega) hcb _)

/-- The nested barycenter of a constant is the constant. -/
theorem nest_const (hq1 : ∑ ℓ, q ℓ = 1) (o : Y) (a b : ℕ) :
    ∀ θ : Fin P → ι, nest q hq (fun _ => o) a b θ = o := by
  induction a using nest_ind b P with
  | hbase a h => exact nest_of_not_lt q hq h
  | hstep a h ih =>
    intro θ
    rw [nest_of_lt q hq h]
    simp only [ih]
    exact bary_const q hq hq1 o

/-! ### Nested averages -/

omit [CompleteCAT0Space Y] [Nonempty Y] in
include hq in
theorem nestEx_mono {φ ψ : (Fin P → ι) → ℝ} (hφψ : ∀ θ, φ θ ≤ ψ θ) (a b : ℕ) :
    ∀ θ : Fin P → ι, nestEx q φ a b θ ≤ nestEx q ψ a b θ := by
  induction a using nest_ind b P with
  | hbase a h =>
    intro θ
    rw [nestEx_of_not_lt q h, nestEx_of_not_lt q h]
    exact hφψ θ
  | hstep a h ih =>
    intro θ
    rw [nestEx_of_lt q h, nestEx_of_lt q h]
    exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (ih _) (hq ℓ)

omit [CompleteCAT0Space Y] [Nonempty Y] in
theorem nestEx_const (hq1 : ∑ ℓ, q ℓ = 1) (c : ℝ) (a b : ℕ) :
    ∀ θ : Fin P → ι, nestEx q (fun _ => c) a b θ = c := by
  induction a using nest_ind b P with
  | hbase a h => exact nestEx_of_not_lt q h
  | hstep a h ih =>
    intro θ
    simp only [nestEx_of_lt q h, ih, ← Finset.sum_mul, hq1, one_mul]

omit [CompleteCAT0Space Y] [Nonempty Y] in
/-- Nested averages commute with uniform expectations. -/
theorem nestEx_expect {Ω : Type*} [Fintype Ω] (φ : Ω → (Fin P → ι) → ℝ) (a b : ℕ) :
    ∀ θ : Fin P → ι,
      nestEx q (fun θ' => 𝔼 ω, φ ω θ') a b θ = 𝔼 ω, nestEx q (φ ω) a b θ := by
  induction a using nest_ind b P with
  | hbase a h =>
    intro θ
    simp only [nestEx_of_not_lt q h]
  | hstep a h ih =>
    intro θ
    simp only [nestEx_of_lt q h, ih, Finset.mul_expect]
    exact (Finset.expect_sum_comm _ _ _).symm

end Cslib.CAT0

end
