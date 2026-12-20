/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Foundations.RingTheory.LaurentSeries

/-!
# Approximate (border) circuits and the class VPBar

A polynomial `P` over `K` is *approximated* by a polynomial `Q` over the Laurent series `K⸨X⸩` in a
parameter `ε` (written `X` for the series) when `Q = P + ε * G` for a polynomial `G` whose
coefficients are power series in `ε` (`Approximates`): no coefficient of `Q` has a term with a
negative power of `ε`, and the terms without `ε` are those of `P`. `P` is *approximated within `s`
nodes* (`ApproximatedWithin`) when such a `Q` is computed within `s` nodes over `K⸨X⸩`, the
circuit's
constants being Laurent series. This is approximative (border) complexity in the form of
[Claude, *VP ≠ VNP over every field*][AnthropicVPVNP2026]. The closure `VPBar K` of
`VP K` consists of the p-families approximated within polynomially many nodes.

The constants of an approximating circuit may be cut off at a high power of `ε`: changing every
constant by terms of order at least `T` changes the computed polynomial only by terms of order at
least `T - B * s`, where `B` bounds the poles of the gate values. So they can be taken to be
Laurent polynomials (`ApproximatedWithin.exists_laurentPolynomial`).

## Main definitions

* `Cslib.Circuits.Arithmetic.Approximates`: `Q = P + ε * G` with power-series coefficients in `G`.
* `Cslib.Circuits.Arithmetic.ApproximatedWithin`: approximation by a circuit with at most `s` nodes.
* `Cslib.Circuits.Arithmetic.VPBar`: the closure of `VP`.

## Main results

* `Cslib.Circuits.Arithmetic.ComputedWithin.approximatedWithin`,
  `Cslib.Circuits.Arithmetic.VP_subset_VPBar`: exact circuits approximate.
* `Cslib.Circuits.Arithmetic.Approximates.add`, `Cslib.Circuits.Arithmetic.Approximates.mul`,
  `Cslib.Circuits.Arithmetic.Approximates.sum`, `Cslib.Circuits.Arithmetic.Approximates.prod`,
  `Cslib.Circuits.Arithmetic.Approximates.aeval`: closure of border approximation under ring
  operations and general polynomial substitution.
* `Cslib.Circuits.Arithmetic.ApproximatedWithin.of_isAffineProjection`: affine projections cost at
  most a factor five.
* `Cslib.Circuits.Arithmetic.ApproximatedWithin.exists_laurentPolynomial`,
  `Cslib.Circuits.Arithmetic.ApproximatedWithin.of_laurentPolynomial` show that Laurent
  polynomial constants suffice, with the same node bound.

## References

* [Claude, *VP ≠ VNP over every field*][AnthropicVPVNP2026]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open scoped LaurentSeries LaurentPolynomial

universe u

variable {K : Type u} [CommRing K] {σ τ : Type*}

/-- `Q`, a polynomial over the Laurent series in `ε`, *approximates* `P`: `Q = P + ε * G` for a
polynomial `G` whose coefficients are power series in `ε`. No coefficient of `Q` has a term with a
negative power of `ε`, and its terms without `ε` are the coefficients of `P`. -/
@[expose] def Approximates (Q : MvPolynomial σ K⸨X⸩) (P : MvPolynomial σ K) : Prop :=
  ∀ (d : σ →₀ ℕ) (i : ℤ), i ≤ 0 → (Q.coeff d).coeff i = if i = 0 then P.coeff d else 0

/-- `P` is *approximated within `s` nodes*: a polynomial approximating `P` is computed within `s`
nodes by a circuit whose constants are Laurent series. -/
@[expose] def ApproximatedWithin (P : MvPolynomial σ K) (s : ℕ) : Prop :=
  ∃ Q : MvPolynomial σ K⸨X⸩, Approximates Q P ∧ ComputedWithin Q s

/-- A polynomial approximates itself. -/
theorem approximates_map_C (P : MvPolynomial σ K) : Approximates (map HahnSeries.C P) P :=
  fun _ _ _ => by simp [coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single]

/-- A polynomial computed within `s` nodes is approximated within `s` nodes. -/
theorem ComputedWithin.approximatedWithin {P : MvPolynomial σ K} {s : ℕ}
    (h : ComputedWithin P s) : ApproximatedWithin P s :=
  ⟨_, approximates_map_C P, h.map _⟩

/-- A bound on the number of nodes may be raised. -/
theorem ApproximatedWithin.mono {P : MvPolynomial σ K} {s t : ℕ} (h : ApproximatedWithin P s)
    (hst : s ≤ t) : ApproximatedWithin P t :=
  let ⟨Q, hQ, hc⟩ := h
  ⟨Q, hQ, hc.mono hst⟩

/-- An approximating circuit has at least one node. -/
theorem ApproximatedWithin.pos {P : MvPolynomial σ K} {s : ℕ} (h : ApproximatedWithin P s) :
    0 < s :=
  let ⟨_, _, hc⟩ := h
  hc.pos

/-- A polynomial computed within `s` nodes over `K[ε, ε⁻¹]` with no negative powers of `ε` and
constant term `P` gives an approximating circuit for `P` within `s` nodes. -/
theorem ApproximatedWithin.of_laurentPolynomial {P : MvPolynomial σ K}
    {Q : MvPolynomial σ K[T;T⁻¹]} {s : ℕ} (hQ : ComputedWithin Q s)
    (h : ∀ (d : σ →₀ ℕ) (i : ℤ), i ≤ 0 → (Q.coeff d).coeff i = if i = 0 then P.coeff d else 0) :
    ApproximatedWithin P s :=
  ⟨map RingTheory.LaurentSeries.ofLaurentPolynomial Q,
    fun d i hi => by simpa [coeff_map] using h d i hi, hQ.map _⟩

/-! ### The closure of VP -/

/-- The closure `VPBar K` of `VP K` [Claude, *VP ≠ VNP over every field*][AnthropicVPVNP2026]:
the p-families whose members are approximated within a polynomially bounded number of nodes. -/
@[expose] def VPBar (K : Type u) [CommRing K] : Set (PolynomialFamily K) :=
  {f | f.IsPFamily ∧ ∃ b : ℕ → ℕ, PolynomiallyBounded b ∧ ∀ n, ApproximatedWithin (f.poly n) (b n)}

/-- `VP` is contained in its closure. -/
theorem VP_subset_VPBar : VP K ⊆ VPBar K := fun _ hf =>
  let ⟨hp, b, hb, h⟩ := mem_VP_iff.1 hf
  ⟨hp, b, hb, fun n => (h n).approximatedWithin⟩

/-! ### Truncating the constants -/

section Truncate

/-- No coefficient of `u` has a term below `ε ^ t`. -/
@[expose] def OrdGe (t : ℤ) (u : MvPolynomial σ K⸨X⸩) : Prop :=
  ∀ (d : σ →₀ ℕ) (i : ℤ), i < t → (u.coeff d).coeff i = 0

/-- Lowering the order threshold preserves `OrdGe`. -/
theorem OrdGe.mono {t t' : ℤ} {u : MvPolynomial σ K⸨X⸩} (h : OrdGe t u) (ht : t' ≤ t) :
    OrdGe t' u :=
  fun d i hi => h d i (by omega)

/-- `OrdGe t` is closed under addition. -/
theorem OrdGe.add {t : ℤ} {u v : MvPolynomial σ K⸨X⸩} (hu : OrdGe t u) (hv : OrdGe t v) :
    OrdGe t (u + v) :=
  fun d i hi => by simp [hu d i hi, hv d i hi]

/-- Multiplying polynomials of order at least `t` and `t'` has order at least `t + t'`. -/
theorem OrdGe.mul {t t' : ℤ} {u v : MvPolynomial σ K⸨X⸩} (hu : OrdGe t u)
    (hv : OrdGe t' v) : OrdGe (t + t') (u * v) := fun d i hi => by
  classical
  rw [coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have := (Finset.mem_antidiagonal.1 hij).2.2
  by_cases h1 : ij.1 < t
  · rw [hu x.1 _ h1, zero_mul]
  · rw [hv x.2 ij.2 (by omega), mul_zero]

/-- Zero has order at least `t` for every `t`. -/
theorem ordGe_zero (t : ℤ) : OrdGe t (0 : MvPolynomial σ K⸨X⸩) :=
  fun _ _ _ => by simp

/-- A constant polynomial has no terms below the order of the constant. -/
private theorem ordGe_C {t : ℤ} {a : K⸨X⸩} (ha : ∀ i < t, a.coeff i = 0) :
    OrdGe t (C a : MvPolynomial σ K⸨X⸩) := fun d i hi => by
  classical
  rw [coeff_C]
  split_ifs <;> simp [ha i hi]

/-- A variable has no terms below `ε ^ 0`. -/
private theorem ordGe_X (j : σ) : OrdGe 0 (X j : MvPolynomial σ K⸨X⸩) := fun d i hi => by
  classical
  rw [coeff_X]
  split_ifs <;> simp [HahnSeries.coeff_one, hi.ne]

/-- Every polynomial over `K⸨X⸩` has bounded poles. -/
theorem exists_ordGe (u : MvPolynomial σ K⸨X⸩) : ∃ B : ℤ, 0 ≤ B ∧ OrdGe (-B) u := by
  induction u using MvPolynomial.induction_on' with
  | monomial e a =>
    refine ⟨|a.order|, abs_nonneg _, fun d i hi => ?_⟩
    classical
    rw [coeff_monomial]
    split_ifs <;> simp [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi (neg_abs_le _))]
  | add p q hp hq =>
    obtain ⟨B, hB, h⟩ := hp
    obtain ⟨B', hB', h'⟩ := hq
    exact ⟨B + B', by omega, (h.mono (by omega)).add (h'.mono (by omega))⟩

/-- Renaming the variables keeps the orders of the coefficients. -/
private theorem OrdGe.rename {t : ℤ} {u : MvPolynomial σ K⸨X⸩} (h : OrdGe t u) (f : σ → τ) :
    OrdGe t (rename f u) := by
  classical
  rw [u.as_sum, map_sum]
  refine Finset.sum_induction _ (OrdGe t) (fun _ _ => OrdGe.add) (ordGe_zero t) fun e _ d i hi => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs <;> simp [h e i hi]

private theorem ordGe_map_C (P : MvPolynomial σ K) :
    OrdGe 0 (map (HahnSeries.C : K →+* K⸨X⸩) P) := fun _ _ hi => by
  simp [coeff_map, HahnSeries.C_apply, hi.ne]

private theorem approximates_iff_ordGe_sub {Q : MvPolynomial σ K⸨X⸩} {P : MvPolynomial σ K} :
    Approximates Q P ↔ OrdGe 1 (Q - map (HahnSeries.C : K →+* K⸨X⸩) P) := by
  simp only [Approximates, OrdGe, AddMonoidAlgebra.coeff_sub, sub_apply, HahnSeries.coeff_sub,
    coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single, sub_eq_zero,
    show ∀ i : ℤ, i < 1 ↔ i ≤ 0 by omega]
  congr!

/-- Border approximation is closed under addition. -/
theorem Approximates.add {Q₁ Q₂ : MvPolynomial σ K⸨X⸩} {P₁ P₂ : MvPolynomial σ K}
    (h₁ : Approximates Q₁ P₁) (h₂ : Approximates Q₂ P₂) :
    Approximates (Q₁ + Q₂) (P₁ + P₂) := by
  rw [approximates_iff_ordGe_sub] at h₁ h₂ ⊢
  rw [map_add, add_sub_add_comm]
  exact h₁.add h₂

/-- Border approximation is closed under multiplication. -/
theorem Approximates.mul {Q₁ Q₂ : MvPolynomial σ K⸨X⸩} {P₁ P₂ : MvPolynomial σ K}
    (h₁ : Approximates Q₁ P₁) (h₂ : Approximates Q₂ P₂) :
    Approximates (Q₁ * Q₂) (P₁ * P₂) := by
  rw [approximates_iff_ordGe_sub] at h₁ h₂ ⊢
  rw [map_mul, show Q₁ * Q₂ - map (HahnSeries.C : K →+* K⸨X⸩) P₁ * map HahnSeries.C P₂ =
      (Q₁ - map HahnSeries.C P₁) * map HahnSeries.C P₂ +
      map HahnSeries.C P₁ * (Q₂ - map HahnSeries.C P₂) +
      (Q₁ - map HahnSeries.C P₁) * (Q₂ - map HahnSeries.C P₂) by ring]
  exact (((h₁.mul (ordGe_map_C P₂)).mono (by omega)).add
    (((ordGe_map_C P₁).mul h₂).mono (by omega))).add ((h₁.mul h₂).mono (by omega))

/-- Border approximation is closed under finite sums. -/
theorem Approximates.sum {ι : Type*} (s : Finset ι) {Q : ι → MvPolynomial σ K⸨X⸩}
    {P : ι → MvPolynomial σ K} (h : ∀ i ∈ s, Approximates (Q i) (P i)) :
    Approximates (∑ i ∈ s, Q i) (∑ i ∈ s, P i) := fun d i hi => by
  simp only [coeff_sum, HahnSeries.coeff_sum]
  rw [Finset.sum_congr rfl fun j hj => h j hj d i hi]
  split_ifs <;> simp

/-- Border approximation is closed under finite products. -/
theorem Approximates.prod {ι : Type*} (s : Finset ι) {Q : ι → MvPolynomial σ K⸨X⸩}
    {P : ι → MvPolynomial σ K} (h : ∀ i ∈ s, Approximates (Q i) (P i)) :
    Approximates (∏ i ∈ s, Q i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approximates_map_C (1 : MvPolynomial σ K)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Border approximation is closed under general polynomial substitution (`aeval`). -/
theorem Approximates.aeval {Q : MvPolynomial τ K⸨X⸩} {P : MvPolynomial τ K}
    {Q_in : τ → MvPolynomial σ K⸨X⸩} {P_in : τ → MvPolynomial σ K}
    (hQ : Approximates Q P) (h_in : ∀ i, Approximates (Q_in i) (P_in i)) :
    Approximates (MvPolynomial.aeval Q_in Q) (MvPolynomial.aeval P_in P) := by
  classical
  have hsub : P.support ⊆ Q.support := fun d hd => mem_support_iff.2 fun h0 =>
    mem_support_iff.1 hd (by simpa [h0] using (hQ d 0 le_rfl).symm)
  rw [Q.as_sum, P.as_sum, Finset.sum_subset hsub fun d _ hd => by simp [notMem_support_iff.1 hd],
    map_sum, map_sum]
  refine Approximates.sum _ fun d _ => ?_
  rw [aeval_monomial, aeval_monomial, algebraMap_eq, algebraMap_eq]
  refine Approximates.mul (fun e i hi => by
    by_cases he : e = 0 <;> simp [coeff_C, he, hQ d i hi]) ?_
  exact Approximates.prod _ fun i _ => by
    simpa using Approximates.prod (Finset.range (d i)) fun _ _ => h_in i

/-- An affine polynomial over `K` stays affine over `K⸨X⸩`. -/
private theorem IsAffine.map_C {P : MvPolynomial σ K} (h : IsAffine P) :
    IsAffine (map (HahnSeries.C : K →+* K⸨X⸩) P) := by
  rcases h with ⟨b, rfl⟩ | ⟨j, a, b, rfl⟩
  · exact Or.inl ⟨HahnSeries.C b, MvPolynomial.map_C _ _⟩
  · exact Or.inr ⟨j, HahnSeries.C a, HahnSeries.C b, by simp⟩

/-- **Affine projections cost at most a factor five** for approximating circuits too: the
substitution is made over `K⸨X⸩`, where it commutes with taking terms of order zero. -/
theorem ApproximatedWithin.of_isAffineProjection {P : MvPolynomial σ K} {Q : MvPolynomial τ K}
    {s : ℕ} (hQ : ApproximatedWithin Q s) (h : IsAffineProjection P Q) :
    ApproximatedWithin P (5 * s) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  obtain ⟨Q', hQ', hc⟩ := hQ
  exact ⟨_, hQ'.aeval fun i => approximates_map_C (ρ i),
    ComputedWithin.of_isAffineProjection hc ⟨_, fun i => (hρ i).map_C, rfl⟩⟩

variable {n g : ℕ}

/-- A constant truncated below `ε ^ T`. -/
noncomputable def truncate (T : ℤ) (a : K⸨X⸩) : K[T;T⁻¹] :=
  (RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt a T).choose

/-- Truncating `a` below `ε ^ T` preserves every coefficient of order `< T`. -/
theorem coeff_truncate {T : ℤ} (a : K⸨X⸩) {i : ℤ} (hi : i < T) :
    (RingTheory.LaurentSeries.ofLaurentPolynomial (truncate T a)).coeff i = a.coeff i :=
  (RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt a T).choose_spec i hi

/-- The position of a wire in the program order: inputs first, then the gates. -/
private def wireIndex : Wire n g → ℕ
  | .input _ => 0
  | .gate k => k + 1

/-- **Truncation along a program.** Truncating the constants of a program below `ε ^ T` changes
the value of a wire `w` only by terms of order at least `T - B * g`, when `B ≥ 0` bounds
the poles of all exact gate values and `T ≥ B * g`. -/
private theorem ordGe_trace_sub (p : Program (arithSignature K⸨X⸩) n g) {B T : ℤ} (hB : 0 ≤ B)
    (hT : B * g ≤ T)
    (hpole : ∀ k, OrdGe (-B) (p.trace (arithInterpretationWith _ C) X (.gate k))) (w : Wire n g) :
    OrdGe (T - B * g)
      (p.trace
          (arithInterpretationWith _
            (C ∘ RingTheory.LaurentSeries.ofLaurentPolynomial ∘ truncate T)) X w -
        p.trace (arithInterpretationWith _ C) X w) := by
  let e := p.trace (arithInterpretationWith K⸨X⸩ C) X
  let f := p.trace (arithInterpretationWith K⸨X⸩
    (C ∘ RingTheory.LaurentSeries.ofLaurentPolynomial ∘ truncate T)) X
  have hpole' : ∀ w, OrdGe (-B) (e w)
    | .input i => (ordGe_X i).mono (by omega)
    | .gate k => hpole k
  refine (p.wire_induction (P := fun w => OrdGe (T - B * wireIndex w) (f w - e w))
    (fun _ => by simpa only [e, f, Program.trace_input, sub_self] using ordGe_zero _)
    (fun k ih => ?_) w).mono (sub_le_sub_left (mul_le_mul_of_nonneg_left (by
      cases w with
      | input _ => simp [wireIndex]
      | gate k => exact_mod_cast k.isLt) hB) T)
  have hk (a) : OrdGe (T - B * k) (f ((p.lines k).wires a) - e ((p.lines k).wires a)) :=
    (ih a).mono <| sub_le_sub_left (mul_le_mul_of_nonneg_left (by
      cases hw : (p.lines k).wires a with
      | input _ => simp [wireIndex]
      | gate j => exact_mod_cast p.lt_of_lines_wires_eq_gate k a j hw) hB) T
  have hkg : (k : ℤ) < g := mod_cast k.isLt
  dsimp only [e, f]
  rw [p.trace_gate, p.trace_gate]
  simp only [wireIndex, Nat.cast_add, Nat.cast_one]
  generalize p.lines k = line at hk
  obtain ⟨op, wires⟩ := line
  cases op with
  | add =>
    change OrdGe _ ((_ + _) - (_ + _))
    rw [add_sub_add_comm]
    exact ((hk 0).add (hk 1)).mono (by nlinarith)
  | mul =>
    change OrdGe _ (f (wires 0) * f (wires 1) - e (wires 0) * e (wires 1))
    rw [show f (wires 0) * f (wires 1) - e (wires 0) * e (wires 1) =
        (f (wires 0) - e (wires 0)) * e (wires 1) + e (wires 0) * (f (wires 1) - e (wires 1)) +
        (f (wires 0) - e (wires 0)) * (f (wires 1) - e (wires 1)) by ring]
    exact (((hk 0).mul (hpole' _)).mono (by nlinarith) |>.add
      (((hpole' _).mul (hk 1)).mono (by nlinarith))).add (((hk 0).mul (hk 1)).mono (by nlinarith))
  | const a =>
    change OrdGe _ (C (RingTheory.LaurentSeries.ofLaurentPolynomial (truncate T a)) - C a)
    rw [← map_sub]
    exact (ordGe_C fun i hi => by
      rw [HahnSeries.coeff_sub, coeff_truncate a hi, sub_self]).mono (by nlinarith)

/-- **The constants of an approximating circuit can be taken to be Laurent polynomials.** A
polynomial approximated within `s` nodes is approximated within `s` nodes by a circuit whose
constants are Laurent polynomials in `ε`. -/
theorem ApproximatedWithin.exists_laurentPolynomial {P : MvPolynomial σ K} {s : ℕ}
    (h : ApproximatedWithin P s) :
    ∃ Q : MvPolynomial σ K[T;T⁻¹], ComputedWithin Q s ∧
      Approximates (map RingTheory.LaurentSeries.ofLaurentPolynomial Q) P := by
  obtain ⟨_, hQ, n, x, c, hs, rfl⟩ := h
  choose B hB hBk using fun k =>
    exists_ordGe (c.program.trace (arithInterpretationWith K⸨X⸩ C) X (.gate k))
  set B₀ : ℤ := ∑ k, B k
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun k _ => hB k
  set T : ℤ := B₀ * c.size + 1
  have herr := ordGe_trace_sub c.program hB₀ (le_of_lt (lt_add_one _))
    (fun k =>
      (hBk k).mono (neg_le_neg (Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ k))))
    (c.outputs 0)
  refine ⟨rename x ((c.mapOp (ArithOp.map (truncate T))).polynomial 0), ⟨n, x, _, hs, rfl⟩, ?_⟩
  rw [approximates_iff_ordGe_sub] at hQ ⊢
  rw [map_rename, Circuit.polynomial_mapOp, Circuit.map_eval_arith,
    show map RingTheory.LaurentSeries.ofLaurentPolynomial ∘ (C ∘ truncate T) =
      (C : K⸨X⸩ → MvPolynomial (Fin n) K⸨X⸩) ∘ RingTheory.LaurentSeries.ofLaurentPolynomial ∘
        truncate T from funext fun _ => map_C _ _,
    show map RingTheory.LaurentSeries.ofLaurentPolynomial ∘ X =
      (X : Fin n → MvPolynomial (Fin n) K⸨X⸩) from funext fun _ => map_X _ _,
    ← sub_add_sub_cancel (rename x _) (rename x (c.polynomial 0)), ← map_sub]
  exact ((herr.rename x).mono (by simp)).add hQ

end Truncate

end Cslib.Circuits.Arithmetic
