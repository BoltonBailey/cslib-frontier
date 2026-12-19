/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Integral
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Shared
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Valuation.Basic
import CslibFrontier.Foundations.Analysis.SpecificLimits.TensorPower
import CslibFrontier.Tactic.LinarithCast

/-!
# Valued spectral lifting and polynomial interpolation on integral tensor classes

Given an infinite base field `E`, a field extension `K / E`, and a rational additive valuation
`v : AddValuation K (WithTop ℚ)` nonnegative on `E`, every additive spectral point `F` on
`PartyTensor E I` lifts to an integral spectral point `G` on `PartyTensor K I` over the valuation
ring `integralRing v = {x : K | 0 ≤ v x}` satisfying `G.comapBase hv = F` and
`(G (scalar K I c) : ℝ) = Real.exp (-(q : ℝ) * b)` whenever `v c = ↑q`
(`Cslib.PartyTensor.AdditiveSpectralPoint.exists_valued_lift`).

The construction combines three ingredients:
1. **Lagrange power interpolation** (`IsPolyFamily.bound_scalar`, `bound_grid`, `integral_mono`):
   for polynomial families of integral tensor classes, taking tensor powers removes the linear
   degree overhead via `Cslib.le_of_forall_pow_le_poly_mul_pow`. In particular, a monotone
   homomorphism on `IntegralClass (constants E K) I` bounded by `1` on scalars in a subring `V`
   automatically respects `V`-integral restrictions.
2. **Filtered linear sampling** (`sample`, `best`, `valuationCutoff`): taking the supremum of `F`
   over linear functionals `l : K →ₗ[E] E` vanishing above a valuation threshold produces an
   additive monotone functional on `IntegralClass (constants E K) I` (by generic-line
   interpolation over the infinite field `E`).
3. **Discounted state and character extraction** (`exists_weighted_state`,
   `exists_weighted_character`): summing the cutoff envelopes with geometric weights `exp (-n * b)`
   gives a positive additive state satisfying scalar stability bounds; applying
   `Cslib.SemiringSpectrum.exists_character_of_products` extracts a multiplicative character whose
   powers pin exact exponential values on all rational valuations.

The module also provides assisted-cost interpolation (`IsPolyFamily.test_nodes`,
`IsPolyFamily.assisted_bound`), constant-test lifting (`IntegralSpectralPoint.lift_assisted`), and
valuation-uniform continuity of polynomial tensor families (`IsPolyFamily.uniform_continuous`).

## Main definitions

* `Cslib.PartyTensor.IntegralClass.IsPolyFamily`: polynomial families of integral tensor classes.
* `Cslib.PartyTensor.constants`: the image of a base ring inside an algebra.
* `Cslib.PartyTensor.integralRing`: the valuation subring `{x | 0 ≤ v x}`.
* `Cslib.PartyTensor.valuationCutoff`: `E`-linear functionals vanishing above a valuation cutoff.
* `Cslib.PartyTensor.sample`, `Cslib.PartyTensor.best`: base-field sampling and filtered envelope.

## Main results

* `Cslib.PartyTensor.IntegralClass.IsPolyFamily.bound_scalar`: power-interpolation bound at
  integral parameters from an infinite set of nodes with unit differences.
* `Cslib.PartyTensor.IntegralClass.integral_mono`: scalar bounds upgrade constant-integral
  monotonicity to `V`-integral monotonicity.
* `Cslib.PartyTensor.AdditiveSpectralPoint.exists_valued_lift`: every additive spectral point over
  an infinite field lifts to a valued integral spectral point with prescribed exponential slope.
* `Cslib.PartyTensor.IntegralClass.IsPolyFamily.assisted_bound`: power interpolation for assisted
  costs.
* `Cslib.PartyTensor.IntegralClass.IsPolyFamily.uniform_continuous`: valuation-uniform continuity
  for polynomial families on the valuation ring.

## References

* [OpenAI2026MatrixExponentNineFourths], §12 (valued spectral lifts and synchronization)
* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, modules
  `OAI.LinearAlgebra.MatrixExponent.Valued.StarWeights`,
  `OAI.LinearAlgebra.MatrixExponent.Valued.Uniform`, and
  `OAI.LinearAlgebra.MatrixExponent.Valued.Shared`
-/

public section

namespace Cslib.PartyTensor

open Finset Filter
open scoped NNReal

/-! ### Polynomial families and Lagrange power interpolation -/

namespace IntegralClass

section PolyFamily

variable {K : Type*} [Field K] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {O : Subring K}

/-- A family of integral tensor classes parametrized by `K` whose entries are polynomials of degree
at most `d` on a fixed leg shape. -/
@[expose] def IsPolyFamily (O : Subring K) (A : K → IntegralClass O I) (d : ℕ) : Prop :=
  ∃ (X : I → Type) (_ : ∀ p, Fintype (X p)) (_ : ∀ p, DecidableEq (X p))
    (P : (∀ p, X p) → Polynomial K),
    (∀ x, (P x).natDegree ≤ d) ∧ ∀ z, A z = mk O (evalFamily X P z)

omit [Nonempty I] in
theorem IsPolyFamily.of_evalFamily (X : I → Type) [∀ p, Fintype (X p)] [∀ p, DecidableEq (X p)]
    (P : (∀ p, X p) → Polynomial K) :
    ∃ d, IsPolyFamily O (fun z => mk O (evalFamily X P z)) d := by
  classical
  obtain ⟨d, hd⟩ := (Set.finite_range fun x => (P x).natDegree).bddAbove
  exact ⟨d, X, inferInstance, inferInstance, P, fun x => hd ⟨x, rfl⟩, fun _ => rfl⟩

omit [Nonempty I] in
theorem IsPolyFamily.mul {A B : K → IntegralClass O I} {d e : ℕ}
    (hA : IsPolyFamily O A d) (hB : IsPolyFamily O B e) :
    IsPolyFamily O (fun z => A z * B z) (d + e) := by
  obtain ⟨X, _, _, P, hP, eA⟩ := hA
  obtain ⟨Y, _, _, Q, hQ, eB⟩ := hB
  refine ⟨fun p => X p × Y p, inferInstance, inferInstance,
    fun x => P (fun p => (x p).1) * Q (fun p => (x p).2),
    fun x => Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hP _) (hQ _)), fun z => ?_⟩
  dsimp only
  rw [eA, eB, ← mk_mul]
  exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.refl _) fun _ =>
    Polynomial.eval_mul.symm)

theorem IsPolyFamily.pow {A : K → IntegralClass O I} {d : ℕ}
    (hA : IsPolyFamily O A d) (n : ℕ) : IsPolyFamily O (fun z => A z ^ n) (n * d) := by
  induction n with
  | zero =>
    refine ⟨fun _ => Unit, inferInstance, inferInstance, fun _ => 1, by simp, fun _ => ?_⟩
    dsimp only
    rw [pow_zero]
    exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.refl _) fun _ =>
      Polynomial.eval_one.symm)
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using ih.mul hA

theorem IsPolyFamily.prod {κ : Type} [Fintype κ]
    (A : κ → K → IntegralClass O I) (h : ∀ k, ∃ d, IsPolyFamily O (A k) d) :
    ∃ d, IsPolyFamily O (fun z => ∏ k, A k z) d := by
  classical
  have key : ∀ (n : ℕ) (B : Fin n → K → IntegralClass O I),
      (∀ k, ∃ d, IsPolyFamily O (B k) d) → ∃ d, IsPolyFamily O (fun z => ∏ k, B k z) d := by
    intro n
    induction n with
    | zero =>
      intro B _
      refine ⟨0, fun _ => Unit, inferInstance, inferInstance, fun _ => 1, by simp, fun _ => ?_⟩
      dsimp only
      rw [Fin.prod_univ_zero]
      exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.refl _) fun _ =>
        Polynomial.eval_one.symm)
    | succ n ih =>
      intro B hB
      obtain ⟨d, hd⟩ := hB 0
      obtain ⟨e, he⟩ := ih (fun k => B k.succ) fun k => hB k.succ
      exact ⟨d + e, by simpa only [Fin.prod_univ_succ] using hd.mul he⟩
  let e := Fintype.equivFin κ
  obtain ⟨d, hd⟩ := key (Fintype.card κ) (fun i => A (e.symm i)) fun i => h (e.symm i)
  refine ⟨d, ?_⟩
  convert hd using 1
  funext z
  exact (e.symm.prod_comp fun k => A k z).symm

/-- Lagrange interpolation dominates a polynomial tensor family by a scalar-weighted sum of its
values at `d + 1` distinct nodes. -/
theorem IsPolyFamily.weighted {A : K → IntegralClass O I} {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hA : IsPolyFamily O A d) (hn : d < Fintype.card κ) (v : κ → K)
    (hv : Function.Injective v) (z : K) :
    A z ≤ ∑ i, scalar O I ((Lagrange.basis univ v i).eval z) * A (v i) := by
  obtain ⟨X, _, _, P, hP, eA⟩ := hA
  let L (i : κ) := (Lagrange.basis univ v i).eval z
  have hE : (fun x => (P x).eval z) = fun x => ∑ i, L i * (P x).eval (v i) := by
    funext x
    have hd : (P x).degree < (univ : Finset κ).card := by
      rw [card_univ]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ((hP x).trans_lt hn))
    have hz := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hv.injOn hd)
    simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, L, mul_comm] using hz
  rw [eA z]
  have hsum : evalFamily X P z = { Index := X, entry := fun x => ∑ i, L i * (P x).eval (v i) } := by
    unfold evalFamily
    rw [hE]
  rw [hsum]
  refine (mk_sum_entries_le O X univ (fun i x => L i * (P x).eval (v i))).trans ?_
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [eA (v i), scalar_mul_mk]
  rfl

/-- One-step Lagrange bound for a monotone homomorphism bounded by `1` on scalars in `V`. -/
theorem IsPolyFamily.interpolate {A : K → IntegralClass O I} {d : ℕ} (hA : IsPolyFamily O A d)
    (g : IntegralClass O I →+* ℝ≥0) (hg : Monotone g) {V : Subring K}
    (hV : ∀ c ∈ V, g (scalar O I c) ≤ 1) {n : ℕ} (hn : d < n) (v : Fin n → K)
    (hv : Function.Injective v) (hi : ∀ i, v i ∈ V) (hu : ∀ i j, i ≠ j → (v i - v j)⁻¹ ∈ V)
    (z : K) (hz : z ∈ V) : g (A z) ≤ ∑ i, g (A (v i)) := by
  have hL (i : Fin n) : (Lagrange.basis univ v i).eval z ∈ V := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact V.prod_mem fun j hj => V.mul_mem (hu i j (ne_of_mem_erase hj).symm) (V.sub_mem hz (hi j))
  have he := hg (hA.weighted (by simpa using hn) v hv z)
  rw [map_sum] at he
  refine he.trans (sum_le_sum fun i _ => ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left (_root_.zero_le (α := ℝ≥0)) (hV _ (hL i))

/-- Power interpolation: a uniform bound on an infinite set of nodes in `V` with pairwise unit
differences extends to every parameter in `V`. -/
theorem IsPolyFamily.bound_scalar {A : K → IntegralClass O I} {d : ℕ} (hA : IsPolyFamily O A d)
    (g : IntegralClass O I →+* ℝ≥0) (hg : Monotone g) {V : Subring K}
    (hV : ∀ c ∈ V, g (scalar O I c) ≤ 1) {J : Type*} [Infinite J] (v : J → K)
    (hv : Function.Injective v) (hi : ∀ i, v i ∈ V) (hu : ∀ i j, i ≠ j → (v i - v j)⁻¹ ∈ V)
    {r : ℝ≥0} (hr : ∀ j, g (A (v j)) ≤ r) (z : K) (hz : z ∈ V) : g (A z) ≤ r := by
  refine NNReal.coe_le_coe.1 <|
    le_of_forall_pow_le_poly_mul_pow (C := (d : ℝ) + 1) 1 fun n => ?_
  let w : Fin (n * d + 1) ↪ J := Fin.valEmbedding.trans (Infinite.natEmbedding J)
  have he := (hA.pow n).interpolate g hg hV (Nat.lt_succ_self (n * d)) (v ∘ w)
    (hv.comp w.injective) (fun i => hi (w i)) (fun i j hij => hu (w i) (w j) (w.injective.ne hij))
    z hz
  rw [map_pow] at he
  have hsum : g (A z) ^ n ≤ ((n * d + 1 : ℕ) : ℝ≥0) * r ^ n := by
    refine he.trans ?_
    calc
      ∑ i : Fin (n * d + 1), g (A (v (w i)) ^ n)
        ≤ ∑ _i : Fin (n * d + 1), r ^ n :=
          sum_le_sum fun i _ => by
            rw [map_pow]; exact pow_le_pow_left₀ (_root_.zero_le (α := ℝ≥0)) (hr (w i)) n
      _ = ((n * d + 1 : ℕ) : ℝ≥0) * r ^ n := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hreal : ((g (A z) : ℝ) ^ n) ≤ ((n * d + 1 : ℕ) : ℝ) * (r : ℝ) ^ n := by
    exact_mod_cast hsum
  refine hreal.trans ?_
  rw [pow_one]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg r.coe_nonneg n)
  cast_nlinarith

/-- Special case of `IsPolyFamily.bound_scalar` for `V = O`. -/
theorem IsPolyFamily.bound {A : K → IntegralClass O I} {d : ℕ} (hA : IsPolyFamily O A d)
    (g : IntegralClass O I →+* ℝ≥0) (hg : Monotone g) {J : Type*} [Infinite J] (v : J → K)
    (hv : Function.Injective v) (hi : ∀ i, v i ∈ O) (hu : ∀ i j, i ≠ j → (v i - v j)⁻¹ ∈ O)
    {r : ℝ≥0} (hr : ∀ j, g (A (v j)) ≤ r) (z : K) (hz : z ∈ O) : g (A z) ≤ r :=
  hA.bound_scalar g hg (fun c hc => by simpa using hg (scalar_le_one hc)) v hv hi hu hr z hz

omit [Nonempty I] in
/-- Varying a single matrix entry in a local-map contraction produces a polynomial tensor family. -/
private theorem IsPolyFamily.of_localMap_update {J : Type} [Fintype J] [DecidableEq J]
    (S : I → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (Y Z : J → Type) [∀ q, DecidableEq (Y q)] [∀ q, Fintype (Z q)] [∀ q, DecidableEq (Z q)]
    (w : (∀ i, S i) → (∀ q, Y q)) (f : (∀ q, Z q) → K)
    (l : (Σ q : J, Y q × Z q) → K) (j : Σ q : J, Y q × Z q) :
    ∃ d, IsPolyFamily O (fun c => mk O
      { Index := S
        entry := fun x => ∑ y : ∀ q, Z q,
          (∏ q, Function.update l j c ⟨q, w x q, y q⟩) * f y }) d := by
  let P (i : Σ q : J, Y q × Z q) : Polynomial K :=
    if i = j then Polynomial.X else Polynomial.C (l i)
  have hP (i) (c : K) : (P i).eval c = Function.update l j c i := by
    by_cases hij : i = j <;> simp [P, hij]
  let Q (x : ∀ i, S i) : Polynomial K :=
    ∑ y : ∀ q, Z q, (∏ q, P ⟨q, w x q, y q⟩) * Polynomial.C (f y)
  obtain ⟨d, hd⟩ := IsPolyFamily.of_evalFamily (O := O) S Q
  refine ⟨d, ?_⟩
  simpa only [evalFamily, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_C, hP] using hd

end PolyFamily

end IntegralClass

/-! ### Base-field constants and coordinate-by-coordinate scalar interpolation -/

section Constants

variable (E K : Type*) [CommRing E] [CommRing K] [Algebra E K]

/-- The image of a base ring `E` inside an `E`-algebra `K`. -/
@[expose] def constants : Subring K := (algebraMap E K).range

end Constants

namespace IntegralClass

section GridInterpolation

variable {E K : Type*} [Field E] [Field K] [Algebra E K] [Infinite E]
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {O V : Subring K}

/-- A uniform bound on a polynomial family over an infinite base field extends to every parameter
in any subring `V` whose scalars have value at most `1`. -/
theorem IsPolyFamily.bound_constants {A : K → IntegralClass O I} {d : ℕ}
    (hA : IsPolyFamily O A d) (g : IntegralClass O I →+* ℝ≥0) (hg : Monotone g)
    (hV : ∀ c ∈ V, g (scalar O I c) ≤ 1) (hEV : constants E K ≤ V)
    {r : ℝ≥0} (hr : ∀ a ∈ constants E K, g (A a) ≤ r) (c : K) (hc : c ∈ V) :
    g (A c) ≤ r := by
  let φ := algebraMap E K
  refine hA.bound_scalar g hg hV φ φ.injective (fun t => hEV ⟨t, rfl⟩) ?_
    (fun t => hr _ ⟨t, rfl⟩) c hc
  intro a b _
  rw [← map_sub, ← map_inv₀]
  exact hEV ⟨(a - b)⁻¹, rfl⟩

/-- Replacing finitely many constant parameters one coordinate at a time by elements of `V`
preserves any uniform upper bound. -/
theorem bound_grid {κ : Type*} [Finite κ] [DecidableEq κ]
    (X : (κ → K) → IntegralClass O I)
    (hX : ∀ l j, ∃ d, IsPolyFamily O (fun c => X (Function.update l j c)) d)
    (g : IntegralClass O I →+* ℝ≥0) (hg : Monotone g)
    (hV : ∀ c ∈ V, g (scalar O I c) ≤ 1) (hEV : constants E K ≤ V)
    {r : ℝ≥0} (hr : ∀ l, (∀ j, l j ∈ constants E K) → g (X l) ≤ r)
    (l : κ → K) (hl : ∀ j, l j ∈ V) : g (X l) ≤ r := by
  classical
  let _ := Fintype.ofFinite κ
  let bad (u : κ → K) : Finset κ := univ.filter fun j => u j ∉ constants E K
  suffices ∀ n : ℕ, ∀ u : κ → K, (∀ j, u j ∈ V) → (bad u).card = n → g (X u) ≤ r from
    this (bad l).card l hl rfl
  intro n
  induction n with
  | zero =>
    intro u _ h0
    refine hr u fun j => ?_
    by_contra hnot
    have hmem : j ∈ bad u := mem_filter.2 ⟨mem_univ j, hnot⟩
    rw [card_eq_zero.1 h0] at hmem
    exact notMem_empty j hmem
  | succ n ih =>
    intro u hu hcard
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < (bad u).card)
    obtain ⟨d, hd⟩ := hX u j
    have hstep (a : K) (ha : a ∈ constants E K) : g (X (Function.update u j a)) ≤ r := by
      refine ih (Function.update u j a) (fun k => ?_) ?_
      · by_cases hkj : k = j
        · subst hkj; simp [hEV ha]
        · simp [hkj, hu k]
      · have hsub : bad (Function.update u j a) = (bad u).erase j := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [bad, ha]
          · simp [bad, hkj]
        rw [hsub, card_erase_of_mem hj, hcard]
        omega
    simpa only [Function.update_eq_self] using
      hd.bound_constants g hg hV hEV hstep (u j) (hu j)

/-- Any monotone homomorphism on `IntegralClass (constants E K) I` bounded by `1` on scalars in
`V` is automatically monotone under `V`-integral restrictions. -/
theorem integral_mono (g : IntegralClass (constants E K) I →+* ℝ≥0) (hg : Monotone g)
    (hV : ∀ c ∈ V, g (scalar (constants E K) I c) ≤ 1) (hEV : constants E K ≤ V)
    {s t : PartyTensor K I} (h : IntegralLe V s t) :
    g (mk (constants E K) s) ≤ g (mk (constants E K) t) := by
  classical
  let κ := Σ p : I, s.Index p × t.Index p
  let X (l : κ → K) : IntegralClass (constants E K) I :=
    mk (constants E K)
      { Index := s.Index
        entry := fun y => ∑ x : ∀ p, t.Index p, (∏ p, l ⟨p, y p, x p⟩) * t.entry x }
  have hX (l : κ → K) (j : κ) :
      ∃ d, IsPolyFamily (constants E K) (fun c => X (Function.update l j c)) d :=
    IsPolyFamily.of_localMap_update s.Index s.Index t.Index id t.entry l j
  have hr (l : κ → K) (hl : ∀ i, l i ∈ constants E K) : g (X l) ≤ g (mk (constants E K) t) :=
    hg (mk_le_mk_iff.2 ⟨⟨fun p => Matrix.of fun y x => l ⟨p, y, x⟩⟩,
      fun p y x => hl ⟨p, y, x⟩, rfl⟩)
  obtain ⟨L, hI, hC⟩ := h
  let l (i : κ) : K := L.matrix i.1 i.2.1 i.2.2
  have hbound := bound_grid X hX g hg hV hEV hr l fun i => hI i.1 i.2.1 i.2.2
  have heq : X l = mk (constants E K) s := by
    unfold X l
    congr 1
    cases s
    exact congrArg _ hC
  rwa [heq] at hbound

end GridInterpolation

end IntegralClass

/-! ### Base-field linear sampling and filtered envelopes -/

section Sampling

variable {E K : Type*} [Field E] [Field K] [Algebra E K]
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Apply an `E`-linear functional entrywise to a `K`-valued party tensor. -/
private def sampleRaw (l : K →ₗ[E] E) (t : PartyTensor K I) : PartyTensor E I where
  Index := t.Index
  entry x := l (t.entry x)

omit [Nonempty I] in
private theorem IntegralLe.sampleRaw (l : K →ₗ[E] E) {s t : PartyTensor K I}
    (h : IntegralLe (constants E K) s t) : sampleRaw l s ≤ sampleRaw l t := by
  obtain ⟨L, hI, hC⟩ := h
  choose M hM using hI
  refine ⟨⟨fun p => Matrix.of fun y x => M p y x⟩, funext fun y => ?_⟩
  change ∑ x, (∏ p, M p (y p) (x p)) * l (t.entry x) = l (s.entry y)
  rw [← hC]
  dsimp only [LocalMap.eval]
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  have hprod : (∏ p, L.matrix p (y p) (x p)) = algebraMap E K (∏ p, M p (y p) (x p)) := by
    rw [map_prod]
    exact prod_congr rfl fun p _ => (hM p (y p) (x p)).symm
  rw [hprod, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Sampling a `K`-tensor class by an `E`-linear functional yields a monotone additive map to
ordinary tensor classes over `E`. -/
def sample (l : K →ₗ[E] E) :
    IntegralClass (constants E K) I →+ Antisymmetrization (PartyTensor E I) (· ≤ ·) where
  toFun := Quotient.map (sampleRaw l) fun _ _ h => ⟨h.1.sampleRaw l, h.2.sampleRaw l⟩
  map_zero' := toAntisymmetrization_eq_zero.2 fun _ => l.map_zero
  map_add' x y := by
    induction x using Antisymmetrization.ind with | _ a
    induction y using Antisymmetrization.ind with | _ b
    refine (toAntisymmetrization_eq _ _ _).2
      (antisymmRel_of_equiv (fun _ => Equiv.refl _) fun z => ?_)
    change l ((if h : ∀ i, (z i).isLeft then a.entry fun i => (z i).getLeft (h i) else 0) +
        if h : ∀ i, (z i).isRight then b.entry fun i => (z i).getRight (h i) else 0) =
      (if h : ∀ i, (z i).isLeft then l (a.entry fun i => (z i).getLeft (h i)) else 0) +
        if h : ∀ i, (z i).isRight then l (b.entry fun i => (z i).getRight (h i)) else 0
    rw [map_add]
    congr 1 <;> split_ifs <;> simp

@[simp, scoped grind =] theorem sample_mk (l : K →ₗ[E] E) (t : PartyTensor K I) :
    sample l (IntegralClass.mk (constants E K) t) =
      toAntisymmetrization (· ≤ ·) ({ Index := t.Index, entry := fun x => l (t.entry x) } :
        PartyTensor E I) := by
  rfl

theorem sample_mono (l : K →ₗ[E] E) : Monotone (sample (I := I) l) := by
  intro x y h
  induction x using Antisymmetrization.ind
  induction y using Antisymmetrization.ind
  exact toAntisymmetrization_le_toAntisymmetrization_iff.2
    ((IntegralClass.mk_le_mk_iff.1 h).sampleRaw l)

theorem sample_fromBase_mul (l : K →ₗ[E] E)
    (a : Antisymmetrization (PartyTensor E I) (· ≤ ·)) (b : IntegralClass (constants E K) I) :
    sample l (IntegralClass.fromBase (le_refl (constants E K)) a * b) = a * sample l b := by
  induction a using Antisymmetrization.ind with | _ A
  induction b using Antisymmetrization.ind with | _ B
  refine (toAntisymmetrization_eq _ _ _).2
    (antisymmRel_of_equiv (fun _ => Equiv.refl _) fun x => ?_)
  change l (algebraMap E K (A.entry fun p => (x p).1) * B.entry fun p => (x p).2) =
    A.entry (fun p => (x p).1) * l (B.entry fun p => (x p).2)
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem sample_scalar (l m : K →ₗ[E] E) (c : K) (h : ∀ x, l (c * x) = m x)
    (a : IntegralClass (constants E K) I) :
    sample l (IntegralClass.scalar (constants E K) I c * a) = sample m a := by
  induction a using Antisymmetrization.ind with | _ A
  change sample l (IntegralClass.scalar (constants E K) I c *
    IntegralClass.mk (constants E K) A) = sample m (IntegralClass.mk (constants E K) A)
  rw [IntegralClass.scalar_mul_mk, sample_mk, sample_mk]
  refine (toAntisymmetrization_eq _ _ _).2
    (antisymmRel_of_equiv (fun _ => Equiv.refl _) fun x => ?_)
  exact h (A.entry x)

theorem sample_bounded (F : AdditiveSpectralPoint E I) (A : IntegralClass (constants E K) I) :
    ∃ C : ℝ, ∀ l : K →ₗ[E] E, (F.toRingHom (sample l A) : ℝ) ≤ C := by
  induction A using Antisymmetrization.ind with | _ t
  refine ⟨(Fintype.card (∀ p, t.Index p) : ℝ), fun l => ?_⟩
  have hle : IntegralClass.mk (⊤ : Subring E) (sampleRaw l t) ≤
      ∑ _x : ∀ p, t.Index p, (1 : IntegralClass (⊤ : Subring E) I) := by
    refine (IntegralClass.mk_le_sum_scalars (⊤ : Subring E) (sampleRaw l t)).trans ?_
    exact sum_le_sum fun x _ => IntegralClass.scalar_le_one (O := ⊤) trivial
  have hord : toAntisymmetrization (· ≤ ·) (sampleRaw l t) ≤
      (Fintype.card (∀ p, t.Index p) : Antisymmetrization (PartyTensor E I) (· ≤ ·)) := by
    have hf := IntegralClass.forget_mono (⊤ : Subring E) hle
    simpa only [IntegralClass.forget_mk, map_sum, map_one, sum_const, card_univ, nsmul_eq_mul,
      mul_one, map_natCast] using hf
  have hF := F.monotone' hord
  rw [map_natCast] at hF
  exact_mod_cast hF

/-- Supremum of `F (sample l A)` over linear functionals `l` in an `E`-submodule `U`. -/
@[expose] noncomputable def best (F : AdditiveSpectralPoint E I)
    (U : Submodule E (K →ₗ[E] E)) (A : IntegralClass (constants E K) I) : ℝ :=
  sSup {r : ℝ | ∃ l : K →ₗ[E] E, l ∈ U ∧ (F.toRingHom (sample l A) : ℝ) = r}

theorem best_le (F : AdditiveSpectralPoint E I) (U : Submodule E (K →ₗ[E] E))
    (A : IntegralClass (constants E K) I) {r : ℝ}
    (h : ∀ l ∈ U, (F.toRingHom (sample l A) : ℝ) ≤ r) : best F U A ≤ r := by
  refine csSup_le ⟨_, 0, U.zero_mem, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem le_best (F : AdditiveSpectralPoint E I) (U : Submodule E (K →ₗ[E] E))
    (A : IntegralClass (constants E K) I) (l : K →ₗ[E] E) (hl : l ∈ U) :
    (F.toRingHom (sample l A) : ℝ) ≤ best F U A := by
  obtain ⟨C, hC⟩ := sample_bounded F A
  refine le_csSup ⟨C, ?_⟩ ⟨l, hl, rfl⟩
  rintro _ ⟨m, _, rfl⟩
  exact hC m

theorem best_nonneg (F : AdditiveSpectralPoint E I) (U : Submodule E (K →ₗ[E] E))
    (A : IntegralClass (constants E K) I) : 0 ≤ best F U A :=
  le_trans (NNReal.coe_nonneg _) (le_best F U A 0 U.zero_mem)

theorem best_mono (F : AdditiveSpectralPoint E I) (U : Submodule E (K →ₗ[E] E)) :
    Monotone (best F U) := fun _ _ h =>
  best_le F U _ fun l hl =>
    (NNReal.coe_le_coe.2 (F.monotone' (sample_mono l h))).trans (le_best F U _ l hl)

@[simp] theorem best_zero (F : AdditiveSpectralPoint E I) (U : Submodule E (K →ₗ[E] E)) :
    best F U 0 = 0 :=
  le_antisymm (best_le F U 0 fun _ _ => by simp) (best_nonneg F U 0)

theorem best_fromBase_mul (F : AdditiveSpectralPoint E I) (U : Submodule E (K →ₗ[E] E))
    (a : Antisymmetrization (PartyTensor E I) (· ≤ ·)) (b : IntegralClass (constants E K) I) :
    best F U (IntegralClass.fromBase (le_refl (constants E K)) a * b) =
      (F.toRingHom a : ℝ) * best F U b := by
  have ha : 0 ≤ (F.toRingHom a : ℝ) := NNReal.coe_nonneg _
  apply le_antisymm
  · refine best_le F U _ fun l hl => ?_
    rw [sample_fromBase_mul, map_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (le_best F U b l hl) ha
  · rcases ha.eq_or_lt with he | hp
    · rw [← he, zero_mul]
      exact best_nonneg F U _
    · rw [mul_comm, ← le_div_iff₀ hp]
      refine best_le F U b fun l hl => ?_
      rw [le_div_iff₀ hp, mul_comm, ← NNReal.coe_mul, ← map_mul, ← sample_fromBase_mul]
      exact le_best F U _ l hl

/-- Along any affine line of linear functionals over an infinite base field, a strict lower bound
at one point holds at all but finitely many points. -/
private theorem generic_line (F : AdditiveSpectralPoint E I)
    (A : IntegralClass (constants E K) I) (l m : K →ₗ[E] E) {r : ℝ} {c : E}
    (h : r < (F.toRingHom (sample (l + c • m) A) : ℝ)) :
    ∀ᶠ a : E in cofinite, r < (F.toRingHom (sample (l + a • m) A) : ℝ) := by
  rcases lt_or_ge r 0 with hr | hr
  · exact Filter.Eventually.of_forall fun a => hr.trans_le (NNReal.coe_nonneg _)
  induction A using Antisymmetrization.ind with | _ t
  let L (a : E) : IntegralClass (⊤ : Subring E) I :=
    IntegralClass.mk ⊤ (sampleRaw (l + a • m) t)
  have hL : IntegralClass.IsPolyFamily (⊤ : Subring E) L 1 := by
    refine ⟨t.Index, inferInstance, inferInstance,
      fun x => Polynomial.C (l (t.entry x)) + Polynomial.X * Polynomial.C (m (t.entry x)), ?_, ?_⟩
    · intro x
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · intro a
      dsimp only [L]
      congr 1
      unfold sampleRaw evalFamily
      congr 1
      funext x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let g := F.toRingHom.comp (IntegralClass.forget (⊤ : Subring E))
  have hg : Monotone g := F.monotone'.comp (IntegralClass.forget_mono ⊤)
  rw [eventually_cofinite]
  by_contra hinf
  let _ : Infinite {a : E // ¬ r < (g (L a) : ℝ)} := Set.Infinite.to_subtype hinf
  let r' : ℝ≥0 := ⟨r, hr⟩
  have hle : ∀ a : {a : E // ¬ r < (g (L a) : ℝ)}, g (L a.val) ≤ r' :=
    fun a => NNReal.coe_le_coe.1 (not_lt.1 a.property)
  have hc := hL.bound g hg Subtype.val Subtype.val_injective (fun _ => trivial)
    (fun _ _ _ => trivial) hle c trivial
  exact h.not_ge (NNReal.coe_le_coe.2 hc)

/-- Filtered envelopes are additive on block direct sums over any infinite base field. -/
theorem best_add [Infinite E] (F : AdditiveSpectralPoint E I) (U : Submodule E (K →ₗ[E] E))
    (A B : IntegralClass (constants E K) I) : best F U (A + B) = best F U A + best F U B := by
  apply le_antisymm
  · refine best_le F U _ fun l hl => ?_
    rw [map_add, map_add, NNReal.coe_add]
    exact add_le_add (le_best F U A l hl) (le_best F U B l hl)
  · apply le_sub_iff_add_le.mp
    refine best_le F U A fun l hl => ?_
    apply le_sub_comm.mp
    refine best_le F U B fun m hm => ?_
    rw [le_sub_iff_add_le']
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ha := generic_line F A l (m - l) (c := 0)
      (r := (F.toRingHom (sample l A) : ℝ) - ε / 2) (by simp only [zero_smul, add_zero]; linarith)
    have hb := generic_line F B l (m - l) (c := 1)
      (r := (F.toRingHom (sample m B) : ℝ) - ε / 2)
      (by simp only [one_smul, add_sub_cancel]; linarith)
    obtain ⟨c, h1, h2⟩ := (ha.and hb).exists
    have h3 := le_best F U (A + B) _ (U.add_mem hl (U.smul_mem c (U.sub_mem hm hl)))
    rw [map_add, map_add, NNReal.coe_add] at h3
    linarith

end Sampling

/-! ### Valuation subring, cutoff subspaces, and discounted state -/

section ValuationLift

variable {E K : Type*} [Field E] [Field K] [Algebra E K]
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The valuation subring `{x : K | 0 ≤ v x}` of a rational additive valuation. -/
@[expose] def integralRing (v : AddValuation K (WithTop ℚ)) : Subring K where
  carrier := {x | (0 : WithTop ℚ) ≤ v x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := v.map_le_add
  neg_mem' h := by simpa only [Set.mem_ofPred_eq, v.map_neg] using h
  mul_mem' hx hy := by simpa only [Set.mem_ofPred_eq, v.map_mul] using add_nonneg hx hy

@[simp, scoped grind =] theorem mem_integralRing_iff (v : AddValuation K (WithTop ℚ)) (x : K) :
    x ∈ integralRing v ↔ (0 : WithTop ℚ) ≤ v x := Iff.rfl

/-- The `E`-submodule of linear functionals `K →ₗ[E] E` vanishing on all elements of valuation
strictly above `r`. -/
@[expose] def valuationCutoff (v : AddValuation K (WithTop ℚ)) (E : Type*) [Field E] [Algebra E K]
    (r : ℚ) : Submodule E (K →ₗ[E] E) where
  carrier := {l | ∀ x, (r : WithTop ℚ) < v x → l x = 0}
  zero_mem' _ _ := rfl
  add_mem' hl hm x hx := by rw [LinearMap.add_apply, hl x hx, hm x hx, add_zero]
  smul_mem' a _ hl x hx := by rw [LinearMap.smul_apply, hl x hx, smul_zero]

private theorem exists_floor (v : AddValuation K (WithTop ℚ)) (c : K) :
    ∃ n : ℕ, ((-(n : ℚ) : ℚ) : WithTop ℚ) ≤ v c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 hc)
  obtain ⟨n, hn⟩ := exists_nat_ge (-q)
  refine ⟨n, ?_⟩
  rw [← hq, WithTop.coe_le_coe]
  linarith

theorem best_cutoff_unit_pos (v : AddValuation K (WithTop ℚ))
    (hv : constants E K ≤ integralRing v) (F : AdditiveSpectralPoint E I) :
    0 < best F (valuationCutoff v E 0) 1 := by
  let V : Submodule E K :=
    { carrier := {x | (0 : WithTop ℚ) < v x}
      zero_mem' := by simp
      add_mem' := v.map_lt_add
      smul_mem' := fun c x hx => by
        change (0 : WithTop ℚ) < v (c • x)
        rw [Algebra.smul_def, v.map_mul]
        exact lt_of_lt_of_le hx (le_add_of_nonneg_left (hv ⟨c, rfl⟩)) }
  have h1 : (1 : K) ∉ V := by simp [V]
  obtain ⟨l, hl1, hker⟩ := V.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  have hl : l ∈ valuationCutoff v E 0 := fun x hx => by
    have hmem : l x ∈ V.map l := ⟨x, hx, rfl⟩
    simpa only [hker, Submodule.mem_bot] using hmem
  have hle : (1 : PartyTensor E I) ≤ sampleRaw l 1 :=
    one_le_of_entry_ne_zero (y := fun _ => ()) (by simpa [sampleRaw] using hl1)
  have hpos : (0 : ℝ) < (F.toRingHom (sample l 1) : ℝ) := by
    have h1le : (1 : ℝ≥0) ≤ F.toRingHom (sample l 1) := by
      have hm := F.monotone' (toAntisymmetrization_le_toAntisymmetrization_iff.2 hle)
      change F.toRingHom 1 ≤ F.toRingHom (sample l 1) at hm
      rwa [map_one] at hm
    exact zero_lt_one.trans_le (NNReal.coe_le_coe.2 h1le)
  exact hpos.trans_le (le_best F (valuationCutoff v E 0) 1 l hl)

theorem best_cutoff_shift (v : AddValuation K (WithTop ℚ)) (F : AdditiveSpectralPoint E I)
    {s q : ℚ} (c : K) (hc : (q : WithTop ℚ) ≤ v c) (A : IntegralClass (constants E K) I) :
    best F (valuationCutoff v E s) (IntegralClass.scalar (constants E K) I c * A) ≤
      best F (valuationCutoff v E (s - q)) A := by
  refine best_le F _ _ fun l hl => ?_
  let m : K →ₗ[E] E :=
    { toFun := fun x => l (c * x)
      map_add' := fun x y => by rw [mul_add, map_add]
      map_smul' := fun a x => by
        rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, map_smul]; rfl }
  have hm : m ∈ valuationCutoff v E (s - q) := by
    intro x hx
    refine hl (c * x) ?_
    rw [v.map_mul]
    have hsum : ((q + (s - q) : ℚ) : WithTop ℚ) < v c + v x := by
      rw [WithTop.coe_add]
      exact WithTop.add_lt_add_of_le_of_lt (by simp) hc hx
    simpa only [add_sub_cancel] using hsum
  rw [sample_scalar l m c (fun _ => rfl) A]
  exact le_best F (valuationCutoff v E (s - q)) A m hm

theorem best_cutoff_floor (v : AddValuation K (WithTop ℚ)) (F : AdditiveSpectralPoint E I)
    (A : IntegralClass (constants E K) I) :
    ∃ N : ℕ, ∀ r : ℚ, r < -(N : ℚ) → best F (valuationCutoff v E r) A = 0 := by
  induction A using Antisymmetrization.ind with | _ t
  choose n hn using fun x : ∀ p, t.Index p => exists_floor v (t.entry x)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun r hr => le_antisymm (best_le _ _ _ fun l hl => ?_) (best_nonneg F _ _)⟩
  have ht : sample l (IntegralClass.mk (constants E K) t) = 0 := by
    rw [sample_mk, toAntisymmetrization_eq_zero]
    intro x
    apply hl
    have hle : (n x : ℚ) ≤ N := Nat.cast_le.2 (hN ⟨x, rfl⟩)
    exact (WithTop.coe_lt_coe.2 (hr.trans_le (neg_le_neg hle))).trans_le (hn x)
  change (F.toRingHom (sample l (IntegralClass.mk (constants E K) t)) : ℝ) ≤ 0
  rw [ht, map_zero, NNReal.coe_zero]

/-- Discounted additive state obtained by geometrically weighting cutoff envelopes. -/
theorem exists_weighted_state [Infinite E] (v : AddValuation K (WithTop ℚ))
    (hv : constants E K ≤ integralRing v) (F : AdditiveSpectralPoint E I)
    {b : ℝ} (hb : 0 < b) :
    ∃ M : IntegralClass (constants E K) I →+ ℝ, Monotone M ∧ 0 < M 1 ∧
      (∀ A B, M (IntegralClass.fromBase (le_refl (constants E K)) A * B) =
        (F.toRingHom A : ℝ) * M B) ∧
      ∀ (c : K) (m : ℤ), ((m : ℚ) : WithTop ℚ) ≤ v c →
        ∀ B, M (IntegralClass.scalar (constants E K) I c * B) ≤
          Real.exp (-(m : ℝ) * b) * M B := by
  let L (A : IntegralClass (constants E K) I) (n : ℤ) : ℝ :=
    Real.exp (-(n : ℝ) * b) * best F (valuationCutoff v E n) A
  have hL_nonneg (A : IntegralClass (constants E K) I) (n : ℤ) : 0 ≤ L A n :=
    mul_nonneg (Real.exp_pos _).le (best_nonneg F _ _)
  have hsum (A : IntegralClass (constants E K) I) : Summable (L A) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · obtain ⟨C, hC⟩ := sample_bounded F A
      have hgeom := summable_geometric_of_lt_one (Real.exp_pos (-b)).le
        (Real.exp_lt_one_iff.2 (neg_neg_of_pos hb))
      refine Summable.of_nonneg_of_le (fun n => hL_nonneg A n) (fun n => ?_) (hgeom.mul_right C)
      dsimp only [L]
      rw [Int.cast_natCast, neg_mul, ← mul_neg, Real.exp_natCast_mul]
      exact mul_le_mul_of_nonneg_left (best_le F _ A fun l _ => hC l) (by positivity)
    · obtain ⟨m, hm⟩ := best_cutoff_floor v F A
      apply (summable_nat_add_iff (m + 1)).1
      have hzero : ∀ n : ℕ, L A (-(↑(n + (m + 1)) : ℤ)) = 0 := fun n => by
        dsimp only [L]
        rw [hm _ (by cast_linarith), mul_zero]
      simpa only [hzero] using (summable_zero : Summable fun _ : ℕ => (0 : ℝ))
  let M : IntegralClass (constants E K) I →+ ℝ :=
    { toFun := fun A => ∑' n, L A n
      map_zero' := by simp [L]
      map_add' := fun A B => by
        rw [← (hsum A).tsum_add (hsum B)]
        exact tsum_congr fun n => by dsimp only [L]; rw [best_add F, mul_add] }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro A B h
    exact (hsum A).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (best_mono F _ h)
      (Real.exp_pos _).le) (hsum B)
  · have h0 : 0 < L 1 0 := by simpa [L] using best_cutoff_unit_pos v hv F
    exact h0.trans_le ((hsum 1).le_tsum 0 fun n _ => hL_nonneg 1 n)
  · intro A B
    change (∑' n, L _ n) = _ * ∑' n, L _ n
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by dsimp only [L]; rw [best_fromBase_mul F, mul_left_comm]
  · intro c m hc B
    let A := IntegralClass.scalar (constants E K) I c * B
    change (∑' n, L A n) ≤ _ * ∑' n, L B n
    rw [← (Equiv.addRight m).tsum_eq (L A), ← tsum_mul_left]
    refine ((hsum A).comp_injective (Equiv.addRight m).injective).tsum_le_tsum (fun n => ?_)
      ((hsum B).mul_left _)
    change L A (n + m) ≤ _ * L B n
    dsimp only [L]
    have hshift := best_cutoff_shift v F (s := ((n + m : ℤ) : ℚ)) c hc B
    rw [Int.cast_add, add_sub_cancel_right, ← Int.cast_add] at hshift
    rw [Int.cast_add, neg_add_rev, add_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hshift (by positivity)

private theorem stable_sum {T κ : Type*} [CommSemiring T] (M : T →+ ℝ)
    (A : κ → T) (r : κ → ℝ) (hr : ∀ i, SemiringSpectrum.StableLE M (A i) 1 (r i))
    (u : Finset κ) : SemiringSpectrum.StableLE M (∑ i ∈ u, A i) 1 (∑ i ∈ u, r i) := fun x => by
  rw [sum_mul, map_sum, sum_mul]
  exact sum_le_sum fun i _ => hr i x

/-- Extract a monotone multiplicative character on `IntegralClass (constants E K) I` extending `F`
and satisfying exponential valuation bounds on scalars. -/
theorem exists_weighted_character [Infinite E] (v : AddValuation K (WithTop ℚ))
    (hv : constants E K ≤ integralRing v) (F : AdditiveSpectralPoint E I)
    {b : ℝ} (hb : 0 < b) :
    ∃ g : IntegralClass (constants E K) I →+* ℝ≥0, Monotone g ∧
      (∀ A, g (IntegralClass.fromBase (le_refl (constants E K)) A) = F.toRingHom A) ∧
      ∀ (c : K) (m : ℤ), ((m : ℚ) : WithTop ℚ) ≤ v c →
        (g (IntegralClass.scalar (constants E K) I c) : ℝ) ≤ Real.exp (-(m : ℝ) * b) := by
  classical
  let O := constants E K
  let T := IntegralClass O I
  obtain ⟨M, hm, h1, hF, hM⟩ := exists_weighted_state v hv F hb
  have hs (c : K) : ∃ r ≥ 0, SemiringSpectrum.StableLE M (IntegralClass.scalar O I c) 1 r := by
    obtain ⟨n, hn⟩ := exists_floor v c
    exact ⟨_, (Real.exp_pos _).le, fun u => by
      rw [one_mul]; exact hM c (-(n : ℤ)) (by simpa using hn) u⟩
  have hmono (x y : T) (h : x ≤ y) (u : T) : M (x * u) ≤ M (y * u) :=
    hm (mul_le_mul_of_nonneg_right h (IntegralClass.zero_le u))
  have hlower (A : T) (hA : A ≠ 0) : ∃ c, SemiringSpectrum.StableLE M 1 A c := by
    induction A using Antisymmetrization.ind with | _ t
    obtain ⟨x, hx⟩ := not_forall.1 (mt IntegralClass.mk_eq_zero.2 hA)
    obtain ⟨r, hr, hsc⟩ := hs (t.entry x)⁻¹
    refine ⟨r, fun u => ?_⟩
    have he := hsc (IntegralClass.scalar O I (t.entry x) * u)
    rw [← mul_assoc, ← IntegralClass.scalar_mul, inv_mul_cancel₀ hx, IntegralClass.scalar_one,
      one_mul, one_mul] at he
    rw [one_mul]
    exact he.trans (mul_le_mul_of_nonneg_left
      (hmono _ _ (IntegralClass.scalar_entry_le O t x) u) hr)
  have hupper (A : T) : ∃ c ≥ 0, SemiringSpectrum.StableLE M A 1 c := by
    induction A using Antisymmetrization.ind with | _ t
    choose r hr hsc using fun x : ∀ p, t.Index p => hs (t.entry x)
    have hsum := stable_sum M (fun x => IntegralClass.scalar O I (t.entry x)) r hsc univ
    exact ⟨∑ x, r x, sum_nonneg fun x _ => hr x, fun u =>
      (hmono _ _ (IntegralClass.mk_le_sum_scalars O t) u).trans (hsum u)⟩
  have htest : ∃ C : ℝ, ∀ w : List Empty,
      M (w.map fun _ => (1 : T)).prod ≤ C * (w.map fun _ => (1 : ℝ)).prod := by
    refine ⟨M 1, fun w => ?_⟩
    cases w with
    | nil => simp
    | cons i _ => exact i.elim
  obtain ⟨gR, hgR, -, hstab⟩ := SemiringSpectrum.exists_character_of_products
    IntegralClass.zero_le (fun _ : Empty => zero_le_one) M hm h1 htest hlower hupper
  have hgR_nonneg (x : T) : 0 ≤ gR x := by simpa only [map_zero] using hgR (IntegralClass.zero_le x)
  let g : T →+* ℝ≥0 :=
    { toFun := fun x => ⟨gR x, hgR_nonneg x⟩
      map_zero' := NNReal.eq gR.map_zero
      map_one' := NNReal.eq gR.map_one
      map_add' := fun x y => NNReal.eq (gR.map_add x y)
      map_mul' := fun x y => NNReal.eq (gR.map_mul x y) }
  refine ⟨g, fun _ _ h => NNReal.coe_le_coe.1 (hgR h), fun A => ?_, fun c m hc => ?_⟩
  · let X := IntegralClass.fromBase (le_refl O) A
    apply NNReal.eq
    change gR X = (F.toRingHom A : ℝ)
    apply le_antisymm
    · simpa only [map_one, mul_one] using hstab X 1 (F.toRingHom A) (fun u => by rw [one_mul, hF])
    · rcases (NNReal.coe_nonneg (F.toRingHom A)).eq_or_lt with he | hp
      · exact he ▸ hgR_nonneg X
      · have hle := hstab 1 X (F.toRingHom A : ℝ)⁻¹
          (fun u => by rw [one_mul, hF, inv_mul_cancel_left₀ hp.ne'])
        rwa [map_one, le_inv_mul_iff₀ hp, mul_one] at hle
  · change gR (IntegralClass.scalar O I c) ≤ Real.exp (-(m : ℝ) * b)
    simpa only [map_one, mul_one] using hstab (IntegralClass.scalar O I c) 1
      (Real.exp (-(m : ℝ) * b)) (fun u => by rw [one_mul]; exact hM c m hc u)

/-- Powering up pins exact exponential values for every rational valuation from integer upper
bounds. -/
private theorem scalar_eq_exp_of_int_bounds {O : Subring K} (g : IntegralClass O I →+* ℝ≥0)
    (v : AddValuation K (WithTop ℚ)) {b : ℝ}
    (hb : ∀ (c : K) (m : ℤ), ((m : ℚ) : WithTop ℚ) ≤ v c →
      (g (IntegralClass.scalar O I c) : ℝ) ≤ Real.exp (-(m : ℝ) * b))
    (c : K) (q : ℚ) (hq : v c = ↑q) :
    (g (IntegralClass.scalar O I c) : ℝ) = Real.exp (-(q : ℝ) * b) := by
  have upper (x : K) (r : ℚ) (hr : v x = ↑r) :
      (g (IntegralClass.scalar O I x) : ℝ) ≤ Real.exp (-(r : ℝ) * b) := by
    have hd : (0 : ℕ) < r.den := r.den_pos
    have hpow : (((r.num : ℤ) : ℚ) : WithTop ℚ) ≤ v (x ^ r.den) := by
      rw [v.map_pow, hr, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul, mul_comm,
        Rat.mul_den_eq_num]
    have hle := hb (x ^ r.den) r.num hpow
    rw [IntegralClass.scalar_pow, map_pow, NNReal.coe_pow] at hle
    have hexp : Real.exp (-(r.num : ℝ) * b) = Real.exp (-(r : ℝ) * b) ^ r.den := by
      rw [← Real.exp_natCast_mul]
      congr 1
      have hnum : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num r
      calc
        -(r.num : ℝ) * b = -((r : ℝ) * (r.den : ℝ)) * b := by rw [hnum]
        _ = (r.den : ℝ) * (-(r : ℝ) * b) := by ring
    rw [hexp] at hle
    exact le_of_pow_le_pow_left₀ hd.ne' (Real.exp_pos _).le hle
  have hne : c ≠ 0 := v.ne_top_iff.1 (by rw [hq]; exact WithTop.coe_ne_top)
  have h1 := upper c q hq
  have h2 := upper c⁻¹ (-q) (by rw [v.map_inv, hq]; rfl)
  have hprod : (g (IntegralClass.scalar O I c) : ℝ) *
      (g (IntegralClass.scalar O I c⁻¹) : ℝ) = 1 := by
    rw [← NNReal.coe_mul, ← map_mul, ← IntegralClass.scalar_mul, mul_inv_cancel₀ hne,
      IntegralClass.scalar_one, map_one, NNReal.coe_one]
  have hpos : 0 < (g (IntegralClass.scalar O I c) : ℝ) := by
    rcases (NNReal.coe_nonneg _).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul] at hprod; exact absurd hprod zero_ne_one
    · exact hp
  have hlow : Real.exp (-(q : ℝ) * b) ≤ (g (IntegralClass.scalar O I c) : ℝ) := by
    have hinv : (g (IntegralClass.scalar O I c⁻¹) : ℝ) ≤ Real.exp ((q : ℝ) * b) := by
      simpa only [Rat.cast_neg, neg_neg] using h2
    have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
    rw [hprod] at hmul
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    simpa only [mul_comm] using hmul
  exact le_antisymm h1 hlow

/-- **Valued spectral lifting** ([OpenAI2026MatrixExponentNineFourths, §12], `Valued.Shared`):
every additive spectral point `F` over an infinite base field `E` lifts along any rational
additive valuation `v` nonnegative on `E` to an integral spectral point `G` over `integralRing v`
with `G.comapBase hv = F` and `(G (scalar K I c) : ℝ) = Real.exp (-(q : ℝ) * b)` whenever
`v c = ↑q`. -/
theorem AdditiveSpectralPoint.exists_valued_lift [Infinite E]
    (v : AddValuation K (WithTop ℚ)) (hv : constants E K ≤ integralRing v)
    (F : AdditiveSpectralPoint E I) {b : ℝ} (hb : 0 < b) :
    ∃ G : IntegralSpectralPoint (integralRing v) I,
      G.comapBase hv = F ∧
      ∀ (c : K) (q : ℚ), v c = ↑q →
        (G (PartyTensor.scalar K I c) : ℝ) = Real.exp (-(q : ℝ) * b) := by
  obtain ⟨g, hg, hbase, hbound⟩ := exists_weighted_character v hv F hb
  have hV (c : K) (hc : c ∈ integralRing v) : g (IntegralClass.scalar (constants E K) I c) ≤ 1 := by
    have h0 := hbound c 0 (by simpa using hc)
    rw [Int.cast_zero, neg_zero, zero_mul, Real.exp_zero] at h0
    exact NNReal.coe_le_coe.1 h0
  have hmono {s t : PartyTensor K I} (h : IntegralLe (integralRing v) s t) :
      g (IntegralClass.mk (constants E K) s) ≤ g (IntegralClass.mk (constants E K) t) :=
    IntegralClass.integral_mono g hg hV hv h
  let p : IntegralClass (integralRing v) I →+* ℝ≥0 :=
    { toFun := Quotient.lift (fun t => g (IntegralClass.mk (constants E K) t))
        fun _ _ h => le_antisymm (hmono h.1) (hmono h.2)
      map_zero' := g.map_zero
      map_one' := g.map_one
      map_add' := fun x y => by
        induction x using Antisymmetrization.ind with | _ a
        induction y using Antisymmetrization.ind with | _ b
        exact g.map_add (IntegralClass.mk (constants E K) a) (IntegralClass.mk (constants E K) b)
      map_mul' := fun x y => by
        induction x using Antisymmetrization.ind with | _ a
        induction y using Antisymmetrization.ind with | _ b
        exact g.map_mul (IntegralClass.mk (constants E K) a) (IntegralClass.mk (constants E K) b) }
  refine ⟨⟨p, fun x y h => by
    induction x using Antisymmetrization.ind with | _ a
    induction y using Antisymmetrization.ind with | _ b
    exact hmono (IntegralClass.mk_le_mk_iff.1 h)⟩, ?_, fun c q hq =>
      scalar_eq_exp_of_int_bounds g v hbound c q hq⟩
  ext t
  exact congrArg NNReal.toReal (hbase (toAntisymmetrization (· ≤ ·) t))

end ValuationLift

/-! ### Assisted-cost interpolation, constant-test lifting, and valuation continuity -/

section AssistedAndContinuity

variable {K : Type*} [Field K] {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype U] [DecidableEq U] {O : Subring K}

theorem IntegralSpectralPoint.assisted_le_iff (F : IntegralSpectralPoint O I)
    (A : PartyTensor K (I ⊕ U)) (r : ℝ≥0) :
    F.assisted A ≤ r ↔
      ∀ (n : ℕ) (s : PartyTensor K I), IntegralLe O (push Sum.inl s) (A ^ n) → F s ≤ r ^ n := by
  obtain ⟨⟨G, he, hGA⟩, hleast⟩ := F.isLeast_assisted A
  constructor
  · intro h n s hs
    rw [← he]
    refine (G.monotone hs).trans ?_
    rw [G.map_pow, hGA]
    exact pow_le_pow_left₀ (_root_.zero_le (α := ℝ≥0)) h n
  · intro h
    obtain ⟨H, hHe, hHA⟩ := (F.exists_extension_iff (fun _ : Unit => A) (fun _ => r)).2
      fun n _ s hs => by
        simpa only [prod_const, card_univ, Fintype.card_fin] using h n s hs
    exact (hleast ⟨H, hHe, rfl⟩).trans (hHA ())

theorem IntegralSpectralPoint.assisted_le_of_poly_loss (F : IntegralSpectralPoint O I)
    (A : PartyTensor K (I ⊕ U)) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ s : PartyTensor K I,
      IntegralLe O (push Sum.inl s) (A ^ n) → (F s : ℝ) ≤ C * ((n : ℝ) + 1) * r ^ n) :
    (F.assisted A : ℝ) ≤ r := by
  let r' : ℝ≥0 := ⟨r, hr⟩
  change (F.assisted A : ℝ) ≤ (r' : ℝ)
  rw [NNReal.coe_le_coe, F.assisted_le_iff]
  intro n s hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    exact F.apply_le_one_of_integralLe_prod_zero hs
  · refine NNReal.coe_le_coe.1 <| le_of_forall_pow_le_poly_mul_pow
        (C := max 1 (C * ((n : ℝ) + 1))) 1 fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, Nat.cast_zero, zero_add, pow_one, mul_one]
      exact le_max_left 1 _
    · have hpow : IntegralLe O (push Sum.inl (s ^ m)) (A ^ (n * m)) := by
        rw [← IntegralClass.mk_le_mk_iff, ← IntegralClass.pushInl_mk, IntegralClass.mk_pow,
          IntegralClass.mk_pow, pow_mul]
        have hpad : ∀ k : ℕ, IntegralClass.pushInl O U (IntegralClass.mk O s ^ k) =
            IntegralClass.pushInl O U (IntegralClass.mk O s) ^ k := by
          intro k
          induction k with
          | zero => exact (IntegralClass.padding_pushInl (U := U) O).apply_one
          | succ k ih =>
            rw [pow_succ, (IntegralClass.padding_pushInl (U := U) O).apply_mul, ih, pow_succ]
        rw [hpad m]
        have hs' : IntegralClass.pushInl O U (IntegralClass.mk O s) ≤ IntegralClass.mk O A ^ n := by
          rw [IntegralClass.pushInl_mk, ← IntegralClass.mk_pow]
          exact IntegralClass.mk_le_mk_iff.2 hs
        exact pow_le_pow_left₀ (IntegralClass.zero_le _) hs' m
      have hbd := h (n * m) (Nat.mul_pos hn hm) (s ^ m) hpow
      rw [F.map_pow, NNReal.coe_pow, pow_mul, Nat.cast_mul] at hbd
      refine hbd.trans ?_
      rw [pow_one, NNReal.coe_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (pow_nonneg hr n) m)
      calc
        C * ((n : ℝ) * (m : ℝ) + 1) ≤ C * (((n : ℝ) + 1) * ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hC
        _ = (C * ((n : ℝ) + 1)) * ((m : ℝ) + 1) := by ring
        _ ≤ max 1 (C * ((n : ℝ) + 1)) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Node-wise Lagrange bound on assisted costs using the additive padding envelope. -/
theorem IntegralClass.IsPolyFamily.test_nodes {A : K → PartyTensor K (I ⊕ U)} {d : ℕ}
    (hA : IntegralClass.IsPolyFamily O (fun z => IntegralClass.mk O (A z)) d)
    (F : IntegralSpectralPoint O I) (n : ℕ) (z : K) {s : PartyTensor K I}
    (hs : IntegralLe O (push Sum.inl s) (A z ^ n)) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → K) (hv : Function.Injective v) (hd : n * d < Fintype.card κ) :
    (F s : ℝ) ≤ ∑ i, (F (PartyTensor.scalar K I ((Lagrange.basis univ v i).eval z)) : ℝ) *
      (F.assisted (A (v i)) : ℝ) ^ n := by
  let fR : IntegralClass O I →+* ℝ := NNReal.toRealHom.comp F.toRingHom
  have hfR : Monotone fR := NNReal.coe_mono.comp F.monotone'
  obtain ⟨M, hM1, hMmono, hMmul, hMle⟩ := (IntegralClass.padding_pushInl (U := U) O).envelope
    IntegralClass.zero_le (IntegralClass.exists_le_sum_pushInl O) fR hfR
  have hMp (a : IntegralClass O I) : fR a = M (IntegralClass.pushInl O U a) := by
    simpa only [mul_one, hM1] using (hMmul a 1).symm
  have hw := hMmono ((hA.pow n).weighted hd v hv z)
  rw [map_sum] at hw
  have hMs : fR (IntegralClass.mk O s) ≤ M (IntegralClass.mk O (A z) ^ n) := by
    rw [hMp, IntegralClass.pushInl_mk, ← IntegralClass.mk_pow]
    exact hMmono (IntegralClass.mk_le_mk_iff.2 hs)
  refine (hMs.trans hw).trans (sum_le_sum fun i _ => ?_)
  rw [← IntegralClass.pushInl_scalar, hMmul]
  refine mul_le_mul_of_nonneg_left ((hMle _ _).2 fun u hu => ?_) (NNReal.coe_nonneg _)
  induction u using Antisymmetrization.ind with | _ u
  change IntegralClass.pushInl O U (IntegralClass.mk O u) ≤ _ at hu
  rw [IntegralClass.pushInl_mk, ← IntegralClass.mk_pow, IntegralClass.mk_le_mk_iff] at hu
  exact_mod_cast (F.assisted_le_iff (A (v i)) (F.assisted (A (v i)))).1 le_rfl n u hu

/-- Power interpolation for assisted costs: a uniform bound on assisted costs at infinitely many
integral nodes with unit differences holds throughout the subring `O`. -/
theorem IntegralClass.IsPolyFamily.assisted_bound {A : K → PartyTensor K (I ⊕ U)} {d : ℕ}
    (hA : IntegralClass.IsPolyFamily O (fun z => IntegralClass.mk O (A z)) d)
    (F : IntegralSpectralPoint O I) {J : Type*} [Infinite J] (v : J → K)
    (hv : Function.Injective v) (hi : ∀ i, v i ∈ O) (hu : ∀ i j, i ≠ j → (v i - v j)⁻¹ ∈ O)
    {r : ℝ≥0} (hr : ∀ j, F.assisted (A (v j)) ≤ r) (z : K) (hz : z ∈ O) :
    F.assisted (A z) ≤ r := by
  refine NNReal.coe_le_coe.1 <|
    F.assisted_le_of_poly_loss (A z) r.coe_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
      fun n _ s hs => ?_
  let w : Fin (n * d + 1) ↪ J := Fin.valEmbedding.trans (Infinite.natEmbedding J)
  have hL (i : Fin (n * d + 1)) : (Lagrange.basis univ (v ∘ w) i).eval z ∈ O := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact O.prod_mem fun j hj =>
      O.mul_mem (hu _ _ (w.injective.ne (ne_of_mem_erase hj).symm)) (O.sub_mem hz (hi _))
  refine (hA.test_nodes F n z hs (v ∘ w) (hv.comp w.injective) (by simp)).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n * d + 1), (r : ℝ) ^ n := by
      refine sum_le_sum fun i _ => ?_
      have hsc : (F (PartyTensor.scalar K I ((Lagrange.basis univ (v ∘ w) i).eval z)) : ℝ) ≤ 1 :=
        NNReal.coe_le_coe.2 (F.apply_scalar_le_one (hL i))
      exact (mul_le_of_le_one_left (pow_nonneg (NNReal.coe_nonneg _) n) hsc).trans
        (pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hr (w i))) n)
    _ ≤ ((d : ℝ) + 1) * ((n : ℝ) + 1) * (r : ℝ) ^ n := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg r.coe_nonneg n)
      cast_nlinarith

/-- Constant-entry restriction tests suffice for any lifted integral spectral point. -/
theorem IntegralSpectralPoint.lift_test {E : Type*} [Field E] [Infinite E] [Algebra E K]
    (hv : constants E K ≤ O) (F : AdditiveSpectralPoint E I) (G : IntegralSpectralPoint O I)
    (hGF : G.comapBase hv = F) (A : PartyTensor E (I ⊕ U)) {r : ℝ≥0}
    (h : ∀ B : PartyTensor E I, push Sum.inl B ≤ A → F B ≤ r)
    (B : PartyTensor K I) (hB : IntegralLe O (push Sum.inl B) (A.mapEntries (algebraMap E K))) :
    G B ≤ r := by
  classical
  let φ := algebraMap E K
  let κ := Σ q : I ⊕ U, (push Sum.inl B).Index q × A.Index q
  let w (x : ∀ i, B.Index i) (q : I ⊕ U) : (push Sum.inl B).Index q :=
    Sum.rec (motive := fun q => (push Sum.inl B).Index q)
      (fun i j => (Sum.inl_injective j.property).symm ▸ x i)
      (fun _ j => (Sum.inl_ne_inr j.property).elim) q
  let X (l : κ → K) : IntegralClass O I :=
    IntegralClass.mk O
      { Index := B.Index
        entry := fun x => ∑ y : ∀ q, A.Index q,
          (∏ q, l ⟨q, w x q, y q⟩) * φ (A.entry y) }
  have hX (l : κ → K) (j : κ) :
      ∃ d, IntegralClass.IsPolyFamily O (fun c => X (Function.update l j c)) d :=
    IntegralClass.IsPolyFamily.of_localMap_update B.Index (push Sum.inl B).Index A.Index w
      (fun y => φ (A.entry y)) l j
  have hr (l : κ → K) (hl : ∀ i, l i ∈ constants E K) : G.toRingHom (X l) ≤ r := by
    choose u hu using hl
    let C : PartyTensor E I :=
      { Index := B.Index
        entry := fun x => ∑ y : ∀ q, A.Index q, (∏ q, u ⟨q, w x q, y q⟩) * A.entry y }
    have hCeq : X l = IntegralClass.mk O (C.mapEntries φ) := by
      unfold X C PartyTensor.mapEntries
      congr 1
      congr 1
      funext x
      simp only [φ, _root_.map_sum, _root_.map_mul, _root_.map_prod, hu]
    rw [hCeq, show G.toRingHom (IntegralClass.mk O (C.mapEntries φ)) = G.comapBase hv C from rfl,
      hGF]
    refine h C ⟨⟨fun q => Matrix.of fun y x => u ⟨q, y, x⟩⟩, funext fun z => ?_⟩
    have hz : w (fun i => z (.inl i) ⟨i, rfl⟩) = z := by
      funext q
      cases q with
      | inl i =>
        funext ⟨j, hj⟩
        have hji : j = i := Sum.inl_injective hj
        subst hji
        rfl
      | inr u =>
        funext ⟨j, hj⟩
        exact (Sum.inl_ne_inr hj).elim
    change ∑ y, (∏ q, u ⟨q, z q, y q⟩) * A.entry y =
      ∑ y, (∏ q, u ⟨q, w (fun i => z (.inl i) ⟨i, rfl⟩) q, y q⟩) * A.entry y
    rw [hz]
  obtain ⟨L, hI, hC⟩ := hB
  let l (i : κ) : K := L.matrix i.1 i.2.1 i.2.2
  have hbd := IntegralClass.bound_grid X hX G.toRingHom G.monotone'
    (fun c hc => G.apply_scalar_le_one hc) hv hr l fun i => hI i.1 i.2.1 i.2.2
  have hBeq : X l = IntegralClass.mk O B := by
    unfold X l
    congr 1
    cases B
    congr 1
    funext x
    exact congrFun hC (w x)
  rwa [hBeq] at hbd

/-- Assisted cost over an integral lift is at most the base-field assisted cost on lifted base
tensors. -/
theorem IntegralSpectralPoint.lift_assisted {E : Type*} [Field E] [Infinite E] [Algebra E K]
    (hv : constants E K ≤ O) (F : AdditiveSpectralPoint E I) (G : IntegralSpectralPoint O I)
    (hGF : G.comapBase hv = F) (A : PartyTensor E (I ⊕ U)) :
    G.assisted (A.mapEntries (algebraMap E K)) ≤ F.assisted A := by
  obtain ⟨⟨H, hHe, hHA⟩, -⟩ := F.isLeast_assisted A
  rw [G.assisted_le_iff]
  intro n B hB
  have hpow : IntegralClass.mk O (A.mapEntries (algebraMap E K) ^ n) =
      IntegralClass.mk O ((A ^ n).mapEntries (algebraMap E K)) := by
    have hv' : (algebraMap E K).range ≤ O := hv
    rw [IntegralClass.mk_pow, ← IntegralClass.fromBase_mk hv', ← _root_.map_pow,
      ← toAntisymmetrization_pow, IntegralClass.fromBase_mk hv']
  have hB' : IntegralLe O (push Sum.inl B) ((A ^ n).mapEntries (algebraMap E K)) :=
    hB.trans (IntegralClass.mk_eq_mk_iff.1 hpow).1
  refine G.lift_test hv F hGF (A ^ n) (fun C hC => ?_) B hB'
  rw [← hHe, ← hHA]
  have hm := H.monotone hC
  change H.toRingHom (toAntisymmetrization (· ≤ ·) (push Sum.inl C)) ≤
    H.toRingHom (toAntisymmetrization (· ≤ ·) (A ^ n)) at hm
  rwa [toAntisymmetrization_pow, _root_.map_pow] at hm

private theorem poly_valuation_lipschitz (v : AddValuation K (WithTop ℚ)) (P : Polynomial K) :
    ∃ q : ℚ, ∀ x y : K, 0 ≤ v x → 0 ≤ v y → ∀ m : ℚ, (m : WithTop ℚ) ≤ v (x - y) →
      (q : WithTop ℚ) ≤ v (P.eval x) ∧ ((q + m : ℚ) : WithTop ℚ) ≤ v (P.eval x - P.eval y) := by
  induction P using Polynomial.induction_on with
  | C a =>
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 ha)
    exact ⟨q, by simp [← hq]⟩
  | add P Q ihP ihQ =>
    obtain ⟨q, hq⟩ := ihP
    obtain ⟨r, hr⟩ := ihQ
    refine ⟨min q r, fun x y hx hy m hm => ?_⟩
    obtain ⟨h1, h2⟩ := hq x y hx hy m hm
    obtain ⟨k1, k2⟩ := hr x y hx hy m hm
    simp only [Polynomial.eval_add]
    rw [add_sub_add_comm]
    exact ⟨v.map_le_add ((WithTop.coe_le_coe.2 (min_le_left _ _)).trans h1)
        ((WithTop.coe_le_coe.2 (min_le_right _ _)).trans k1),
      v.map_le_add ((WithTop.coe_le_coe.2 (add_le_add_left (min_le_left _ _) _)).trans h2)
        ((WithTop.coe_le_coe.2 (add_le_add_left (min_le_right _ _) _)).trans k2)⟩
  | monomial n a ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q, fun x y hx hy m hm => ?_⟩
    let P := Polynomial.C a * Polynomial.X ^ n
    obtain ⟨h1, h2⟩ := hq x y hx hy m hm
    rw [pow_succ, ← mul_assoc]
    change (q : WithTop ℚ) ≤ v ((P * Polynomial.X).eval x) ∧
      ((q + m : ℚ) : WithTop ℚ) ≤ v ((P * Polynomial.X).eval x - (P * Polynomial.X).eval y)
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    constructor
    · rw [v.map_mul]; exact h1.trans (le_add_of_nonneg_right hx)
    · rw [show P.eval x * x - P.eval y * y = (P.eval x - P.eval y) * y + P.eval x * (x - y) by
        ring]
      refine v.map_le_add ?_ ?_
      · rw [v.map_mul]; exact h2.trans (le_add_of_nonneg_right hy)
      · rw [v.map_mul, WithTop.coe_add]; exact add_le_add h1 hm

theorem scalar_le_exp_of_val_le {v : AddValuation K (WithTop ℚ)}
    (G : IntegralSpectralPoint (integralRing v) I) {b : ℝ} (hb : 0 ≤ b)
    (hval : ∀ (z : K) (q : ℚ), v z = ↑q →
      (G (PartyTensor.scalar K I z) : ℝ) = Real.exp (-(q : ℝ) * b))
    {z : K} {q : ℚ} (hz : (q : WithTop ℚ) ≤ v z) :
    (G (PartyTensor.scalar K I z) : ℝ) ≤ Real.exp (-(q : ℝ) * b) := by
  by_cases h0 : z = 0
  · rw [h0, show G (PartyTensor.scalar K I 0) = 0 from by
      change G.toRingHom (IntegralClass.scalar _ _ 0) = 0; simp]
    positivity
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 h0)
  rw [hval z r hr.symm, Real.exp_le_exp]
  have hqr : (q : ℝ) ≤ (r : ℝ) := Rat.cast_le.2 (WithTop.coe_le_coe.1 (hz.trans_eq hr.symm))
  nlinarith

/-- Uniform boundedness and exponential valuation-Lipschitz estimate for a polynomial tensor family
over all valued integral spectral points of slope `1`. -/
theorem IntegralClass.IsPolyFamily.uniform_bound {v : AddValuation K (WithTop ℚ)}
    {A : K → IntegralClass (integralRing v) I} {d : ℕ}
    (hA : IntegralClass.IsPolyFamily (integralRing v) A d) :
    ∃ B : ℝ, 0 < B ∧ ∀ (G : IntegralSpectralPoint (integralRing v) I),
      (∀ (z : K) (q : ℚ), v z = ↑q →
        (G (PartyTensor.scalar K I z) : ℝ) = Real.exp (-(q : ℝ))) →
      ∀ x y : K, x ∈ integralRing v → y ∈ integralRing v → ∀ m : ℚ, (m : WithTop ℚ) ≤ v (x - y) →
        (G.toRingHom (A x) : ℝ) ≤ B ∧
          |(G.toRingHom (A x) : ℝ) - (G.toRingHom (A y) : ℝ)| ≤ B * Real.exp (-(m : ℝ)) := by
  classical
  obtain ⟨X, _, _, P, -, hP⟩ := hA
  choose q hq using fun i => poly_valuation_lipschitz v (P i)
  let B : ℝ := ∑ i, Real.exp (-(q i : ℝ))
  have hB : 0 ≤ B := sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨B + 1, by linarith, fun G hval x y hx hy m hm => ?_⟩
  have hval' (z : K) (r : ℚ) (hr : v z = ↑r) :
      (G (PartyTensor.scalar K I z) : ℝ) = Real.exp (-(r : ℝ) * 1) := by
    simpa only [mul_one] using hval z r hr
  have hcoord (a : (∀ p, X p) → K) :
      (G.toRingHom (IntegralClass.mk (integralRing v) { Index := X, entry := a }) : ℝ) ≤
        ∑ i, (G (PartyTensor.scalar K I (a i)) : ℝ) := by
    have hle := G.monotone' (IntegralClass.mk_le_sum_scalars (integralRing v)
      { Index := X, entry := a })
    rw [map_sum] at hle
    exact_mod_cast hle
  have hAx : (G.toRingHom (A x) : ℝ) ≤ B := by
    rw [hP x]
    refine (hcoord _).trans (sum_le_sum fun i _ => ?_)
    simpa only [mul_one] using scalar_le_exp_of_val_le G zero_le_one hval' (hq i x y hx hy m hm).1
  have hdiff (u w : K) (hu : u ∈ integralRing v) (hw : w ∈ integralRing v)
      (hd : (m : WithTop ℚ) ≤ v (u - w)) :
      (G.toRingHom (A u) : ℝ) - (G.toRingHom (A w) : ℝ) ≤ B * Real.exp (-(m : ℝ)) := by
    have hsub : (G.toRingHom (IntegralClass.mk (integralRing v)
        { Index := X, entry := fun i => (P i).eval u - (P i).eval w }) : ℝ) ≤
        B * Real.exp (-(m : ℝ)) := by
      dsimp only [B]
      rw [sum_mul]
      refine (hcoord _).trans (sum_le_sum fun i _ => ?_)
      rw [← Real.exp_add, ← neg_add, ← Rat.cast_add]
      simpa only [mul_one] using scalar_le_exp_of_val_le G zero_le_one hval' (hq i u w hu hw m hd).2
    have hadd := G.monotone (integralLe_table_add (O := integralRing v) X
      (fun i => (P i).eval u - (P i).eval w) (fun i => (P i).eval w))
    have heq : (fun i => (P i).eval u - (P i).eval w) + (fun i => (P i).eval w) =
        fun i => (P i).eval u := funext fun i => sub_add_cancel _ _
    rw [heq] at hadd
    have haddR : (G.toRingHom (A u) : ℝ) ≤
        (G.toRingHom (IntegralClass.mk (integralRing v)
          { Index := X, entry := fun i => (P i).eval u - (P i).eval w }) : ℝ) +
        (G.toRingHom (A w) : ℝ) := by
      rw [hP u, hP w]
      rw [G.map_directSum] at hadd
      exact NNReal.coe_le_coe.2 hadd
    linarith
  have hm' : (m : WithTop ℚ) ≤ v (y - x) := by rwa [v.map_sub_swap]
  exact ⟨hAx.trans (le_add_of_nonneg_right zero_le_one),
    (abs_sub_le_iff.2 ⟨hdiff x y hx hy hm, hdiff y x hy hx hm'⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _))⟩

/-- Valuation-uniform continuity of a polynomial family on the valuation ring. -/
theorem IntegralClass.IsPolyFamily.uniform_continuous {v : AddValuation K (WithTop ℚ)}
    {A : K → IntegralClass (integralRing v) I} {d : ℕ}
    (hA : IntegralClass.IsPolyFamily (integralRing v) A d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℚ, 0 < m ∧ ∀ (G : IntegralSpectralPoint (integralRing v) I),
      (∀ (z : K) (q : ℚ), v z = ↑q →
        (G (PartyTensor.scalar K I z) : ℝ) = Real.exp (-(q : ℝ))) →
      ∀ x y : K, x ∈ integralRing v → y ∈ integralRing v → (m : WithTop ℚ) ≤ v (x - y) →
        |(G.toRingHom (A x) : ℝ) - (G.toRingHom (A y) : ℝ)| ≤ ε := by
  obtain ⟨B, hB, hc⟩ := hA.uniform_bound
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
  have hn' : (0 : ℝ) < (n : ℝ) := (div_pos hB hε).trans hn
  refine ⟨(n : ℚ), by exact_mod_cast hn', fun G hval x y hx hy hm =>
    (hc G hval x y hx hy n hm).2.trans ?_⟩
  rw [Rat.cast_natCast, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hε).1 (hn.le.trans (by linarith [Real.add_one_le_exp (n : ℝ)]))

end AssistedAndContinuity

end Cslib.PartyTensor
