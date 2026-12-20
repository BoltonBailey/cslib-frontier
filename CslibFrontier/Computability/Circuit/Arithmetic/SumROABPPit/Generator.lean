/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.ComputeDegree

/-!
# Division-Free Shpilka–Volkovich Generator and Simplex Grid

This module defines the division-free `K`-spike Shpilka–Volkovich generator `svGen`
[ShpilkaVolkovich2015], its finite deterministic simplex-grid hitting set `svHittingSet` of
cardinality at most `A.card ^ K * Nat.choose (D + K) K`, its additivity and low-support
spike-hitting properties, and the irreducible quadratic `f2Quad = X ^ 2 + X + 1` over `ZMod 2`.

## Main definitions

* `minFieldSize`: minimum field-size threshold `max n (max (D + 1) (D * (n - 1) + 1))`.
* `lagrangeBasis`, `lagrangeScale`: unnormalized division-free Lagrange basis polynomials and
  nonzero scales `∏_{r ≠ i} (α i - α r)`.
* `svGen`, `svGenEval`, `svGenFrac`: formal, evaluated, and fraction-field Shpilka–Volkovich
  generators in variables `Fin K ⊕ Fin K`.
* `simplexFinset`, `svHittingSet`: discrete simplex `{e : Fin K → ℕ | ∑ e ≤ D}` and finite
  hitting-set grid over an extension field `E`.
* `f2Quad`: the irreducible quadratic `X ^ 2 + X + 1 ∈ (ZMod 2)[X]`.

## Main results

* `card_svHittingSet_poly_bound`: explicit upper bound `2 ^ K * n ^ (3 * K) * d ^ (2 * K)` (via
  simplex cardinality `Nat.choose (D + K) K` and hitting-set cardinality `A.card ^ K * choose`).
* `aeval_svGen_ne_zero_of_low_support`: any polynomial over an extension field with a nonzero
  monomial of support size at most `L` remains nonzero on `svGen α L`.
* `exists_algHom_svGen_two_spike`: specializes the `2`-spike generator `svGen α 2` into
  `MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) E))` sending spike `0` to
  `svGenFrac α 1` and spike `1` to an arbitrary subset of cardinality at most `1`.
* `irreducible_f2Quad`: irreducibility of `f2Quad = X ^ 2 + X + 1` over `ZMod 2`.

## References

* [A. Shpilka and I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-- Minimum field-size threshold `max(n, D + 1, D * (n - 1) + 1)`. -/
@[expose] def minFieldSize (n D : ℕ) : ℕ := max n (max (D + 1) (D * (n - 1) + 1))

/-- Division-free Lagrange basis polynomial `∏_{r ≠ i} (X - α_r) ∈ E[X]` (empty product `= 1`
when `n = 1`). -/
@[expose] noncomputable def lagrangeBasis {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (i : Fin n) : E[X] :=
  ∏ r ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α r))

/-- Nonzero Lagrange normalization constant `∏_{r ≠ i} (α_i - α_r) ∈ E`. -/
@[expose] def lagrangeScale {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (i : Fin n) : E := ∏ r ∈ Finset.univ.erase i, (α i - α r)

theorem lagrangeBasis_eval_self {E : Type*} [CommRing E] {n : ℕ} (α : Fin n → E) (i : Fin n) :
    (lagrangeBasis α i).eval (α i) = lagrangeScale α i := by
  simp [lagrangeBasis, lagrangeScale, Polynomial.eval_prod]

theorem lagrangeBasis_eval_ne {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) {i j : Fin n} (hij : j ≠ i) :
    (lagrangeBasis α i).eval (α j) = 0 := by
  rw [lagrangeBasis, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩) (by simp)

theorem lagrangeScale_ne_zero {E : Type*} [CommRing E] [IsDomain E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) (i : Fin n) :
    lagrangeScale α i ≠ 0 := by
  rw [lagrangeScale, Finset.prod_ne_zero_iff]
  exact fun r hr => sub_ne_zero.2 fun h => (Finset.mem_erase.1 hr).1 (hα h.symm)

theorem natDegree_lagrangeBasis_le {E : Type*} [CommRing E] {n : ℕ} (α : Fin n → E) (i : Fin n) :
    (lagrangeBasis α i).natDegree ≤ n - 1 := by
  nat_degree [lagrangeBasis]

/-- Division-free `K`-spike Shpilka–Volkovich generator in variables `Fin K ⊕ Fin K`, where
`Sum.inl j` represents `y_j` and `Sum.inr j` represents `z_j`. -/
@[expose] noncomputable def svGen {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (K : ℕ) (i : Fin n) : MvPolynomial (Fin K ⊕ Fin K) E :=
  ∑ j : Fin K, X (Sum.inr j) * Polynomial.aeval (X (Sum.inl j)) (lagrangeBasis α i)

/-- Concrete evaluation of `svGen α K` at `(y, z) ∈ E^K × E^K`. -/
@[expose] noncomputable def svGenEval {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (K : ℕ) (y z : Fin K → E) (i : Fin n) : E :=
  ∑ j : Fin K, z j * (lagrangeBasis α i).eval (y j)

/-- Image of `svGen α K` in `FractionRing (MvPolynomial (Fin K ⊕ Fin K) E)`. -/
@[expose] noncomputable def svGenFrac {E : Type*} [Field E] {n : ℕ}
    (α : Fin n → E) (K : ℕ) (i : Fin n) :
    FractionRing (MvPolynomial (Fin K ⊕ Fin K) E) := algebraMap _ _ (svGen α K i)

theorem eval_aeval_svGen {F E : Type*} [Field F] [Field E] [Algebra F E] {n K : ℕ}
    (α : Fin n → E) (y z : Fin K → E) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.eval (Sum.elim y z) (MvPolynomial.aeval (svGen α K)
      (MvPolynomial.map (algebraMap F E) f)) =
      MvPolynomial.eval (svGenEval α K y z) (MvPolynomial.map (algebraMap F E) f) := by
  change ((MvPolynomial.aeval (R := E) (Sum.elim y z)).comp (MvPolynomial.aeval (svGen α K))) _ =
    MvPolynomial.aeval (R := E) (svGenEval α K y z) _
  congr 1
  ext i
  simp only [AlgHom.comp_apply, aeval_X, svGen, svGenEval, map_sum, map_mul,
    ← Polynomial.aeval_algHom_apply, Sum.elim_inl, Sum.elim_inr, Polynomial.coe_aeval_eq_eval]

/-- The `K`-dimensional discrete simplex `{e : Fin K → ℕ | ∑ j, e j ≤ D}`. -/
@[expose] def simplexFinset (K D : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset fun _ : Fin K => Finset.range (D + 1)).filter fun e => ∑ j : Fin K, e j ≤ D

theorem mem_simplexFinset_iff {K D : ℕ} {e : Fin K → ℕ} :
    e ∈ simplexFinset K D ↔ ∑ j : Fin K, e j ≤ D := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans h)

/-- Exact cardinality of the discrete simplex: `(simplexFinset K D).card = Nat.choose (D + K) K`. -/
theorem card_simplexFinset (K D : ℕ) : (simplexFinset K D).card = Nat.choose (D + K) K := by
  have hsum (m : Sym (Fin (K + 1)) D) :
      ∑ j : Fin K, m.val.count j.castSucc + m.val.count (Fin.last K) = D := by
    have h := m.property
    rw [← Multiset.sum_count_eq_card (s := Finset.univ) (fun _ _ => mem_univ _),
      Fin.sum_univ_castSucc] at h
    exact h
  have hcard : (simplexFinset K D).card = Fintype.card (Sym (Fin (K + 1)) D) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun e =>
          ⟨∑ j : Fin K, Multiset.replicate (e.val j) j.castSucc +
            Multiset.replicate (D - ∑ j : Fin K, e.val j) (Fin.last K),
            by simp [Nat.add_sub_cancel' (mem_simplexFinset_iff.1 e.property)]⟩
        invFun := fun m => ⟨fun j => m.val.count j.castSucc,
          mem_simplexFinset_iff.2 (Nat.le_of_add_right_le (hsum m).le)⟩
        left_inv := fun e => Subtype.ext <| funext fun i => by
          simp [Multiset.count_sum', Multiset.count_replicate, (Fin.castSucc_ne_last _).symm,
            Fin.castSucc_inj]
        right_inv := fun m => Subtype.ext <| Multiset.ext.2 fun i => by
          cases i using Fin.lastCases with
          | last =>
            have := hsum m
            simp only [Multiset.count_add, Multiset.count_sum', Multiset.count_replicate,
              Fin.castSucc_ne_last, ↓reduceIte, Finset.sum_const_zero, zero_add]
            omega
          | cast i =>
            simp [Multiset.count_sum', Multiset.count_replicate, (Fin.castSucc_ne_last _).symm,
              Fin.castSucc_inj] }
  rw [hcard, Sym.card_sym_eq_choose, Fintype.card_fin,
    show K + 1 + D - 1 = D + K by omega, Nat.choose_symm_add]

open scoped Classical in
/-- Explicit finite Shpilka–Volkovich simplex hitting set
`{svGenEval α K a (b ∘ e) : a ∈ A^K, ∑ e ≤ D} ⊆ E^n`. -/
@[expose] noncomputable def svHittingSet {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (K D : ℕ) (A : Finset E) (b : ℕ → E) : Finset (Fin n → E) :=
  ((Fintype.piFinset fun _ : Fin K => A) ×ˢ simplexFinset K D).image fun p =>
    svGenEval α K p.fst (fun j => b (p.snd j))

/-- Cardinality upper bound `(svHittingSet α K D A b).card ≤ A.card ^ K * Nat.choose (D + K) K`. -/
theorem card_svHittingSet_le {E : Type*} [CommRing E] {n : ℕ}
    (α : Fin n → E) (K D : ℕ) (A : Finset E) (b : ℕ → E) :
    (svHittingSet α K D A b).card ≤ A.card ^ K * Nat.choose (D + K) K := by
  classical
  simpa [svHittingSet, card_simplexFinset] using
    Finset.card_image_le (s := (Fintype.piFinset fun _ : Fin K => A) ×ˢ simplexFinset K D)
      (f := fun p => svGenEval α K p.fst (fun j => b (p.snd j)))

/-- Explicit polynomial cardinality bound `2^K * n^(3K) * d^(2K)` when `A.card ≤ D * (n - 1) + 1`,
`D ≤ n * d`, `1 ≤ n`, and `1 ≤ d`. -/
theorem card_svHittingSet_poly_bound {E : Type*} [CommRing E] {n K D d : ℕ}
    (α : Fin n → E) (A : Finset E) (b : ℕ → E)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : D ≤ n * d) (hA : A.card ≤ D * (n - 1) + 1) :
    (svHittingSet α K D A b).card ≤ 2 ^ K * n ^ (3 * K) * d ^ (2 * K) := by
  have hnd : 1 ≤ n * d := Nat.mul_pos hn hd
  have h1 : A.card ≤ n ^ 2 * d := by
    have := Nat.mul_le_mul_right (n - 1) hD
    have hmul : n * d * (n - 1) + n * d = n ^ 2 * d := by
      rw [← mul_add_one, Nat.sub_add_cancel hn]
      ring
    omega
  have h2 : D + 1 ≤ 2 * n * d := by simp only [mul_assoc]; omega
  calc (svHittingSet α K D A b).card
      ≤ A.card ^ K * Nat.choose (D + K) K := card_svHittingSet_le α K D A b
    _ ≤ (n ^ 2 * d) ^ K * (2 * n * d) ^ K := Nat.mul_le_mul (Nat.pow_le_pow_left h1 K)
        ((Nat.choose_add_le_add_one_pow D K).trans (Nat.pow_le_pow_left h2 K))
    _ = 2 ^ K * n ^ (3 * K) * d ^ (2 * K) := by ring

/-- Extract `(α, A, b)` for `svHittingSet` from any injection `Fin (minFieldSize n D) → E`. -/
theorem exists_grid_params_of_injective {E : Type*} [Field E] {n D : ℕ}
    (enum : Fin (minFieldSize n D) → E) (henum : Function.Injective enum) :
    ∃ (α : Fin n → E) (A : Finset E) (b : ℕ → E), Function.Injective α ∧ A.card = D * (n - 1) + 1 ∧
      Set.InjOn b (Finset.range (D + 1)) := by
  classical
  refine ⟨fun i => enum ⟨i, by simp only [minFieldSize]; omega⟩,
    Finset.univ.image fun i : Fin (D * (n - 1) + 1) => enum ⟨i, by simp only [minFieldSize]; omega⟩,
    fun k => if hk : k < minFieldSize n D then enum ⟨k, hk⟩ else 0,
    fun _ _ h => Fin.ext (by simpa only [Fin.mk.injEq] using henum h),
    by
      rw [Finset.card_image_of_injective _ fun _ _ h =>
        Fin.ext (by simpa only [Fin.mk.injEq] using henum h)]
      simp,
    fun i hi j hj h => ?_⟩
  have hi' : i < minFieldSize n D := by
    simp only [Finset.mem_coe, Finset.mem_range, minFieldSize] at hi ⊢; omega
  have hj' : j < minFieldSize n D := by
    simp only [Finset.mem_coe, Finset.mem_range, minFieldSize] at hj ⊢; omega
  exact congrArg Fin.val (henum (by simpa only [dite_eq_left hi', dite_eq_left hj'] using h))

/-- Embedding of the leading `K₁` spikes into `Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂)`. -/
@[expose] def svLeftVar (K₁ K₂ : ℕ) : Fin K₁ ⊕ Fin K₁ → Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂)
  | Sum.inl j => Sum.inl (Fin.castAdd K₂ j)
  | Sum.inr j => Sum.inr (Fin.castAdd K₂ j)

/-- Embedding of the trailing `K₂` spikes into `Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂)`. -/
@[expose] def svRightVar (K₁ K₂ : ℕ) : Fin K₂ ⊕ Fin K₂ → Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂)
  | Sum.inl j => Sum.inl (Fin.natAdd K₁ j)
  | Sum.inr j => Sum.inr (Fin.natAdd K₁ j)

/-- Additivity of the division-free Shpilka–Volkovich generator. -/
theorem svGen_add {E : Type*} [CommRing E] {n : ℕ} (α : Fin n → E) (K₁ K₂ : ℕ) (i : Fin n) :
    svGen α (K₁ + K₂) i = MvPolynomial.rename (svLeftVar K₁ K₂) (svGen α K₁ i) +
        MvPolynomial.rename (svRightVar K₁ K₂) (svGen α K₂ i) := by
  simp [svGen, Fin.sum_univ_add, ← Polynomial.aeval_algHom_apply, svLeftVar, svRightVar]

/-- Spike-zeroing projection `svGen (K₁ + K₂) ↦ svGen K₁`. -/
theorem aeval_dropRight_svGen {E : Type*} [CommRing E] {n : ℕ} (α : Fin n → E)
    (K₁ K₂ : ℕ) (i : Fin n) :
    MvPolynomial.aeval (fun v : Fin (K₁ + K₂) ⊕ Fin (K₁ + K₂) =>
      match v with
      | Sum.inl j =>
          if hj : j.val < K₁ then (X (Sum.inl ⟨j.val, hj⟩) : MvPolynomial (Fin K₁ ⊕ Fin K₁) E)
          else 0
      | Sum.inr j =>
          if hj : j.val < K₁ then (X (Sum.inr ⟨j.val, hj⟩) : MvPolynomial (Fin K₁ ⊕ Fin K₁) E)
          else 0)
      (svGen α (K₁ + K₂) i) = svGen α K₁ i := by
  simp [svGen, Fin.sum_univ_add, ← Polynomial.aeval_algHom_apply]

/-- Shared monomial-restriction coefficient helper: setting variables outside `S` to `0`
preserves coefficients of monomials supported in `S`. -/
theorem coeff_kill_outside {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) (h : MvPolynomial (Fin n) R) {m : Fin n →₀ ℕ} (hm : m.support ⊆ S) :
    (MvPolynomial.aeval (fun i : Fin n => if i ∈ S then (X i : MvPolynomial (Fin n) R) else 0)
      h).coeff m = h.coeff m := by
  classical
  simpa only [Finset.mem_coe, ite_eq_left (fun i hi => hm hi)] using
    MvPolynomial.coeff_aeval_ite_mem_X_zero (S : Set (Fin n)) h m

/-- Evaluating a single Lagrange spike at `(α x, (lagrangeScale α x)⁻¹ * X x)` isolates `X x`. -/
private theorem lagrange_spike_eval {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) (x i : Fin n) :
    (C (algebraMap E K (lagrangeScale α x)⁻¹) * X x : MvPolynomial (Fin n) K) *
      Polynomial.aeval (Algebra.ofId E (MvPolynomial (Fin n) K) (α x)) (lagrangeBasis α i) =
      if x = i then X i else 0 := by
  rw [Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval, Algebra.ofId_apply,
    IsScalarTower.algebraMap_apply E K (MvPolynomial (Fin n) K), algebraMap_eq]
  split_ifs with h
  · subst h
    rw [lagrangeBasis_eval_self, mul_right_comm, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (lagrangeScale_ne_zero hα x), map_one, map_one, one_mul]
  · simp [lagrangeBasis_eval_ne α h]

/-- Specialize the `2`-spike generator `svGen α 2` into
`MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) E))`, keeping spike `0` as
`svGenFrac α 1` and sending spike `1` to `if u ∈ S then X u else 0` for any `S` with
`S.card ≤ 1`. -/
theorem exists_algHom_svGen_two_spike {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) {S : Finset (Fin n)} (hS : S.card ≤ 1) :
    ∃ ψ : MvPolynomial (Fin 2 ⊕ Fin 2) E →ₐ[E]
        MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) E)),
      ∀ u : Fin n, ψ (svGen α 2 u) =
        C (svGenFrac α 1 u) + if u ∈ S then X u else 0 := by
  classical
  let F1 := FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) E)
  let ι₁ : MvPolynomial (Fin 1 ⊕ Fin 1) E →ₐ[E] MvPolynomial (Fin n) F1 :=
    (IsScalarTower.toAlgHom E F1 _).comp (IsScalarTower.toAlgHom E _ F1)
  let mkψ (a b : MvPolynomial (Fin n) F1) :
      MvPolynomial (Fin 2 ⊕ Fin 2) E →ₐ[E] MvPolynomial (Fin n) F1 :=
    MvPolynomial.aeval (Sum.elim ![ι₁ (X (Sum.inl 0)), a] ![ι₁ (X (Sum.inr 0)), b])
  have hmk : ∀ a b u, mkψ a b (svGen α 2 u) =
      C (svGenFrac α 1 u) + b * Polynomial.aeval a (lagrangeBasis α u) := fun a b u => by
    change mkψ a b (svGen α 2 u) = ι₁ (svGen α 1 u) + b * Polynomial.aeval a (lagrangeBasis α u)
    simp [svGen, Fin.sum_univ_two, ← Polynomial.aeval_algHom_apply, mkψ]
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨v₀, hv₀⟩
  · exact ⟨mkψ 0 0, fun u => by simp [hmk]⟩
  · have hS_eq : S = {v₀} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hv₀, fun w hw => Finset.card_le_one.1 hS w hw v₀ hv₀⟩
    subst hS_eq
    refine ⟨mkψ (Algebra.ofId E _ (α v₀))
      (C (algebraMap E F1 (lagrangeScale α v₀)⁻¹) * X v₀), fun u => ?_⟩
    rw [hmk, lagrange_spike_eval hα v₀ u]
    simp only [Finset.mem_singleton, @eq_comm _ u v₀]

/-- Spike-hitting property: any polynomial `h : MvPolynomial (Fin n) K` over a field extension `K`
of `E` having a nonzero monomial `m` with `m.support.card ≤ L` remains nonzero on `svGen α L`. -/
theorem aeval_svGen_ne_zero_of_low_support {E K : Type*} [Field E] [Field K] [Algebra E K]
    {n L : ℕ} {α : Fin n → E} (hα : Function.Injective α)
    {h : MvPolynomial (Fin n) K} {m : Fin n →₀ ℕ}
    (hm : h.coeff m ≠ 0) (hsupp : m.support.card ≤ L) :
    MvPolynomial.aeval (fun i => MvPolynomial.map (algebraMap E K) (svGen α L i)) h ≠ 0 := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsupp
  set S : Finset (Fin n) := m.support
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let σ : Fin (S.card + d) ⊕ Fin (S.card + d) → MvPolynomial (Fin n) K := Sum.elim
    (Fin.addCases (motive := fun _ => MvPolynomial (Fin n) K)
      (fun j => Algebra.ofId E _ (α (e j).val)) (fun _ => 0))
    (Fin.addCases (motive := fun _ => MvPolynomial (Fin n) K)
      (fun j => C (algebraMap E K (lagrangeScale α (e j).val)⁻¹) * X (e j).val) (fun _ => 0))
  have hcoord (i : Fin n) :
      MvPolynomial.aeval σ (MvPolynomial.map (algebraMap E K) (svGen α (S.card + d) i)) =
        if i ∈ S then X i else 0 := by
    let ψ : MvPolynomial (Fin (S.card + d) ⊕ Fin (S.card + d)) E →ₐ[E] MvPolynomial (Fin n) K :=
      ((MvPolynomial.aeval σ).restrictScalars E).comp (MvPolynomial.mapAlgHom (Algebra.ofId E K))
    change ψ (svGen α (S.card + d) i) = if i ∈ S then X i else 0
    rw [svGen, map_sum, Fin.sum_univ_add]
    simp only [map_mul, ← Polynomial.aeval_algHom_apply, ψ, AlgHom.comp_apply,
      AlgHom.coe_restrictScalars', mapAlgHom_apply, map_X, aeval_X, σ, Sum.elim_inl, Sum.elim_inr,
      Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero,
      lagrange_spike_eval hα]
    rw [Equiv.sum_comp e (fun x : S => if x.val = i then (X i : MvPolynomial (Fin n) K) else 0),
      Finset.sum_coe_sort S (fun x => if x = i then (X i : MvPolynomial (Fin n) K) else 0),
      Finset.sum_ite_eq']
  intro hzero
  have hc := coeff_kill_outside S h Subset.rfl
  have hcomp : ((MvPolynomial.aeval σ).comp
      (MvPolynomial.aeval fun i => MvPolynomial.map (algebraMap E K) (svGen α (S.card + d) i))) h =
      MvPolynomial.aeval (fun i => if i ∈ S then (X i : MvPolynomial (Fin n) K) else 0) h :=
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => by simp [hcoord]) h
  rw [AlgHom.comp_apply, hzero, map_zero] at hcomp
  rw [← hcomp] at hc
  exact hm hc.symm

/-! ### Explicit Irreducible Quadratic over `ZMod 2` -/

/-- Explicit irreducible quadratic `X ^ 2 + X + 1 ∈ (ZMod 2)[X]` constructing `𝔽₄`. -/
@[expose] noncomputable def f2Quad : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1

/-- Irreducibility of `f2Quad = X ^ 2 + X + 1` over `ZMod 2`. -/
theorem irreducible_f2Quad : Irreducible f2Quad := by
  have hdeg : f2Quad.natDegree = 2 := by
    unfold f2Quad
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun a => ?_
  simp only [Polynomial.IsRoot, f2Quad, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  fin_cases a <;> decide

end Cslib.Circuits.Arithmetic.SumROABPPit
