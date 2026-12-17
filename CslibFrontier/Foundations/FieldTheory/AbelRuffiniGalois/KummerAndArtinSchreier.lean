/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension

/-!
# Cyclic Hilbert 90, Kummer Extensions, and Artin–Schreier Theory

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
cyclic Galois theory built directly atop Mathlib's character independence
(`linearIndependent_monoidHom`), fixed-field degree (`IsGalois.card_aut_eq_finrank`), and Kummer
splitting-field API (`Mathlib.FieldTheory.KummerExtension`).

## Main definitions

* `Cslib.FieldTheory.AbelRuffiniAndGalois.IsCyclicSplittingField`: bundled `Prop`-valued
  specification that a polynomial's splitting field is cyclic Galois of a given degree `n` with
  Galois group isomorphic to `Multiplicative (ZMod n)`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.KummerPrimeCharacterization`: prime-degree Kummer
  irreducibility, splitting-field, and cyclic-extension classification bundle.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.artinSchreierPoly`: the Artin–Schreier polynomial
  `X ^ p - X - C a ∈ K[X]`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.ArtinSchreierDichotomy`: characteristic-`p` dichotomy
  bundle for `artinSchreierPoly p a`.

## Main results

* `Cslib.FieldTheory.AbelRuffiniAndGalois.hilbert_theorem_90_mul_iff`: cyclic multiplicative
  Hilbert–Noether Theorem 90 (`iff`, all characteristics, no finiteness or Galois hypothesis).
* `Cslib.FieldTheory.AbelRuffiniAndGalois.hilbert_theorem_90_add_iff`: cyclic additive
  Hilbert–Noether Theorem 90 (`iff`, all characteristics including `char L = p ∣ n`).
* `Cslib.FieldTheory.AbelRuffiniAndGalois.kummer_cyclic_dvd_iff`: two-way Kummer classification
  of cyclic extensions of degree dividing `n` when `(n : K) ≠ 0` and `ζ ∈ K` is a primitive
  `n`-th root of unity.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.kummer_prime_irred_and_cyclic_iff`: prime-degree Kummer
  irreducibility criterion, splitting-field Galois group, and cyclic classification (including
  `q = 2`).
* `Cslib.FieldTheory.AbelRuffiniAndGalois.artinSchreierPoly_dichotomy`: separability, linear
  factorization vs. irreducibility dichotomy, and cyclic splitting field for `X ^ p - X - C a`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.artin_schreier_cyclic_iff`: two-way classification of
  degree-`p` Galois extensions in characteristic `p` via additive Hilbert 90.

## Implementation notes

* `Prop`-valued structures (`IsCyclicSplittingField`, `KummerPrimeCharacterization`,
  `ArtinSchreierDichotomy`) replace nested conjunction chains and `let`-bound theorem statements,
  allowing downstream modules to project fields by name.
* Evaluation and `map` normal-form `@[simp]` lemmas for `artinSchreierPoly` keep downstream proofs
  compact without long `simp only` lists.
* Reusable polynomial root-product and reducible-divisor lemmas shared with
  `DedekindFrobenius` and `Quintics` are kept public in this base module.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.AbelRuffiniAndGalois

open scoped BigOperators

universe u v

/-! ### Shared Polynomial and Cardinality Helpers -/

section SharedHelpers

/-- If a product of linear factors `∏ k ∈ s, (X - C (c k))` vanishes at `x` over an integral
domain, then `x = c k` for some `k ∈ s`. -/
theorem exists_eq_of_eval_prod_X_sub_C_eq_zero {R ι : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {c : ι → R} {x : R}
    (h : (∏ k ∈ s, (Polynomial.X - Polynomial.C (c k))).eval x = 0) :
    ∃ k ∈ s, x = c k := by
  rw [Polynomial.eval_prod] at h
  obtain ⟨k, hk, h0⟩ := Finset.prod_eq_zero_iff.mp h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
  exact ⟨k, hk, h0⟩

/-- Any reducible polynomial of degree `≥ 2` over a field admits a proper monic divisor of
positive degree. -/
theorem exists_monic_dvd_of_not_irreducible {K : Type u} [Field K]
    {f : Polynomial K} (hdeg : 2 ≤ f.natDegree) (hnot : ¬ Irreducible f) :
    ∃ g : Polynomial K, g.Monic ∧ g ∣ f ∧ 1 ≤ g.natDegree ∧ g.natDegree < f.natDegree := by
  have hf0 : f ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hnu : ¬ IsUnit f := fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  -- Extract a non-trivial factorization `f = g * h`.
  have hred : ∃ g h : Polynomial K, f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra hno_fac
    push Not at hno_fac
    refine hnot ⟨hnu, fun g h hgh => ?_⟩
    by_contra hboth
    push Not at hboth
    exact hboth.right (hno_fac g h hgh hboth.left)
  obtain ⟨g, h, hgh, hgn, hhn⟩ := hred
  have hg0 : g ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hgh
    exact hf0 hgh
  have hh0 : h ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hgh
    exact hf0 hgh
  have hg_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    refine hgn (Polynomial.isUnit_iff_degree_eq_zero.mpr ?_)
    rw [Polynomial.degree_eq_natDegree hg0, hd0]
    rfl
  have hh_pos : 1 ≤ h.natDegree := by
    by_contra h0
    have hd0 : h.natDegree = 0 := by omega
    refine hhn (Polynomial.isUnit_iff_degree_eq_zero.mpr ?_)
    rw [Polynomial.degree_eq_natDegree hh0, hd0]
    rfl
  have hsum : g.natDegree + h.natDegree = f.natDegree := by
    rw [hgh, Polynomial.natDegree_mul hg0 hh0]
  -- Normalize `g` by the inverse of its leading coefficient to make it monic.
  set g₁ : Polynomial K := Polynomial.C g.leadingCoeff⁻¹ * g
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  have hg₁_mon : g₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hg₁_deg : g₁.natDegree = g.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)
  have hg₁_dvd : g₁ ∣ f := by
    refine ⟨Polynomial.C g.leadingCoeff * h, ?_⟩
    dsimp only [g₁]
    rw [hgh]
    calc
      g * h = 1 * (g * h) := (one_mul _).symm
      _ = (Polynomial.C g.leadingCoeff⁻¹ * Polynomial.C g.leadingCoeff) * (g * h) := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc_ne, Polynomial.C_1]
      _ = Polynomial.C g.leadingCoeff⁻¹ * g * (Polynomial.C g.leadingCoeff * h) := by ring
  exact ⟨g₁, hg₁_mon, hg₁_dvd, by omega, by omega⟩

end SharedHelpers

/-! ### 1. Cyclic Multiplicative and Additive Hilbert–Noether Theorem 90 -/

private theorem sum_range_shift_eq {R : Type*} [CommRing R] (f : ℕ → R) {n : ℕ}
    (h : f n = f 0) :
    ∑ m ∈ Finset.range n, f (m + 1) = ∑ m ∈ Finset.range n, f m := by
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  linear_combination h2 - h1 + h

section Hilbert90

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

private theorem algEquiv_pow_ne_of_lt (σ : L ≃ₐ[K] L) {n : ℕ}
    (hord : ∀ k : ℕ, 1 ≤ k → k < n → σ ^ k ≠ 1) {i j : ℕ} (hij : i < j) (hj : j < n) :
    σ ^ i ≠ σ ^ j := by
  intro heq
  have hdiff : σ ^ (j - i) = 1 := by
    apply mul_left_cancel (a := σ ^ i)
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hij), mul_one, heq]
  exact hord (j - i) (by omega) (by omega) hdiff

private theorem exists_linear_comb_pow_ne_zero (σ : L ≃ₐ[K] L) {n : ℕ}
    (hord : ∀ k : ℕ, 1 ≤ k → k < n → σ ^ k ≠ 1) (a : ℕ → L) (ha : ∃ m < n, a m ≠ 0) :
    ∃ x : L, ∑ m ∈ Finset.range n, a m * (σ ^ m) x ≠ 0 := by
  by_contra hall
  push Not at hall
  let χ : Fin n → (L →* L) := fun m => ((σ ^ m.val).toRingEquiv : L →* L)
  have hχ_inj : Function.Injective χ := by
    intro m₁ m₂ h
    by_contra hne
    have hpow_eq : σ ^ m₁.val = σ ^ m₂.val :=
      AlgEquiv.ext fun x => congrArg (fun f : L →* L => f x) h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact algEquiv_pow_ne_of_lt σ hord hlt m₂.isLt hpow_eq
    · exact algEquiv_pow_ne_of_lt σ hord hgt m₁.isLt hpow_eq.symm
  have hli : LinearIndependent L (fun (m : Fin n) (x : L) => (σ ^ m.val) x) :=
    (linearIndependent_monoidHom L L).comp χ hχ_inj
  have hsum0 : ∑ m : Fin n, a m.val • (fun x : L => (σ ^ m.val) x) = 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hx := hall x
    rw [← Fin.sum_univ_eq_sum_range (fun m => a m * (σ ^ m) x) n] at hx
    exact hx
  have hzero := Fintype.linearIndependent_iff.mp hli (fun m : Fin n => a m.val) hsum0
  obtain ⟨m, hm, ham⟩ := ha
  exact ham (hzero ⟨m, hm⟩)

/-- **Hilbert–Noether Multiplicative Theorem 90 (`iff`):** for any `σ : L ≃ₐ[K] L` of exact order
`n ≥ 1` (without finiteness or Galois assumptions on `L / K`),
`∏ j < n, (σ ^ j) b = 1 ↔ ∃ c ≠ 0, b = σ c / c`. -/
theorem hilbert_theorem_90_mul_iff (σ : L ≃ₐ[K] L) {n : ℕ} (hn : 1 ≤ n) (hpow : σ ^ n = 1)
    (hord : ∀ k : ℕ, 1 ≤ k → k < n → σ ^ k ≠ 1) (b : L) :
    (∏ j ∈ Finset.range n, (σ ^ j) b) = 1 ↔ ∃ c : L, c ≠ 0 ∧ b = σ c / c := by
  constructor
  · intro hprod
    -- Define the partial cocycle products `a m = ∏_{j < m} σ^j(b)` and apply Dedekind's lemma.
    let a : ℕ → L := fun m => ∏ j ∈ Finset.range m, (σ ^ j) b
    have ha0 : a 0 = 1 := by simp [a]
    have han : a n = 1 := hprod
    have ha_succ : ∀ m : ℕ, a (m + 1) = b * σ (a m) := fun m => by
      dsimp only [a]
      rw [Finset.prod_range_succ', pow_zero, AlgEquiv.one_apply, map_prod, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [pow_succ', AlgEquiv.mul_apply]
    obtain ⟨x, hx⟩ := exists_linear_comb_pow_ne_zero σ hord a
      ⟨0, by omega, ha0 ▸ one_ne_zero⟩
    -- Form the Poincaré series `d = ∑_{m < n} a_m σ^m(x)`, satisfying `b * σ d = d`.
    set d : L := ∑ m ∈ Finset.range n, a m * (σ ^ m) x
    have hbd : b * σ d = d := by
      dsimp only [d]
      rw [map_sum, Finset.mul_sum]
      have hterm : ∀ m ∈ Finset.range n,
          b * σ (a m * (σ ^ m) x) = a (m + 1) * (σ ^ (m + 1)) x := fun m _ => by
        rw [map_mul, ← mul_assoc, ← ha_succ m, pow_succ', AlgEquiv.mul_apply]
      rw [Finset.sum_congr rfl hterm]
      exact sum_range_shift_eq (fun m => a m * (σ ^ m) x) (by rw [han, ha0, hpow, pow_zero])
    refine ⟨d⁻¹, inv_ne_zero hx, ?_⟩
    have hσd_ne : σ d ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hbd
      exact hx hbd.symm
    rw [map_inv₀, div_inv_eq_mul]
    exact (eq_inv_mul_iff_mul_eq₀ hσd_ne).mpr (by rw [mul_comm, hbd])
  · rintro ⟨c, hc, rfl⟩
    -- Telescoping product of `σ^j(σ c / c) = σ^(j + 1) c / σ^j c`.
    have hstep : ∀ m : ℕ, ∏ j ∈ Finset.range m, (σ ^ j) (σ c / c) = (σ ^ m) c / c := by
      intro m
      induction m with
      | zero => simp [div_self hc]
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, map_div₀]
        have hne : (σ ^ m) c ≠ 0 := fun h0 =>
          hc ((σ ^ m).injective (by simpa only [map_zero] using h0))
        rw [← AlgEquiv.mul_apply, ← pow_succ, div_mul_div_cancel₀' hne]
    rw [hstep n, hpow, AlgEquiv.one_apply, div_self hc]

/-- **Hilbert–Noether Additive Theorem 90 (`iff`, all characteristics):** for any `σ : L ≃ₐ[K] L`
of exact order `n ≥ 1` (including `char L = p ∣ n` and without finiteness on `L / K`),
`∑ j < n, (σ ^ j) b = 0 ↔ ∃ c, b = σ c - c`. -/
theorem hilbert_theorem_90_add_iff (σ : L ≃ₐ[K] L) {n : ℕ} (hn : 1 ≤ n) (hpow : σ ^ n = 1)
    (hord : ∀ k : ℕ, 1 ≤ k → k < n → σ ^ k ≠ 1) (b : L) :
    (∑ j ∈ Finset.range n, (σ ^ j) b) = 0 ↔ ∃ c : L, b = σ c - c := by
  constructor
  · intro hsum
    -- Pick `y ∈ L` with nonzero trace `t = ∑_{j < n} σ^j(y)` by Dedekind independence.
    obtain ⟨y, hy⟩ := exists_linear_comb_pow_ne_zero σ hord (fun _ => (1 : L))
      ⟨0, by omega, one_ne_zero⟩
    set t : L := ∑ j ∈ Finset.range n, (σ ^ j) y
    have ht_ne : t ≠ 0 := by simpa only [one_mul, t] using hy
    have hσt : σ t = t := by
      dsimp only [t]
      rw [map_sum]
      have hterm : ∀ j ∈ Finset.range n, σ ((σ ^ j) y) = (σ ^ (j + 1)) y := fun j _ => by
        rw [pow_succ', AlgEquiv.mul_apply]
      rw [Finset.sum_congr rfl hterm]
      exact sum_range_shift_eq (fun j => (σ ^ j) y) (by rw [hpow, pow_zero])
    -- Build partial trace sums `s m = ∑_{j < m} σ^j(b)` and the twisted sum `u`.
    let s : ℕ → L := fun m => ∑ j ∈ Finset.range m, (σ ^ j) b
    have hs0 : s 0 = 0 := by simp [s]
    have hsn : s n = 0 := hsum
    have hs_succ : ∀ m : ℕ, b + σ (s m) = s (m + 1) := fun m => by
      dsimp only [s]
      rw [Finset.sum_range_succ', pow_zero, AlgEquiv.one_apply, map_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', AlgEquiv.mul_apply]
    set u : L := ∑ m ∈ Finset.range n, s m * (σ ^ m) y
    have hσu : σ u = u - b * t := by
      have hadd : σ u + b * σ t = u := by
        dsimp only [u, t]
        rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hterm : ∀ m ∈ Finset.range n,
            σ (s m * (σ ^ m) y) + b * σ ((σ ^ m) y) = s (m + 1) * (σ ^ (m + 1)) y := fun m _ => by
          rw [map_mul, ← add_mul, add_comm (σ (s m)) b, hs_succ m, pow_succ', AlgEquiv.mul_apply]
        rw [Finset.sum_congr rfl hterm]
        exact sum_range_shift_eq (fun m => s m * (σ ^ m) y)
          (by rw [hsn, hs0, zero_mul, zero_mul])
      rw [hσt] at hadd
      linear_combination hadd
    -- Normalize by `-t⁻¹` so `σ(-t⁻¹ * u) - (-t⁻¹ * u) = b`.
    refine ⟨-t⁻¹ * u, ?_⟩
    rw [map_mul, map_neg, map_inv₀, hσt, hσu]
    have hmul : t⁻¹ * (b * t) = b := by rw [mul_comm b t, inv_mul_cancel_left₀ ht_ne]
    linear_combination -hmul
  · rintro ⟨c, rfl⟩
    -- Telescoping sum of `σ^j(σ c - c) = σ^(j + 1) c - σ^j c`.
    have hstep : ∀ m : ℕ, ∑ j ∈ Finset.range m, (σ ^ j) (σ c - c) = (σ ^ m) c - c := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
        ring
    rw [hstep n, hpow, AlgEquiv.one_apply, sub_self]

end Hilbert90

/-! ### 2. Kummer Cyclic Extensions (`iff`) -/

/-- A splitting field of `f ∈ K[X]` is cyclic Galois of degree `n` over `K`, with Galois group
isomorphic to `Multiplicative (ZMod n)`. -/
structure IsCyclicSplittingField (K : Type u) [Field K] (f : Polynomial K) (n : ℕ) : Prop where
  /-- The splitting field of `f` is Galois over `K`. -/
  isGalois : IsGalois K f.SplittingField
  /-- The extension degree `[f.SplittingField : K]` equals `n`. -/
  finrank_eq : Module.finrank K f.SplittingField = n
  /-- The Galois group is isomorphic to `Multiplicative (ZMod n)`. -/
  galEquiv : Nonempty ((f.SplittingField ≃ₐ[K] f.SplittingField) ≃* Multiplicative (ZMod n))

/-- Prime-degree Kummer characterization for a field `K` containing a primitive `q`-th root of
unity (`q` prime, `(q : K) ≠ 0`). -/
structure KummerPrimeCharacterization (K : Type u) [Field K] (q : ℕ) : Prop where
  /-- `X ^ q - C a` is irreducible over `K` iff `a` is not a `q`-th power in `K`. -/
  irreducible_iff : ∀ a : K,
    Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) ↔ ∀ r : K, r ^ q ≠ a
  /-- Whenever `X ^ q - C a` is irreducible, its splitting field is cyclic Galois of degree `q`. -/
  isCyclicSplittingField : ∀ a : K,
    Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) →
    IsCyclicSplittingField K (Polynomial.X ^ q - Polynomial.C a) q
  /-- A finite extension `L / K` is Galois of prime degree `q` iff it is generated by a root of
  an irreducible Kummer binomial `X ^ q - C a`. -/
  cyclic_iff : ∀ {L : Type v} [Field L] [Algebra K L] [FiniteDimensional K L],
    (IsGalois K L ∧ Module.finrank K L = q) ↔
      ∃ (a : K) (α : L),
        Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) ∧
        α ^ q = algebraMap K L a ∧
        IntermediateField.adjoin K ({α} : Set L) = ⊤

section CyclicExtensionHelpers

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

private theorem splits_and_card_roots_map_of_dvd_monic {f g : Polynomial K} (hf : f.Monic)
    (hsplit : (f.map (algebraMap K L)).Splits) (hdvd : g ∣ f) :
    (g.map (algebraMap K L)).Splits ∧ (g.map (algebraMap K L)).roots.card = g.natDegree := by
  have hmap_ne : f.map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hf.ne_zero
  have hg_splits : (g.map (algebraMap K L)).Splits :=
    hsplit.of_dvd hmap_ne (Polynomial.map_dvd (algebraMap K L) hdvd)
  exact ⟨hg_splits, by rw [Polynomial.splits_iff_card_roots.mp hg_splits, Polynomial.natDegree_map]⟩

private theorem algEquiv_eq_of_eq_on_adjoin_singleton [FiniteDimensional K L] {α : L}
    (hadj : IntermediateField.adjoin K ({α} : Set L) = ⊤) {σ τ : L ≃ₐ[K] L}
    (hα : σ α = τ α) : σ = τ := by
  have htop : Algebra.adjoin K ({α} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α),
      hadj, IntermediateField.top_toSubalgebra]
  exact AlgEquiv.ext (AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top htop
    (φ₁ := σ.toAlgHom) (φ₂ := τ.toAlgHom) fun y hy => Set.mem_singleton_iff.mp hy ▸ hα))

private theorem finrank_eq_natDegree_minpoly_of_adjoin_top [FiniteDimensional K L] {α : L}
    (hadj : IntermediateField.adjoin K ({α} : Set L) = ⊤) :
    Module.finrank K L = (minpoly K α).natDegree := by
  have h1 : Module.finrank K (⊤ : IntermediateField K L) = Module.finrank K L :=
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  rw [← h1, ← hadj, IntermediateField.adjoin.finrank (IsIntegral.of_finite K α)]

private theorem nat_card_aut_eq_orderOf_gen [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    ∃ σ : L ≃ₐ[K] L,
      (∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) ∧
      σ ^ Module.finrank K L = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < Module.finrank K L → σ ^ k ≠ 1) := by
  obtain ⟨σ, hσ⟩ := ‹IsCyclic (L ≃ₐ[K] L)›
  have hord : orderOf σ = Module.finrank K L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  refine ⟨σ, hσ, hord ▸ pow_orderOf_eq_one σ, fun k hk1 hklt hpow => ?_⟩
  have hdvd : orderOf σ ∣ k := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf σ ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem irreducible_X_pow_sub_C_of_prime {q : ℕ} (hq : q.Prime) {ζ : K}
    (hζ : IsPrimitiveRoot ζ q) (a : K) :
    Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) ↔ ∀ r : K, r ^ q ≠ a := by
  have hmon : (Polynomial.X ^ q - Polynomial.C a : Polynomial K).Monic :=
    Polynomial.monic_X_pow_sub_C a hq.ne_zero
  have hdegq : (Polynomial.X ^ q - Polynomial.C a : Polynomial K).natDegree = q :=
    Polynomial.natDegree_X_pow_sub_C a
  have hdeg2 : 2 ≤ (Polynomial.X ^ q - Polynomial.C a : Polynomial K).natDegree := by
    rw [hdegq]
    exact hq.two_le
  constructor
  · intro hirr r hr
    exact hirr.not_isRoot_of_natDegree_ne_one (by omega) (x := r) (by simp [Polynomial.IsRoot, hr])
  · intro hno
    have ha : a ≠ 0 := fun h0 => hno 0 (by rw [zero_pow hq.ne_zero, h0])
    by_contra hnot
    -- Extract a proper monic divisor `g₁` of degree `1 ≤ k < q` and pass to the splitting field.
    obtain ⟨g₁, hg₁_mon, hg₁_dvd, hk1, hk_lt⟩ :=
      exists_monic_dvd_of_not_irreducible hdeg2 hnot
    rw [hdegq] at hk_lt
    set k := g₁.natDegree
    let S := (Polynomial.X ^ q - Polynomial.C a : Polynomial K).SplittingField
    have hsplit : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map
        (algebraMap K S)).Splits :=
      Polynomial.SplittingField.splits _
    have hdeg_pos : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map
        (algebraMap K S)).degree ≠ 0 := by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hmon.ne_zero, hdegq]
      exact Nat.cast_ne_zero.mpr hq.ne_zero
    let α : S := Polynomial.rootOfSplits hsplit hdeg_pos
    have hα_pow : α ^ q = algebraMap K S a := by
      have hr : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map
          (algebraMap K S)).eval α = 0 :=
        Polynomial.eval_rootOfSplits hsplit hdeg_pos
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at hr
      simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] using hr
    have hα_ne : α ≠ 0 := fun h0 => by
      rw [h0, zero_pow hq.ne_zero] at hα_pow
      exact ha ((algebraMap K S).injective (by simpa only [map_zero] using hα_pow.symm))
    have hζS : IsPrimitiveRoot (algebraMap K S ζ) q :=
      hζ.map_of_injective (algebraMap K S).injective
    have hprod_S : (Polynomial.X ^ q - Polynomial.C a : Polynomial K).map (algebraMap K S) =
        ∏ j ∈ Finset.range q, (Polynomial.X - Polynomial.C ((algebraMap K S ζ) ^ j * α)) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact X_pow_sub_C_eq_prod hζS hq.pos hα_pow
    -- Express the constant term of `g₁` as `± ζ^s * α^k` so that `α^k ∈ K`.
    obtain ⟨hg₁_splits, hroots_card⟩ :=
      splits_and_card_roots_map_of_dvd_monic hmon hsplit hg₁_dvd
    have hg₁_mon_S : (g₁.map (algebraMap K S)).Monic := hg₁_mon.map _
    have hroot_form : ∀ r ∈ (g₁.map (algebraMap K S)).roots,
        ∃ j : ℕ, r = (algebraMap K S ζ) ^ j * α := by
      intro r hr
      have hrt : (g₁.map (algebraMap K S)).IsRoot r :=
        (Polynomial.mem_roots hg₁_mon_S.ne_zero).mp hr
      have hrt' : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map
          (algebraMap K S)).IsRoot r := by
        obtain ⟨c, hc⟩ := Polynomial.map_dvd (algebraMap K S) hg₁_dvd
        rw [Polynomial.IsRoot, hc, Polynomial.eval_mul, hrt, zero_mul]
      obtain ⟨j, _, hj⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero (hprod_S ▸ hrt')
      exact ⟨j, hj⟩
    have hms : ∀ m : Multiset S, (∀ r ∈ m, ∃ j : ℕ, r = (algebraMap K S ζ) ^ j * α) →
        ∃ s : ℕ, (m.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval 0 =
          (-1 : S) ^ m.card * (algebraMap K S ζ) ^ s * α ^ m.card := by
      intro m
      induction m using Multiset.induction_on with
      | empty =>
        intro _
        exact ⟨0, by simp⟩
      | cons r m ih =>
        intro hmem
        obtain ⟨j, rfl⟩ := hmem r (Multiset.mem_cons_self r m)
        obtain ⟨s, hs⟩ := ih fun x hx => hmem x (Multiset.mem_cons_of_mem hx)
        refine ⟨j + s, ?_⟩
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, hs,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
          Multiset.card_cons, pow_succ, pow_succ, pow_add]
        ring
    obtain ⟨s, hs⟩ := hms (g₁.map (algebraMap K S)).roots hroot_form
    rw [hroots_card, ← hg₁_splits.eq_prod_roots_of_monic hg₁_mon_S,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hs
    set cK : K := (-1 : K) ^ k * (ζ ^ s)⁻¹ * g₁.coeff 0
    have hαk : α ^ k = algebraMap K S cK := by
      have hζs_ne : (algebraMap K S ζ) ^ s ≠ 0 := pow_ne_zero s (hζS.ne_zero hq.ne_zero)
      have hsign_sq : (-1 : S) ^ k * (-1 : S) ^ k = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      dsimp only [cK]
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_inv₀, map_pow, hs]
      calc
        α ^ k = ((-1 : S) ^ k * (-1 : S) ^ k) *
            (((algebraMap K S ζ) ^ s)⁻¹ * (algebraMap K S ζ) ^ s) * α ^ k := by
          rw [hsign_sq, inv_mul_cancel₀ hζs_ne, one_mul, one_mul]
        _ = (-1 : S) ^ k * ((algebraMap K S ζ) ^ s)⁻¹ *
            ((-1 : S) ^ k * (algebraMap K S ζ) ^ s * α ^ k) := by ring
    -- Combine `α ^ k = cK` and `α ^ q = a` via Bézout's identity for `gcd(k, q) = 1`.
    have hcop : Nat.Coprime k q :=
      (hq.coprime_iff_not_dvd.mpr fun hdvd => by
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega).symm
    have hbez : (Nat.gcdA k q) * (k : ℤ) + (Nat.gcdB k q) * (q : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab k q
      rw [hcop, Nat.cast_one] at h
      linear_combination -h
    set u : ℤ := Nat.gcdA k q
    set v : ℤ := Nat.gcdB k q
    refine hno (cK ^ u * a ^ v) ?_
    apply (algebraMap K S).injective
    rw [map_pow, map_mul, map_zpow₀, map_zpow₀, ← hαk, ← hα_pow, ← zpow_natCast α k,
      ← zpow_natCast α q, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hα_ne,
      ← zpow_natCast (_ ^ _), ← zpow_mul]
    have hexp : ((k : ℤ) * u + (q : ℤ) * v) * (q : ℤ) = (q : ℤ) := by
      linear_combination (q : ℤ) * hbez
    rw [hexp, zpow_natCast, hα_pow]

end CyclicExtensionHelpers

/-- **Kummer's Cyclic Extension Theorem (`finrank ∣ n`, `iff`):** if `(n : K) ≠ 0` and `ζ ∈ K` is
a primitive `n`-th root of unity, then a finite extension `L / K` is cyclic Galois with
`[L : K] ∣ n` iff `L = K(α)` for some `α ∈ L` with `α ^ n ∈ K`. -/
theorem kummer_cyclic_dvd_iff {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {n : ℕ} (hn : 1 ≤ n) (hnK : (n : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) ∧ Module.finrank K L ∣ n) ↔
      ∃ (a : K) (α : L),
        α ^ n = algebraMap K L a ∧ IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
  constructor
  · -- Forward direction: apply multiplicative Hilbert 90 to a cyclic generator of `Gal(L / K)`.
    rintro ⟨hGal, hCyc, hdvd⟩
    set d := Module.finrank K L
    have hd_pos : 1 ≤ d := Module.finrank_pos
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    obtain ⟨σ, hσ_gen, hσ_pow, hσ_ord⟩ := nat_card_aut_eq_orderOf_gen (K := K) (L := L)
    set ξ : K := ζ ^ m
    have hξ : IsPrimitiveRoot ξ d := by
      have hd_eq : d = n / m := by rw [hm, Nat.mul_div_cancel d hm_pos]
      rw [hd_eq]
      exact hζ.pow_of_dvd (by omega) ⟨d, by rw [hm, mul_comm]⟩
    have hnorm : ∏ j ∈ Finset.range d, (σ ^ j) (algebraMap K L ξ) = 1 := by
      have hfix : ∀ j ∈ Finset.range d, (σ ^ j) (algebraMap K L ξ) = algebraMap K L ξ :=
        fun j _ => (σ ^ j).commutes ξ
      rw [Finset.prod_congr rfl hfix, Finset.prod_const, Finset.card_range, ← map_pow,
        hξ.pow_eq_one, map_one]
    obtain ⟨α, hα_ne, hα_eq⟩ :=
      (hilbert_theorem_90_mul_iff σ hd_pos hσ_pow hσ_ord (algebraMap K L ξ)).mp hnorm
    have hσα : σ α = algebraMap K L ξ * α := ((eq_div_iff hα_ne).mp hα_eq).symm
    have hσ_pow_α : ∀ j : ℕ, (σ ^ j) α = algebraMap K L (ξ ^ j) * α := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, σ.commutes, hσα, pow_succ, map_mul]
        ring
    have hαd_fix : ∀ τ : L ≃ₐ[K] L, τ (α ^ d) = α ^ d := by
      intro τ
      obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ_gen τ)
      rw [map_pow, hσ_pow_α k, mul_pow, ← map_pow, ← pow_mul, mul_comm k d, pow_mul,
        hξ.pow_eq_one, one_pow, map_one, one_mul]
    obtain ⟨a₀, ha₀⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (α ^ d)).mpr
      hαd_fix
    refine ⟨a₀ ^ m, α, ?_, ?_⟩
    · rw [hm, pow_mul, ← ha₀, map_pow]
    · have hfix_bot :
          IntermediateField.fixingSubgroup (IntermediateField.adjoin K ({α} : Set L)) = ⊥ := by
        rw [eq_bot_iff]
        intro τ hτ
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ_gen τ)
        have hfixα : (σ ^ k) α = α := hτ ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
        rw [hσ_pow_α k] at hfixα
        have hξk1 : ξ ^ k = 1 := by
          apply (algebraMap K L).injective
          rw [map_one]
          exact mul_right_cancel₀ hα_ne (by simpa only [one_mul] using hfixα)
        obtain ⟨t, ht⟩ := hξ.dvd_of_pow_eq_one k hξk1
        dsimp only
        rw [Subgroup.mem_bot, ht, pow_mul, hσ_pow, one_pow]
      rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K ({α} : Set L)),
        hfix_bot, IntermediateField.fixedField_bot]
  · -- Backward direction: embed `Gal(L / K)` into `⟨ζ⟩ ≤ Kˣ` via `σ ↦ σ α / α`.
    rintro ⟨a, α, hαn, hadj⟩
    by_cases ha : a = 0
    · have hα0 : α = 0 := eq_zero_of_pow_eq_zero (by rwa [ha, map_zero] at hαn)
      have htop_bot : (⊤ : IntermediateField K L) = ⊥ := by
        rw [← hadj, hα0, eq_bot_iff]
        exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (zero_mem ⊥))
      let eKL : K ≃ₐ[K] L :=
        (IntermediateField.botEquiv K L).symm.trans
          ((IntermediateField.equivOfEq htop_bot.symm).trans IntermediateField.topEquiv)
      have hfin1 : Module.finrank K L = 1 := by
        rw [← eKL.toLinearEquiv.finrank_eq, Module.finrank_self]
      have hGal : IsGalois K L := IsGalois.of_algEquiv eKL
      have hcard1 : Nat.card (L ≃ₐ[K] L) = 1 := by rw [IsGalois.card_aut_eq_finrank, hfin1]
      have : Subsingleton (L ≃ₐ[K] L) := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      exact ⟨hGal, isCyclic_of_subsingleton, hfin1 ▸ one_dvd n⟩
    · have hα_ne : α ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega)] at hαn
        exact ha ((algebraMap K L).injective (by simpa only [map_zero] using hαn.symm))
      have hsep : (Polynomial.X ^ n - Polynomial.C a : Polynomial K).Separable :=
        Polynomial.separable_X_pow_sub_C _ hnK ha
      have hζL : IsPrimitiveRoot (algebraMap K L ζ) n :=
        hζ.map_of_injective (algebraMap K L).injective
      have hsplit : ((Polynomial.X ^ n - Polynomial.C a : Polynomial K).map
          (algebraMap K L)).Splits := by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          X_pow_sub_C_eq_prod hζL (by omega) hαn]
        exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
      have : (Polynomial.X ^ n - Polynomial.C a : Polynomial K).IsSplittingField K L := by
        refine ⟨hsplit, ?_⟩
        rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hadj,
          IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α)]
        apply Algebra.adjoin_mono
        rw [Set.singleton_subset_iff,
          Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero (by omega) a),
          Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
          hαn, sub_self]
      have hGal : IsGalois K L := IsGalois.of_separable_splitting_field hsep
      let ζu : Kˣ := Units.mk0 ζ (hζ.ne_zero (by omega))
      have hmap_val : ∀ σ : L ≃ₐ[K] L, ∃ c : Subgroup.zpowers ζu,
          σ α = algebraMap K L c.val.val * α := by
        intro σ
        have hdiv_pow : (σ α / α) ^ n = 1 := by
          rw [div_pow, ← map_pow, hαn, σ.commutes, div_self (hαn ▸ pow_ne_zero n hα_ne)]
        have : NeZero n := ⟨by omega⟩
        obtain ⟨k, _, hk⟩ := hζL.eq_pow_of_pow_eq_one hdiv_pow
        refine ⟨⟨ζu ^ (k : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
        dsimp only
        rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hk,
          div_mul_cancel₀ _ hα_ne]
      let φ_fun : (L ≃ₐ[K] L) → Subgroup.zpowers ζu := fun σ => (hmap_val σ).choose
      have hφ_spec : ∀ σ : L ≃ₐ[K] L, σ α = algebraMap K L (φ_fun σ).val.val * α :=
        fun σ => (hmap_val σ).choose_spec
      let φ : (L ≃ₐ[K] L) →* Subgroup.zpowers ζu :=
        { toFun := φ_fun
          map_one' := by
            apply Subtype.ext
            apply Units.ext
            apply (algebraMap K L).injective
            have h1 := hφ_spec 1
            rw [AlgEquiv.one_apply] at h1
            exact mul_right_cancel₀ hα_ne
              (by simpa only [Subgroup.coe_one, Units.val_one, map_one, one_mul] using h1.symm)
          map_mul' := fun σ τ => by
            apply Subtype.ext
            apply Units.ext
            apply (algebraMap K L).injective
            have h1 := hφ_spec (σ * τ)
            rw [AlgEquiv.mul_apply, hφ_spec τ, map_mul, σ.commutes, hφ_spec σ] at h1
            apply mul_right_cancel₀ hα_ne
            rw [Subgroup.coe_mul, Units.val_mul, map_mul, ← h1]
            ring }
      have hφ_inj : Function.Injective φ := fun σ τ hst =>
        algEquiv_eq_of_eq_on_adjoin_singleton hadj <| by
          rw [hφ_spec σ, hφ_spec τ]
          exact congrArg (fun c : Subgroup.zpowers ζu => algebraMap K L c.val.val * α) hst
      have hord_ζu : orderOf ζu = n := by
        have hprim : IsPrimitiveRoot ζu n := by
          rw [IsPrimitiveRoot.iff_def]
          refine ⟨Units.ext ?_, fun l hl => hζ.dvd_of_pow_eq_one l ?_⟩
          · simpa only [ζu, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
              hζ.pow_eq_one
          · simpa only [ζu, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
              congrArg Units.val hl
        exact hprim.eq_orderOf.symm
      have hcard_zp : Nat.card (Subgroup.zpowers ζu) = n := by rw [Nat.card_zpowers, hord_ζu]
      have : Finite (Subgroup.zpowers ζu) := Nat.finite_of_card_ne_zero (by omega)
      have eφ : (L ≃ₐ[K] L) ≃* φ.range :=
        MulEquiv.ofBijective φ.rangeRestrict
          ⟨fun _ _ h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
      have hcyc : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_surjective eφ.symm eφ.symm.surjective
      have hdvd : Module.finrank K L ∣ n := by
        rw [← IsGalois.card_aut_eq_finrank, ← hcard_zp, Nat.card_congr eφ.toEquiv]
        exact Subgroup.card_subgroup_dvd_card φ.range
      exact ⟨hGal, hcyc, hdvd⟩

/-- **Prime-Degree Kummer Theorem (all primes `q`, including `q = 2`):** irreducibility criterion
for `X ^ q - C a`, splitting-field Galois group `Multiplicative (ZMod q)`, and two-way degree-`q`
Galois classification. -/
theorem kummer_prime_irred_and_cyclic_iff {K : Type u} [Field K]
    {q : ℕ} (hq : q.Prime) (hqK : (q : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    KummerPrimeCharacterization.{u, v} K q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hprim_ne : (primitiveRoots q K).Nonempty := ⟨ζ, (mem_primitiveRoots hq.pos).mpr hζ⟩
  refine
    { irreducible_iff := irreducible_X_pow_sub_C_of_prime hq hζ
      isCyclicSplittingField := fun a hirr =>
        { isGalois := isGalois_of_isSplittingField_X_pow_sub_C hprim_ne hirr _
          finrank_eq := finrank_of_isSplittingField_X_pow_sub_C hprim_ne hirr _
          galEquiv := ⟨autEquivZmod hirr _ hζ⟩ }
      cyclic_iff := ?_ }
  intro L _ _ _
  constructor
  · rintro ⟨hGal, hfin⟩
    have : Fact q.Prime := ⟨hq⟩
    have hcard : Nat.card (L ≃ₐ[K] L) = q := by rw [IsGalois.card_aut_eq_finrank, hfin]
    have hcyc : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
    obtain ⟨a, α, hαq, hadj⟩ :=
      (kummer_cyclic_dvd_iff hq.one_le hqK hζ).mp ⟨hGal, hcyc, hfin ▸ dvd_rfl⟩
    have hirr : Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) := by
      rw [← hfin]
      exact irreducible_X_pow_sub_C_of_root_adjoin_eq_top (hfin.symm ▸ hαq) hadj
    exact ⟨a, α, hirr, hαq, hadj⟩
  · rintro ⟨a, α, hirr, hαq, hadj⟩
    have hGal_cyc := (kummer_cyclic_dvd_iff hq.one_le hqK hζ).mpr ⟨a, α, hαq, hadj⟩
    have hmin : minpoly K α = Polynomial.X ^ q - Polynomial.C a := by
      symm
      refine minpoly.eq_of_irreducible_of_monic hirr ?_ (Polynomial.monic_X_pow_sub_C a hq.ne_zero)
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hαq, sub_self]
    have hfin : Module.finrank K L = q := by
      rw [finrank_eq_natDegree_minpoly_of_adjoin_top hadj, hmin, Polynomial.natDegree_X_pow_sub_C]
    exact ⟨hGal_cyc.left, hfin⟩

/-! ### 3. Artin–Schreier Theory (`char K = p`) -/

/-- The Artin–Schreier polynomial `X ^ p - X - C a ∈ K[X]`. -/
@[expose] noncomputable def artinSchreierPoly {K : Type u} [Field K] (p : ℕ) (a : K) :
    Polynomial K :=
  Polynomial.X ^ p - Polynomial.X - Polynomial.C a

/-- Evaluating `artinSchreierPoly p a` at `x : K`. -/
@[simp]
theorem eval_artinSchreierPoly {K : Type u} [Field K] (p : ℕ) (a x : K) :
    (artinSchreierPoly p a).eval x = x ^ p - x - a := by
  simp [artinSchreierPoly]

/-- Evaluating `artinSchreierPoly p a` at `x : L` via `Polynomial.aeval`. -/
@[simp]
theorem aeval_artinSchreierPoly {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (p : ℕ) (a : K) (x : L) :
    Polynomial.aeval x (artinSchreierPoly p a) = x ^ p - x - algebraMap K L a := by
  simp [artinSchreierPoly]

/-- Mapping `artinSchreierPoly p a` along a ring homomorphism. -/
@[simp]
theorem map_artinSchreierPoly {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (p : ℕ) (a : K) :
    (artinSchreierPoly p a).map f = artinSchreierPoly p (f a) := by
  simp [artinSchreierPoly]

/-- The Artin–Schreier dichotomy for `X ^ p - X - C a` over a characteristic-`p` field:
separability, linear factorization into `p` distinct roots when a root exists, irreducibility
criterion, and cyclic degree-`p` splitting field when irreducible. -/
structure ArtinSchreierDichotomy {K : Type u} [Field K] (p : ℕ) (a : K) : Prop where
  /-- `X ^ p - X - C a` is always separable in characteristic `p`. -/
  separable : (artinSchreierPoly p a).Separable
  /-- Any root `r` yields the complete linear factorization over `K`. -/
  eq_prod_of_root : ∀ r : K, r ^ p - r = a →
    artinSchreierPoly p a =
      ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K)))
  /-- The `p` shifts `r + j` (`j < p`) are pairwise distinct. -/
  roots_injective : ∀ r : K, ∀ i j : Fin p, r + (i.val : K) = r + (j.val : K) → i = j
  /-- `X ^ p - X - C a` is irreducible iff `a` is not of the form `r ^ p - r` in `K`. -/
  irreducible_iff : Irreducible (artinSchreierPoly p a) ↔ ∀ r : K, r ^ p - r ≠ a
  /-- When irreducible, the splitting field is cyclic Galois of degree `p`. -/
  isCyclicSplittingField : Irreducible (artinSchreierPoly p a) →
    IsCyclicSplittingField K (artinSchreierPoly p a) p

private theorem artinSchreierPoly_natDegree {K : Type u} [Field K] {p : ℕ} (hp : 2 ≤ p) (a : K) :
    (artinSchreierPoly p a).natDegree = p := by
  unfold artinSchreierPoly
  have h1 : 1 ≠ p := by omega
  have h0 : p ≠ 0 := by omega
  compute_degree!
  · simp [Ne.symm h1, h0]
  · omega

private theorem artinSchreierPoly_monic {K : Type u} [Field K] {p : ℕ} (hp : 2 ≤ p) (a : K) :
    (artinSchreierPoly p a).Monic := by
  unfold artinSchreierPoly
  have h1 : 1 ≤ p := by omega
  have h2 : ¬ p ≤ 1 := by omega
  monicity!
  simp [h1, h2]

private theorem artinSchreierPoly_separable {K : Type u} [Field K] {p : ℕ} [CharP K p] (a : K) :
    (artinSchreierPoly p a).Separable := by
  rw [Polynomial.Separable]
  have hderiv : (artinSchreierPoly p a).derivative = -1 := by
    unfold artinSchreierPoly
    rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, CharP.cast_eq_zero K p,
      Polynomial.C_0, zero_mul, zero_sub, sub_zero]
  rw [hderiv]
  exact ⟨0, -1, by ring⟩

section ArtinSchreierHelpers

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem artinSchreierPoly_eq_prod {a r : K} (hr : r ^ p - r = a) :
    artinSchreierPoly p a =
      ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K))) := by
  have hp : p.Prime := Fact.out
  have hmon1 : (artinSchreierPoly p a).Monic := artinSchreierPoly_monic hp.two_le a
  have hmon2 : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdeg2 :
      (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K)))).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hroot : ∀ j ∈ Finset.range p, (artinSchreierPoly p a).IsRoot (r + (j : K)) := by
    intro j _
    have hj_pow : (j : K) ^ p = (j : K) := map_natCast (frobenius K p) j
    rw [Polynomial.IsRoot, eval_artinSchreierPoly, add_pow_char, hj_pow, ← hr]
    ring
  have hdvd : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K)))) ∣
      artinSchreierPoly p a := by
    refine Finset.prod_dvd_of_coprime ?_ fun j hj => Polynomial.dvd_iff_isRoot.mpr (hroot j hj)
    intro i hi j hj hne
    refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ fun h0 => ?_)
    exact hne (CharP.natCast_injOn_Iio K p (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (add_left_cancel (sub_eq_zero.mp h0)))
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd
    ((artinSchreierPoly_natDegree hp.two_le a).trans hdeg2.symm).le

private theorem exists_root_artinSchreier_splittingField (a : K) :
    ∃ α : (artinSchreierPoly p a).SplittingField,
      α ^ p - α = algebraMap K (artinSchreierPoly p a).SplittingField a ∧
      (artinSchreierPoly p a).map (algebraMap K (artinSchreierPoly p a).SplittingField) =
        ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (α + (j : _))) := by
  have hp : p.Prime := Fact.out
  let S := (artinSchreierPoly p a).SplittingField
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hsplit : ((artinSchreierPoly p a).map (algebraMap K S)).Splits :=
    Polynomial.SplittingField.splits _
  have hdeg_pos : ((artinSchreierPoly p a).map (algebraMap K S)).degree ≠ 0 := by
    rw [Polynomial.degree_map,
      Polynomial.degree_eq_natDegree (artinSchreierPoly_monic hp.two_le a).ne_zero,
      artinSchreierPoly_natDegree hp.two_le a]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  let α : S := Polynomial.rootOfSplits hsplit hdeg_pos
  have hα_eq : α ^ p - α = algebraMap K S a := by
    have hr : ((artinSchreierPoly p a).map (algebraMap K S)).eval α = 0 :=
      Polynomial.eval_rootOfSplits hsplit hdeg_pos
    rw [map_artinSchreierPoly, eval_artinSchreierPoly, sub_eq_zero] at hr
    exact hr
  refine ⟨α, hα_eq, ?_⟩
  rw [map_artinSchreierPoly]
  exact artinSchreierPoly_eq_prod hα_eq

private theorem irreducible_artinSchreierPoly_iff (a : K) :
    Irreducible (artinSchreierPoly p a) ↔ ∀ r : K, r ^ p - r ≠ a := by
  have hp : p.Prime := Fact.out
  have hmon : (artinSchreierPoly p a).Monic := artinSchreierPoly_monic hp.two_le a
  have hdeg : (artinSchreierPoly p a).natDegree = p := artinSchreierPoly_natDegree hp.two_le a
  have hdeg2 : 2 ≤ (artinSchreierPoly p a).natDegree := by
    rw [hdeg]
    exact hp.two_le
  constructor
  · intro hirr r hr
    exact hirr.not_isRoot_of_natDegree_ne_one (by omega) (x := r) (by simp [Polynomial.IsRoot, hr])
  · intro hno
    by_contra hnot
    -- Extract a proper monic divisor `g₁` of degree `1 ≤ k < p` and pass to the splitting field.
    obtain ⟨g₁, hg₁_mon, hg₁_dvd, hk1, hk_lt⟩ :=
      exists_monic_dvd_of_not_irreducible hdeg2 hnot
    rw [hdeg] at hk_lt
    set k := g₁.natDegree
    let S := (artinSchreierPoly p a).SplittingField
    obtain ⟨α, hα_eq, hprod_S⟩ := exists_root_artinSchreier_splittingField a
    obtain ⟨hg₁_splits, hroots_card⟩ :=
      splits_and_card_roots_map_of_dvd_monic hmon (Polynomial.SplittingField.splits _) hg₁_dvd
    have hg₁_mon_S : (g₁.map (algebraMap K S)).Monic := hg₁_mon.map _
    -- Every root of `g₁` has the form `α + j`, so the root sum is `k * α + s ∈ K`.
    have hroot_form : ∀ r ∈ (g₁.map (algebraMap K S)).roots, ∃ j : ℕ, r = α + (j : S) := by
      intro r hr
      have hrt : (g₁.map (algebraMap K S)).IsRoot r :=
        (Polynomial.mem_roots hg₁_mon_S.ne_zero).mp hr
      obtain ⟨c, hc⟩ := Polynomial.map_dvd (algebraMap K S) hg₁_dvd
      obtain ⟨j, _, hj⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero <| by
        rw [← hprod_S, hc, Polynomial.eval_mul, hrt, zero_mul]
      exact ⟨j, hj⟩
    have hsum_roots : (g₁.map (algebraMap K S)).roots.sum =
        algebraMap K S (-g₁.coeff (k - 1)) := by
      have hnext := hg₁_splits.nextCoeff_eq_neg_sum_roots_of_monic hg₁_mon_S
      have hdeg_pos : 0 < (g₁.map (algebraMap K S)).natDegree := by
        rw [Polynomial.natDegree_map]
        omega
      have hnc : (g₁.map (algebraMap K S)).nextCoeff = algebraMap K S (g₁.coeff (k - 1)) := by
        rw [Polynomial.nextCoeff_of_natDegree_pos hdeg_pos,
          Polynomial.natDegree_map, Polynomial.coeff_map]
      rw [hnc] at hnext
      rw [map_neg]
      linear_combination hnext
    have hms : ∀ m : Multiset S, (∀ r ∈ m, ∃ j : ℕ, r = α + (j : S)) →
        ∃ s : ℕ, m.sum = (m.card : S) * α + (s : S) := by
      intro m
      induction m using Multiset.induction_on with
      | empty =>
        intro _
        exact ⟨0, by simp⟩
      | cons r m ih =>
        intro hmem
        obtain ⟨j, rfl⟩ := hmem r (Multiset.mem_cons_self r m)
        obtain ⟨s, hs⟩ := ih fun x hx => hmem x (Multiset.mem_cons_of_mem hx)
        refine ⟨j + s, ?_⟩
        rw [Multiset.sum_cons, hs, Multiset.card_cons]
        push_cast
        ring
    obtain ⟨s, hs⟩ := hms (g₁.map (algebraMap K S)).roots hroot_form
    rw [hroots_card] at hs
    -- Since `1 ≤ k < p`, `k ≠ 0` in `K`, forcing `α ∈ K` and contradicting `hno`.
    have hkK_ne : (k : K) ≠ 0 := fun h0 => by
      have hle := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p k).mp h0)
      omega
    set rK : K := (k : K)⁻¹ * (-g₁.coeff (k - 1) - (s : K))
    have hα_inK : α = algebraMap K S rK := by
      have hkS_ne : (k : S) ≠ 0 := by
        simpa only [map_natCast] using (map_ne_zero (algebraMap K S)).mpr hkK_ne
      dsimp only [rK]
      rw [map_mul, map_inv₀, map_natCast, map_sub, map_natCast, ← hsum_roots, hs,
        add_sub_cancel_right, inv_mul_cancel_left₀ hkS_ne]
    refine hno rK ?_
    apply (algebraMap K S).injective
    rw [map_sub, map_pow, ← hα_inK, hα_eq]

private theorem isCyclicSplittingField_artinSchreierPoly {a : K}
    (hirr : Irreducible (artinSchreierPoly p a)) :
    IsCyclicSplittingField K (artinSchreierPoly p a) p := by
  have hp : p.Prime := Fact.out
  have hsep : (artinSchreierPoly p a).Separable := artinSchreierPoly_separable a
  have hmon : (artinSchreierPoly p a).Monic := artinSchreierPoly_monic hp.two_le a
  have hdeg : (artinSchreierPoly p a).natDegree = p := artinSchreierPoly_natDegree hp.two_le a
  let S := (artinSchreierPoly p a).SplittingField
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hGal : IsGalois K S := IsGalois.of_separable_splitting_field hsep
  obtain ⟨α, hα_eq, hprod_S⟩ := exists_root_artinSchreier_splittingField a
  -- Show `S = K(α)` and `[S : K] = p`.
  have hmin : minpoly K α = artinSchreierPoly p a := by
    symm
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ hmon
    rw [aeval_artinSchreierPoly, sub_eq_zero]
    exact hα_eq
  have hadj : IntermediateField.adjoin K ({α} : Set S) = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α),
      eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet (K := K) (f := artinSchreierPoly p a)]
    apply Algebra.adjoin_le
    intro r hr
    rw [Polynomial.mem_rootSet_of_ne hmon.ne_zero, Polynomial.aeval_def, ← Polynomial.eval_map,
      hprod_S] at hr
    obtain ⟨j, _, hj⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero hr
    rw [hj]
    exact add_mem (Algebra.subset_adjoin (Set.mem_singleton α)) (natCast_mem _ j)
  have hfin : Module.finrank K S = p := by
    rw [finrank_eq_natDegree_minpoly_of_adjoin_top hadj, hmin, hdeg]
  -- Construct the translation isomorphism `ψ : Gal(S / K) ≃* Multiplicative (ZMod p)`.
  have hshift_ex : ∀ σ : S ≃ₐ[K] S, ∃ j : ZMod p, σ α = α + (j.val : S) := by
    intro σ
    have h1 : (σ α) ^ p - σ α = algebraMap K S a := by
      rw [← map_pow, ← map_sub, hα_eq, σ.commutes]
    obtain ⟨j, hj_mem, hj⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero (x := σ α) <| by
      rw [← hprod_S, map_artinSchreierPoly, eval_artinSchreierPoly, h1, sub_self]
    exact ⟨(j : ZMod p), by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj_mem), hj]⟩
  let ψ_fun : (S ≃ₐ[K] S) → ZMod p := fun σ => (hshift_ex σ).choose
  have hψ_spec : ∀ σ : S ≃ₐ[K] S, σ α = α + ZMod.castHom (dvd_rfl : p ∣ p) S (ψ_fun σ) :=
    fun σ => by simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using (hshift_ex σ).choose_spec
  let ψ : (S ≃ₐ[K] S) →* Multiplicative (ZMod p) :=
    { toFun := fun σ => Multiplicative.ofAdd (ψ_fun σ)
      map_one' := by
        change Multiplicative.ofAdd (ψ_fun 1) = Multiplicative.ofAdd 0
        congr 1
        apply (ZMod.castHom (dvd_rfl : p ∣ p) S).injective
        have h1 := hψ_spec 1
        rw [AlgEquiv.one_apply] at h1
        rw [map_zero]
        linear_combination -h1
      map_mul' := fun σ τ => by
        change Multiplicative.ofAdd (ψ_fun (σ * τ)) = Multiplicative.ofAdd (ψ_fun σ + ψ_fun τ)
        congr 1
        apply (ZMod.castHom (dvd_rfl : p ∣ p) S).injective
        have h1 := hψ_spec (σ * τ)
        have hfix : σ (ZMod.castHom (dvd_rfl : p ∣ p) S (ψ_fun τ)) =
            ZMod.castHom (dvd_rfl : p ∣ p) S (ψ_fun τ) := by
          simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using map_natCast σ (ψ_fun τ).val
        rw [AlgEquiv.mul_apply, hψ_spec τ, map_add, hψ_spec σ, hfix] at h1
        rw [map_add]
        linear_combination -h1 }
  have hψ_inj : Function.Injective ψ := fun σ τ hst => by
    have hjeq : ψ_fun σ = ψ_fun τ := Multiplicative.ofAdd.injective hst
    exact algEquiv_eq_of_eq_on_adjoin_singleton hadj (by rw [hψ_spec σ, hψ_spec τ, hjeq])
  have hcard_eq : Nat.card (S ≃ₐ[K] S) = Nat.card (Multiplicative (ZMod p)) := by
    rw [IsGalois.card_aut_eq_finrank, hfin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨hGal, hfin, ⟨MulEquiv.ofBijective ψ (hψ_inj.bijective_of_nat_card_le hcard_eq.ge)⟩⟩

end ArtinSchreierHelpers

/-- **Artin–Schreier Dichotomy (`char K = p`):** separability, complete linear factorization
into `p` distinct roots, irreducibility `iff` (`∀ r : K, r ^ p - r ≠ a`), and cyclic degree-`p`
splitting field `Gal ≃* Multiplicative (ZMod p)`. -/
theorem artinSchreierPoly_dichotomy {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (a : K) :
    ArtinSchreierDichotomy p a :=
  { separable := artinSchreierPoly_separable a
    eq_prod_of_root := fun _ hr => artinSchreierPoly_eq_prod hr
    roots_injective := fun _ i j heq =>
      Fin.ext (CharP.natCast_injOn_Iio K p i.isLt j.isLt (add_left_cancel heq))
    irreducible_iff := irreducible_artinSchreierPoly_iff a
    isCyclicSplittingField := isCyclicSplittingField_artinSchreierPoly }

/-- **Artin–Schreier Cyclic Classification (`iff`, `char K = p`):** a finite extension `L / K`
in characteristic `p` is Galois of prime degree `p` iff `L = K(α)` where `α ^ p - α = a ∈ K`
and `artinSchreierPoly p a` is irreducible. -/
theorem artin_schreier_cyclic_iff {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {p : ℕ} [Fact p.Prime] [CharP K p] :
    (IsGalois K L ∧ Module.finrank K L = p) ↔
      ∃ (a : K) (α : L),
        Irreducible (artinSchreierPoly p a) ∧
        α ^ p - α = algebraMap K L a ∧
        IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
  have hp : p.Prime := Fact.out
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  constructor
  · rintro ⟨hGal, hfin⟩
    -- Extract a cyclic generator `σ` and apply additive Hilbert 90 to `1` (trace `p = 0`).
    have hcard : Nat.card (L ≃ₐ[K] L) = p := by rw [IsGalois.card_aut_eq_finrank, hfin]
    have : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
    obtain ⟨σ, hσ_gen, hσ_pow, hσ_ord⟩ := nat_card_aut_eq_orderOf_gen (K := K) (L := L)
    rw [hfin] at hσ_pow hσ_ord
    have htr : ∑ j ∈ Finset.range p, (σ ^ j) (1 : L) = 0 := by
      have h1 : ∀ j ∈ Finset.range p, (σ ^ j) (1 : L) = 1 := fun _ _ => map_one _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        CharP.cast_eq_zero L p]
    obtain ⟨α, hα_eq⟩ := (hilbert_theorem_90_add_iff σ hp.one_le hσ_pow hσ_ord 1).mp htr
    have hσα : σ α = α + 1 := by linear_combination -hα_eq
    have hσ_pow_α : ∀ j : ℕ, (σ ^ j) α = α + (j : L) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, hσα, map_natCast]
        push_cast
        ring
    -- Show `α ^ p - α` is fixed by `Gal(L / K)`, so it lies in `K`, and `K(α) = L`.
    have hfix_as : ∀ τ : L ≃ₐ[K] L, τ (α ^ p - α) = α ^ p - α := by
      intro τ
      obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ_gen τ)
      have hk_pow : (k : L) ^ p = (k : L) := map_natCast (frobenius L p) k
      rw [map_sub, map_pow, hσ_pow_α k, add_pow_char, hk_pow]
      ring
    obtain ⟨a, ha⟩ :=
      (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (α ^ p - α)).mpr hfix_as
    have hadj : IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
      have hfix_bot :
          IntermediateField.fixingSubgroup (IntermediateField.adjoin K ({α} : Set L)) = ⊥ := by
        rw [eq_bot_iff]
        intro τ hτ
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ_gen τ)
        have hfixα : (σ ^ k) α = α := hτ ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
        rw [hσ_pow_α k] at hfixα
        have hk0 : (k : L) = 0 := by linear_combination hfixα
        obtain ⟨t, ht⟩ := (CharP.cast_eq_zero_iff L p k).mp hk0
        dsimp only
        rw [Subgroup.mem_bot, ht, pow_mul, hσ_pow, one_pow]
      rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K ({α} : Set L)),
        hfix_bot, IntermediateField.fixedField_bot]
    -- Show `X ^ p - X - C a` has no root in `K` (otherwise `σ` would fix `α - r`).
    have hirr : Irreducible (artinSchreierPoly p a) := by
      rw [(artinSchreierPoly_dichotomy a).irreducible_iff]
      intro r hr
      have hrt : (α - algebraMap K L r) ^ p - (α - algebraMap K L r) = 0 := by
        rw [sub_pow_char, ← map_pow]
        have hr' : algebraMap K L (r ^ p) - algebraMap K L r = algebraMap K L a := by
          rw [← map_sub, hr]
        linear_combination ha.symm - hr'
      have hfix_y : σ (α - algebraMap K L r) = α - algebraMap K L r := by
        have hy_prod : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (0 + (j : L)))).eval
            (α - algebraMap K L r) = 0 := by
          rw [← artinSchreierPoly_eq_prod (a := (0 : L)) (r := 0) (by simp [zero_pow hp.ne_zero])]
          simp [hrt]
        obtain ⟨j, _, hj⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero hy_prod
        rw [hj, zero_add, map_natCast]
      rw [map_sub, σ.commutes, hσα] at hfix_y
      exact one_ne_zero (by linear_combination hfix_y : (1 : L) = 0)
    exact ⟨a, α, hirr, ha.symm, hadj⟩
  · rintro ⟨a, α, hirr, hα, hadj⟩
    have hmon : (artinSchreierPoly p a).Monic := artinSchreierPoly_monic hp.two_le a
    have hmin : minpoly K α = artinSchreierPoly p a := by
      symm
      refine minpoly.eq_of_irreducible_of_monic hirr ?_ hmon
      rw [aeval_artinSchreierPoly, hα, sub_self]
    have hfin : Module.finrank K L = p := by
      rw [finrank_eq_natDegree_minpoly_of_adjoin_top hadj, hmin,
        artinSchreierPoly_natDegree hp.two_le a]
    have hsplit : ((artinSchreierPoly p a).map (algebraMap K L)).Splits := by
      rw [map_artinSchreierPoly, artinSchreierPoly_eq_prod hα]
      exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
    have : (artinSchreierPoly p a).IsSplittingField K L := by
      refine ⟨hsplit, ?_⟩
      rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hadj,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α)]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, Polynomial.mem_rootSet_of_ne hmon.ne_zero,
        aeval_artinSchreierPoly, hα, sub_self]
    exact ⟨IsGalois.of_separable_splitting_field (artinSchreierPoly_separable a), hfin⟩

end Cslib.FieldTheory.AbelRuffiniAndGalois
