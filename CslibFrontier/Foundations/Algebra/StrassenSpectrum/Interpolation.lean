/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.StrassenSpectrum.Extension
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.BigOperators.Field

/-!
# `A`-Cover Property, Spectral Interpolation, Contractibility, and Asymptotic Rank/Subrank

This module formalizes the `A`-cover property for finite tuples of spectral points, Lemma 2.9 on
weighted geometric averages, all six parts of Theorem 2.10 on continuous and jointly continuous
spectral interpolation, Corollaries 2.11–2.13 (path-connectedness, closed-interval evaluation
images, contractibility, and log-convexity), and Section 2.5 on asymptotic rank, subrank, and path
log-convexity, following Sections 2.3–2.5 (pp. 16–20) of [VranaZuiddam2026].

## Main definitions

* `Cslib.Algebra.StrassenSpectrum.HasACoverProperty`, `Cslib.Algebra.StrassenSpectrum.geomAvg`:
  the `A`-cover property for finite tuples of spectral points and weighted geometric averages
  (Section 2.3, Definition 2.7, pp. 16–17).
* `Cslib.Algebra.StrassenSpectrum.spectralInterp`, `Cslib.Algebra.StrassenSpectrum.contractionMap`,
  `Cslib.Algebra.StrassenSpectrum.restrictAHomeomorph`,
  `Cslib.Algebra.StrassenSpectrum.evalTuple`, `Cslib.Algebra.StrassenSpectrum.evalImage`:
  spectral interpolation paths, continuous contraction of the asymptotic spectrum, restriction
  homeomorphism onto `A → ℝ`, and evaluation images (Section 2.4, pp. 17–19).
* `Cslib.Algebra.StrassenSpectrum.subrank`, `Cslib.Algebra.StrassenSpectrum.rank`,
  `Cslib.Algebra.StrassenSpectrum.asymptoticSubrank`,
  `Cslib.Algebra.StrassenSpectrum.asymptoticRank`: rank, subrank, and their asymptotic Fekete
  limits (Section 2.5, pp. 19–20).

## Main results

* `Cslib.Algebra.StrassenSpectrum.isAGood_geomAvg_of_hasACoverProperty`: Lemma 2.9 (p. 17).
* `Cslib.Algebra.StrassenSpectrum.spectralInterp_zero`,
  `Cslib.Algebra.StrassenSpectrum.spectralInterp_one`,
  `Cslib.Algebra.StrassenSpectrum.spectralInterp_on_A`,
  `Cslib.Algebra.StrassenSpectrum.continuous_spectralInterp`,
  `Cslib.Algebra.StrassenSpectrum.continuous_spectralInterp_joint`: all six parts of Theorem 2.10
  (Section 2.4, pp. 17–18; Theorem 2.10, p. 18).
* `Cslib.Algebra.StrassenSpectrum.isPathConnected_evalTuple`,
  `Cslib.Algebra.StrassenSpectrum.evalImage_eq_Icc`,
  `Cslib.Algebra.StrassenSpectrum.contractibleSpace_spectralPoint`,
  `Cslib.Algebra.StrassenSpectrum.convex_log_evalA`: Corollaries 2.11–2.13 (pp. 18–19).
* `Cslib.Algebra.StrassenSpectrum.tendsto_rank_rpow`,
  `Cslib.Algebra.StrassenSpectrum.tendsto_subrank_rpow`,
  `Cslib.Algebra.StrassenSpectrum.asymptoticSubrank_le_spectralPoint_le_asymptoticRank`,
  `Cslib.Algebra.StrassenSpectrum.log_spectralInterp_convexOn`,
  `Cslib.Algebra.StrassenSpectrum.spectralInterp_le_geomAvg`: Section 2.5 (pp. 19–20).

## References

* [VranaZuiddam2026]: P. Vrana and J. Zuiddam, *The asymptotic spectrum of tensors is connected*,
  arXiv:2611.34664v1 (2026), Sections 2.3–2.5, pp. 16–20.
* [Strassen1988]: V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384
  (1988), 102–152 (secondary citation via [VranaZuiddam2026]).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators unitInterval

namespace Cslib.Algebra.StrassenSpectrum

/-! ### Section 5: `A`-Cover Property and Weighted Geometric Averages (Lemma 2.9) -/

section CoverProperty

variable {S : Type*} [StrassenSemiring S]

/-- A tuple of spectral points `g : Fin r → SpectralPoint S` has the **`A`-cover property**
([VranaZuiddam2026], Definition 2.7, p. 17) if for every `a ∈ A` there is a subexponential
sequence `1 ≤ κ n` (`(κ n)^{1/n} → 1`) such that `a^n ≤ ∑ s_i` implies
`(κ n)⁻¹ ≤ ∑ g_i(s_i) / g_i(a)^n`. -/
@[expose] def HasACoverProperty (A : Set S) {r : ℕ} (g : Fin r → SpectralPoint S) : Prop :=
  ∀ a ∈ A, ∃ κ : ℕ → ℝ, (∀ n, 1 ≤ κ n) ∧
    Tendsto (fun n : ℕ => (κ n) ^ (n : ℝ)⁻¹) atTop (𝓝 1) ∧
    ∀ (n : ℕ) (s : Fin r → S), a ^ n ≤ ∑ i, s i → (κ n)⁻¹ ≤ ∑ i, g i (s i) / g i a ^ n

/-- Probability simplex `P(Fin r)` of nonnegative weights summing to `1`. -/
@[expose] def IsProbSimplex {r : ℕ} (θ : Fin r → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1

/-- Weighted geometric average `w_θ(s) := ∏_i g_i(s)^{θ_i}` ([VranaZuiddam2026], Section 2.3,
p. 16). -/
@[expose] def geomAvg {r : ℕ} (g : Fin r → SpectralPoint S) (θ : Fin r → ℝ) (s : S) : ℝ :=
  ∏ i, g i s ^ θ i

/-- A constant tuple of copies of the same spectral point always satisfies the `A`-cover property
with `κ ≡ 1` ([VranaZuiddam2026], Section 2.3, p. 17). -/
theorem hasACoverProperty_const {A : Set S} (hA : ∀ a ∈ A, a ≠ 0) {r : ℕ} (f : SpectralPoint S) :
    HasACoverProperty A (fun _ : Fin r => f) := by
  intro a ha
  refine ⟨fun _ => 1, fun _ => le_refl 1, ?_, fun n s hs => ?_⟩
  · simpa only [Real.one_rpow] using tendsto_const_nhds
  · have hfa : 0 < f a ^ n := pow_pos (f.pos_of_ne_zero (hA a ha)) n
    rw [inv_one, ← Finset.sum_div, one_le_div hfa, ← f.map_sum, ← f.map_pow]
    exact f.monotone hs

/-- Nonnegativity of weighted geometric averages. -/
theorem geomAvg_nonneg {r : ℕ} (g : Fin r → SpectralPoint S) (θ : Fin r → ℝ) (s : S) :
    0 ≤ geomAvg g θ s :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg ((g i).nonneg s) (θ i)

/-- Strict positivity of weighted geometric averages at nonzero elements. -/
theorem geomAvg_pos_of_ne_zero {r : ℕ} (g : Fin r → SpectralPoint S) (θ : Fin r → ℝ)
    {s : S} (hs : s ≠ 0) : 0 < geomAvg g θ s :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos ((g i).pos_of_ne_zero hs) (θ i)

/-- Multiplicativity of weighted geometric averages. -/
@[simp, scoped grind =]
theorem geomAvg_mul {r : ℕ} (g : Fin r → SpectralPoint S) (θ : Fin r → ℝ) (s t : S) :
    geomAvg g θ (s * t) = geomAvg g θ s * geomAvg g θ t := by
  unfold geomAvg
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [SpectralPoint.map_mul, Real.mul_rpow ((g i).nonneg s) ((g i).nonneg t)]

/-- Normalization of weighted geometric averages on positive natural numbers. -/
@[simp, scoped grind =]
theorem geomAvg_natCast {r : ℕ} (g : Fin r → SpectralPoint S) {θ : Fin r → ℝ}
    (hθ : IsProbSimplex θ) {m : ℕ} (hm : 1 ≤ m) :
    geomAvg g θ (m : S) = (m : ℝ) := by
  unfold geomAvg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  simp only [SpectralPoint.map_natCast]
  rw [← Real.rpow_sum_of_pos hm_pos, hθ.2, Real.rpow_one]

/-- Product of weighted geometric averages over a finite index set. -/
theorem geomAvg_prod {r : ℕ} (g : Fin r → SpectralPoint S) {θ : Fin r → ℝ}
    (hθ : IsProbSimplex θ) {ι : Type*} (J : Finset ι) (f : ι → S) :
    geomAvg g θ (∏ i ∈ J, f i) = ∏ i ∈ J, geomAvg g θ (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      have h1 := geomAvg_natCast g hθ (le_refl 1)
      simpa only [Finset.prod_empty, Nat.cast_one] using h1
  | @insert a J ha ih => simp only [Finset.prod_insert ha, geomAvg_mul, ih]

private theorem list_map_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M] (f : α → M) :
    ∀ l : List α, (l.map f).sum = ∑ j : Fin l.length, f l[j]
  | [] => by simp only [List.map_nil, List.sum_nil, List.length_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, list_map_sum_eq_fin_sum f l]

private theorem min_ratio_le_geomAvg {r : ℕ} (g : Fin r → SpectralPoint S)
    {θ : Fin r → ℝ} (hθ : IsProbSimplex θ) {a x : S} (ha : a ≠ 0) (n : ℕ)
    {i₀ : Fin r} (hmin : ∀ i : Fin r, g i₀ x / g i₀ a ^ n ≤ g i x / g i a ^ n) :
    g i₀ x / g i₀ a ^ n ≤ geomAvg g θ x / geomAvg g θ a ^ n := by
  have hwa_pos : 0 < geomAvg g θ a := geomAvg_pos_of_ne_zero g θ ha
  have hnn : 0 ≤ g i₀ x / g i₀ a ^ n :=
    div_nonneg ((g i₀).nonneg x) (pow_nonneg ((g i₀).nonneg a) n)
  by_cases hm0 : g i₀ x / g i₀ a ^ n = 0
  · rw [hm0]
    exact div_nonneg (geomAvg_nonneg g θ x) (pow_nonneg hwa_pos.le n)
  · have hm_pos : 0 < g i₀ x / g i₀ a ^ n := lt_of_le_of_ne hnn (Ne.symm hm0)
    calc g i₀ x / g i₀ a ^ n
        = (g i₀ x / g i₀ a ^ n) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (g i₀ x / g i₀ a ^ n) ^ (∑ i : Fin r, θ i) := by rw [hθ.2]
      _ = ∏ i : Fin r, (g i₀ x / g i₀ a ^ n) ^ θ i :=
          Real.rpow_sum_of_pos hm_pos θ Finset.univ
      _ ≤ ∏ i : Fin r, (g i x / g i a ^ n) ^ θ i :=
          Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg hm_pos.le (θ i))
            (fun i _ => Real.rpow_le_rpow hm_pos.le (hmin i) (hθ.1 i))
      _ = (∏ i : Fin r, g i x ^ θ i) / ∏ i : Fin r, (g i a ^ n) ^ θ i := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ =>
            Real.div_rpow ((g i).nonneg x) (pow_nonneg ((g i).nonneg a) n) (θ i)
      _ = geomAvg g θ x / geomAvg g θ a ^ n := by
          congr 1
          rw [geomAvg, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ => by
            rw [← Real.rpow_natCast (g i a) n, ← Real.rpow_mul ((g i).nonneg a), mul_comm,
              Real.rpow_mul ((g i).nonneg a), Real.rpow_natCast]

/-- Lemma 2.9 of [VranaZuiddam2026] (p. 17): if `g₁, ..., g_r ∈ Δ(S)` have the `A`-cover
property, then every weighted geometric average `w_θ` (`θ ∈ P([r])`) is `A`-good. -/
theorem isAGood_geomAvg_of_hasACoverProperty {A : Set S} (hA : ∀ a ∈ A, a ≠ 0)
    {r : ℕ} {g : Fin r → SpectralPoint S} (hcov : HasACoverProperty A g)
    {θ : Fin r → ℝ} (hθ : IsProbSimplex θ) : IsAGood A (geomAvg g θ) := by
  refine ⟨fun a _ => geomAvg_nonneg g θ a, fun a _ b _ => geomAvg_mul g θ a b,
    fun m hm => geomAvg_natCast g hθ hm, ?_⟩
  intro a ha l _ hal
  have hruniv : (Finset.univ : Finset (Fin r)).Nonempty := by
    by_contra hempty
    have hsum0 := hθ.2
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum0
    exact zero_ne_one hsum0
  obtain ⟨κ, hκ1, hκlim, hκcov⟩ := hcov a ha
  set q := l.length
  let u : Fin q → S := fun j => l[j]
  have hl_sum : l.sum = ∑ j : Fin q, u j := by
    simpa only [List.map_id, id_eq] using list_map_sum_eq_fin_sum (id : S → S) l
  have hlw_sum : (l.map (geomAvg g θ)).sum = ∑ j : Fin q, geomAvg g θ (u j) :=
    list_map_sum_eq_fin_sum (geomAvg g θ) l
  have hwa_pos : 0 < geomAvg g θ a := geomAvg_pos_of_ne_zero g θ (hA a ha)
  have hsum_nn : 0 ≤ ∑ j : Fin q, geomAvg g θ (u j) :=
    Finset.sum_nonneg fun j _ => geomAvg_nonneg g θ (u j)
  have hhi : Tendsto (fun n : ℕ => (κ n) ^ (n : ℝ)⁻¹ * ∑ j : Fin q, geomAvg g θ (u j))
      atTop (𝓝 (∑ j : Fin q, geomAvg g θ (u j))) := by
    simpa only [one_mul] using hκlim.mul tendsto_const_nhds
  rw [hlw_sum]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hhi
    ((eventually_ge_atTop 1).mono fun n hn => ?_)
  let aJ : (Fin n → Fin q) → S := fun J => ∏ k : Fin n, u (J k)
  let ratio : (Fin n → Fin q) → Fin r → ℝ := fun J i => g i (aJ J) / g i a ^ n
  have hex_min : ∀ J : Fin n → Fin q, ∃ i : Fin r, ∀ i' : Fin r, ratio J i ≤ ratio J i' :=
    fun J => by
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (ratio J) hruniv
      exact ⟨i, fun i' => hi i' (Finset.mem_univ i')⟩
  let iJ : (Fin n → Fin q) → Fin r := fun J => (hex_min J).choose
  let b : Fin r → S := fun i => ∑ J ∈ Finset.univ.filter (fun J => iJ J = i), aJ J
  have hpow_le : a ^ n ≤ ∑ i : Fin r, b i := by
    have h1 : a ^ n ≤ (∑ j : Fin q, u j) ^ n := hl_sum ▸ StrassenSemiring.pow_le_pow_left hal n
    have h3 : ∑ J : Fin n → Fin q, aJ J = ∑ i : Fin r, b i :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) aJ).symm
    rwa [Fintype.sum_pow u n, h3] at h1
  have hrewrite : ∑ i : Fin r, g i (b i) / g i a ^ n = ∑ J : Fin n → Fin q, ratio J (iJ J) := by
    have hinner : ∀ i : Fin r, g i (b i) / g i a ^ n =
        ∑ J ∈ Finset.univ.filter (fun J => iJ J = i), ratio J (iJ J) := fun i => by
      simp only [b, SpectralPoint.map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [(Finset.mem_filter.mp hJ).2]
    simp_rw [hinner]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun J => ratio J (iJ J))
  have hsum_w : ∑ J : Fin n → Fin q, geomAvg g θ (aJ J) / geomAvg g θ a ^ n =
      (∑ j : Fin q, geomAvg g θ (u j)) ^ n / geomAvg g θ a ^ n := by
    rw [← Finset.sum_div, Fintype.sum_pow]
    congr 1
    exact Finset.sum_congr rfl fun J _ => geomAvg_prod g hθ Finset.univ (fun k => u (J k))
  have hmain : (κ n)⁻¹ ≤ (∑ j : Fin q, geomAvg g θ (u j)) ^ n / geomAvg g θ a ^ n := by
    calc (κ n)⁻¹ ≤ ∑ i : Fin r, g i (b i) / g i a ^ n := hκcov n b hpow_le
      _ = ∑ J : Fin n → Fin q, ratio J (iJ J) := hrewrite
      _ ≤ ∑ J : Fin n → Fin q, geomAvg g θ (aJ J) / geomAvg g θ a ^ n :=
          Finset.sum_le_sum fun J _ =>
            min_ratio_le_geomAvg g hθ (hA a ha) n (hex_min J).choose_spec
      _ = (∑ j : Fin q, geomAvg g θ (u j)) ^ n / geomAvg g θ a ^ n := hsum_w
  have hκpos : 0 < κ n := lt_of_lt_of_le zero_lt_one (hκ1 n)
  have hpow_bound : geomAvg g θ a ^ n ≤ κ n * (∑ j : Fin q, geomAvg g θ (u j)) ^ n := by
    have h2 := (div_le_div_iff₀ hκpos (pow_pos hwa_pos n)).mp (one_div (κ n) ▸ hmain)
    linarith
  have hr := Real.rpow_le_rpow (pow_nonneg hwa_pos.le n) hpow_bound
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  rwa [Real.pow_rpow_inv_natCast hwa_pos.le (by omega),
    Real.mul_rpow hκpos.le (pow_nonneg hsum_nn n),
    Real.pow_rpow_inv_natCast hsum_nn (by omega)] at hr

/-- Pairwise weighted geometric mean `w_t(s) := f₀(s)^{1 - t} * f₁(s)^t`
([VranaZuiddam2026], Section 2.4, p. 17). -/
@[expose] def pairWeight (f₀ f₁ : SpectralPoint S) (t : ℝ) (s : S) : ℝ :=
  f₀ s ^ (1 - t) * f₁ s ^ t

/-- `pairWeight` coincides with `geomAvg` for the 2-tuple `![f₀, f₁]` and weight `![1 - t, t]`. -/
@[simp, scoped grind =]
theorem pairWeight_eq_geomAvg (f₀ f₁ : SpectralPoint S) (t : ℝ) (s : S) :
    pairWeight f₀ f₁ t s = geomAvg ![f₀, f₁] ![1 - t, t] s := by
  simp only [pairWeight, geomAvg, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- For `t ∈ [0, 1]`, `![1 - t, t]` lies in the 2-point probability simplex. -/
theorem isProbSimplex_pair {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbSimplex ![1 - t, t] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact sub_nonneg.mpr ht.2
    · exact ht.1
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel]

/-- For a pair `(f₀, f₁)` with the `A`-cover property and `t ∈ [0, 1]`, `pairWeight f₀ f₁ t` is
`A`-good. -/
theorem isAGood_pairWeight {A : Set S} (hA : ∀ a ∈ A, a ≠ 0)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsAGood A (pairWeight f₀ f₁ t) := by
  have h := isAGood_geomAvg_of_hasACoverProperty hA hcov (isProbSimplex_pair ht)
  have heq : pairWeight f₀ f₁ t = geomAvg ![f₀, f₁] ![1 - t, t] :=
    funext fun s => pairWeight_eq_geomAvg f₀ f₁ t s
  rwa [heq]

end CoverProperty

/-! ### Section 6: Spectral Interpolation, Path-Connectedness, Contractibility, Log-Convexity -/

section Interpolation

variable {S : Type*} [StrassenSemiring S]

/-- Restriction of spectral points to a subset `A ⊆ S`. -/
@[expose] def restrictA (A : Set S) (f : SpectralPoint S) : A → ℝ := fun a => f a.val

/-- Restriction to `A` is continuous into the product topology on `A → ℝ`. -/
theorem continuous_restrictA (A : Set S) : Continuous (restrictA A (S := S)) :=
  continuous_pi fun a => SpectralPoint.continuous_eval a.val

/-- In an `A`-decomposable semiring, restriction to `A` is injective (Theorem 2.4(vi)). -/
theorem injective_restrictA {A : Set S} (hA : IsADecomposable A) :
    Function.Injective (restrictA A (S := S)) := fun _ _ h =>
  SpectralPoint.eq_of_eqOn_A hA fun a ha => congrFun h ⟨a, ha⟩

/-- Homeomorphism `Δ(S) ≃ₜ Δ(A)` from the compact asymptotic spectrum onto its image in `A → ℝ`
([VranaZuiddam2026], Theorem 2.10 proof & Corollary 2.13, pp. 18–19). -/
def restrictAHomeomorph {A : Set S} (hA : IsADecomposable A) :
    SpectralPoint S ≃ₜ Set.range (restrictA A (S := S)) :=
  ((continuous_restrictA A).subtype_mk fun f => Set.mem_range_self f).homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (restrictA A) (injective_restrictA hA))

/-- Restriction to `A` is a topological embedding when `S` is `A`-decomposable. -/
theorem isEmbedding_restrictA {A : Set S} (hA : IsADecomposable A) :
    IsEmbedding (restrictA A (S := S)) :=
  IsEmbedding.subtypeVal.comp (restrictAHomeomorph hA).isEmbedding

/-- Underlying spectral interpolation value `F_t^{f₀}(s) := F_{w_t}(s)`
([VranaZuiddam2026], Section 2.4, p. 17). -/
@[expose] def spectralInterpVal (A : Set S) (f₀ f₁ : SpectralPoint S) (t : ℝ) (s : S) : ℝ :=
  spectralVal A (pairWeight f₀ f₁ t) s

/-- Theorem 2.10(i) of [VranaZuiddam2026] (p. 18): the interpolating spectral point `F_t^{f₀}`
for `t ∈ [0, 1]` between `f₀` and `f₁` satisfying the `A`-cover property. -/
@[expose] def spectralInterp {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : SpectralPoint S :=
  spectralPointOfAGood hA (isAGood_pairWeight hA.subset_ne_zero hcov ht)

/-- Evaluation formula for `spectralInterp`. -/
@[simp, scoped grind =]
theorem spectralInterp_apply {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : S) :
    spectralInterp hA hcov ht s = spectralInterpVal A f₀ f₁ t s := rfl

/-- Theorem 2.10(iv): on `a ∈ A`, `F_t(a) = f₀(a)^{1 - t} * f₁(a)^t`. -/
theorem spectralInterp_on_A {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a : S} (ha : a ∈ A) :
    spectralInterp hA hcov ht a = f₀ a ^ (1 - t) * f₁ a ^ t :=
  spectralPointOfAGood_eq_of_mem hA (isAGood_pairWeight hA.subset_ne_zero hcov ht) ha

/-- Theorem 2.10(ii): `F_0 = f₀`. -/
@[simp, scoped grind =]
theorem spectralInterp_zero {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁]) :
    spectralInterp hA hcov (left_mem_Icc.mpr zero_le_one) = f₀ := by
  refine SpectralPoint.eq_of_eqOn_A hA fun a ha => ?_
  rw [spectralInterp_on_A hA hcov _ ha]
  simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]

/-- Theorem 2.10(iii): `F_1 = f₁`. -/
@[simp, scoped grind =]
theorem spectralInterp_one {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁]) :
    spectralInterp hA hcov (right_mem_Icc.mpr zero_le_one) = f₁ := by
  refine SpectralPoint.eq_of_eqOn_A hA fun a ha => ?_
  rw [spectralInterp_on_A hA hcov _ ha]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul]

/-- Theorem 2.10(v): `t ↦ F_t` is continuous from `[0, 1]` to `Δ(S)`. -/
theorem continuous_spectralInterp {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁]) :
    Continuous (fun t : I => spectralInterp hA hcov t.property) := by
  rw [(isEmbedding_restrictA hA).continuous_iff, continuous_pi_iff]
  intro a
  have heq :
      (fun t : I => (restrictA A ∘ fun t : I => spectralInterp hA hcov t.property) t a) =
      fun t : I => f₀ a.val ^ (1 - (t : ℝ)) * f₁ a.val ^ (t : ℝ) :=
    funext fun t => spectralInterp_on_A hA hcov t.property a.property
  rw [heq]
  have h0 : f₀ a.val ≠ 0 := (f₀.pos_of_ne_zero (hA.subset_ne_zero a.val a.property)).ne'
  have h1 : f₁ a.val ≠ 0 := (f₁.pos_of_ne_zero (hA.subset_ne_zero a.val a.property)).ne'
  exact (continuous_const.rpow (continuous_const.sub continuous_subtypeVal)
      (fun _ => Or.inl h0)).mul
    (continuous_const.rpow continuous_subtypeVal (fun _ => Or.inl h1))

/-- Bundled continuous path in `Δ(S)` from `f₀` to `f₁` (Theorem 2.10(i)–(v)). -/
def spectralInterpPath {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁]) : Path f₀ f₁ where
  toFun t := spectralInterp hA hcov t.property
  continuous_toFun := continuous_spectralInterp hA hcov
  source' := spectralInterp_zero hA hcov
  target' := spectralInterp_one hA hcov

/-- Theorem 2.10(vi): when every pair `(f₀, f₁)` has the `A`-cover property, the map
`Δ(S) × [0, 1] → Δ(S), (f₀, t) ↦ F_t^{f₀}` is jointly continuous ([VranaZuiddam2026], p. 18). -/
theorem continuous_spectralInterp_joint {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁]) :
    Continuous (fun p : SpectralPoint S × I => spectralInterp hA (hcov p.1) p.2.property) := by
  rw [(isEmbedding_restrictA hA).continuous_iff, continuous_pi_iff]
  intro a
  have heq :
      (fun p : SpectralPoint S × I =>
        (restrictA A ∘ fun p : SpectralPoint S × I =>
          spectralInterp hA (hcov p.1) p.2.property) p a) =
      fun p : SpectralPoint S × I => p.1 a.val ^ (1 - (p.2 : ℝ)) * f₁ a.val ^ (p.2 : ℝ) :=
    funext fun p => spectralInterp_on_A hA (hcov p.1) p.2.property a.property
  rw [heq]
  have h1 : f₁ a.val ≠ 0 := (f₁.pos_of_ne_zero (hA.subset_ne_zero a.val a.property)).ne'
  exact (((SpectralPoint.continuous_eval a.val).comp continuous_fst).rpow
      (continuous_const.sub (continuous_subtypeVal.comp continuous_snd))
      fun p => Or.inl (p.1.pos_of_ne_zero (hA.subset_ne_zero a.val a.property)).ne').mul
    (continuous_const.rpow (continuous_subtypeVal.comp continuous_snd) fun _ => Or.inl h1)

/-- Multi-point spectral interpolation `F_{w_θ}` for an `r`-tuple with the `A`-cover property
([VranaZuiddam2026], remark after Theorem 2.10, p. 18). -/
@[expose] def spectralInterpTuple {A : Set S} (hA : IsADecomposable A)
    {r : ℕ} {g : Fin r → SpectralPoint S} (hcov : HasACoverProperty A g)
    {θ : Fin r → ℝ} (hθ : IsProbSimplex θ) : SpectralPoint S :=
  spectralPointOfAGood hA (isAGood_geomAvg_of_hasACoverProperty hA.subset_ne_zero hcov hθ)

/-- On `a ∈ A`, multi-point interpolation agrees with the weighted geometric mean `geomAvg g θ`. -/
theorem spectralInterpTuple_on_A {A : Set S} (hA : IsADecomposable A)
    {r : ℕ} {g : Fin r → SpectralPoint S} (hcov : HasACoverProperty A g)
    {θ : Fin r → ℝ} (hθ : IsProbSimplex θ) {a : S} (ha : a ∈ A) :
    spectralInterpTuple hA hcov hθ a = geomAvg g θ a :=
  spectralPointOfAGood_eq_of_mem hA
    (isAGood_geomAvg_of_hasACoverProperty hA.subset_ne_zero hcov hθ) ha

/-- Simultaneous evaluation image `Δ(s₁, ..., s_q) ⊆ ℝ^q` ([VranaZuiddam2026], Corollary 2.11,
p. 18). -/
@[expose] def evalTuple {q : ℕ} (s : Fin q → S) : Set (Fin q → ℝ) :=
  Set.range fun g : SpectralPoint S => fun j => g (s j)

/-- Single-element evaluation image `Δ(s) := {g s | g ∈ Δ(S)} ⊆ ℝ`. -/
@[expose] def evalImage (s : S) : Set ℝ :=
  Set.range fun g : SpectralPoint S => g s

/-- Contraction homotopy `H : Δ(S) × [0, 1] → Δ(S)` onto `f₁` ([VranaZuiddam2026], Corollary 2.12,
p. 19). -/
@[expose] def contractionMap {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁]) :
    SpectralPoint S × I → SpectralPoint S :=
  fun p => spectralInterp hA (hcov p.1) p.2.property

/-- `contractionMap` is continuous (Corollary 2.12). -/
theorem continuous_contractionMap {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁]) :
    Continuous (contractionMap hA f₁ hcov) :=
  continuous_spectralInterp_joint hA f₁ hcov

/-- `H(f, 0) = f` (Corollary 2.12). -/
@[simp, scoped grind =]
theorem contractionMap_zero {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁])
    (f : SpectralPoint S) : contractionMap hA f₁ hcov (f, 0) = f :=
  spectralInterp_zero hA (hcov f)

/-- `H(f, 1) = f₁` (Corollary 2.12). -/
@[simp, scoped grind =]
theorem contractionMap_one {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁])
    (f : SpectralPoint S) : contractionMap hA f₁ hcov (f, 1) = f₁ :=
  spectralInterp_one hA (hcov f)

/-- `H(f₁, t) = f₁` for all `t ∈ [0, 1]` (Corollary 2.12, p. 19). -/
@[simp, scoped grind =]
theorem contractionMap_fixed {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁])
    (t : I) : contractionMap hA f₁ hcov (f₁, t) = f₁ := by
  refine SpectralPoint.eq_of_eqOn_A hA fun a ha => ?_
  rw [contractionMap, spectralInterp_on_A hA (hcov f₁) t.property ha,
    ← Real.rpow_add (f₁.pos_of_ne_zero (hA.subset_ne_zero a ha)), sub_add_cancel, Real.rpow_one]

/-- Corollary 2.12 of [VranaZuiddam2026] (p. 19): `Δ(S)` is contractible. -/
theorem contractibleSpace_spectralPoint {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁]) :
    ContractibleSpace (SpectralPoint S) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨f₁, ⟨{
    toFun := fun p => contractionMap hA f₁ hcov (p.2, p.1)
    continuous_toFun := (continuous_contractionMap hA f₁ hcov).comp continuous_swap
    map_zero_left := fun f => contractionMap_zero hA f₁ hcov f
    map_one_left := fun f => contractionMap_one hA f₁ hcov f
  }⟩⟩

/-- `Δ(S)` is path-connected under the hypotheses of Theorem 2.10. -/
theorem pathConnectedSpace_spectralPoint {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁]) :
    PathConnectedSpace (SpectralPoint S) := by
  have : ContractibleSpace (SpectralPoint S) := contractibleSpace_spectralPoint hA f₁ hcov
  infer_instance

/-- Explicit path in `ℝ^q` from `(f₀ (s j))` to `(f₁ (s j))` staying inside `evalTuple s`
([VranaZuiddam2026], Corollary 2.11, p. 18). -/
def evalTuplePath {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {q : ℕ} (s : Fin q → S) :
    Path (fun j : Fin q => f₀ (s j)) (fun j : Fin q => f₁ (s j)) :=
  (spectralInterpPath hA hcov).map (continuous_pi fun j => SpectralPoint.continuous_eval (s j))

/-- Corollary 2.11 (first part) of [VranaZuiddam2026] (p. 18): every tuple evaluation image
`Δ(s₁, ..., s_q) ⊆ ℝ^q` is path-connected. -/
theorem isPathConnected_evalTuple {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁])
    {q : ℕ} (s : Fin q → S) : IsPathConnected (evalTuple s) := by
  have : PathConnectedSpace (SpectralPoint S) := pathConnectedSpace_spectralPoint hA f₁ hcov
  exact isPathConnected_range (continuous_pi fun j => SpectralPoint.continuous_eval (s j))

/-- Corollary 2.11 (second part) of [VranaZuiddam2026] (pp. 18–19): for every `s ∈ S`, `Δ(s) ⊆ ℝ`
is the closed interval `[sInf Δ(s), sSup Δ(s)]`. -/
theorem evalImage_eq_Icc {A : Set S} (hA : IsADecomposable A)
    (f₁ : SpectralPoint S) (hcov : ∀ f₀ : SpectralPoint S, HasACoverProperty A ![f₀, f₁])
    (s : S) : evalImage s = Set.Icc (sInf (evalImage s)) (sSup (evalImage s)) := by
  have : PathConnectedSpace (SpectralPoint S) := pathConnectedSpace_spectralPoint hA f₁ hcov
  have hconn : IsConnected (evalImage s) :=
    (isPathConnected_range (SpectralPoint.continuous_eval s)).isConnected
  have hcomp : IsCompact (evalImage s) := isCompact_range (SpectralPoint.continuous_eval s)
  exact eq_Icc_of_connected_compact hconn hcomp

/-- Corollary 2.13 (compactness): `Δ(A) = Set.range (restrictA A)` is compact in `A → ℝ`. -/
theorem isCompact_range_restrictA (A : Set S) :
    IsCompact (Set.range (restrictA A (S := S))) :=
  isCompact_range (continuous_restrictA A)

/-- Corollary 2.13 (log-convexity) of [VranaZuiddam2026] (p. 19): if every pair `(f₀, f₁)` has the
`A`-cover property, then `log Δ(A) ⊆ A → ℝ` is convex. -/
theorem convex_log_evalA {A : Set S} (hA : IsADecomposable A)
    (hcov : ∀ f₀ f₁ : SpectralPoint S, HasACoverProperty A ![f₀, f₁]) :
    Convex ℝ (Set.range fun f : SpectralPoint S => fun a : A => Real.log (f a.val)) := by
  rintro _ ⟨f₀, rfl⟩ _ ⟨f₁, rfl⟩ u v hu hv huv
  have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
  refine ⟨spectralInterp hA (hcov f₀ f₁) hv_mem, ?_⟩
  ext a
  have hf₀ : 0 < f₀ a.val := f₀.pos_of_ne_zero (hA.subset_ne_zero a.val a.property)
  have hf₁ : 0 < f₁ a.val := f₁.pos_of_ne_zero (hA.subset_ne_zero a.val a.property)
  have hu_eq : 1 - v = u := by linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    spectralInterp_on_A hA (hcov f₀ f₁) hv_mem a.property, hu_eq]
  rw [Real.log_mul (Real.rpow_pos_of_pos hf₀ u).ne' (Real.rpow_pos_of_pos hf₁ v).ne',
    Real.log_rpow hf₀, Real.log_rpow hf₁]

end Interpolation

/-! ### Section 7: Asymptotic Rank, Subrank, and Log-Convexity of Paths -/

section AsymptoticRankSubrank

variable {S : Type*} [StrassenSemiring S]

/-- Subrank `Q(s) := max { m ∈ ℕ | m ≤ s }` ([VranaZuiddam2026], Section 2.5, p. 20). -/
@[expose] def subrank (s : S) : ℕ :=
  sSup { m : ℕ | (m : S) ≤ s }

/-- Rank `R(s) := min { m ∈ ℕ | s ≤ m }` ([VranaZuiddam2026], Section 2.5, p. 20). -/
@[expose] def rank (s : S) : ℕ :=
  sInf { m : ℕ | s ≤ (m : S) }

/-- Asymptotic subrank `Q̃(s) := sup_{n ≥ 1} Q(s^n)^{1/n}` ([VranaZuiddam2026], Section 2.5,
p. 20). -/
@[expose] def asymptoticSubrank (s : S) : ℝ :=
  sSup ((fun n : ℕ => (subrank (s ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

/-- Asymptotic rank `R̃(s) := inf_{n ≥ 1} R(s^n)^{1/n}` ([VranaZuiddam2026], Section 2.5, p. 20). -/
@[expose] def asymptoticRank (s : S) : ℝ :=
  sInf ((fun n : ℕ => (rank (s ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

private theorem bddAbove_subrank_set (s : S) : BddAbove { m : ℕ | (m : S) ≤ s } := by
  obtain ⟨M, _, hM⟩ := StrassenSemiring.exists_le_natCast s
  exact ⟨M, fun m hm => StrassenSemiring.natCast_le_natCast_iff.mp (hm.trans hM)⟩

private theorem nonempty_subrank_set (s : S) : { m : ℕ | (m : S) ≤ s }.Nonempty :=
  ⟨0, by simp only [Set.mem_ofPred_eq, Nat.cast_zero]; exact StrassenSemiring.zero_le s⟩

private theorem nonempty_rank_set (s : S) : { m : ℕ | s ≤ (m : S) }.Nonempty := by
  obtain ⟨M, _, hM⟩ := StrassenSemiring.exists_le_natCast s
  exact ⟨M, hM⟩

/-- `(subrank s : S) ≤ s`. -/
theorem natCast_subrank_le (s : S) : (subrank s : S) ≤ s :=
  Nat.sSup_mem (nonempty_subrank_set s) (bddAbove_subrank_set s)

/-- `m ≤ subrank s` whenever `(m : S) ≤ s`. -/
theorem le_subrank_of_natCast_le {s : S} {m : ℕ} (h : (m : S) ≤ s) : m ≤ subrank s :=
  le_csSup (bddAbove_subrank_set s) h

/-- `s ≤ (rank s : S)`. -/
theorem le_natCast_rank (s : S) : s ≤ (rank s : S) :=
  Nat.sInf_mem (nonempty_rank_set s)

/-- `rank s ≤ m` whenever `s ≤ (m : S)`. -/
theorem rank_le_of_le_natCast {s : S} {m : ℕ} (h : s ≤ (m : S)) : rank s ≤ m :=
  Nat.sInf_le h

/-- `subrank 0 = 0`. -/
@[simp, scoped grind =]
theorem subrank_zero : subrank (0 : S) = 0 := by
  have h : (subrank (0 : S) : S) ≤ ((0 : ℕ) : S) := by
    rw [Nat.cast_zero]
    exact natCast_subrank_le (0 : S)
  exact Nat.eq_zero_of_le_zero (StrassenSemiring.natCast_le_natCast_iff.mp h)

/-- `rank 0 = 0`. -/
@[simp, scoped grind =]
theorem rank_zero : rank (0 : S) = 0 :=
  Nat.eq_zero_of_le_zero (rank_le_of_le_natCast (by simp only [Nat.cast_zero, le_refl]))

/-- `subrank (m : S) = m`. -/
@[simp, scoped grind =]
theorem subrank_natCast (m : ℕ) : subrank (m : S) = m :=
  le_antisymm
    (StrassenSemiring.natCast_le_natCast_iff.mp (natCast_subrank_le (m : S)))
    (le_subrank_of_natCast_le (le_refl _))

/-- `rank (m : S) = m`. -/
@[simp, scoped grind =]
theorem rank_natCast (m : ℕ) : rank (m : S) = m :=
  le_antisymm
    (rank_le_of_le_natCast (le_refl _))
    (StrassenSemiring.natCast_le_natCast_iff.mp (le_natCast_rank (m : S)))

/-- `subrank s ≤ rank s`. -/
theorem subrank_le_rank (s : S) : subrank s ≤ rank s :=
  StrassenSemiring.natCast_le_natCast_iff.mp ((natCast_subrank_le s).trans (le_natCast_rank s))

scoped grind_pattern subrank_le_rank => subrank s, rank s

/-- `subrank` is monotone. -/
theorem subrank_mono {s t : S} (h : s ≤ t) : subrank s ≤ subrank t :=
  le_subrank_of_natCast_le ((natCast_subrank_le s).trans h)

/-- `rank` is monotone. -/
theorem rank_mono {s t : S} (h : s ≤ t) : rank s ≤ rank t :=
  rank_le_of_le_natCast (h.trans (le_natCast_rank t))

/-- `subrank` is supermultiplicative. -/
theorem subrank_mul_ge (s t : S) : subrank s * subrank t ≤ subrank (s * t) := by
  refine le_subrank_of_natCast_le ?_
  rw [Nat.cast_mul]
  exact StrassenSemiring.mul_le_mul (natCast_subrank_le s) (natCast_subrank_le t)

/-- `rank` is submultiplicative. -/
theorem rank_mul_le (s t : S) : rank (s * t) ≤ rank s * rank t := by
  refine rank_le_of_le_natCast ?_
  rw [Nat.cast_mul]
  exact StrassenSemiring.mul_le_mul (le_natCast_rank s) (le_natCast_rank t)

/-- `rank` is subadditive. -/
theorem rank_add_le (s t : S) : rank (s + t) ≤ rank s + rank t := by
  refine rank_le_of_le_natCast ?_
  rw [Nat.cast_add]
  exact StrassenSemiring.add_le_add (le_natCast_rank s) (le_natCast_rank t)

/-- Every element `s ≥ 1` has `1 ≤ subrank s`. -/
theorem one_le_subrank {s : S} (hs : (1 : S) ≤ s) : 1 ≤ subrank s :=
  le_subrank_of_natCast_le (by simpa only [Nat.cast_one] using hs)

/-- Every nonzero element has `1 ≤ rank s`. -/
theorem one_le_rank {s : S} (hs : s ≠ 0) : 1 ≤ rank s := by
  by_contra h0
  have hr0 : rank s = 0 := by omega
  have hle := le_natCast_rank s
  rw [hr0, Nat.cast_zero] at hle
  exact hs (StrassenSemiring.le_zero_iff.mp hle)

/-- Fekete limit for asymptotic rank: `R(s^n)^{1/n} → R̃(s)` ([VranaZuiddam2026], Section 2.5,
p. 20). -/
theorem tendsto_rank_rpow (s : S) :
    Tendsto (fun n : ℕ => (rank (s ^ n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (asymptoticRank s)) := by
  have hsub : Submultiplicative (fun n : ℕ => (rank (s ^ n) : ℝ)) := by
    intro m n
    dsimp only
    rw [pow_add]
    exact_mod_cast rank_mul_le (s ^ m) (s ^ n)
  exact hsub.tendsto_lim fun n => Nat.cast_nonneg _

/-- Fekete limit for asymptotic subrank when `1 ≤ s`: `Q(s^n)^{1/n} → Q̃(s)`
([VranaZuiddam2026], Section 2.5, p. 20). -/
theorem tendsto_subrank_rpow {s : S} (hs : (1 : S) ≤ s) :
    Tendsto (fun n : ℕ => (subrank (s ^ n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (asymptoticSubrank s)) := by
  have hs0 : s ≠ 0 := fun h => StrassenSemiring.not_one_le_zero (h ▸ hs)
  have h1pow : ∀ n : ℕ, (1 : S) ≤ s ^ n := fun n => by
    simpa only [one_pow] using StrassenSemiring.pow_le_pow_left hs n
  have hQpos : ∀ n : ℕ, (0 : ℝ) < (subrank (s ^ n) : ℝ) := fun n => by
    exact_mod_cast one_le_subrank (h1pow n)
  have hsub : Submultiplicative (fun n : ℕ => ((subrank (s ^ n) : ℝ))⁻¹) := by
    intro m n
    dsimp only
    rw [← mul_inv, pow_add]
    exact inv_anti₀ (mul_pos (hQpos m) (hQpos n)) (by exact_mod_cast subrank_mul_ge (s ^ m) (s ^ n))
  have hlim := hsub.tendsto_lim fun n => inv_nonneg.mpr (hQpos n).le
  have hrank_pow : ∀ n : ℕ, rank (s ^ n) ≤ rank s ^ n := fun n => by
    induction n with
    | zero => simpa only [pow_zero, Nat.cast_one] using (rank_natCast (S := S) 1).le
    | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (rank_mul_le (s ^ n) s).trans (Nat.mul_le_mul_right _ ih)
  have hrpos : (0 : ℝ) < (rank s : ℝ) := by exact_mod_cast one_le_rank hs0
  have hQr : ∀ n : ℕ, (subrank (s ^ n) : ℝ) ≤ (rank s : ℝ) ^ n := fun n => by
    exact_mod_cast (subrank_le_rank (s ^ n)).trans (hrank_pow n)
  have hlim_pos : 0 < hsub.lim := by
    refine lt_of_lt_of_le (inv_pos.mpr hrpos) ?_
    refine le_csInf ⟨((subrank (s ^ 1) : ℝ))⁻¹ ^ ((1 : ℕ) : ℝ)⁻¹, 1, le_refl 1, rfl⟩ ?_
    rintro r ⟨n, hn, rfl⟩
    have hn1 : 1 ≤ n := hn
    have hr := Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg hrpos.le n))
      (inv_anti₀ (hQpos n) (hQr n)) (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.inv_rpow (pow_nonneg hrpos.le n),
      Real.pow_rpow_inv_natCast hrpos.le (by omega)] at hr
  have hlim_inv : (hsub.lim)⁻¹ = asymptoticSubrank s := by
    have hbdd_Q : BddAbove ((fun n : ℕ => (subrank (s ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
      refine ⟨(rank s : ℝ), ?_⟩
      rintro r ⟨n, hn, rfl⟩
      have hn1 : 1 ≤ n := hn
      have hr := Real.rpow_le_rpow (hQpos n).le (hQr n) (inv_nonneg.mpr (Nat.cast_nonneg n))
      rwa [Real.pow_rpow_inv_natCast hrpos.le (by omega)] at hr
    have hne_Q : ((fun n : ℕ => (subrank (s ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1).Nonempty :=
      ⟨_, 1, le_refl 1, rfl⟩
    have hne_inv : ((fun n : ℕ => ((subrank (s ^ n) : ℝ))⁻¹ ^ (n : ℝ)⁻¹) '' Set.Ici 1).Nonempty :=
      ⟨_, 1, le_refl 1, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [inv_le_iff_one_le_mul₀' hlim_pos]
      have hQ_pos : 0 < asymptoticSubrank s := by
        have h1' : (1 : ℝ) ≤ (subrank (s ^ 1) : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ := by
          simp only [Nat.cast_one, inv_one, Real.rpow_one]
          exact_mod_cast one_le_subrank (h1pow 1)
        exact lt_of_lt_of_le zero_lt_one (h1'.trans (le_csSup hbdd_Q ⟨1, le_refl 1, rfl⟩))
      rw [← inv_le_iff_one_le_mul₀ hQ_pos]
      refine le_csInf hne_inv ?_
      rintro r ⟨n, hn, rfl⟩
      dsimp only
      rw [Real.inv_rpow (hQpos n).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (hQpos n) _) (le_csSup hbdd_Q ⟨n, hn, rfl⟩)
    · refine csSup_le hne_Q ?_
      rintro r ⟨n, hn, rfl⟩
      have hn1 : 1 ≤ n := hn
      rw [le_inv_comm₀ (Real.rpow_pos_of_pos (hQpos n) _) hlim_pos, ← Real.inv_rpow (hQpos n).le]
      exact hsub.lim_le_rpow (fun k => inv_nonneg.mpr (hQpos k).le) (by omega)
  rw [← hlim_inv]
  exact (hlim.inv₀ hlim_pos.ne').congr fun n => by rw [Real.inv_rpow (hQpos n).le, inv_inv]

/-- Every spectral point lies between asymptotic subrank and asymptotic rank
([VranaZuiddam2026], Section 2.5, p. 20). -/
theorem asymptoticSubrank_le_spectralPoint_le_asymptoticRank (f : SpectralPoint S) (s : S) :
    asymptoticSubrank s ≤ f s ∧ f s ≤ asymptoticRank s := by
  have hQ : asymptoticSubrank s ≤ f s := by
    refine csSup_le ⟨_, 1, le_refl 1, rfl⟩ ?_
    rintro r ⟨n, hn, rfl⟩
    have hn1 : 1 ≤ n := hn
    have h1 : (subrank (s ^ n) : ℝ) ≤ f s ^ n := by
      simpa only [f.map_natCast, f.map_pow] using f.monotone (natCast_subrank_le (s ^ n))
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast (f.nonneg s) (by omega)] at hr
  have hR : f s ≤ asymptoticRank s := by
    refine le_csInf ⟨_, 1, le_refl 1, rfl⟩ ?_
    rintro r ⟨n, hn, rfl⟩
    have hn1 : 1 ≤ n := hn
    have h1 : f s ^ n ≤ (rank (s ^ n) : ℝ) := by
      simpa only [f.map_natCast, f.map_pow] using f.monotone (le_natCast_rank (s ^ n))
    have hr := Real.rpow_le_rpow (pow_nonneg (f.nonneg s) n) h1 (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast (f.nonneg s) (by omega)] at hr
  exact ⟨hQ, hR⟩

/-- Multiplicative convexity of `spectralInterpVal` along convex combinations in `[0, 1]`. -/
theorem spectralInterpVal_le_geomAvg_of_convexComb {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {t₁ t₂ p q : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (s : S) :
    spectralInterpVal A f₀ f₁ (p * t₁ + q * t₂) s ≤
      spectralInterpVal A f₀ f₁ t₁ s ^ p * spectralInterpVal A f₀ f₁ t₂ s ^ q := by
  have hF₁_nn : 0 ≤ spectralInterpVal A f₀ f₁ t₁ s :=
    (spectralInterp hA hcov ht₁).nonneg s
  have hF₂_nn : 0 ≤ spectralInterpVal A f₀ f₁ t₂ s :=
    (spectralInterp hA hcov ht₂).nonneg s
  have hbdd₁ := bddAbove_spectralVal hA.natCast_mem
    (isAGood_pairWeight hA.subset_ne_zero hcov ht₁) s
  have hbdd₂ := bddAbove_spectralVal hA.natCast_mem
    (isAGood_pairWeight hA.subset_ne_zero hcov ht₂) s
  by_cases hne : { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ a ∈ A, a ≤ s ^ n ∧
      r = pairWeight f₀ f₁ (p * t₁ + q * t₂) a ^ (n : ℝ)⁻¹ }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨n, hn, a, ha, has, rfl⟩
    have hf₀ : 0 < f₀ a := f₀.pos_of_ne_zero (hA.subset_ne_zero a ha)
    have hf₁ : 0 < f₁ a := f₁.pos_of_ne_zero (hA.subset_ne_zero a ha)
    have hsplit : pairWeight f₀ f₁ (p * t₁ + q * t₂) a =
        pairWeight f₀ f₁ t₁ a ^ p * pairWeight f₀ f₁ t₂ a ^ q := by
      have h1 : 1 - (p * t₁ + q * t₂) = p * (1 - t₁) + q * (1 - t₂) := by linarith
      unfold pairWeight
      rw [h1, Real.rpow_add hf₀, Real.rpow_add hf₁,
        Real.mul_rpow (Real.rpow_pos_of_pos hf₀ _).le (Real.rpow_pos_of_pos hf₁ _).le,
        Real.mul_rpow (Real.rpow_pos_of_pos hf₀ _).le (Real.rpow_pos_of_pos hf₁ _).le,
        ← Real.rpow_mul hf₀.le, ← Real.rpow_mul hf₀.le,
        ← Real.rpow_mul hf₁.le, ← Real.rpow_mul hf₁.le]
      ring_nf
    have hw₁_pos : 0 < pairWeight f₀ f₁ t₁ a :=
      mul_pos (Real.rpow_pos_of_pos hf₀ _) (Real.rpow_pos_of_pos hf₁ _)
    have hw₂_pos : 0 < pairWeight f₀ f₁ t₂ a :=
      mul_pos (Real.rpow_pos_of_pos hf₀ _) (Real.rpow_pos_of_pos hf₁ _)
    have hle₁ : pairWeight f₀ f₁ t₁ a ^ (n : ℝ)⁻¹ ≤ spectralInterpVal A f₀ f₁ t₁ s :=
      le_csSup hbdd₁ ⟨n, hn, a, ha, has, rfl⟩
    have hle₂ : pairWeight f₀ f₁ t₂ a ^ (n : ℝ)⁻¹ ≤ spectralInterpVal A f₀ f₁ t₂ s :=
      le_csSup hbdd₂ ⟨n, hn, a, ha, has, rfl⟩
    rw [hsplit, Real.mul_rpow (Real.rpow_pos_of_pos hw₁_pos p).le
      (Real.rpow_pos_of_pos hw₂_pos q).le,
      ← Real.rpow_mul hw₁_pos.le, ← Real.rpow_mul hw₂_pos.le,
      mul_comm p _, mul_comm q _, Real.rpow_mul hw₁_pos.le, Real.rpow_mul hw₂_pos.le]
    exact mul_le_mul
      (Real.rpow_le_rpow (Real.rpow_pos_of_pos hw₁_pos _).le hle₁ hp)
      (Real.rpow_le_rpow (Real.rpow_pos_of_pos hw₂_pos _).le hle₂ hq)
      (Real.rpow_nonneg (Real.rpow_pos_of_pos hw₂_pos _).le q)
      (Real.rpow_nonneg hF₁_nn p)
  · rw [spectralInterpVal, spectralVal, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg (Real.rpow_nonneg hF₁_nn p) (Real.rpow_nonneg hF₂_nn q)

/-- Log-convexity along spectral interpolation paths ([VranaZuiddam2026], Section 2.5, p. 20):
for every nonzero `s : S`, `t ↦ Real.log (F_t(s))` is convex on `[0, 1]`. -/
theorem log_spectralInterp_convexOn {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {s : S} (hs : s ≠ 0) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => Real.log (spectralInterpVal A f₀ f₁ t s)) := by
  refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ p q hp hq hpq => ?_⟩
  have ht : p * t₁ + q * t₂ ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 ht₁ ht₂ hp hq hpq
  have hpos_t : 0 < spectralInterpVal A f₀ f₁ (p * t₁ + q * t₂) s :=
    (spectralInterp hA hcov ht).pos_of_ne_zero hs
  have hpos₁ : 0 < spectralInterpVal A f₀ f₁ t₁ s :=
    (spectralInterp hA hcov ht₁).pos_of_ne_zero hs
  have hpos₂ : 0 < spectralInterpVal A f₀ f₁ t₂ s :=
    (spectralInterp hA hcov ht₂).pos_of_ne_zero hs
  have hle := spectralInterpVal_le_geomAvg_of_convexComb hA hcov ht₁ ht₂ hp hq hpq s
  have hlog := Real.log_le_log hpos_t hle
  rw [Real.log_mul (Real.rpow_pos_of_pos hpos₁ p).ne' (Real.rpow_pos_of_pos hpos₂ q).ne',
    Real.log_rpow hpos₁, Real.log_rpow hpos₂] at hlog
  simpa only [smul_eq_mul] using hlog

/-- Upper bound along spectral interpolation paths ([VranaZuiddam2026], Section 2.5, p. 20):
`F_t(s) ≤ f₀(s)^{1 - t} * f₁(s)^t` for all `t ∈ [0, 1]` and `s : S`. -/
theorem spectralInterp_le_geomAvg {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : S) :
    spectralInterp hA hcov ht s ≤ f₀ s ^ (1 - t) * f₁ s ^ t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hle := spectralInterpVal_le_geomAvg_of_convexComb hA hcov h0 h1
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) s
  have hcomb : (1 - t) * 0 + t * 1 = t := by ring
  rw [hcomb] at hle
  have hf₀ : spectralInterpVal A f₀ f₁ 0 s = f₀ s :=
    congrArg (fun f : SpectralPoint S => f s) (spectralInterp_zero hA hcov)
  have hf₁ : spectralInterpVal A f₀ f₁ 1 s = f₁ s :=
    congrArg (fun f : SpectralPoint S => f s) (spectralInterp_one hA hcov)
  rw [hf₀, hf₁] at hle
  exact hle

/-- Corollary of log-convexity ([VranaZuiddam2026], Section 2.5, p. 20):
`F_t(s) ≤ max (f₀ s) (f₁ s)` for all `t ∈ [0, 1]` and `s : S`. -/
theorem spectralInterp_le_max {A : Set S} (hA : IsADecomposable A)
    {f₀ f₁ : SpectralPoint S} (hcov : HasACoverProperty A ![f₀, f₁])
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : S) :
    spectralInterp hA hcov ht s ≤ max (f₀ s) (f₁ s) := by
  have hle := spectralInterp_le_geomAvg hA hcov ht s
  have hm_nn : 0 ≤ max (f₀ s) (f₁ s) := le_max_of_le_left (f₀.nonneg s)
  by_cases hm0 : max (f₀ s) (f₁ s) = 0
  · have h0 : f₀ s = 0 := le_antisymm ((le_max_left _ _).trans_eq hm0) (f₀.nonneg s)
    have h1 : f₁ s = 0 := le_antisymm ((le_max_right _ _).trans_eq hm0) (f₁.nonneg s)
    have hprod : f₀ s ^ (1 - t) * f₁ s ^ t = 0 := by
      by_cases ht0 : t = 0
      · subst ht0
        simp only [h0, sub_zero, Real.rpow_one, zero_mul]
      · simp only [h1, Real.zero_rpow ht0, mul_zero]
    rw [hm0]
    exact hle.trans_eq hprod
  · have hm_pos : 0 < max (f₀ s) (f₁ s) := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    calc spectralInterp hA hcov ht s
        ≤ f₀ s ^ (1 - t) * f₁ s ^ t := hle
      _ ≤ max (f₀ s) (f₁ s) ^ (1 - t) * max (f₀ s) (f₁ s) ^ t :=
          mul_le_mul
            (Real.rpow_le_rpow (f₀.nonneg s) (le_max_left _ _) (sub_nonneg.mpr ht.2))
            (Real.rpow_le_rpow (f₁.nonneg s) (le_max_right _ _) ht.1)
            (Real.rpow_nonneg (f₁.nonneg s) t)
            (Real.rpow_nonneg hm_nn (1 - t))
      _ = max (f₀ s) (f₁ s) := by
          rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]

end AsymptoticRankSubrank

/-! ### Inline non-vacuity witnesses -/

private example :
    ∃ (_ : StrassenSemiring NNReal) (A : Set NNReal) (f : SpectralPoint NNReal),
      ContractibleSpace (SpectralPoint NNReal) ∧
      evalImage (2 : NNReal) =
        Set.Icc (sInf (evalImage (2 : NNReal))) (sSup (evalImage (2 : NNReal))) ∧
      Convex ℝ (Set.range fun g : SpectralPoint NNReal => fun a : A => Real.log (g a.val)) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => Real.log (spectralInterpVal A f f t 2)) ∧
      Tendsto (fun n : ℕ => (subrank ((3 / 2 : NNReal) ^ n) : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 (asymptoticSubrank (3 / 2 : NNReal))) ∧
      Tendsto (fun n : ℕ => (rank ((3 / 2 : NNReal) ^ n) : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 (asymptoticRank (3 / 2 : NNReal))) := by
  let _ : StrassenSemiring NNReal :=
    { zero_le _ := bot_le
      add_le_add_left h u := add_le_add h (le_refl u)
      mul_le_mul_of_nonneg_left h u := mul_le_mul_of_nonneg_left h bot_le
      natCast_le_natCast_iff := Nat.cast_le
      archimedean {s} hs t := by
        obtain ⟨m, hm⟩ := exists_nat_gt ((t : ℝ) / (s : ℝ))
        have hs0 : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
        exact ⟨m, by exact_mod_cast ((div_lt_iff₀ hs0).mp hm).le⟩ }
  let A : Set NNReal := {x : NNReal | x ≠ 0}
  have hA : IsADecomposable A :=
    IsADecomposable.of_tendsto (fun _ h => h) (fun _ ha _ hb => mul_ne_zero ha hb)
      (fun m hm => Nat.cast_ne_zero.mpr (by omega)) (fun s hs => ⟨s, hs, le_refl s⟩) fun s hs => by
        have h1 : ∀ n : ℕ, ((aLength A (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹ = 1 := fun n => by
          rw [aLength_eq_one_of_mem (pow_ne_zero n hs) (pow_ne_zero n hs)]
          simp only [ENat.toNat_one, Nat.cast_one, Real.one_rpow]
        simp_rw [h1]
        exact tendsto_const_nhds
  let idF : SpectralPoint NNReal :=
    ⟨fun x => (x : ℝ), NNReal.coe_nonneg, NNReal.coe_zero, NNReal.coe_one,
      NNReal.coe_add, NNReal.coe_mul, fun h => NNReal.coe_le_coe.mpr h⟩
  have heq : ∀ g : SpectralPoint NNReal, g = idF := fun g => by
    ext x
    change g x = (x : ℝ)
    refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
    have hn0 : (0 : ℝ) < n := (inv_pos.mpr hε).trans hn
    set p := Nat.floor ((n : ℝ) * x)
    have h1 : (p : NNReal) ≤ (n : NNReal) * x := by
      exact_mod_cast Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) * x)
    have h2 : (n : NNReal) * x ≤ ((p + 1 : ℕ) : NNReal) := by
      exact_mod_cast (Nat.lt_floor_add_one ((n : ℝ) * x)).le
    have hf1 : (p : ℝ) ≤ (n : ℝ) * g x := by
      simpa only [g.map_natCast, g.map_mul] using g.monotone h1
    have hf2 : (n : ℝ) * g x ≤ (p : ℝ) + 1 := by
      have hm := g.monotone h2
      rwa [g.map_mul, g.map_natCast, g.map_natCast, Nat.cast_add, Nat.cast_one] at hm
    have hεn : (1 : ℝ) ≤ (n : ℝ) * ε := ((inv_lt_iff_one_lt_mul₀ hε).mp hn).le
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) * x)
    have hlt := Nat.lt_floor_add_one ((n : ℝ) * x)
    rw [zero_add, abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  have hcov : ∀ f₀ f₁ : SpectralPoint NNReal, HasACoverProperty A ![f₀, f₁] := fun f₀ f₁ => by
    have hfun : ![f₀, f₁] = fun _ => idF := funext fun i => heq _
    rw [hfun]
    exact hasACoverProperty_const (fun _ h => h) idF
  have h32 : (1 : NNReal) ≤ (3 / 2 : NNReal) := by
    exact_mod_cast (by norm_num : (1 : ℝ) ≤ 3 / 2)
  exact ⟨inferInstance, A, idF,
    contractibleSpace_spectralPoint hA idF fun f₀ => hcov f₀ idF,
    evalImage_eq_Icc hA idF (fun f₀ => hcov f₀ idF) 2,
    convex_log_evalA hA hcov,
    log_spectralInterp_convexOn hA (hcov idF idF) (by norm_num : (2 : NNReal) ≠ 0),
    tendsto_subrank_rpow h32,
    tendsto_rank_rpow (3 / 2 : NNReal)⟩

end Cslib.Algebra.StrassenSpectrum
