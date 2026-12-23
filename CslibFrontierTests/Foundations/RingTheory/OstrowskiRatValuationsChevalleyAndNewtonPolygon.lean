/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.RingTheory.OstrowskiRatValuationsChevalleyAndNewtonPolygon

/-!
# Checked Witnesses for `OstrowskiRatValuationsChevalleyAndNewtonPolygon`

Ordinary-`import` `module`-client tests exercising all 18 public declarations of
`CslibFrontier.Foundations.RingTheory.OstrowskiRatValuationsChevalleyAndNewtonPolygon` with
top-level `assert_not_exists Real` and `assert_not_exists Complex` and full, non-conjunct-discarding
binder-free witnesses:

1. Rational product formula (`q = 1, -1, 1/2, -12/35`), `ratPLocalValuationSubring`,
   `mem_ratPLocalValuationSubring_iff`, `ostrowski_rat_valuationSubring_classification` (both `⊤`
   and `ℤ_{(5)}` branches), Ostrowski–Krull intersection `⋂_p ℤ_{(p)} = ℤ`, and
   `ostrowski_rat_discrete_valuation_iff` on `AddValuation ℚ (WithTop ℤ)` (both `padicValRat 3` and
   trivial valuation);
2. Dumas's `tropicalNewton_spec` and `dumas_tropicalNewton_mul`, single-segment coprime-slope
   irreducibility over `ℤ` and `ℚ` (`X ^ 3 + 4 * X + 4` and non-primitive `3 * (X ^ 3 + 4 * X + 4)`
   at `p = 2`), Sophie Germain's `X ^ 4 + 4` sharpness (`sophie_germain_dumas_coprime_sharp`),
   Eisenstein criterion (`eisenstein_irreducible_of_dumas` on `X ^ 3 + 6 * X + 2`, concretely
   exercising both `ℚ[X]` and primitive `ℤ[X]` irreducibility), non-Eisenstein Königsberger–Dumas
   binomials (`X ^ 5 + 4`, `X ^ 4 - 27`), and Schur's prime-power truncated exponential
   irreducibility at `(p, m) = (2, 0), (3, 2)`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.RingTheory.OstrowskiRatValuationsChevalleyAndNewtonPolygon

open scoped BigOperators Polynomial
open Cslib.RingTheory.ValuationsAndNewtonPolygon

/-! ### 1. Rational product formula, `ValuationSubring`, and `AddValuation` witnesses -/

/-- Rational product formula witnesses on `q = 1, -1, 1/2, -12/35` over `S = {2, 3, 5, 7}`. -/
example :
    let S : Finset ℕ := {2, 3, 5, 7}
    (|(1 : ℚ)| * ∏ p ∈ S, (p : ℚ) ^ (-padicValRat p 1) = 1) ∧
    (|(-1 : ℚ)| * ∏ p ∈ S, (p : ℚ) ^ (-padicValRat p (-1)) = 1) ∧
    (|(1 / 2 : ℚ)| * ∏ p ∈ S, (p : ℚ) ^ (-padicValRat p (1 / 2)) = 1) ∧
    (|(-12 / 35 : ℚ)| * ∏ p ∈ S, (p : ℚ) ^ (-padicValRat p (-12 / 35)) = 1) := by
  let S : Finset ℕ := {2, 3, 5, 7}
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hdiv_le : ∀ {p : ℕ}, p.Prime → p ∣ 2 * 3 * 5 * 7 → p ∈ S := by
    intro p hp hdvd
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases hp.dvd_mul.mp hdvd with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with h2' | h3
        · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd p h2').resolve_left hp.ne_one)
        · exact Or.inr (Or.inl
            ((Nat.prime_three.eq_one_or_self_of_dvd p h3).resolve_left hp.ne_one))
      · exact Or.inr (Or.inr (Or.inl
          ((Nat.prime_five.eq_one_or_self_of_dvd p h5).resolve_left hp.ne_one)))
    · exact Or.inr (Or.inr (Or.inr
        ((Nat.prime_seven.eq_one_or_self_of_dvd p h7).resolve_left hp.ne_one)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rat_product_formula (by norm_num) S hSprime
      (fun p hp hd => absurd hd (by simpa using hp.not_dvd_one))
      (fun p hp hd => absurd hd (by simpa using hp.not_dvd_one))
  · exact rat_product_formula (by norm_num) S hSprime
      (fun p hp hd => absurd hd (by simpa using hp.not_dvd_one))
      (fun p hp hd => absurd hd (by simpa using hp.not_dvd_one))
  · exact rat_product_formula (by norm_num) S hSprime
      (fun p hp hd => absurd hd (by norm_num [hp.not_dvd_one]))
      (fun p hp hd => by
        have h2 : ((1 / 2 : ℚ)).den = 2 := by norm_num
        rw [h2] at hd
        exact hdiv_le hp (hd.trans (by decide)))
  · exact rat_product_formula (by norm_num) S hSprime
      (fun p hp hd => by
        have h12 : ((-12 / 35 : ℚ)).num.natAbs = 12 := by norm_num
        rw [h12] at hd
        have h23 : p ∣ 2 * 3 := by
          have : p ∣ 2 * (2 * 3) := by simpa using hd
          rcases hp.dvd_mul.mp this with h | h
          · exact h.trans (by decide)
          · exact h
        exact hdiv_le hp (h23.trans (by decide)))
      (fun p hp hd => by
        have h35 : ((-12 / 35 : ℚ)).den = 35 := by norm_num
        rw [h35] at hd
        exact hdiv_le hp (hd.trans (by decide)))

/-- Full 4-conjunct witness for `mem_ratPLocalValuationSubring_iff`. -/
example :
    ((3 / 7 : ℚ) ∈ ratPLocalValuationSubring 5 (by decide) ↔ ¬ 5 ∣ (3 / 7 : ℚ).den) ∧
      ((3 / 7 : ℚ) ∈ ratPLocalValuationSubring 5 (by decide) ↔
        (3 / 7 : ℚ) = 0 ∨ 0 ≤ padicValRat 5 (3 / 7 : ℚ)) ∧
      ratPLocalValuationSubring 5 (by decide) ≠ ⊤ ∧
      (∀ (p' : ℕ) (hp' : p'.Prime),
        ratPLocalValuationSubring 5 (by decide) = ratPLocalValuationSubring p' hp' → 5 = p') :=
  mem_ratPLocalValuationSubring_iff (by decide) (3 / 7 : ℚ)

/-- Full witnesses for `ostrowski_rat_valuationSubring_classification` on both `⊤` and
`ratPLocalValuationSubring 5`. -/
example :
    ((⊤ : ValuationSubring ℚ) = ⊤ ∨
      ∃! p : ℕ, ∃ hp : p.Prime, (⊤ : ValuationSubring ℚ) = ratPLocalValuationSubring p hp) ∧
    (∃! p : ℕ, ∃ hp : p.Prime,
      ratPLocalValuationSubring 5 (by decide) = ratPLocalValuationSubring p hp) := by
  refine ⟨ostrowski_rat_valuationSubring_classification ⊤, ?_⟩
  rcases ostrowski_rat_valuationSubring_classification
      (ratPLocalValuationSubring 5 (by decide)) with htop | hex
  · exact absurd htop (mem_ratPLocalValuationSubring_iff (by decide) (0 : ℚ)).right.right.left
  · exact hex

/-- Both directions of `rat_mem_forall_pLocalValuationSubring_iff_int` on `7` and `1/2`. -/
example :
    (∀ (p : ℕ) (hp : p.Prime), (7 : ℚ) ∈ ratPLocalValuationSubring p hp) ∧
    (¬ ∀ (p : ℕ) (hp : p.Prime), (1 / 2 : ℚ) ∈ ratPLocalValuationSubring p hp) := by
  refine ⟨(rat_mem_forall_pLocalValuationSubring_iff_int 7).mpr ⟨7, by norm_num⟩, ?_⟩
  rw [rat_mem_forall_pLocalValuationSubring_iff_int]
  rintro ⟨z, hz⟩
  have h2z : (2 : ℚ) * (z : ℚ) = 1 := by linarith
  have hint : (2 : ℤ) * z = 1 := by exact_mod_cast h2z
  omega

/-- Full positive and negative `AddValuation ℚ (WithTop ℤ)` witnesses for
`ostrowski_rat_discrete_valuation_iff` (`padicValRat 3` and the trivial valuation). -/
example :
    (∃ v : AddValuation ℚ (WithTop ℤ),
      (∃ x : ℚ, x ≠ 0 ∧ v x ≠ 0) ∧
        ∃! pk : ℕ × ℕ,
          pk.fst.Prime ∧ 1 ≤ pk.snd ∧
            ∀ x : ℚ,
              v x = if x = 0 then ⊤ else (((pk.snd : ℤ) * padicValRat pk.fst x : ℤ) : WithTop ℤ)) ∧
    (∃ v₀ : AddValuation ℚ (WithTop ℤ),
      ¬ ∃! pk : ℕ × ℕ,
          pk.fst.Prime ∧ 1 ≤ pk.snd ∧
            ∀ x : ℚ,
              v₀ x = if x = 0 then ⊤ else
                (((pk.snd : ℤ) * padicValRat pk.fst x : ℤ) : WithTop ℤ)) := by
  have hp3 : (3 : ℕ).Prime := by decide
  have : Fact (3 : ℕ).Prime := ⟨hp3⟩
  let v3 : AddValuation ℚ (WithTop ℤ) :=
    AddValuation.of (fun x : ℚ => if x = 0 then (⊤ : WithTop ℤ) else (padicValRat 3 x : WithTop ℤ))
      (by simp)
      (by simp)
      (fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        · by_cases hx : x = 0
          · subst hx; simp
          · by_cases hy : y = 0
            · subst hy; simp
            · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy, ← WithTop.coe_min,
                WithTop.coe_le_coe]
              exact padicValRat.min_le_padicValRat_add (p := 3) hxy)
      (fun x y => by
        by_cases hx : x = 0
        · subst hx; simp
        · by_cases hy : y = 0
          · subst hy; simp
          · rw [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy,
              padicValRat.mul hx hy, WithTop.coe_add])
  have hv3_nt : ∃ x : ℚ, x ≠ 0 ∧ v3 x ≠ 0 := by
    refine ⟨(3 : ℚ), by norm_num, ?_⟩
    change (if (3 : ℚ) = 0 then (⊤ : WithTop ℤ) else (padicValRat 3 3 : WithTop ℤ)) ≠ 0
    rw [ite_eq_right (by norm_num), show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      Nat.Prime.multiplicity_self, Nat.cast_one]
    intro h
    have := WithTop.coe_inj.mp h
    omega
  let vtriv : AddValuation ℚ (WithTop ℤ) :=
    AddValuation.of (fun x : ℚ => if x = 0 then (⊤ : WithTop ℤ) else (0 : WithTop ℤ))
      (by simp)
      (by simp)
      (fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        · by_cases hx : x = 0
          · subst hx; simp
          · by_cases hy : y = 0
            · subst hy; simp
            · simp [hx, hy, hxy])
      (fun x y => by
        by_cases hx : x = 0
        · subst hx; simp
        · by_cases hy : y = 0
          · subst hy; simp
          · simp [hx, hy, mul_ne_zero hx hy])
  have hvtriv_triv : ¬ ∃ x : ℚ, x ≠ 0 ∧ vtriv x ≠ 0 := by
    rintro ⟨x, hx, hne⟩
    exact hne (by change (if x = 0 then (⊤ : WithTop ℤ) else 0) = 0; rw [ite_eq_right hx])
  refine ⟨⟨v3, hv3_nt, (ostrowski_rat_discrete_valuation_iff v3).mp hv3_nt⟩,
    ⟨vtriv, (ostrowski_rat_discrete_valuation_iff vtriv).not.mp hvtriv_triv⟩⟩

/-! ### 2. Dumas Newton Polygon, Sophie Germain, Eisenstein, Binomials, and Schur -/

/-- Full witness for `tropicalNewton_spec` on `X ^ 2 + 2 * X + 4`. -/
example :
    (tropicalNewtonVal 2 2 2 (Polynomial.X ^ 2 + 2 * Polynomial.X + 4) = ⊤ ↔
      (Polynomial.X ^ 2 + 2 * Polynomial.X + 4 : Polynomial ℤ) = 0) ∧
      ((Polynomial.X ^ 2 + 2 * Polynomial.X + 4 : Polynomial ℤ) ≠ 0 →
        let g : Polynomial ℤ := Polynomial.X ^ 2 + 2 * Polynomial.X + 4
        let i₀ := tropicalNewtonMinIdx 2 2 2 g
        let i₁ := tropicalNewtonMaxIdx 2 2 2 g
        ∃ w : ℕ, tropicalNewtonVal 2 2 2 g = (w : WithTop ℕ) ∧
          (∀ i : ℕ, g.coeff i ≠ 0 → w ≤ 2 * multiplicity 2 (g.coeff i).natAbs + 2 * i) ∧
          g.coeff i₀ ≠ 0 ∧ 2 * multiplicity 2 (g.coeff i₀).natAbs + 2 * i₀ = w ∧
          g.coeff i₁ ≠ 0 ∧ 2 * multiplicity 2 (g.coeff i₁).natAbs + 2 * i₁ = w ∧
          i₀ ≤ i₁ ∧ i₁ ≤ g.natDegree ∧
          (∀ i : ℕ, g.coeff i ≠ 0 → 2 * multiplicity 2 (g.coeff i).natAbs + 2 * i = w →
            i₀ ≤ i ∧ i ≤ i₁)) :=
  tropicalNewton_spec 2 2 2 (Polynomial.X ^ 2 + 2 * Polynomial.X + 4)

/-- Full 3-conjunct witness for `dumas_tropicalNewton_mul` on the Sophie Germain factors. -/
example :
    let g : Polynomial ℤ := Polynomial.X ^ 2 - 2 * Polynomial.X + 2
    let h : Polynomial ℤ := Polynomial.X ^ 2 + 2 * Polynomial.X + 2
    tropicalNewtonVal 2 4 2 (g * h) = tropicalNewtonVal 2 4 2 g + tropicalNewtonVal 2 4 2 h ∧
      tropicalNewtonMinIdx 2 4 2 (g * h) =
        tropicalNewtonMinIdx 2 4 2 g + tropicalNewtonMinIdx 2 4 2 h ∧
      tropicalNewtonMaxIdx 2 4 2 (g * h) =
        tropicalNewtonMaxIdx 2 4 2 g + tropicalNewtonMaxIdx 2 4 2 h := by
  refine dumas_tropicalNewton_mul (p := 2) (n := 4) (by decide) (by decide) 2 ?_ ?_
  · intro h0
    have := congrArg (fun q : Polynomial ℤ => q.coeff 0) h0
    simp at this
  · intro h0
    have := congrArg (fun q : Polynomial ℤ => q.coeff 0) h0
    simp at this

/-- Direct non-Eisenstein witnesses for `dumas_newton_polygon_irreducible_int` and
`dumas_newton_polygon_irreducible_rat` on `X ^ 3 + 4 * X + 4` and `3 * (X ^ 3 + 4 * X + 4)`
at `p = 2` (`n = 3, r = 2`, violating Eisenstein's `4 ∤ c₀` yet satisfying Dumas). -/
example :
    Irreducible (Polynomial.X ^ 3 + 4 * Polynomial.X + 4 : Polynomial ℤ) ∧
      Irreducible ((3 * (Polynomial.X ^ 3 + 4 * Polynomial.X + 4 : Polynomial ℤ)).map
        (Int.castRingHom ℚ)) := by
  let f : Polynomial ℤ := Polynomial.X ^ 3 + 4 * Polynomial.X + 4
  have hf_coeff : ∀ i : ℕ, f.coeff i =
      (if i = 3 then 1 else 0) + (if i = 1 then 4 else 0) + (if i = 0 then 4 else 0) := by
    intro i
    dsimp only [f]
    have h4x : (4 * Polynomial.X : Polynomial ℤ) = Polynomial.C 4 * Polynomial.X := by simp
    have h4 : (4 : Polynomial ℤ) = Polynomial.C 4 := rfl
    rw [Polynomial.coeff_add, Polynomial.coeff_add, h4x, h4, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have hf_deg : f.natDegree = 3 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [hf_coeff i]; simp [show i ≠ 3 by omega, show i ≠ 1 by omega, show i ≠ 0 by omega]
    · rw [hf_coeff 3]; norm_num
  have hf_mon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, hf_coeff 3]; norm_num
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have hv4 : multiplicity 2 (4 : ℕ) = 2 := by
    have : (4 : ℕ) = 2 ^ 2 := by decide
    rw [this, multiplicity_pow_self (by decide) Nat.prime_two.prime.not_isUnit 2]
  have hc0 : f.coeff 0 = 4 := by rw [hf_coeff 0]; norm_num
  have hc1 : f.coeff 1 = 4 := by rw [hf_coeff 1]; norm_num
  have hc2 : f.coeff 2 = 0 := by rw [hf_coeff 2]; norm_num
  have hv_c0 : multiplicity 2 (f.coeff 0).natAbs = 2 := by rw [hc0]; exact hv4
  have h1 : Irreducible f := by
    refine dumas_newton_polygon_irreducible_int Nat.prime_two hf_mon.isPrimitive
      (by omega) (by rw [hf_mon.leadingCoeff]; decide) (by rw [hc0]; decide)
      (by rw [hv_c0]; decide) (fun i hi hci => ?_) (by rw [hf_deg, hv_c0]; decide)
    rw [hf_deg] at hi ⊢
    rw [hv_c0]
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · rw [hv_c0]
    · rw [hc1, show (4 : ℤ).natAbs = 4 by decide, hv4]; decide
    · exact absurd hc2 hci
  let g : Polynomial ℤ := 3 * f
  have hg_coeff : ∀ i : ℕ, g.coeff i = 3 * f.coeff i := fun i => by
    dsimp only [g]
    rw [show (3 : Polynomial ℤ) = Polynomial.C 3 from rfl, Polynomial.coeff_C_mul]
  have hg_deg : g.natDegree = 3 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [hg_coeff i, hf_coeff i]
      simp [show i ≠ 3 by omega, show i ≠ 1 by omega, show i ≠ 0 by omega]
    · rw [hg_coeff 3, hf_coeff 3]; norm_num
  have hv12 : multiplicity 2 (12 : ℕ) = 2 := by
    have hmul := multiplicity_mul (p := 2) (a := 3) (b := 4) (Nat.prime_iff.mp Nat.prime_two)
      (Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩)
    rw [multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), zero_add, hv4] at hmul
    exact hmul
  have hg_c0 : g.coeff 0 = 12 := by rw [hg_coeff 0, hc0]; norm_num
  have hg_c1 : g.coeff 1 = 12 := by rw [hg_coeff 1, hc1]; norm_num
  have hg_c2 : g.coeff 2 = 0 := by rw [hg_coeff 2, hc2]; norm_num
  have hg_v0 : multiplicity 2 (g.coeff 0).natAbs = 2 := by rw [hg_c0]; exact hv12
  have h2 : Irreducible (g.map (Int.castRingHom ℚ)) := by
    refine dumas_newton_polygon_irreducible_rat Nat.prime_two (by omega)
      (by rw [Polynomial.leadingCoeff, hg_deg, hg_coeff 3, hf_coeff 3]; norm_num)
      (by rw [hg_c0]; decide) (by rw [hg_v0]; decide) (fun i hi hci => ?_)
      (by rw [hg_deg, hg_v0]; decide)
    rw [hg_deg] at hi ⊢
    rw [hg_v0]
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · rw [hg_v0]
    · rw [hg_c1, show (12 : ℤ).natAbs = 12 by decide, hv12]; decide
    · exact absurd hg_c2 hci
  exact ⟨h1, h2⟩

/-- Full 3-conjunct witness for `sophie_germain_dumas_coprime_sharp`. -/
example :
    let f : Polynomial ℤ := Polynomial.X ^ 4 + 4
    f = (Polynomial.X ^ 2 - 2 * Polynomial.X + 2) * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ∧
      ¬ Irreducible f ∧ ¬ Irreducible (f.map (Int.castRingHom ℚ)) :=
  sophie_germain_dumas_coprime_sharp

/-- Full 2-conjunct witness for `eisenstein_irreducible_of_dumas` on `X ^ 3 + 6 * X + 2`,
concretely exercising both `ℚ[X]` and primitive `ℤ[X]` irreducibility. -/
example :
    let f : Polynomial ℤ := Polynomial.X ^ 3 + 6 * Polynomial.X + 2
    Irreducible (f.map (Int.castRingHom ℚ)) ∧ Irreducible f := by
  let f : Polynomial ℤ := Polynomial.X ^ 3 + 6 * Polynomial.X + 2
  have hf_coeff : ∀ i : ℕ, f.coeff i =
      (if i = 3 then 1 else 0) + (if i = 1 then 6 else 0) + (if i = 0 then 2 else 0) := by
    intro i
    dsimp only [f]
    have h6x : (6 * Polynomial.X : Polynomial ℤ) = Polynomial.C 6 * Polynomial.X := by simp
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [Polynomial.coeff_add, Polynomial.coeff_add, h6x, h2, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have hf_deg : f.natDegree = 3 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [hf_coeff i]; simp [show i ≠ 3 by omega, show i ≠ 1 by omega, show i ≠ 0 by omega]
    · rw [hf_coeff 3]; norm_num
  have hf_mon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, hf_coeff 3]; norm_num
  have heis := eisenstein_irreducible_of_dumas Nat.prime_two (by rw [hf_deg]; decide)
    (by rw [Polynomial.leadingCoeff, hf_deg, hf_coeff 3]; norm_num)
    (fun i hi => by
      rw [hf_deg] at hi
      rw [hf_coeff i]
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl <;> norm_num)
    (by rw [hf_coeff 0]; norm_num)
  exact ⟨heis.left, heis.right hf_mon.isPrimitive⟩

/-- Full 2-conjunct witnesses for `binomial_prime_pow_irreducible` on `X ^ 5 + 4` and
`X ^ 4 - 27`. -/
example :
    Irreducible (Polynomial.X ^ 5 + Polynomial.C ((1 : ℤ) * ((2 ^ 2 : ℕ) : ℤ))) ∧
      Irreducible ((Polynomial.X ^ 5 + Polynomial.C ((1 : ℤ) * ((2 ^ 2 : ℕ) : ℤ))).map
        (Int.castRingHom ℚ)) :=
  binomial_prime_pow_irreducible (p := 2) (n := 5) (r := 2) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    Irreducible (Polynomial.X ^ 4 + Polynomial.C ((-1 : ℤ) * ((3 ^ 3 : ℕ) : ℤ))) ∧
      Irreducible ((Polynomial.X ^ 4 + Polynomial.C ((-1 : ℤ) * ((3 ^ 3 : ℕ) : ℤ))).map
        (Int.castRingHom ℚ)) :=
  binomial_prime_pow_irreducible (p := 3) (n := 4) (r := 3) (c := -1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Full 3-conjunct witnesses for `schur_primePow_truncExp_irreducible` on `(2, 0)` & `(3, 2)`. -/
example :
    Irreducible (scaledTruncExpPoly (2 ^ 0)) ∧
      Irreducible ((scaledTruncExpPoly (2 ^ 0)).map (Int.castRingHom ℚ)) ∧
      Irreducible (∑ j ∈ Finset.range (2 ^ 0 + 1),
        Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j) :=
  schur_primePow_truncExp_irreducible (p := 2) (by decide) 0

example :
    Irreducible (scaledTruncExpPoly (3 ^ 2)) ∧
      Irreducible ((scaledTruncExpPoly (3 ^ 2)).map (Int.castRingHom ℚ)) ∧
      Irreducible (∑ j ∈ Finset.range (3 ^ 2 + 1),
        Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j) :=
  schur_primePow_truncExp_irreducible (p := 3) (by decide) 2

end CslibFrontierTests.RingTheory.OstrowskiRatValuationsChevalleyAndNewtonPolygon
