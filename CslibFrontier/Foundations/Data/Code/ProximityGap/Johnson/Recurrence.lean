/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Johnson.DegZ
import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import CslibFrontier.Tactic.SumRing

/-!
# Step 5: Universal Power-Series-Free Taylor Recurrence (`recPoly`)

Defines the `γ²`-scaled Hensel-lift recurrence polynomials `N_n(Z, Y) ∈ F[Z][Y]` (`recPoly`)
without `PowerSeries` imports, proves weighted/total `Z`-degree and `Y`-degree bounds using
`DegBound`, and establishes exact coefficient specialization for polynomial roots of `S`.

## Main definitions and results

* `Cslib.Code.ProximityGap.shiftedCoeff`: Taylor coefficient `S̃_a(Z, Y)` of `(X - x₀)^a`.
* `Cslib.Code.ProximityGap.recPoly`: `γ²`-scaled universal Hensel recurrence polynomial.
* `Cslib.Code.ProximityGap.coeff_eq_map_recPoly`: root-expansion specialization identity.
-/

public section

namespace Cslib.Code.ProximityGap

open Finset Polynomial Polynomial.Bivariate

variable {F : Type*} [Field F]

/-- Finite Taylor expansion in arbitrary characteristic via Hasse derivatives. -/
private theorem eval₂_add_eq_sum_hasseDeriv {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (p : R[X]) {s : ℕ} (hs : p.natDegree ≤ s) (y u : A) :
    p.eval₂ f (y + u) = ∑ j ∈ range (s + 1), (hasseDeriv j p).eval₂ f y * u ^ j := by
  rw [← Polynomial.eval_map, add_comm y u, ← Polynomial.taylor_eval y (p.map f) u,
    eval_eq_sum_range' (Nat.lt_succ_of_le
      (natDegree_taylor (p.map f) y ▸ Polynomial.natDegree_map_le.trans hs))]
  exact Finset.sum_congr rfl fun j _ => by rw [taylor_coeff, hasseDeriv_map, Polynomial.eval_map]

private theorem coeff_pow_eq_zero_of_lt_of_coeff_zero {R : Type*} [CommSemiring R] {p : R[X]}
    (hp0 : p.coeff 0 = 0) : ∀ j k, k < j → (p ^ j).coeff k = 0 :=
  fun j k hk => X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hp0) j) k hk

private theorem coeff_pow_eq_of_coeff_eq_of_coeff_zero {R : Type*} [CommSemiring R] {p q : R[X]}
    (hp0 : p.coeff 0 = 0) (hq0 : q.coeff 0 = 0) {m : ℕ}
    (heq : ∀ k ≤ m, p.coeff k = q.coeff k) :
    ∀ j k, (j = 0 ∨ k ≤ m + j - 1) → (p ^ j).coeff k = (q ^ j).coeff k := by
  intro j
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.1 hx
    by_cases hx2 : x.2 = 0
    · simp [hx2, hp0, hq0]
    · by_cases hx1 : x.1 < j
      · simp [coeff_pow_eq_zero_of_lt_of_coeff_zero hp0 j x.1 hx1,
          coeff_pow_eq_zero_of_lt_of_coeff_zero hq0 j x.1 hx1]
      · rw [ih x.1 (by omega), heq x.2 (by omega)]

/-- Coefficient `S̃_a(Z, Y) ∈ F[Z][Y]` of `(X - x₀)^a` in `S(Z, X + x₀, Y)`. -/
noncomputable def shiftedCoeff (S : F[X][X][X]) (x₀ : F) (a : ℕ) : F[X][X] :=
  (Bivariate.swap (S.map (Polynomial.taylorAlgHom (C x₀)).toRingHom)).coeff a

private theorem coeff_shiftedCoeff (S : F[X][X][X]) (x₀ : F) (a b : ℕ) :
    (shiftedCoeff S x₀ a).coeff b = (taylor (C x₀) (S.coeff b)).coeff a := by
  rw [shiftedCoeff, coeff_coeff_swap, coeff_map]
  rfl

theorem shiftedCoeff_zero (S : F[X][X][X]) (x₀ : F) :
    shiftedCoeff S x₀ 0 = S.map (Polynomial.evalRingHom (C x₀)) := by
  ext b : 2
  rw [coeff_shiftedCoeff, taylor_coeff_zero, coeff_map]
  rfl

theorem degZ₂_shiftedCoeff_le (S : F[X][X][X]) (x₀ : F) (a : ℕ) :
    degZ₂ (shiftedCoeff S x₀ a) ≤ degZ S :=
  degZ₂_le_iff.2 fun b => by
    rw [coeff_shiftedCoeff]
    exact (degZ₂_le_iff.1 (degZ₂_taylor_C_le (S.coeff b) x₀) a).trans (degZ₂_coeff_le_degZ S b)

private theorem natDegree_shiftedCoeff_le (S : F[X][X][X]) (x₀ : F) (a : ℕ) :
    (shiftedCoeff S x₀ a).natDegree ≤ S.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun b hb => by
    rw [coeff_shiftedCoeff, coeff_eq_zero_of_natDegree_lt hb, map_zero, coeff_zero]

private theorem shiftedCoeff_weighted_le {S : F[X][X][X]} {x₀ : F} {w D : ℕ}
    (hS_wd : ∀ a b, ((S.coeff b).coeff a) ≠ 0 → a + w * b ≤ D)
    {a b : ℕ} (hab : (shiftedCoeff S x₀ a).coeff b ≠ 0) :
    a + w * b ≤ D := by
  rw [coeff_shiftedCoeff] at hab
  have ha_le : a ≤ (S.coeff b).natDegree := by
    simpa only [natDegree_taylor] using le_natDegree_of_ne_zero hab
  have hle := hS_wd (S.coeff b).natDegree b
    (leadingCoeff_ne_zero.2 fun h0 => hab (by simp [h0]))
  omega

private theorem shiftedCoeff_eq_zero_of_gt {S : F[X][X][X]} {x₀ : F} {w D : ℕ}
    (hS_wd : ∀ a b, ((S.coeff b).coeff a) ≠ 0 → a + w * b ≤ D)
    {a : ℕ} (ha : D < a) :
    shiftedCoeff S x₀ a = 0 := by
  ext b : 2
  by_contra hne
  have := shiftedCoeff_weighted_le hS_wd (by simpa using hne)
  omega

/-- Expanding `S(Z, X + x₀, Y)` mapped under `ψ : F[Z] →+* A` and evaluated at `W ∈ A[X]`. -/
private theorem eval_map_shifted_eq_sum {A : Type*} [CommRing A]
    (ψ : F[X] →+* A) (S : F[X][X][X]) (x₀ : F) {w D : ℕ}
    (hS_wd : ∀ a b, ((S.coeff b).coeff a) ≠ 0 → a + w * b ≤ D) (W : A[X]) :
    ((S.map (Polynomial.taylorAlgHom (C x₀)).toRingHom).map (Polynomial.mapRingHom ψ)).eval W =
      ∑ a ∈ range (D + 1), (shiftedCoeff S x₀ a).eval₂ (C.comp ψ) W * X ^ a := by
  set Sshift : F[X][X][X] := S.map (Polynomial.taylorAlgHom (C x₀)).toRingHom
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le
    (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le))]
  have hinner (b : ℕ) : (Sshift.map (Polynomial.mapRingHom ψ)).coeff b =
      ∑ a ∈ range (D + 1), C (ψ ((shiftedCoeff S x₀ a).coeff b)) * X ^ a := by
    have hSc : Sshift.coeff b = taylor (C x₀) (S.coeff b) := coeff_map _ _
    rw [coeff_map]
    change (Sshift.coeff b).map ψ = _
    rw [Polynomial.as_sum_range' _ (D + 1) (Nat.lt_succ_of_le <|
      Polynomial.natDegree_map_le.trans <| natDegree_le_iff_coeff_eq_zero.2 fun a ha =>
        by_contra fun hne => absurd (shiftedCoeff_weighted_le hS_wd (a := a) (b := b)
          (by rwa [coeff_shiftedCoeff, ← hSc])) (by omega))]
    exact Finset.sum_congr rfl fun a _ => by
      rw [coeff_map, ← C_mul_X_pow_eq_monomial, coeff_shiftedCoeff, hSc]
  have heval (a : ℕ) : (shiftedCoeff S x₀ a).eval₂ (C.comp ψ) W =
      ∑ b ∈ range (S.natDegree + 1), C (ψ ((shiftedCoeff S x₀ a).coeff b)) * W ^ b :=
    eval₂_eq_sum_range' (C.comp ψ) (Nat.lt_succ_of_le (natDegree_shiftedCoeff_le S x₀ a)) W
  change ∑ b ∈ range (S.natDegree + 1),
      (Sshift.map (Polynomial.mapRingHom ψ)).coeff b * W ^ b = _
  sum_ring [hinner, heval]

/-- Shifting `S(Z, X, P(X))` by `x₀` after mapping `F[Z] →+* A` matches evaluating `Sshift` at
`taylor (ψ (C x₀)) P`. -/
theorem taylor_eval_map_eq_sum {A : Type*} [CommRing A]
    (ψ : F[X] →+* A) (S : F[X][X][X]) (x₀ : F) {w D : ℕ}
    (hS_wd : ∀ a b, ((S.coeff b).coeff a) ≠ 0 → a + w * b ≤ D) (P : A[X]) :
    taylor (ψ (C x₀)) ((S.map (Polynomial.mapRingHom ψ)).eval P) =
      ∑ a ∈ range (D + 1),
        (shiftedCoeff S x₀ a).eval₂ (C.comp ψ) (taylor (ψ (C x₀)) P) * X ^ a := by
  let τ : A[X] →+* A[X] := (Polynomial.taylorAlgHom (ψ (C x₀))).toRingHom
  have hcomm : τ.comp (Polynomial.mapRingHom ψ) =
      (Polynomial.mapRingHom ψ).comp (Polynomial.taylorAlgHom (C x₀)).toRingHom := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro p
      simp [τ, taylor_C]
    · simp [τ, taylor_X]
  have hhom := Polynomial.hom_eval₂ (S.map (Polynomial.mapRingHom ψ)) (RingHom.id A[X]) τ P
  rw [RingHom.comp_id, Polynomial.eval₂_id, Polynomial.eval₂_map, hcomm, ← Polynomial.eval₂_map,
    ← Polynomial.eval_map] at hhom
  exact hhom.trans (eval_map_shifted_eq_sum ψ S x₀ hS_wd (τ P))

/-- Universal `γ²`-scaled Taylor recurrence polynomials `N_n(Z, Y) ∈ F[Z][Y]` (zero `PowerSeries`).
-/
noncomputable def recPoly (S : F[X][X][X]) (x₀ : F) (s : ℕ) : ℕ → F[X][X]
  | 0 => X
  | n + 1 =>
    let S₀ := S.map (Polynomial.evalRingHom (C x₀))
    let γ := S₀.derivative
    let U : (F[X][X])[X] := ∑ k ∈ (Icc 1 n).attach, C (recPoly S x₀ s k.val) * X ^ k.val
    Neg.neg (∑ a ∈ range (n + 2), ∑ j ∈ range (s + 1),
      if (a = 0 ∧ j = 0) ∨ (a = 0 ∧ j = 1) then 0
      else hasseDeriv j (shiftedCoeff S x₀ a) * γ ^ (2 * a + j - 2) *
        (U ^ j).coeff (n + 1 - a))
termination_by n => n
decreasing_by
  have := (Finset.mem_Icc.1 k.property).2
  omega

/-- Truncated universal series `U_M(T) = ∑_{k=1}^M N_k(Z, Y) T^k ∈ (F[Z][Y])[T]`. -/
private noncomputable def recU (S : F[X][X][X]) (x₀ : F) (s M : ℕ) : (F[X][X])[X] :=
  ∑ k ∈ Icc 1 M, C (recPoly S x₀ s k) * X ^ k

private theorem coeff_recU_zero (S : F[X][X][X]) (x₀ : F) (s M : ℕ) :
    (recU S x₀ s M).coeff 0 = 0 := by
  rw [recU, coeff_sum_Icc_C_mul_X_pow, ite_eq_right (by omega)]

private theorem coeff_recU (S : F[X][X][X]) (x₀ : F) (s M k : ℕ) :
    (recU S x₀ s M).coeff k = if 1 ≤ k ∧ k ≤ M then recPoly S x₀ s k else 0 :=
  coeff_sum_Icc_C_mul_X_pow 1 M k (recPoly S x₀ s)

private theorem recPoly_succ (S : F[X][X][X]) (x₀ : F) (s n : ℕ) :
    recPoly S x₀ s (n + 1) =
      -(∑ a ∈ range (n + 2), ∑ j ∈ range (s + 1),
        if (a = 0 ∧ j = 0) ∨ (a = 0 ∧ j = 1) then 0
        else hasseDeriv j (shiftedCoeff S x₀ a) *
          (S.map (Polynomial.evalRingHom (C x₀))).derivative ^ (2 * a + j - 2) *
          ((recU S x₀ s n) ^ j).coeff (n + 1 - a)) := by
  rw [recPoly]
  rw [Finset.sum_attach (Icc 1 n) (fun k => C (recPoly S x₀ s k) * X ^ k)]
  rfl

/-- Degree bound on coefficients of `U ^ j` when `U.coeff 0 = 0` and
`deg (U.coeff k) ≤ (2 * k - 1) * B` for all `k ≥ 1`. -/
private theorem deg_pow_coeff_le {R : Type*} [CommRing R] (db : DegBound R)
    {U : R[X]} {B : ℕ} (hU0 : U.coeff 0 = 0)
    (hUk : ∀ k, 1 ≤ k → U.coeff k ≠ 0 → db.deg (U.coeff k) ≤ (2 * k - 1) * B) :
    ∀ j t, (U ^ j).coeff t ≠ 0 → j ≤ t ∧ db.deg ((U ^ j).coeff t) ≤ (2 * t - j) * B := by
  intro j
  induction j with
  | zero => exact fun | 0, _ => by simp [db.one] | _ + 1, hne => by simp [coeff_one] at hne
  | succ j ih =>
    intro t hne
    refine ⟨by_contra fun hlt =>
      hne (coeff_pow_eq_zero_of_lt_of_coeff_zero hU0 (j + 1) t (by omega)), ?_⟩
    rw [pow_succ, coeff_mul]
    refine db.sum_le _ _ fun x hx => ?_
    have := Finset.mem_antidiagonal.1 hx
    by_cases h1 : (U ^ j).coeff x.1 = 0
    · simp [h1, db.zero]
    · by_cases h2 : U.coeff x.2 = 0
      · simp [h2, db.zero]
      · have hIH := ih x.1 h1
        have hx2 : 1 ≤ x.2 := Nat.pos_of_ne_zero fun h0 => h2 (h0 ▸ hU0)
        exact (db.mul_le _ _).trans <| (Nat.add_le_add hIH.2 (hUk x.2 hx2 h2)).trans_eq <|
          (add_mul _ _ B).symm.trans (congrArg (· * B) (by omega))

/-- Generic degree bound for `recPoly` under any `DegBound` on `F[Z][Y]`. -/
private theorem deg_recPoly_le (db : DegBound F[X][X])
    {S : F[X][X][X]} {x₀ : F} {s B : ℕ}
    (hS : ∀ a j, db.deg (hasseDeriv j (shiftedCoeff S x₀ a)) ≤ B)
    (hγ : db.deg (S.map (Polynomial.evalRingHom (C x₀))).derivative ≤ B) :
    ∀ n, 1 ≤ n → db.deg (recPoly S x₀ s n) ≤ (2 * n - 1) * B := by
  refine fun n => Nat.strongRecOn n fun n ih hn => ?_
  rcases n with _ | m
  · omega
  · have hUpow := deg_pow_coeff_le db (coeff_recU_zero S x₀ s m) (B := B) fun k hk hne => by
      rw [coeff_recU] at hne ⊢
      split_ifs at hne ⊢ with hkm <;> [exact ih k (by omega) hkm.1; exact absurd rfl hne]
    rw [recPoly_succ, db.neg]
    refine db.sum_le _ _ fun a ha => db.sum_le _ _ fun j _ => ?_
    have ha_le : a ≤ m + 1 := Nat.lt_succ_iff.1 (mem_range.1 ha)
    split_ifs with hskip
    · simp [db.zero]
    · by_cases hU0 : ((recU S x₀ s m) ^ j).coeff (m + 1 - a) = 0
      · simp [hU0, db.zero]
      · have hUdeg := hUpow j (m + 1 - a) hU0
        refine (db.mul_le _ _).trans <| (Nat.add_le_add (db.mul_le _ _) le_rfl).trans <|
          (Nat.add_le_add (Nat.add_le_add (hS a j)
            ((db.pow_le _ (2 * a + j - 2)).trans (Nat.mul_le_mul_left _ hγ)))
            hUdeg.2).trans_eq ?_
        rw [← one_add_mul, ← add_mul]
        exact congrArg (· * B) (by omega)

theorem degZ₂_recPoly_le {S : F[X][X][X]} {x₀ : F} {s B_Z : ℕ}
    (hS_degZ : degZ S ≤ B_Z) :
    ∀ n, 1 ≤ n → degZ₂ (recPoly S x₀ s n) ≤ (2 * n - 1) * B_Z :=
  deg_recPoly_le (DegBound.degZ₂ F)
    (fun a j => (degZ₂_hasseDeriv_le j _).trans ((degZ₂_shiftedCoeff_le S x₀ a).trans hS_degZ))
    ((degZ₂_derivative_le _).trans (by
      rw [← shiftedCoeff_zero]; exact (degZ₂_shiftedCoeff_le S x₀ 0).trans hS_degZ))

theorem natDegree_recPoly_le {S : F[X][X][X]} {x₀ : F} {s : ℕ}
    (hS_deg : S.natDegree ≤ s) :
    ∀ n, 1 ≤ n → (recPoly S x₀ s n).natDegree ≤ (2 * n - 1) * s := by
  refine deg_recPoly_le (DegBound.natDegree F[X]) (fun a j => ?_) ?_
  · exact (Polynomial.natDegree_hasseDeriv_le _ j).trans
      ((Nat.sub_le _ _).trans ((natDegree_shiftedCoeff_le S x₀ a).trans hS_deg))
  · exact (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans (Polynomial.natDegree_map_le.trans hS_deg))

private theorem eval₂_shifted_comp_mul_X_coeff {A : Type*} [CommRing A]
    (S : F[X][X][X]) (x₀ : F) {s w D : ℕ} (hS_deg : S.natDegree ≤ s)
    (hS_wd : ∀ a b, ((S.coeff b).coeff a) ≠ 0 → a + w * b ≤ D)
    (φ : F[X][X] →+* A) (g : A) (U : A[X]) (n : ℕ) :
    (∑ a ∈ range (D + 1),
      (shiftedCoeff S x₀ a).eval₂ (C.comp (φ.comp C)) (C (φ X) + C g * U) *
        (C (g ^ 2) * X) ^ a).coeff n =
      ∑ a ∈ range (n + 1), ∑ j ∈ range (s + 1),
        φ (hasseDeriv j (shiftedCoeff S x₀ a)) * g ^ (2 * a + j) * (U ^ j).coeff (n - a) := by
  rw [finsetSum_coeff,
    ← Finset.sum_subset (range_mono (Nat.succ_le_succ (min_le_left D n))) fun a ha hna => by
      rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow', ite_eq_right (by grind)],
    ← Finset.sum_subset (range_mono (Nat.succ_le_succ (min_le_right D n))) fun a ha hna =>
      Finset.sum_eq_zero fun _ _ => by
        simp [shiftedCoeff_eq_zero_of_gt (a := a) hS_wd (by grind)]]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow', ite_eq_left (by grind),
    eval₂_add_eq_sum_hasseDeriv _ _ ((natDegree_shiftedCoeff_le S x₀ a).trans hS_deg),
    Finset.sum_mul, finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Polynomial.hom_eval₂ _ (φ.comp C) (C : A →+* A[X]) (φ X), ← Polynomial.hom_eval₂ _ C φ X,
      Polynomial.eval₂_C_X, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, mul_right_comm _ (U ^ j),
      ← C_mul, coeff_C_mul, ← pow_mul, mul_assoc (φ _), ← pow_add, add_comm j]

/-- Specialization uniqueness: for any domain homomorphism `φ : F[Z][Y] →+* A` with `φ S₀ = 0`
and `φ γ ≠ 0`, any polynomial `W ∈ A[X]` solving `∑_a S̃_a(W) X^a = 0` with `W(0) = φ Y`
satisfies `(φ γ)^(2 n - 1) * W.coeff n = φ (N_n)` for every `n ≥ 1`. -/
theorem coeff_eq_map_recPoly {A : Type*} [CommRing A] [IsDomain A]
    {S : F[X][X][X]} {x₀ : F} {s w D : ℕ}
    (hs1 : 1 ≤ s) (hS_deg : S.natDegree ≤ s)
    (hS_wd : ∀ a b, ((S.coeff b).coeff a) ≠ 0 → a + w * b ≤ D)
    (φ : F[X][X] →+* A)
    (hγ_ne : φ (S.map (Polynomial.evalRingHom (C x₀))).derivative ≠ 0)
    {W : A[X]} (hW0 : W.coeff 0 = φ X)
    (hWeq : ∑ a ∈ range (D + 1), (shiftedCoeff S x₀ a).eval₂ (C.comp (φ.comp C)) W * X ^ a = 0) :
    ∀ n, 1 ≤ n →
      (φ (S.map (Polynomial.evalRingHom (C x₀))).derivative) ^ (2 * n - 1) * W.coeff n =
      φ (recPoly S x₀ s n) := by
  set γ := (S.map (Polynomial.evalRingHom (C x₀))).derivative
  set g : A := φ γ
  set U_W : A[X] := ∑ k ∈ Icc 1 W.natDegree, C (g ^ (2 * k - 1) * W.coeff k) * X ^ k
  have hU_W_zero : U_W.coeff 0 = 0 := by simp [U_W]
  have hU_W_coeff : ∀ k, 1 ≤ k → U_W.coeff k = g ^ (2 * k - 1) * W.coeff k := fun k hk1 => by
    rw [coeff_sum_Icc_C_mul_X_pow]
    split_ifs with hk <;> [rfl; rw [coeff_eq_zero_of_natDegree_lt (p := W) (by omega), mul_zero]]
  have hW_comp : W.comp (C (g ^ 2) * X) = C (φ X) + C g * U_W := by
    ext (_ | k)
    · rw [Polynomial.comp_C_mul_X_coeff]
      simp [hU_W_zero, hW0]
    · rw [Polynomial.comp_C_mul_X_coeff, coeff_add, coeff_C_succ, zero_add, coeff_C_mul,
        hU_W_coeff (k + 1) (by omega), ← pow_mul, mul_comm (W.coeff _), ← mul_assoc, ← pow_succ']
      rfl
  have hcomp0 : ∑ a ∈ range (D + 1),
      (shiftedCoeff S x₀ a).eval₂ (C.comp (φ.comp C)) (C (φ X) + C g * U_W) *
        (C (g ^ 2) * X) ^ a = 0 := by
    rw [← hW_comp, ← Polynomial.zero_comp (p := C (g ^ 2) * X), ← hWeq, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    refine congrArg (· * _) ?_
    have hev := (Polynomial.hom_eval₂ (shiftedCoeff S x₀ a) (C.comp (φ.comp C))
      (Polynomial.compRingHom (C (g ^ 2) * X)) W).symm
    rwa [show (Polynomial.compRingHom (C (g ^ 2) * X)).comp (C.comp (φ.comp C)) =
      C.comp (φ.comp C) from RingHom.ext fun _ => by simp [Polynomial.compRingHom]] at hev
  refine fun n => Nat.strongRecOn n fun
    | 0, _, hn => by omega
    | m + 1, ih, _ => by
      have hagree : ∀ k ≤ m, U_W.coeff k = ((recU S x₀ s m).map φ).coeff k := fun
        | 0, _ => by simp [hU_W_zero, coeff_recU_zero]
        | k + 1, hk => by
          rw [coeff_map, coeff_recU, ite_eq_left ⟨by omega, hk⟩, hU_W_coeff (k + 1) (by omega)]
          exact ih (k + 1) (by omega) (by omega)
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hγ_ne))
      rw [mul_sub, recPoly_succ, map_neg, mul_neg, sub_neg_eq_add,
        show g ^ 2 * (g ^ (2 * (m + 1) - 1) * W.coeff (m + 1)) =
          ∑ a ∈ range (m + 2), ∑ j ∈ range (s + 1),
            if a = 0 ∧ j = 1 then g ^ 2 * (g ^ (2 * (m + 1) - 1) * W.coeff (m + 1)) else 0 by
          simp [ite_and, Finset.sum_ite_eq', show 1 < s + 1 by omega]]
      simp_rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine ((Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun j _ => ?_).symm.trans
        (eval₂_shifted_comp_mul_X_coeff S x₀ hS_deg hS_wd φ g U_W (m + 1)).symm).trans
        (by rw [hcomp0, coeff_zero])
      have ha_le : a ≤ m + 1 := Nat.lt_succ_iff.1 (mem_range.1 ha)
      by_cases h00 : a = 0 ∧ j = 0
      · simp [h00.1, h00.2, coeff_one]
      · by_cases h01 : a = 0 ∧ j = 1
        · simp only [h01.1, h01.2, and_self, ↓reduceIte, or_true, map_zero, mul_zero, add_zero,
            Nat.sub_zero, pow_one, shiftedCoeff_zero, hasseDeriv_one',
            hU_W_coeff (m + 1) (by omega), zero_add]
          ring
        · rw [ite_eq_right h01, zero_add, ite_eq_right (by tauto : ¬ ((a = 0 ∧ j = 0) ∨ _)),
            show g ^ (2 * a + j) = g ^ 2 * g ^ (2 * a + j - 2) by
              rw [← pow_add, Nat.add_sub_of_le (by omega)],
            (coeff_pow_eq_of_coeff_eq_of_coeff_zero hU_W_zero (by simp [coeff_recU_zero]) hagree j
              (m + 1 - a) (by omega)).trans (by rw [← Polynomial.map_pow, coeff_map]),
            map_mul, map_mul, map_pow, show φ γ = g from rfl]
          ring

end Cslib.Code.ProximityGap
