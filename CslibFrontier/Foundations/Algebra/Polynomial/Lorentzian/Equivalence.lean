/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.LogConcavity
public import CslibFrontier.Init
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of Lorentzian and Strongly Log-Concave Polynomials

Establishes the reverse implication from Gurvits strong log-concavity to the Lorentzian
conditions (Brändén–Huh 2020, Theorem 2.30) and deduces coefficientwise limit closure of
`IsLorentzian`.

## Main results

* `Cslib.Lorentzian.isLorentzian_iff_isStronglyLogConcave`: Brändén–Huh Theorem 2.30, showing
  `IsLorentzian d P ↔ IsStronglyLogConcave d P`.
* `Cslib.Lorentzian.isLorentzian_of_tendsto`: coefficientwise limit closure of `IsLorentzian d`.

## Implementation notes

In the reverse direction (`IsStronglyLogConcave → IsLorentzian`), quadratic log-concavity yields
`HasAtMostOnePosEig` of degree-`2` Hessians and M-convexity for degree `2`. For degrees `≥ 3`,
when two support monomials `α, β` have disjoint coordinate supports, log-concavity along a scaled
midpoint (`exists_mixed_of_concaveOn_log`) forces a mixed monomial `γ` whose `β`-weight and
`α`-excess are minimized via induction on `pderiv`. Coefficientwise limit closure transfers
log-concavity along `IsStronglyLogConcave` over the finite box `degFinset σ d`.
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open scoped BigOperators

section Equivalence

variable {σ : Type*}

/-- If `∂_k P` has M-convex support, then any two monomials in `P.support` sharing coordinate `k`
admit an exchange step. -/
private lemma exchange_of_pderiv_mconvex {P : MvPolynomial σ ℝ} {k : σ}
    (hmc : IsMConvexSupport (MvPolynomial.pderiv k P).support)
    {γ δ : σ →₀ ℕ} (hγ : γ ∈ P.support) (hδ : δ ∈ P.support)
    (hγk : 0 < γ k) (hδk : 0 < δ k) {r : σ} (hr : δ r < γ r) :
    ∃ j : σ, γ j < δ j ∧ γ - Finsupp.single r 1 + Finsupp.single j 1 ∈ P.support := by
  classical
  have hsub : ∀ {μ : σ →₀ ℕ}, μ ∈ P.support → 0 < μ k →
      μ - Finsupp.single k (1 : ℕ) ∈ (MvPolynomial.pderiv k P).support := fun hμ hk =>
    (mem_support_pderiv_iff k _).mpr (by rwa [tsub_add_cancel_of_le (finsupp_single_le_of_pos hk)])
  obtain ⟨j, hj', hstep⟩ := hmc _ (hsub hγ hγk) _ (hsub hδ hδk) r (by grind [Finsupp.tsub_apply])
  have hrew : (γ - Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ) +
      Finsupp.single j (1 : ℕ)) + Finsupp.single k (1 : ℕ) =
      γ - Finsupp.single r (1 : ℕ) + Finsupp.single j (1 : ℕ) := by
    ext m
    clear hmc hsub hstep
    grind [Finsupp.tsub_apply]
  exact ⟨j, by clear hmc hsub hstep hrew; grind [Finsupp.tsub_apply],
    hrew ▸ (mem_support_pderiv_iff k _).mp hstep⟩

private lemma eq_ite_one_of_sum_eq_one [DecidableEq σ] {s : Finset σ} {f : σ → ℕ} {a : σ}
    (hsum : ∑ k ∈ s, f k = 1) (ha : a ∈ s) (hfa : f a ≠ 0) :
    ∀ k ∈ s, f k = if k = a then 1 else 0 := fun k hk => by
  by_cases hka : k = a
  · subst hka
    have hle : f k ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
    simp only [↓reduceIte]
    omega
  · have hpair : f a + f k ≤ 1 := by
      rw [← hsum, ← Finset.sum_pair (Ne.symm hka)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => Nat.zero_le _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    simp only [hka, ↓reduceIte]
    omega

private lemma finset_sum_dec_at {s : Finset σ} {f g : σ → ℕ} {a : σ}
    (ha : a ∈ s) (hfa : 0 < f a)
    (hga : g a = f a - 1) (hrest : ∀ k ∈ s, k ≠ a → g k = f k) :
    ∑ k ∈ s, g k + 1 = ∑ k ∈ s, f k := by
  classical
  calc ∑ k ∈ s, g k + 1
      = ∑ k ∈ s, g k + ∑ k ∈ s, (if k = a then 1 else 0) := by
        simp only [Finset.sum_ite_eq', ha, ↓reduceIte]
    _ = ∑ k ∈ s, (g k + if k = a then 1 else 0) := (Finset.sum_add_distrib).symm
    _ = ∑ k ∈ s, f k := Finset.sum_congr rfl fun k hk => by
        by_cases hka : k = a
        · subst hka
          simp only [↓reduceIte, hga]
          omega
        · simp only [hka, ↓reduceIte, add_zero, hrest k hk hka]

private lemma finsupp_sum_filter_exchange (s : Finset σ)
    {γ : σ →₀ ℕ} {a b : σ} (ha : a ∈ s) (hγa : 0 < γ a) (hb : b ∉ s) :
    ∑ k ∈ s, (γ - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) k = (∑ k ∈ s, γ k) - 1 := by
  classical
  have h1 := finset_sum_dec_at (s := s) (f := fun k => γ k)
    (g := fun k => (γ - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) k) ha hγa
    (by
      have hba : b ≠ a := fun h => hb (h ▸ ha)
      grind [Finsupp.tsub_apply])
    (fun k hk hka => by
      have hbk : b ≠ k := fun h => hb (h ▸ hk)
      grind [Finsupp.tsub_apply])
  omega

private lemma hessian_zero_coeff_eq [DecidableEq σ] (P : MvPolynomial σ ℝ) (i j : σ) :
    MvPolynomial.hessian 0 P i j =
      if i = j then 2 * P.coeff (Finsupp.single i 2)
      else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  simp only [MvPolynomial.hessian, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
    MvPolynomial.coeff_pderiv, zero_add]
  by_cases hij : i = j
  · subst hij
    rw [← Finsupp.single_add, Finsupp.single_eq_same]
    simp only [↓reduceIte, FunLike.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, Nat.cast_one]
    ring
  · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]
    simp only [hij, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one]

/-- A monomial `γ` mixing coordinates from disjoint supports of `α` and `β` without leaving
their union. -/
private structure IsMixedMonomial (α β γ : σ →₀ ℕ) : Prop where
  exists_left : ∃ a : σ, 0 < α a ∧ 0 < γ a
  exists_right : ∃ b : σ, 0 < β b ∧ 0 < γ b
  subset_union : ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k

private lemma eval_mul_le_sq_midpoint {P : MvPolynomial σ ℝ} (hnn : ∀ α, 0 ≤ P.coeff α)
    (hP0 : P ≠ 0) (hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)))
    {x y : σ → ℝ} (hx : x ∈ posOrthant σ) (hy : y ∈ posOrthant σ) :
    MvPolynomial.eval x P * MvPolynomial.eval y P ≤
      (MvPolynomial.eval ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) P) ^ 2 := by
  have hp1 := eval_pos_of_nonneg_ne_zero hnn hP0 hx
  have hp2 := eval_pos_of_nonneg_ne_zero hnn hP0 hy
  have hpm := eval_pos_of_nonneg_ne_zero hnn hP0
    (convex_posOrthant σ hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num))
  have hmid := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hmid
  refine (Real.log_le_log_iff (mul_pos hp1 hp2) (sq_pos_of_pos hpm)).mp ?_
  rw [Real.log_mul hp1.ne' hp2.ne', Real.log_pow]
  cast_linarith

variable [Fintype σ]

private lemma isLorentzian_imp_isStronglyLogConcave
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    IsStronglyLogConcave d P := by
  refine ⟨hP.isHomogeneous, hP.coeff_nonneg, fun α => ?_⟩
  by_cases hle : (∑ i : σ, α i) ≤ d
  · exact (hP.iterPDeriv α hle).concaveOn_log_and_hessian.1
  · exact Or.inl (iterPDeriv_eq_zero_of_lt hP.isHomogeneous (by omega))

private lemma eval_deg_two_eq_half_quad
    {Q : MvPolynomial σ ℝ} (hQ : Q.IsHomogeneous 2) (x : σ → ℝ) :
    MvPolynomial.eval x Q = (1 / 2 : ℝ) * dotProduct x ((MvPolynomial.hessian 0 Q).mulVec x) := by
  have h := dotProduct_hessian_mulVec_self hQ x
  rw [hessian_eq_zero_eval_of_deg_two hQ x] at h
  cast_linarith

private lemma hasAtMostOnePosEig_of_deg_two_concaveOn_log
    {Q : MvPolynomial σ ℝ} (hQ : Q.IsHomogeneous 2) (hnn : ∀ α, 0 ≤ Q.coeff α)
    (hconc : Q = 0 ∨ ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x Q))) :
    HasAtMostOnePosEig (MvPolynomial.hessian 0 Q) := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    simpa only [hessian_zero] using hasAtMostOnePosEig_zero
  replace hconc := hconc.resolve_left hQ0
  set H := MvPolynomial.hessian 0 Q
  have hHsym : H.IsSymm := hessian_isSymm Q 0
  set w : σ → ℝ := fun _ => 1
  have hw : w ∈ posOrthant σ := fun _ => zero_lt_one
  have hQw : 0 < MvPolynomial.eval w Q := eval_pos_of_nonneg_ne_zero hnn hQ0 hw
  refine hasAtMostOnePosEig_of_orth_nonpos hHsym (w := w) fun v hv => ?_
  set B : ℝ := 2 * (∑ i : σ, |v i|) + 2
  have hB : 0 < B := by positivity
  set t : ℝ := B⁻¹
  have htv_lt : ∀ i : σ, |t * v i| < 1 := fun i => by
    have hle : |v i| ≤ ∑ j : σ, |v j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hB)]
    exact (inv_mul_lt_iff₀ hB).mpr (by linarith)
  have hmem_add : w + t • v ∈ posOrthant σ := fun i => by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_lt.mp (htv_lt i)).1]
  have hmem_sub : w + (-t) • v ∈ posOrthant σ := fun i => by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_lt.mp (htv_lt i)).2]
  have heval_pm : ∀ s : ℝ, MvPolynomial.eval (w + s • v) Q =
      MvPolynomial.eval w Q + (1 / 2 : ℝ) * s ^ 2 * dotProduct v (H.mulVec v) := fun s => by
    rw [eval_deg_two_eq_half_quad hQ, eval_deg_two_eq_half_quad hQ,
      quad_add_smul hHsym v w s, dotProduct_mulVec_symm hHsym v w, hv]
    ring
  have hmid := eval_mul_le_sq_midpoint hnn hQ0 hconc hmem_add hmem_sub
  rw [show (1 / 2 : ℝ) • (w + t • v) + (1 / 2 : ℝ) • (w + (-t) • v) = w by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring,
    heval_pm t, heval_pm (-t), neg_sq] at hmid
  have hpos_add : 0 < MvPolynomial.eval w Q + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H.mulVec v) :=
    heval_pm t ▸ eval_pos_of_nonneg_ne_zero hnn hQ0 hmem_add
  have hle : MvPolynomial.eval w Q + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H.mulVec v) ≤
      MvPolynomial.eval w Q := by nlinarith
  have ht2 : 0 < (1 / 2 : ℝ) * t ^ 2 := by positivity
  nlinarith

private lemma exists_pair_of_sum_eq_two {α : σ →₀ ℕ} (hα : ∑ k : σ, α k = 2) :
    ∃ a b : σ, α = Finsupp.single a 1 + Finsupp.single b 1 := by
  obtain ⟨a, hα_eq, hsum'⟩ := finsupp_exists_sub_single (m := 1) hα
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ k : σ, (α - Finsupp.single a (1 : ℕ)) k ≠ 0)
  exact ⟨a, b, by rw [hα_eq, finsupp_eq_single_of_sum_eq_one hsum' hb, add_comm]⟩

/-- Every degree-`2` nonnegative quadratic form whose Hessian has at most one positive eigenvalue
has M-convex support. -/
private lemma isMConvexSupport_of_deg_two_lorentzian
    {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous 2) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hH : HasAtMostOnePosEig (MvPolynomial.hessian 0 P)) :
    IsMConvexSupport P.support := by
  classical
  set H := MvPolynomial.hessian 0 P
  have hH_nonneg : ∀ a b, 0 ≤ H a b := fun a b => by
    dsimp only [H]
    rw [hessian_zero_coeff_eq]
    split_ifs
    · linarith [hnn (Finsupp.single a 2)]
    · exact hnn _
  have hH_pos_iff : ∀ a b : σ,
      0 < H a b ↔ Finsupp.single a 1 + Finsupp.single b 1 ∈ P.support := fun a b => by
    dsimp only [H]
    rw [hessian_zero_coeff_eq, MvPolynomial.mem_support_iff]
    by_cases hab : a = b
    · subst hab
      rw [← Finsupp.single_add]
      simp only [↓reduceIte]
      have hnn0 := hnn (Finsupp.single a 2)
      exact ⟨fun h h0 => by linarith, fun h => mul_pos two_pos (lt_of_le_of_ne hnn0 (Ne.symm h))⟩
    · simp only [hab, ↓reduceIte]
      exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (hnn _) (Ne.symm h)⟩
  -- Bilinear evaluation of `H` on 2-term combinations of standard basis vectors.
  have hbilin : ∀ (c₁ c₂ d₁ d₂ : ℝ) (p₁ p₂ q₁ q₂ : σ),
      dotProduct (c₁ • Pi.single p₁ 1 + c₂ • Pi.single p₂ 1)
        (H.mulVec (d₁ • Pi.single q₁ 1 + d₂ • Pi.single q₂ 1)) =
        c₁ * d₁ * H p₁ q₁ + c₁ * d₂ * H p₁ q₂ + c₂ * d₁ * H p₂ q₁ + c₂ * d₂ * H p₂ q₂ := by
    intro c₁ c₂ d₁ d₂ p₁ p₂ q₁ q₂
    have hsingle : ∀ p q : σ, dotProduct (Pi.single p 1) (H.mulVec (Pi.single q 1)) = H p q := by
      intro p q
      simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsingle]
    ring
  intro α hα β hβ i hi
  have hdegα := sum_eq_of_mem_support hdeg hα
  have hdegβ := sum_eq_of_mem_support hdeg hβ
  have hsum_rem := finsupp_sum_sub_single (α := α) (i := i) (by omega)
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ m : σ, (α - Finsupp.single i (1 : ℕ)) m ≠ 0)
  have hrem_eq : α - Finsupp.single i (1 : ℕ) = Finsupp.single k (1 : ℕ) :=
    finsupp_eq_single_of_sum_eq_one (by omega) hk
  have hα_eq : α = Finsupp.single i 1 + Finsupp.single k 1 := by
    rw [← tsub_add_cancel_of_le (finsupp_single_le_of_pos (α := α) (i := i) (by omega)),
      hrem_eq, add_comm]
  obtain ⟨a, b, hβ_eq⟩ := exists_pair_of_sum_eq_two hdegβ
  have hHki : 0 < H k i := (hH_pos_iff k i).mpr (by rw [add_comm, ← hα_eq]; exact hα)
  have hHab : 0 < H a b := (hH_pos_iff a b).mpr (hβ_eq ▸ hβ)
  have hlt_of_eq : ∀ {a' b' : σ}, β = Finsupp.single a' 1 + Finsupp.single b' 1 →
      (k = a' ∨ (k ≠ a' ∧ k ≠ b')) → α b' < β b' := fun {a' b'} hβ' hk' => by
    have hi' := hi
    rw [hα_eq, hβ'] at hi' ⊢
    simp only [add_apply, Finsupp.single_apply] at hi' ⊢
    rcases hk' with rfl | ⟨_, _⟩ <;> split_ifs at hi' ⊢ <;> subst_vars <;>
      first | omega | contradiction
  have hmatch : ∀ a' b' : σ, β = Finsupp.single a' 1 + Finsupp.single b' 1 → k = a' →
      ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ P.support :=
    fun a' b' hβ' hka' => ⟨b', hlt_of_eq hβ' (Or.inl hka'), by
      rw [hrem_eq, hka', ← hβ']
      exact hβ⟩
  by_cases hka : k = a
  · exact hmatch a b hβ_eq hka
  · by_cases hkb : k = b
    · exact hmatch b a (by rw [hβ_eq, add_comm]) hkb
    · by_cases hHka : 0 < H k a
      · exact ⟨a, hlt_of_eq (by rw [hβ_eq, add_comm]) (Or.inr ⟨hkb, hka⟩),
          hrem_eq ▸ (hH_pos_iff k a).mp hHka⟩
      · by_cases hHkb : 0 < H k b
        · exact ⟨b, hlt_of_eq hβ_eq (Or.inr ⟨hka, hkb⟩), hrem_eq ▸ (hH_pos_iff k b).mp hHkb⟩
        · exfalso
          have hka0 : H k a = 0 := le_antisymm (not_lt.mp hHka) (hH_nonneg k a)
          have hkb0 : H k b = 0 := le_antisymm (not_lt.mp hHkb) (hH_nonneg k b)
          let u : σ → ℝ := (1 : ℝ) • Pi.single a 1 + (1 : ℝ) • Pi.single b 1
          have hu_pos : 0 < dotProduct u (H.mulVec u) := by
            rw [hbilin, hH.isSymm.apply a b]
            linarith [hH_nonneg a a, hH_nonneg b b]
          set C := H a i + H b i
          set M : ℝ := C ^ 2 / (dotProduct u (H.mulVec u) * H k i) + 1
          let v : σ → ℝ := M • Pi.single k 1 + (1 : ℝ) • Pi.single i 1
          have hcs := hH.cauchy_sylvester u v hu_pos
          rw [hbilin 1 1 M 1, hbilin M 1 M 1, hH.isSymm.apply k a, hH.isSymm.apply k b, hka0, hkb0,
            hH.isSymm.apply k i] at hcs
          have hpos_p : 0 < dotProduct u (H.mulVec u) * H k i := mul_pos hu_pos hHki
          have hmul_eq : dotProduct u (H.mulVec u) * (M * H k i) =
              C ^ 2 + dotProduct u (H.mulVec u) * H k i := by
            dsimp only [M]
            field_simp [hpos_p.ne']
          have hv_ge : 2 * (M * H k i) ≤
              M * M * H k k + M * 1 * H k i + 1 * M * H k i + 1 * 1 * H i i := by
            nlinarith [sq_nonneg M, hH_nonneg k k, hH_nonneg i i]
          dsimp only [C] at hmul_eq
          nlinarith

private lemma two_mul_three_pow_lt_four_pow (d : ℕ) :
    2 * (3 : ℝ) ^ (d + 3) < (4 : ℝ) ^ (d + 3) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (d + 3) := by positivity
    rw [show d + 1 + 3 = (d + 3) + 1 by omega, pow_succ (3 : ℝ), pow_succ (4 : ℝ)]
    linarith

end Equivalence

/-- For a degree-`(d + 3)` log-concave polynomial with two disjoint-support monomials `α, β`,
there must exist a mixed support monomial `γ` hitting both `supp α` and `supp β` inside their
union. -/
private lemma exists_mixed_of_concaveOn_log {σ : Type*} [Finite σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous (d + 3)) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)))
    {α β : σ →₀ ℕ} (hα : α ∈ P.support) (hβ : β ∈ P.support)
    (hdisj : ∀ k : σ, α k = 0 ∨ β k = 0) :
    ∃ γ ∈ P.support, IsMixedMonomial α β γ := by
  classical
  have := Fintype.ofFinite σ
  by_contra hNoMix
  push Not at hNoMix
  set SA := P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < α k)
  set SB := P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < β k)
  set A : ℝ := ∑ γ ∈ SA, P.coeff γ
  set B : ℝ := ∑ γ ∈ SB, P.coeff γ
  have hS_pos : ∀ {μ : σ →₀ ℕ}, μ ∈ P.support →
      0 < ∑ γ ∈ P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < μ k), P.coeff γ := fun {μ} hμ =>
    Finset.sum_pos' (fun γ _ => hnn γ)
      ⟨μ, Finset.mem_filter.mpr ⟨hμ, fun _ hk => hk⟩,
        lt_of_le_of_ne (hnn μ) (Ne.symm (MvPolynomial.mem_support_iff.mp hμ))⟩
  have hA_pos : 0 < A := hS_pos hα
  have hB_pos : 0 < B := hS_pos hβ
  set D : ℕ := d + 3
  set a : ℝ := (1 / A) ^ (1 / (D : ℝ))
  set b : ℝ := (1 / B) ^ (1 / (D : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (one_div_pos.mpr hA_pos) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (one_div_pos.mpr hB_pos) _
  have hpow_cancel : ∀ {X : ℝ}, 0 < X → X * ((1 / X) ^ (1 / (D : ℝ))) ^ D = 1 := fun {X} hX => by
    have hD_ne : (D : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul (one_div_nonneg.mpr hX.le),
      one_div_mul_cancel hD_ne, Real.rpow_one, mul_one_div_cancel hX.ne']
  have hAa : A * a ^ D = 1 := hpow_cancel hA_pos
  have hBb : B * b ^ D = 1 := hpow_cancel hB_pos
  -- Send coordinates outside `supp α ∪ supp β` to `0`, converging to `A t^D + B s^D`.
  let mkPt : ℝ → ℝ → ℝ → σ → ℝ := fun t s ε k =>
    if 0 < α k then t else if 0 < β k then s else ε
  have hmkPt_pos : ∀ {t s ε : ℝ}, 0 < t → 0 < s → 0 < ε → mkPt t s ε ∈ posOrthant σ :=
    fun ht hs hε k => by
      simp only [mkPt]
      split_ifs <;> assumption
  have heval_zero : ∀ t s : ℝ, MvPolynomial.eval (mkPt t s 0) P = A * t ^ D + B * s ^ D := by
    intro t s
    rw [MvPolynomial.eval_eq]
    have hprod_const : ∀ (γ : σ →₀ ℕ) (v : ℝ), γ ∈ P.support →
        (∀ k ∈ γ.support, mkPt t s 0 k = v) →
        ∏ k ∈ γ.support, (mkPt t s 0 k) ^ (γ k) = v ^ D := fun γ v hγ hv => by
      rw [Finset.prod_congr rfl fun k hk => by rw [hv k hk], Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← sum_eq_of_mem_support hdeg hγ]
      exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => Finsupp.notMem_support_iff.mp hk
    have hterm : ∀ γ ∈ P.support, P.coeff γ * ∏ k ∈ γ.support, (mkPt t s 0 k) ^ (γ k) =
        (if γ ∈ SA then P.coeff γ * t ^ D else 0) + (if γ ∈ SB then P.coeff γ * s ^ D else 0) := by
      intro γ hγ
      by_cases hγA : γ ∈ SA
      · have hγB : γ ∉ SB := fun hB => by
          have hdegγ := sum_eq_of_mem_support hdeg hγ
          obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : σ, γ k ≠ 0)
          have h1 := (Finset.mem_filter.mp hγA).2 k (Nat.pos_of_ne_zero hk)
          have h2 := (Finset.mem_filter.mp hB).2 k (Nat.pos_of_ne_zero hk)
          rcases hdisj k with h0 | h0 <;> omega
        simp only [hγA, hγB, ↓reduceIte, add_zero]
        rw [hprod_const γ t hγ fun k hk => by
          have hαk := (mem_filter.mp hγA).2 k (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
          simp only [mkPt, hαk, ↓reduceIte]]
      · by_cases hγB : γ ∈ SB
        · simp only [hγA, hγB, ↓reduceIte, zero_add]
          rw [hprod_const γ s hγ fun k hk => by
            have hβk := (mem_filter.mp hγB).2 k (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
            have hαk : ¬ 0 < α k := by rcases hdisj k with h0 | h0 <;> omega
            simp only [mkPt, hαk, hβk, ↓reduceIte]]
        · simp only [hγA, hγB, ↓reduceIte, add_zero]
          have hex_out : ∃ k₀ ∈ γ.support, α k₀ = 0 ∧ β k₀ = 0 := by
            by_contra hall
            push Not at hall
            have hin_union : ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k := fun k hk => by
              have := hall k (Finsupp.mem_support_iff.mpr hk.ne')
              omega
            refine hNoMix γ hγ ⟨?_, ?_, hin_union⟩
            · by_contra hnoA
              exact hγB <| Finset.mem_filter.mpr ⟨hγ, fun k hk =>
                (hin_union k hk).resolve_left fun hαk => hnoA ⟨k, hαk, hk⟩⟩
            · by_contra hnoB
              exact hγA <| Finset.mem_filter.mpr ⟨hγ, fun k hk =>
                (hin_union k hk).resolve_right fun hβk => hnoB ⟨k, hβk, hk⟩⟩
          obtain ⟨k₀, hk₀, hα0, hβ0⟩ := hex_out
          rw [Finset.prod_eq_zero hk₀ (by
            simp only [mkPt, hα0, hβ0, lt_self_iff_false, ↓reduceIte]
            exact zero_pow (Finsupp.mem_support_iff.mp hk₀)), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ← Finset.sum_mul, ← Finset.sum_mul]
  have hlim_eval : ∀ t s : ℝ,
      Filter.Tendsto (fun n : ℕ => MvPolynomial.eval (mkPt t s (1 / ((n : ℝ) + 1))) P)
        Filter.atTop (nhds (A * t ^ D + B * s ^ D)) := fun t s => by
    rw [← heval_zero t s, MvPolynomial.eval_eq]
    simp_rw [MvPolynomial.eval_eq]
    refine tendsto_finsetSum P.support fun γ _ => Filter.Tendsto.const_mul _ <|
      tendsto_finsetProd γ.support fun k _ => Filter.Tendsto.pow ?_ (γ k)
    simp only [mkPt]
    split_ifs <;> first | exact tendsto_const_nhds | exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- Apply midpoint log-concavity between `(2a, b)` and `(a, 2b)` and pass to the limit.
  have hineq_n : ∀ n : ℕ,
      MvPolynomial.eval (mkPt (2 * a) b (1 / ((n : ℝ) + 1))) P *
        MvPolynomial.eval (mkPt a (2 * b) (1 / ((n : ℝ) + 1))) P ≤
      (MvPolynomial.eval (mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) (1 / ((n : ℝ) + 1))) P) ^ 2 :=
    fun n => by
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hmid := eval_mul_le_sq_midpoint hnn (MvPolynomial.support_nonempty.mp ⟨α, hα⟩) hconc
        (hmkPt_pos (by positivity : 0 < 2 * a) hb_pos hε)
        (hmkPt_pos ha_pos (by positivity : 0 < 2 * b) hε)
      rwa [show (1 / 2 : ℝ) • mkPt (2 * a) b (1 / ((n : ℝ) + 1)) +
          (1 / 2 : ℝ) • mkPt a (2 * b) (1 / ((n : ℝ) + 1)) =
          mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) (1 / ((n : ℝ) + 1)) by
        ext k
        simp only [mkPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring] at hmid
  have hlim_le := le_of_tendsto_of_tendsto ((hlim_eval (2 * a) b).mul (hlim_eval a (2 * b)))
    ((hlim_eval ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b)).pow 2) (Filter.Eventually.of_forall hineq_n)
  have hscal : ∀ c₁ c₂ : ℝ, A * (c₁ * a) ^ D + B * (c₂ * b) ^ D = c₁ ^ D + c₂ ^ D := fun c₁ c₂ => by
    rw [mul_pow, mul_pow, ← mul_assoc, mul_comm A, mul_assoc, hAa,
      ← mul_assoc, mul_comm B, mul_assoc, hBb, mul_one, mul_one]
  rw [show A * (2 * a) ^ D + B * b ^ D = 2 ^ D + 1 by
        simpa only [one_mul, one_pow] using hscal 2 1,
    show A * a ^ D + B * (2 * b) ^ D = 1 + 2 ^ D by
        simpa only [one_mul, one_pow] using hscal 1 2,
    hscal] at hlim_le
  have hlin : (2 : ℝ) ^ D + 1 ≤ 2 * (3 / 2 : ℝ) ^ D := by
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ D + 1 by positivity,
      show (0 : ℝ) ≤ (3 / 2 : ℝ) ^ D by positivity]
  have hmul := mul_le_mul_of_nonneg_right hlin (by positivity : (0 : ℝ) ≤ 2 ^ D)
  have h4 : (2 : ℝ) ^ D * 2 ^ D = 4 ^ D := by
    rw [← mul_pow]
    norm_num
  have h3 : (3 / 2 : ℝ) ^ D * 2 ^ D = 3 ^ D := by
    rw [← mul_pow]
    norm_num
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  nlinarith [two_mul_three_pow_lt_four_pow d]

section ReverseEquivalence

variable {σ : Type*} [Fintype σ]

private lemma isStronglyLogConcave_pderiv
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStronglyLogConcave (d + 1) P) (i : σ) :
    IsStronglyLogConcave d (MvPolynomial.pderiv i P) := by
  refine ⟨isHomogeneous_pderiv hP.isHomogeneous i, isNonnegCoeff_pderiv hP.coeff_nonneg i,
    fun α => ?_⟩
  have hiter : iterPDeriv α (MvPolynomial.pderiv i P) =
      iterPDeriv (α + Finsupp.single i (1 : ℕ)) P := by
    rw [iterPDeriv_add_single, iterPDeriv_pderiv]
  rw [hiter]
  exact hP.concaveOn_log_iterPDeriv _

/-- Reverse direction of Brändén–Huh Theorem 2.30: strong log-concavity implies Lorentzian. -/
private lemma isStronglyLogConcave_imp_isLorentzian
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStronglyLogConcave d P) :
    IsLorentzian d P := by
  classical
  refine ⟨hP.isHomogeneous, hP.coeff_nonneg, ?_, fun α hα => ?_⟩
  · induction d generalizing P with
    | zero =>
      intro α hα _ _ i hi
      have hdegα := sum_eq_of_mem_support hP.isHomogeneous hα
      have := single_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    | succ d ih =>
      rcases d with _ | _ | d
      · intro α hα β hβ i hi
        have hdeg : ∀ μ ∈ P.support, ∑ k : σ, μ k = 1 := fun μ hμ =>
          sum_eq_of_mem_support hP.isHomogeneous hμ
        obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hdeg β hβ]; decide)
        have hα_eq := finsupp_eq_single_of_sum_eq_one (hdeg α hα) (by omega : α i ≠ 0)
        have hβ_eq := finsupp_eq_single_of_sum_eq_one (hdeg β hβ) hj
        refine ⟨j, ?_, ?_⟩
        · rw [hα_eq, hβ_eq, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (fun h => lt_irrefl _ (h ▸ hα_eq ▸ hβ_eq ▸ hi))]
          omega
        · rw [hα_eq, tsub_self, zero_add, ← hβ_eq]
          exact hβ
      · exact isMConvexSupport_of_deg_two_lorentzian hP.isHomogeneous hP.coeff_nonneg <|
          hasAtMostOnePosEig_of_deg_two_concaveOn_log hP.isHomogeneous hP.coeff_nonneg
            (by simpa only [iterPDeriv_zero] using hP.concaveOn_log_iterPDeriv 0)
      · have hih := fun k => ih (isStronglyLogConcave_pderiv hP k)
        intro α hα β hβ i hi
        by_cases hsh : ∃ k : σ, 0 < α k ∧ 0 < β k
        · obtain ⟨k, hαk, hβk⟩ := hsh
          exact exchange_of_pderiv_mconvex (hih k) hα hβ hαk hβk hi
        · -- Disjoint supports: minimize `(d + 4) * wB + excess` over mixed monomials.
          push Not at hsh
          have hdisj : ∀ k : σ, α k = 0 ∨ β k = 0 := fun k =>
            (eq_or_ne (α k) 0).imp_right fun h0 =>
              Nat.eq_zero_of_le_zero (hsh k (Nat.pos_of_ne_zero h0))
          have hdisj_ne : ∀ {a b : σ}, 0 < α a → 0 < β b → b ≠ a := fun {a _} ha hb h => by
            have := h ▸ hb
            rcases hdisj a with h0 | h0 <;> omega
          have hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (eval x P)) :=
            (iterPDeriv_zero P ▸ hP.concaveOn_log_iterPDeriv 0).resolve_left
              (support_nonempty.mp ⟨α, hα⟩)
          let FA := univ.filter (fun k : σ => 0 < α k)
          let FB := univ.filter (fun k : σ => 0 < β k)
          have hmemA : ∀ {k : σ}, k ∈ FA ↔ 0 < α k := fun {_} => by simp [FA]
          have hmemB : ∀ {k : σ}, k ∈ FB ↔ 0 < β k := fun {_} => by simp [FB]
          have hsum_deg : ∀ {μ : σ →₀ ℕ} {s : Finset σ}, μ ∈ P.support →
              (∀ k, 0 < μ k → k ∈ s) → ∑ k ∈ s, μ k = d + 3 := fun {μ s} hμ hs => by
            rw [← sum_eq_of_mem_support hP.isHomogeneous hμ, sum_subset (subset_univ _)]
            exact fun k _ hk => Nat.eq_zero_of_not_pos fun hpos => hk (hs k hpos)
          let Mix := P.support.filter (fun γ => IsMixedMonomial α β γ)
          let wB : (σ →₀ ℕ) → ℕ := fun γ => ∑ k ∈ FB, γ k
          let excess : (σ →₀ ℕ) → ℕ := fun γ => ∑ k ∈ FA, (γ k - α k)
          let score : (σ →₀ ℕ) → ℕ := fun γ => (d + 4) * wB γ + excess γ
          have hMix_ne : Mix.Nonempty :=
            let ⟨γ, hγ, hm⟩ := exists_mixed_of_concaveOn_log hP.isHomogeneous hP.coeff_nonneg
              hconc hα hβ hdisj
            ⟨γ, mem_filter.mpr ⟨hγ, hm⟩⟩
          have hstep_Mix : ∀ {μ : σ →₀ ℕ} {r a : σ},
              (∀ k : σ, 0 < μ k → 0 < α k ∨ 0 < β k) → 0 < α a →
              μ - Finsupp.single r 1 + Finsupp.single a 1 ∈ P.support →
              0 < wB (μ - Finsupp.single r 1 + Finsupp.single a 1) →
              μ - Finsupp.single r 1 + Finsupp.single a 1 ∈ Mix := fun {μ r a} hsupp hαa hm hp =>
            mem_filter.mpr ⟨hm, ⟨⟨a, hαa, by
              simp only [add_apply, Finsupp.single_eq_same]
              omega⟩,
              let ⟨b', hb', hμ'⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
              ⟨b', hmemB.mp hb', Nat.pos_of_ne_zero hμ'⟩,
              fun k hk => if hka : k = a then Or.inl (hka ▸ hαa) else
                hsupp k (by
                  rw [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hka, add_zero] at hk
                  omega)⟩⟩
          obtain ⟨γ, hγMix, hγmin⟩ := exists_min_image Mix score hMix_ne
          obtain ⟨hγ_supp, hγ_mix⟩ := mem_filter.mp hγMix
          obtain ⟨b₀, hβb₀, hγb₀⟩ := hγ_mix.exists_right
          have hαb₀ : α b₀ = 0 := (hdisj b₀).resolve_right (by omega)
          have hwB_eq1 : wB γ = 1 := by
            have hle1 : γ b₀ ≤ wB γ := single_le_sum (fun _ _ => Nat.zero_le _) (hmemB.mpr hβb₀)
            by_contra hne1
            obtain ⟨a₀, hαa₀, hγa₀⟩ := hγ_mix.exists_left
            obtain ⟨j, hj, hγ₁⟩ :=
              exchange_of_pderiv_mconvex (hih a₀) hγ_supp hα hγa₀ hαa₀ (r := b₀) (by omega)
            set γ₁ := γ - Finsupp.single b₀ (1 : ℕ) + Finsupp.single j (1 : ℕ)
            have hwB_γ₁ : wB γ₁ = wB γ - 1 := finsupp_sum_filter_exchange FB
              (hmemB.mpr hβb₀) hγb₀ (mt hmemB.mp (by linarith [(hdisj j).resolve_left (by omega)]))
            have hex_le : excess γ₁ ≤ d + 3 :=
              (sum_le_sum fun k _ => Nat.sub_le (γ₁ k) (α k)).trans <|
                (sum_le_sum_of_subset_of_nonneg (subset_univ FA) (fun _ _ _ => Nat.zero_le _)).trans
                  (hsum_deg hγ₁ fun _ _ => mem_univ _).le
            have hle : (d + 4) * wB γ + excess γ ≤ (d + 4) * wB γ₁ + excess γ₁ :=
              hγmin γ₁ (hstep_Mix hγ_mix.subset_union (by omega) hγ₁
                (hwB_γ₁.symm ▸ Nat.sub_pos_of_lt (by omega : 1 < wB γ)))
            have hmul : (d + 4) * wB γ₁ + (d + 4) = (d + 4) * wB γ := by
              rw [← Nat.mul_add_one, hwB_γ₁, Nat.sub_add_cancel (by omega)]
            omega
          have hexcess0 : excess γ = 0 := by
            by_contra hne0
            obtain ⟨a₁, ha₁, ha₁_ne⟩ := exists_ne_zero_of_sum_ne_zero hne0
            obtain ⟨a₂, ha₂, hγ'⟩ := exchange_of_pderiv_mconvex (hih a₁) hγ_supp hα
              (by omega) (hmemA.mp ha₁) (r := a₁) (by omega)
            set γ' := γ - Finsupp.single a₁ (1 : ℕ) + Finsupp.single a₂ (1 : ℕ)
            have hwB_γ' : wB γ' = 1 := hwB_eq1 ▸ sum_congr rfl fun k hk => by
              simp only [γ', add_apply, Finsupp.tsub_apply,
                Finsupp.single_eq_of_ne (hdisj_ne (hmemA.mp ha₁) (hmemB.mp hk)),
                Finsupp.single_eq_of_ne (hdisj_ne (a := a₂) (by omega) (hmemB.mp hk)),
                tsub_zero, add_zero]
            have hdec : excess γ' + 1 = excess γ :=
              finset_sum_dec_at (a := a₁) ha₁ (by omega) (by
                simp only [γ', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                split_ifs <;> subst_vars <;> omega)
                fun k _ hka₁ => by
                  simp only [γ', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                  split_ifs <;> subst_vars <;> first | omega | contradiction
            have hle : (d + 4) * wB γ + excess γ ≤ (d + 4) * wB γ' + excess γ' :=
              hγmin γ' (hstep_Mix hγ_mix.subset_union (by omega) hγ' (hwB_γ'.symm ▸ Nat.one_pos))
            rw [hwB_γ', hwB_eq1] at hle
            omega
          -- Conclude `γ = α - e_{a₀} + e_{b₀}` and transfer the exchange to coordinate `i`.
          have hγ_le_α : ∀ k : σ, 0 < α k → γ k ≤ α k := fun k hαk =>
            Nat.sub_eq_zero_iff_le.mp ((sum_eq_zero_iff.mp hexcess0) k (hmemA.mpr hαk))
          have hγ_on_B := eq_ite_one_of_sum_eq_one hwB_eq1 (hmemB.mpr hβb₀) hγb₀.ne'
          have hsumA_α : ∑ k ∈ FA, α k = d + 3 := hsum_deg hα fun _ => hmemA.mpr
          have hsumA_γ : ∑ k ∈ FA, γ k = d + 2 := by
            have hunion := hsum_deg hγ_supp fun k hk => mem_union.mpr
              ((hγ_mix.subset_union k hk).imp hmemA.mpr hmemB.mpr)
            rw [sum_union (disjoint_filter.mpr fun k _ h1 h2 => by
              rcases hdisj k with h | h <;> omega)] at hunion
            change (∑ k ∈ FA, γ k) + wB γ = d + 3 at hunion
            omega
          have hdiff_sum : ∑ k ∈ FA, (α k - γ k) = 1 := by
            have hadd : (∑ k ∈ FA, (α k - γ k)) + ∑ k ∈ FA, γ k = ∑ k ∈ FA, α k := by
              rw [← sum_add_distrib]
              exact sum_congr rfl fun k hk => Nat.sub_add_cancel (hγ_le_α k (hmemA.mp hk))
            omega
          obtain ⟨a₀, ha₀, ha₀_ne⟩ := exists_ne_zero_of_sum_ne_zero (hdiff_sum.symm ▸ one_ne_zero)
          have hdiff_at := eq_ite_one_of_sum_eq_one hdiff_sum ha₀ ha₀_ne
          have hγ_eq : γ = α - Finsupp.single a₀ (1 : ℕ) + Finsupp.single b₀ (1 : ℕ) := by
            ext k
            simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hαk : 0 < α k
            · have hd := hdiff_at k (hmemA.mpr hαk)
              have hle := hγ_le_α k hαk
              split_ifs at hd ⊢ <;> subst_vars <;> omega
            · have hαa₀ := hmemA.mp ha₀
              by_cases hβk : 0 < β k
              · have hb := hγ_on_B k (hmemB.mpr hβk)
                split_ifs at hb ⊢ <;> subst_vars <;> omega
              · have : γ k = 0 := Nat.eq_zero_of_not_pos fun hk =>
                  (hγ_mix.subset_union k hk).elim hαk hβk
                split_ifs <;> subst_vars <;> omega
          by_cases ha₀i : a₀ = i
          · exact ⟨b₀, by omega, ha₀i ▸ hγ_eq ▸ hγ_supp⟩
          · have hβi : β i = 0 := (hdisj i).resolve_left (by omega)
            have hγi : γ i = α i := by
              rw [hγ_eq, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm ha₀i),
                Finsupp.single_eq_of_ne (hdisj_ne (a := i) (by omega) hβb₀).symm,
                tsub_zero, add_zero]
            obtain ⟨b₁, hb₁, hδ⟩ :=
              exchange_of_pderiv_mconvex (hih b₀) hγ_supp hβ hγb₀ hβb₀ (r := i) (by omega)
            set δ := γ - Finsupp.single i (1 : ℕ) + Finsupp.single b₁ (1 : ℕ)
            have hsumA_δ : ∑ k ∈ FA, δ k ≠ 0 := by
              have hdec := finsupp_sum_filter_exchange FA (γ := γ) (a := i) (b := b₁)
                (hmemA.mpr (by omega)) (by omega)
                (mt hmemA.mp (by linarith [(hdisj b₁).resolve_right (by omega)]))
              change ∑ k ∈ FA, δ k = _ at hdec
              omega
            obtain ⟨a₂, ha₂, hδa₂⟩ := exists_ne_zero_of_sum_ne_zero hsumA_δ
            have hδi : δ i < α i := by
              simp only [δ, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (hdisj_ne (a := i) (b := b₁) (by omega) (by omega)).symm]
              omega
            obtain ⟨j, hj, hfinal⟩ := exchange_of_pderiv_mconvex (hih a₂) hα hδ
              (hmemA.mp ha₂) (Nat.pos_of_ne_zero hδa₂) (r := i) hδi
            refine ⟨j, ?_, hfinal⟩
            by_cases hjb₀ : j = b₀
            · subst hjb₀
              omega
            · by_cases hjb₁ : j = b₁
              · subst hjb₁
                have := hdisj j
                omega
              · have hγj : γ j ≤ α j := by
                  rw [hγ_eq, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hjb₀, add_zero]
                  exact Nat.sub_le _ _
                have hδj : δ j ≤ γ j := by
                  simp only [δ, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hjb₁,
                    add_zero]
                  exact Nat.sub_le _ _
                omega
  · exact hasAtMostOnePosEig_of_deg_two_concaveOn_log
      (by simpa only [show d - ∑ i : σ, α i = 2 by omega] using
        isHomogeneous_iterPDeriv hP.isHomogeneous α (by omega))
      (isNonnegCoeff_iterPDeriv hP.coeff_nonneg α) (hP.concaveOn_log_iterPDeriv α)

/-- **Brändén–Huh Theorem 2.30 (Lorentzian ↔ Strongly Log-Concave)**. -/
theorem isLorentzian_iff_isStronglyLogConcave {d : ℕ} {P : MvPolynomial σ ℝ} :
    IsLorentzian d P ↔ IsStronglyLogConcave d P :=
  ⟨isLorentzian_imp_isStronglyLogConcave, isStronglyLogConcave_imp_isLorentzian⟩

end ReverseEquivalence

/-! ### Coefficientwise Limit Closure of `IsLorentzian` -/

section LimitClosure

variable {σ : Type*} [Fintype σ]

private noncomputable def degFinset (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm

private lemma mem_degFinset_of_sum_le [DecidableEq σ]
    {d : ℕ} {α : σ →₀ ℕ} (hα : (∑ i : σ, α i) ≤ d) :
    α ∈ degFinset σ d := by
  unfold degFinset
  rw [Finset.mem_image]
  refine ⟨Finsupp.equivFunOnFinite α, ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : α i ≤ ∑ j : σ, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change α i < d + 1
  omega

private lemma eval_eq_sum_degFinset [DecidableEq σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) (x : σ → ℝ) :
    MvPolynomial.eval x P =
      ∑ α ∈ degFinset σ d, P.coeff α * ∏ i : σ, (x i) ^ (α i) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_subset (fun α hα => mem_degFinset_of_sum_le (sum_eq_of_mem_support hP hα).le)
    fun α _ hα => by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]

/-- Coefficientwise limit closure of `IsLorentzian d`. -/
theorem isLorentzian_of_tendsto
    {d : ℕ} {seq : ℕ → MvPolynomial σ ℝ} {P : MvPolynomial σ ℝ}
    (hdegP : P.IsHomogeneous d) (hseq : ∀ k, IsLorentzian d (seq k))
    (hlim : ∀ α : σ →₀ ℕ,
      Filter.Tendsto (fun k => (seq k).coeff α) Filter.atTop (nhds (P.coeff α))) :
    IsLorentzian d P := by
  classical
  rw [isLorentzian_iff_isStronglyLogConcave]
  have hnnP : ∀ α, 0 ≤ P.coeff α := fun α =>
    ge_of_tendsto' (hlim α) fun k => (hseq k).coeff_nonneg α
  refine ⟨hdegP, hnnP, fun α => ?_⟩
  by_cases h0 : iterPDeriv α P = 0
  · exact Or.inl h0
  · right
    have hle : (∑ i : σ, α i) ≤ d := by
      by_contra hgt
      exact h0 (iterPDeriv_eq_zero_of_lt hdegP (by omega))
    have hlim_iter : ∀ β : σ →₀ ℕ,
        Filter.Tendsto (fun k => (iterPDeriv α (seq k)).coeff β) Filter.atTop
          (nhds ((iterPDeriv α P).coeff β)) := fun β => by
      simp_rw [coeff_iterPDeriv]
      exact (hlim (β + α)).mul_const _
    have hlim_eval : ∀ x : σ → ℝ,
        Filter.Tendsto (fun k => MvPolynomial.eval x (iterPDeriv α (seq k))) Filter.atTop
          (nhds (MvPolynomial.eval x (iterPDeriv α P))) := fun x => by
      have hdeg_iter := isHomogeneous_iterPDeriv hdegP α hle
      have heq_seq : ∀ k, MvPolynomial.eval x (iterPDeriv α (seq k)) =
          ∑ β ∈ degFinset σ (d - ∑ i : σ, α i),
            (iterPDeriv α (seq k)).coeff β * ∏ i : σ, (x i) ^ (β i) := fun k =>
        eval_eq_sum_degFinset (isHomogeneous_iterPDeriv (hseq k).isHomogeneous α hle) x
      rw [eval_eq_sum_degFinset hdeg_iter x]
      simp_rw [heq_seq]
      exact tendsto_finsetSum _ fun β _ => (hlim_iter β).mul_const _
    refine ⟨convex_posOrthant σ, fun x hx y hy a b ha hb hab => ?_⟩
    have hpos : ∀ {z : σ → ℝ}, z ∈ posOrthant σ → 0 < MvPolynomial.eval z (iterPDeriv α P) :=
      fun hz => eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hnnP α) h0 hz
    have hlog : ∀ {z : σ → ℝ}, z ∈ posOrthant σ →
        Filter.Tendsto (fun k => Real.log (MvPolynomial.eval z (iterPDeriv α (seq k))))
          Filter.atTop (nhds (Real.log (MvPolynomial.eval z (iterPDeriv α P)))) :=
      fun hz => (hlim_eval _).log (hpos hz).ne'
    have hne_ev : ∀ᶠ k in Filter.atTop, iterPDeriv α (seq k) ≠ 0 := by
      filter_upwards [(hlim_eval x).eventually (lt_mem_nhds (hpos hx))] with k hk hzero
      rw [hzero, map_zero] at hk
      exact lt_irrefl 0 hk
    have hineq_ev : ∀ᶠ k in Filter.atTop,
        a * Real.log (MvPolynomial.eval x (iterPDeriv α (seq k))) +
          b * Real.log (MvPolynomial.eval y (iterPDeriv α (seq k))) ≤
        Real.log (MvPolynomial.eval (a • x + b • y) (iterPDeriv α (seq k))) := by
      filter_upwards [hne_ev] with k hk
      simpa only [smul_eq_mul] using (((isLorentzian_iff_isStronglyLogConcave.mp
        (hseq k)).concaveOn_log_iterPDeriv α).resolve_left hk).2 hx hy ha hb hab
    simpa only [smul_eq_mul] using
      le_of_tendsto_of_tendsto (((hlog hx).const_mul a).add ((hlog hy).const_mul b))
        (hlog (convex_posOrthant σ hx hy ha hb hab)) hineq_ev

end LimitClosure

end Cslib.Lorentzian
