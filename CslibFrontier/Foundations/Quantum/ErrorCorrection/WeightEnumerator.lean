/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.Krawtchouk
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.QuantumSingleton
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shor-Laflamme quantum weight enumerators and subset-level Weyl-Heisenberg duality

This module develops the operator-algebraic foundation for quantum weight enumerators on `n` qudits
of local dimension `q` (`[NeZero q]`) using the multi-qudit Weyl-Heisenberg unitary error basis
`weylHeisenbergN n q` from `CslibFrontier.Foundations.Quantum.ErrorCorrection.QuantumSingleton`:

1. **Weyl-Heisenberg completeness and local expansion** (`sum_weylHeisenberg_mul_conj`,
   `sum_weylHeisenbergN_mul_conj_of_subset`, `liftOp_eq_sum_weylHeisenbergN`): proved purely from
   the projective commutation algebra of `weylHeisenberg q a b` and square-matrix invertibility,
   showing that every `S`-supported operator `liftOp S A` is a linear combination of
   Weyl-Heisenberg operators with support contained in `S`.
2. **Subset-level two-operator Weyl-Heisenberg duality and Boolean Möbius inversion**
   (`quantumPrimalSubsetSum`, `quantumDualSubsetSum`, `quantumDualSubsetSum_subset_duality`,
   `quantumDualSubsetSum_eq`): for arbitrary operators `P, Q : QuditOp n q` and any subset
   `W : Finset (Fin n)`, the dual subset sum expresses in closed form as a `q^2`-ary Krawtchouk-type
   combination of primal subset sums, underpinning both the Shor-Laflamme quantum MacWilliams
   identity ([Shor and Laflamme][ShorLaflamme1997]) and the Rains shadow transform
   ([Rains][Rains1998]; [Rains][Rains1999]).
3. **Shor-Laflamme weight enumerators `A_j(P)` and `B_j(P)`** (`shorLaflammeA`, `shorLaflammeB`,
   `shorLaflammeAPoly`, `shorLaflammeBPoly`): normalization at weight `0`, the quantum MacWilliams
   identities (`quantumMacWilliams_krawtchouk`, `quantumMacWilliams_transform`), the Shor-Laflamme
   inequality `0 ≤ A_j(P) ≤ B_j(P)` (`shorLaflamme_ineq`), and the exact algebraic characterization
   `HasDistance P d ↔ ∀ j < d, A_j(P) = B_j(P)`
   (`hasDistance_iff_weightEnumerator_eq`, [Shor and Laflamme][ShorLaflamme1997]).

## Main definitions

* `Cslib.Quantum.ErrorCorrection.quantumPrimalSubsetSum`: subset-indexed primal two-operator
  Weyl-Heisenberg sum `∑_{supp(σ) = S} Tr(E_σ P) Tr(E_σᴴ Q)`.
* `Cslib.Quantum.ErrorCorrection.quantumDualSubsetSum`: subset-indexed dual two-operator
  Weyl-Heisenberg sum `∑_{supp(σ) = S} Tr(E_σ P E_σᴴ Q)`.
* `Cslib.Quantum.ErrorCorrection.quantumPrimalWeightSum`,
  `Cslib.Quantum.ErrorCorrection.quantumDualWeightSum`: weight-indexed two-operator
  Weyl-Heisenberg sums.
* `Cslib.Quantum.ErrorCorrection.shorLaflammeA`, `Cslib.Quantum.ErrorCorrection.shorLaflammeB`:
  the Shor-Laflamme quantum weight enumerators `A_j(P)` and `B_j(P)`.
* `Cslib.Quantum.ErrorCorrection.shorLaflammeAPoly`,
  `Cslib.Quantum.ErrorCorrection.shorLaflammeBPoly`: the homogeneous bivariate weight enumerator
  polynomials `A(x, y)` and `B(x, y)`.

## Main results

* `Cslib.Quantum.ErrorCorrection.sum_weylHeisenberg_mul_conj`: single-qudit Weyl-Heisenberg
  completeness / twirling identity.
* `Cslib.Quantum.ErrorCorrection.liftOp_eq_sum_weylHeisenbergN`: expansion of any `S`-supported
  operator in the multi-qudit Weyl-Heisenberg basis restricted to `S`.
* `Cslib.Quantum.ErrorCorrection.quantumDualSubsetSum_subset_duality`: exact subset-duality
  identity relating dual sums over `U ⊆ T` to primal sums over `V ⊆ Tᶜ`.
* `Cslib.Quantum.ErrorCorrection.quantumDualSubsetSum_eq`: closed-form subset-level transform via
  Boolean Möbius inversion.
* `Cslib.Quantum.ErrorCorrection.quantumDualWeightSum_eq_krawtchouk`: general two-operator
  `q^2`-ary Krawtchouk transform (using `Polynomial.krawtchoukPoly`).
* `Cslib.Quantum.ErrorCorrection.quantumMacWilliams_krawtchouk`,
  `Cslib.Quantum.ErrorCorrection.quantumMacWilliams_transform`: Shor-Laflamme quantum MacWilliams
  identities in Krawtchouk coefficient and bivariate polynomial form.
* `Cslib.Quantum.ErrorCorrection.shorLaflamme_ineq`: `0 ≤ shorLaflammeA P j ≤ shorLaflammeB P j`.
* `Cslib.Quantum.ErrorCorrection.hasDistance_iff_weightEnumerator_eq`: exact distance
  characterization `HasDistance P d ↔ ∀ j < d, shorLaflammeA P j = shorLaflammeB P j`.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [P. W. Shor, R. Laflamme, *Quantum Analog of the MacWilliams Identities for Classical Coding
  Theory*][ShorLaflamme1997]
* [E. M. Rains, *Quantum Weight Enumerators*][Rains1998]
* [E. M. Rains, *Quantum Shadow Enumerators*][Rains1999]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
-/

public section

namespace Cslib.Quantum.ErrorCorrection

open Matrix Finset Cslib.Quantum

/-! ### Weyl-Heisenberg trace orthogonality and completeness -/

section WeylHeisenbergCompleteness

private theorem exp_two_pi_I_mul_div_ne_one {q m : ℕ} (hm0 : 0 < m) (hmq : m < q) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) ≠ 1 := by
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans hm0 hmq))
  have hmul : (m : ℂ) = (k : ℂ) * (q : ℂ) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (q : ℂ)) := by
      have hdiv := (div_eq_iff hq0).mp hk
      linear_combination hdiv
    exact mul_left_cancel₀ hpi h1
  have hint : (m : ℤ) = k * (q : ℤ) := by exact_mod_cast hmul
  have hk_pos : 0 < k := by
    by_contra hk_le
    have hle : k ≤ 0 := not_lt.mp hk_le
    have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
    have hprod : k * (q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hq_nonneg
    omega
  have hk_ge : 1 ≤ k := by omega
  have hge : (q : ℤ) ≤ k * (q : ℤ) := by nlinarith
  omega

/-- Trace of a single-qudit Weyl-Heisenberg operator: `Tr(X^a Z^b) = q` if `(a, b) = (0, 0)` and
`0` otherwise. -/
theorem trace_weylHeisenberg (q : ℕ) [NeZero q] (a b : Fin q) :
    (weylHeisenberg q a b).trace = if a = 0 ∧ b = 0 then (q : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [and_self, ite_true, weylHeisenberg_zero_zero, trace_one, Fintype.card_fin]
    · simp only [hb, and_false, ite_false]
      have hb0 : 0 < b.val := Nat.pos_of_ne_zero fun h => hb (Fin.ext h)
      have hq1 : 1 < q := lt_of_le_of_lt hb0 b.isLt
      let c : Fin q := ⟨1, hq1⟩
      have hcomm :
          (weylHeisenberg q c 0 * weylHeisenberg q (0 - c) b).trace =
            (weylHeisenberg q (0 - c) b * weylHeisenberg q c 0).trace :=
        trace_mul_comm _ _
      rw [weylHeisenberg_mul, weylHeisenberg_mul, trace_smul, trace_smul] at hcomm
      have hleft : Complex.exp (2 * Real.pi * Complex.I *
          (((0 : Fin q).val : ℂ) * ((0 - c).val : ℂ)) / (q : ℂ)) = 1 := by
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div, Complex.exp_zero]
      have hright : Complex.exp (2 * Real.pi * Complex.I *
          ((b.val : ℂ) * (c.val : ℂ)) / (q : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (q : ℂ)) := by
        simp only [c, Nat.cast_one, mul_one]
      have hca : c + (0 - c) = 0 := add_sub_cancel c 0
      have hac : (0 - c) + c = 0 := sub_add_cancel 0 c
      have h0b : (0 : Fin q) + b = b := zero_add b
      have hb0' : b + (0 : Fin q) = b := add_zero b
      rw [hleft, hright, hca, hac, h0b, hb0', smul_eq_mul, smul_eq_mul, one_mul] at hcomm
      have hne : Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (q : ℂ)) - 1 ≠ 0 :=
        sub_ne_zero.mpr (exp_two_pi_I_mul_div_ne_one hb0 b.isLt)
      exact (mul_eq_zero.mp (show
        (Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (q : ℂ)) - 1) *
          (weylHeisenberg q 0 b).trace = 0 by linear_combination -hcomm)).resolve_left hne
  · simp only [ha, false_and, ite_false]
    have ha0 : 0 < a.val := Nat.pos_of_ne_zero fun h => ha (Fin.ext h)
    have hq1 : 1 < q := lt_of_le_of_lt ha0 a.isLt
    let d : Fin q := ⟨1, hq1⟩
    have hcomm :
        (weylHeisenberg q 0 d * weylHeisenberg q a (b - d)).trace =
          (weylHeisenberg q a (b - d) * weylHeisenberg q 0 d).trace :=
      trace_mul_comm _ _
    rw [weylHeisenberg_mul, weylHeisenberg_mul, trace_smul, trace_smul] at hcomm
    have hleft : Complex.exp (2 * Real.pi * Complex.I *
        ((d.val : ℂ) * (a.val : ℂ)) / (q : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) := by
      simp only [d, Nat.cast_one, one_mul]
    have hright : Complex.exp (2 * Real.pi * Complex.I *
        (((b - d).val : ℂ) * ((0 : Fin q).val : ℂ)) / (q : ℂ)) = 1 := by
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
    rw [hleft, hright, zero_add, add_zero, add_sub_cancel, sub_add_cancel, smul_eq_mul,
      smul_eq_mul, one_mul] at hcomm
    exact (mul_eq_zero.mp (show
        (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) - 1) *
          (weylHeisenberg q a b).trace = 0 by linear_combination hcomm)).resolve_left
      (sub_ne_zero.mpr (exp_two_pi_I_mul_div_ne_one ha0 a.isLt))

private theorem trace_weylHeisenberg_conjTranspose_mul (q : ℕ) [NeZero q] (a₁ b₁ a₂ b₂ : Fin q) :
    ((weylHeisenberg q a₁ b₁)ᴴ * weylHeisenberg q a₂ b₂).trace =
      if a₁ = a₂ ∧ b₁ = b₂ then (q : ℂ) else 0 := by
  by_cases h : a₁ = a₂ ∧ b₁ = b₂
  · rcases h with ⟨rfl, rfl⟩
    have hunit := mem_unitaryGroup_iff'.mp (weylHeisenberg_mem_unitaryGroup q a₁ b₁)
    rw [star_eq_conjTranspose] at hunit
    simp only [and_self, ite_true, hunit, trace_one, Fintype.card_fin]
  · simp only [h, ite_false]
    rw [weylHeisenberg_conjTranspose, Matrix.smul_mul, weylHeisenberg_mul, smul_smul,
      trace_smul, smul_eq_mul, trace_weylHeisenberg]
    have hne : ¬ (-a₁ + a₂ = 0 ∧ -b₁ + b₂ = 0) := by
      rintro ⟨ha, hb⟩
      exact h ⟨neg_add_eq_zero.mp ha, neg_add_eq_zero.mp hb⟩
    simp only [hne, ite_false, mul_zero]

/-- Single-qudit Weyl-Heisenberg completeness / twirling identity:
`∑_{a, b} (X^a Z^b)_{x, y} * star ((X^a Z^b)_{u, v}) = q · δ_{x, u} δ_{y, v}`. -/
theorem sum_weylHeisenberg_mul_conj (q : ℕ) [NeZero q] (x y u v : Fin q) :
    ∑ p : Fin q × Fin q,
      weylHeisenberg q p.fst p.snd x y * star (weylHeisenberg q p.fst p.snd u v) =
      if x = u ∧ y = v then (q : ℂ) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
    fun p xy => weylHeisenberg q p.fst p.snd xy.fst xy.snd
  let N : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ := ((q : ℂ)⁻¹) • Mᴴ
  have hMN : M * N = 1 := by
    ext p r
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [N, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul]
    dsimp only [M]
    have hsum :
        ∑ xy : Fin q × Fin q,
          weylHeisenberg q p.fst p.snd xy.fst xy.snd *
            ((q : ℂ)⁻¹ * star (weylHeisenberg q r.fst r.snd xy.fst xy.snd)) =
        (q : ℂ)⁻¹ * ((weylHeisenberg q r.fst r.snd)ᴴ * weylHeisenberg q p.fst p.snd).trace := by
      rw [Fintype.sum_prod_type]
      sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [hsum, trace_weylHeisenberg_conjTranspose_mul]
    by_cases hpr : p = r
    · subst hpr
      simp only [and_self, ite_true, inv_mul_cancel₀ hq0]
    · have hne : ¬ (r.fst = p.fst ∧ r.snd = p.snd) := by
        rintro ⟨h1, h2⟩
        exact hpr (Prod.ext h1.symm h2.symm)
      simp only [hpr, hne, ite_false, mul_zero]
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  have hentry := congrFun (congrFun hNM (u, v)) (x, y)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simp only [N, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul, Prod.mk.injEq] at hentry
  dsimp only [M] at hentry
  have hpull :
      (q : ℂ)⁻¹ * ∑ p : Fin q × Fin q,
        weylHeisenberg q p.fst p.snd x y * star (weylHeisenberg q p.fst p.snd u v) =
      if u = x ∧ v = y then (1 : ℂ) else 0 := by
    rw [← hentry]
    sum_ring
  have hmul := congrArg ((q : ℂ) * ·) hpull
  rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul] at hmul
  rw [hmul]
  by_cases hxy : x = u ∧ y = v
  · rcases hxy with ⟨rfl, rfl⟩
    simp only [and_self, ite_true, mul_one]
  · have hne : ¬ (u = x ∧ v = y) := fun ⟨h1, h2⟩ => hxy ⟨h1.symm, h2.symm⟩
    simp only [hxy, hne, ite_false, mul_zero]

private theorem weylHeisenbergN_zero (n q : ℕ) [NeZero q] :
    weylHeisenbergN n q (fun _ => (0, 0)) = 1 := by
  simp only [weylHeisenbergN, weylHeisenberg_zero_zero, transversalMatrix_one]

private theorem errorSupport_eq_empty_iff {n q : ℕ} [NeZero q] (σ : Fin n → Fin q × Fin q) :
    errorSupport σ = ∅ ↔ σ = fun _ => (0, 0) := by
  constructor
  · intro h
    funext i
    by_contra hne
    have hmem : i ∈ errorSupport σ := by
      simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hne
    rw [h] at hmem
    exact Finset.notMem_empty i hmem
  · rintro rfl
    ext i
    simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false,
      Finset.notMem_empty]

/-- Weight of `σ` is zero iff `σ` is the all-zero label. -/
theorem errorWeight_eq_zero_iff {n q : ℕ} [NeZero q] (σ : Fin n → Fin q × Fin q) :
    errorWeight σ = 0 ↔ σ = fun _ => (0, 0) := by
  rw [errorWeight, Finset.card_eq_zero, errorSupport_eq_empty_iff]

/-- Multi-qudit Weyl-Heisenberg twirling sum over all operators supported within a subset `T`:
`∑_{supp(σ) ⊆ T} (E_σ)_{x, y} * star ((E_σ)_{u, v}) = q^{|T|}` when `x|_T = u|_T, y|_T = v|_T`
and `x|_{Tᶜ} = y|_{Tᶜ}, u|_{Tᶜ} = v|_{Tᶜ}`, and `0` otherwise. -/
theorem sum_weylHeisenbergN_mul_conj_of_subset {n q : ℕ} [NeZero q]
    (T : Finset (Fin n)) (x y u v : QuditConfig n q) :
    ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ ⊆ T),
      weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v) =
      if (∀ i ∈ T, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ T → x i = y i ∧ u i = v i) then
        (q : ℂ) ^ T.card
      else 0 := by
  let extT : (T → Fin q × Fin q) → (Fin n → Fin q × Fin q) :=
    fun f i => if h : i ∈ T then f ⟨i, h⟩ else (0, 0)
  have hext_inj : Function.Injective extT := by
    intro f₁ f₂ h
    funext ⟨i, hi⟩
    have := congrFun h i
    simpa only [extT, hi, ↓reduceDIte] using this
  have hfilter_eq : Finset.univ.filter (fun σ : Fin n → Fin q × Fin q => errorSupport σ ⊆ T) =
      Finset.univ.image extT := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hsub
      refine ⟨fun i => σ i.val, ?_⟩
      funext i
      by_cases hi : i ∈ T
      · simp only [extT, hi, ↓reduceDIte]
      · simp only [extT, hi, ↓reduceDIte]
        by_contra hne
        have hmem : i ∈ errorSupport σ := by
          simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Ne.symm hne
        exact hi (hsub hmem)
    · rintro ⟨f, rfl⟩ i hi
      simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hnot
      exact hi (by simp only [extT, hnot, ↓reduceDIte])
  rw [hfilter_eq, Finset.sum_image (fun f₁ _ f₂ _ h => hext_inj h)]
  have hfactor : ∀ f : T → Fin q × Fin q,
      weylHeisenbergN n q (extT f) x y * star (weylHeisenbergN n q (extT f) u v) =
        (∏ i ∈ Tᶜ, (if x i = y i ∧ u i = v i then (1 : ℂ) else 0)) *
          ∏ i : T,
            weylHeisenberg q (f i).fst (f i).snd (x i.val) (y i.val) *
              star (weylHeisenberg q (f i).fst (f i).snd (u i.val) (v i.val)) := by
    intro f
    simp only [weylHeisenbergN, transversalMatrix, star_prod, ← Finset.prod_mul_distrib]
    rw [← Finset.prod_mul_prod_compl T, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : i ∉ T := Finset.mem_compl.mp hi
      have h0 : extT f i = (0, 0) := by simp only [extT, hnot, ↓reduceDIte]
      rw [h0, weylHeisenberg_zero_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases hxy : x i = y i <;> by_cases huv : u i = v i <;> simp [hxy, huv]
    · rw [← Finset.prod_attach T]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hval : extT f i.val = f i := by simp only [extT, i.property, ↓reduceDIte]
      rw [hval]
  simp_rw [hfactor]
  rw [← Finset.mul_sum]
  have hprod_sum :
      ∑ f : T → Fin q × Fin q, ∏ i : T,
        weylHeisenberg q (f i).fst (f i).snd (x i.val) (y i.val) *
          star (weylHeisenberg q (f i).fst (f i).snd (u i.val) (v i.val)) =
      ∏ i : T, ∑ p : Fin q × Fin q,
        weylHeisenberg q p.fst p.snd (x i.val) (y i.val) *
          star (weylHeisenberg q p.fst p.snd (u i.val) (v i.val)) :=
    (Fintype.prod_sum fun (i : T) (p : Fin q × Fin q) =>
      weylHeisenberg q p.fst p.snd (x i.val) (y i.val) *
        star (weylHeisenberg q p.fst p.snd (u i.val) (v i.val))).symm
  rw [hprod_sum]
  simp_rw [sum_weylHeisenberg_mul_conj]
  have hinner :
      (∏ i : T, if x i.val = u i.val ∧ y i.val = v i.val then (q : ℂ) else 0) =
        if ∀ i ∈ T, x i = u i ∧ y i = v i then (q : ℂ) ^ T.card else 0 := by
    by_cases hT : ∀ i ∈ T, x i = u i ∧ y i = v i
    · simp only [eq_true hT, ite_true]
      rw [Finset.prod_congr rfl fun i _ => ite_eq_left (hT i.val i.property),
        Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    · simp only [eq_false hT, ite_false]
      push Not at hT
      obtain ⟨i, hiT, hne⟩ := hT
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hiT⟩ : T))
        (ite_eq_right fun h => hne h.1 h.2)
  have houter :
      (∏ i ∈ Tᶜ, if x i = y i ∧ u i = v i then (1 : ℂ) else 0) =
        if ∀ i, i ∉ T → x i = y i ∧ u i = v i then 1 else 0 := by
    by_cases hTc : ∀ i, i ∉ T → x i = y i ∧ u i = v i
    · simp only [eq_true hTc, ite_true]
      exact Finset.prod_eq_one fun i hi => ite_eq_left (hTc i (Finset.mem_compl.mp hi))
    · simp only [eq_false hTc, ite_false]
      push Not at hTc
      obtain ⟨i, hiT, hne⟩ := hTc
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hiT)
        (ite_eq_right fun h => hne h.1 h.2)
  rw [hinner, houter]
  split_ifs <;> simp_all

/-- Every `S`-supported multi-qudit operator `liftOp S A` expands as a linear combination of
Weyl-Heisenberg operators whose supports lie inside `S`. -/
theorem liftOp_eq_sum_weylHeisenbergN {n q : ℕ} [NeZero q] (S : Finset (Fin n))
    (A : Matrix (S → Fin q) (S → Fin q) ℂ) :
    ∃ c : (Fin n → Fin q × Fin q) → ℂ,
      (∀ σ, c σ ≠ 0 → errorSupport σ ⊆ S) ∧
        liftOp S A = ∑ σ, c σ • weylHeisenbergN n q σ := by
  have hqn0 : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))
  let c : (Fin n → Fin q × Fin q) → ℂ := fun σ =>
    if errorSupport σ ⊆ S then
      ((q : ℂ) ^ n)⁻¹ * ((weylHeisenbergN n q σ)ᴴ * liftOp S A).trace
    else 0
  refine ⟨c, fun σ hne => by by_contra h; exact hne (by simp [c, h]), ?_⟩
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, c, ite_mul, zero_mul, ← Finset.sum_filter]
  have hswap :
      ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ ⊆ S),
        ((q : ℂ) ^ n)⁻¹ * ((weylHeisenbergN n q σ)ᴴ * liftOp S A).trace *
          weylHeisenbergN n q σ x y =
      ((q : ℂ) ^ n)⁻¹ *
        ∑ u : QuditConfig n q, ∑ v : QuditConfig n q,
          liftOp S A u v *
            ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ ⊆ S),
              weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v) := by
    sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [hswap]
  simp_rw [sum_weylHeisenbergN_mul_conj_of_subset]
  by_cases hout : ∀ i, i ∉ S → x i = y i
  · rw [liftOp_apply, ite_eq_left hout]
    let xS : S → Fin q := fun i => x i.val
    let yS : S → Fin q := fun i => y i.val
    rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    have hterm_uv (uS : S → Fin q) (w : (Sᶜ : Finset (Fin n)) → Fin q) :
        ∑ v : QuditConfig n q,
          liftOp S A ((configSplitEquiv S).symm (uS, w)) v *
            (if (∀ i ∈ S, x i = (configSplitEquiv S).symm (uS, w) i ∧ y i = v i) ∧
                (∀ i, i ∉ S → x i = y i ∧ (configSplitEquiv S).symm (uS, w) i = v i) then
              (q : ℂ) ^ S.card
            else 0) =
          if uS = xS then A xS yS * (q : ℂ) ^ S.card else 0 := by
      rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      have hcond (vS : S → Fin q) (w' : (Sᶜ : Finset (Fin n)) → Fin q) :
          ((∀ i ∈ S, x i = (configSplitEquiv S).symm (uS, w) i ∧
              y i = (configSplitEquiv S).symm (vS, w') i) ∧
            (∀ i, i ∉ S → x i = y i ∧
              (configSplitEquiv S).symm (uS, w) i = (configSplitEquiv S).symm (vS, w') i)) ↔
            (uS = xS ∧ vS = yS ∧ w' = w) := by
        refine ⟨fun ⟨h1, h2⟩ => ⟨funext fun ⟨i, hi⟩ => ?_, funext fun ⟨i, hi⟩ => ?_,
          funext fun ⟨i, hi⟩ => ?_⟩, ?_⟩
        · simpa [configSplitEquiv, hi] using (h1 i hi).1.symm
        · simpa [configSplitEquiv, hi] using (h1 i hi).2.symm
        · have hi' : i ∉ S := Finset.mem_compl.mp hi
          simpa [configSplitEquiv, hi'] using (h2 i hi').2.symm
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨fun i hi => by simp [configSplitEquiv, hi, xS, yS],
            fun i hi => ⟨hout i hi, by simp [configSplitEquiv, hi]⟩⟩
      simp_rw [hcond]
      by_cases hu : uS = xS
      · subst hu
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single_of_mem yS (Finset.mem_univ yS) (fun vS _ hv => by simp [hv]),
          Finset.sum_eq_single_of_mem w (Finset.mem_univ w) (fun w' _ hw => by simp [hw])]
        have hlift : liftOp S A ((configSplitEquiv S).symm (xS, w))
            ((configSplitEquiv S).symm (yS, w)) = A xS yS := by
          rw [liftOp_apply, ite_eq_left fun i hi => by simp [configSplitEquiv, hi]]
          congr 1 <;> funext ⟨i, hi⟩ <;> simp [configSplitEquiv, hi]
        simp [hlift]
      · simp [hu]
    simp_rw [hterm_uv]
    rw [Finset.sum_eq_single_of_mem xS (Finset.mem_univ xS) (fun uS _ hu => by simp [hu])]
    simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    have hpow : (q : ℂ) ^ n = (q : ℂ) ^ Sᶜ.card * (q : ℂ) ^ S.card := by
      rw [← pow_add, show Sᶜ.card + S.card = n by simp [Finset.card_compl_add_card]]
    calc A xS yS = ((q : ℂ) ^ n)⁻¹ * ((q : ℂ) ^ n * A xS yS) := by
          rw [← mul_assoc, inv_mul_cancel₀ hqn0, one_mul]
      _ = ((q : ℂ) ^ n)⁻¹ * ((q : ℂ) ^ Sᶜ.card * (A xS yS * (q : ℂ) ^ S.card)) := by
          rw [hpow]
          ring
  · rw [liftOp_apply, ite_eq_right hout]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_)
    exact mul_eq_zero_of_right _ (ite_eq_right fun h => hout fun i hi => (h.right i hi).left)

end WeylHeisenbergCompleteness

/-! ### Subset-level two-operator Weyl-Heisenberg duality and Boolean Möbius inversion -/

section SubsetDuality

/-- Subset-indexed primal two-operator Weyl-Heisenberg sum:
`∑_{supp(σ) = S} Tr(E_σ P) Tr(E_σᴴ Q)`. -/
@[expose] noncomputable def quantumPrimalSubsetSum {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (S : Finset (Fin n)) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ = S),
    (weylHeisenbergN n q σ * P).trace * ((weylHeisenbergN n q σ)ᴴ * Q).trace

/-- Subset-indexed dual two-operator Weyl-Heisenberg sum:
`∑_{supp(σ) = S} Tr(E_σ P E_σᴴ Q)`. -/
@[expose] noncomputable def quantumDualSubsetSum {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (S : Finset (Fin n)) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ = S),
    (weylHeisenbergN n q σ * P * (weylHeisenbergN n q σ)ᴴ * Q).trace

private theorem sum_powerset_filter_errorSupport {n q : ℕ} [NeZero q] {α : Type*}
    [AddCommMonoid α] (T : Finset (Fin n)) (f : (Fin n → Fin q × Fin q) → α) :
    ∑ U ∈ T.powerset, ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ = U), f σ =
      ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ ⊆ T), f σ := by
  have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q × Fin q => errorSupport σ ⊆ T),
      errorSupport σ ∈ T.powerset := by
    intro σ hσ
    exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hσ).right
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUT : U ⊆ T := Finset.mem_powerset.mp hU
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨h.symm ▸ hUT, h⟩
  · intro h; exact h.right

private theorem sum_weylHeisenbergN_subset_quad {n q : ℕ} [NeZero q]
    (U : Finset (Fin n)) (c : ℂ)
    (F : QuditConfig n q → QuditConfig n q → QuditConfig n q → QuditConfig n q → ℂ)
    (hc : c * (q : ℂ) ^ U.card = (q : ℂ) ^ n) :
    c * ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ ⊆ U),
      ∑ x : QuditConfig n q, ∑ y : QuditConfig n q,
        ∑ u : QuditConfig n q, ∑ v : QuditConfig n q,
          (weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v)) * F x y u v =
    (q : ℂ) ^ n *
      ∑ x : QuditConfig n q, ∑ y : QuditConfig n q,
        ∑ u : QuditConfig n q, ∑ v : QuditConfig n q,
          if (∀ i ∈ U, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ U → x i = y i ∧ u i = v i) then
            F x y u v
          else 0 := by
  rw [Finset.sum_comm]
  have hswap :
      ∑ x : QuditConfig n q, ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ ⊆ U),
        ∑ y : QuditConfig n q, ∑ u : QuditConfig n q, ∑ v : QuditConfig n q,
          (weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v)) * F x y u v =
      ∑ x : QuditConfig n q, ∑ y : QuditConfig n q,
        ∑ u : QuditConfig n q, ∑ v : QuditConfig n q,
          (∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ ⊆ U),
            weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v)) * F x y u v := by
    sum_ring
  rw [hswap]
  simp_rw [sum_weylHeisenbergN_mul_conj_of_subset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [← mul_assoc, hc]

/-- **Exact subset-level Weyl-Heisenberg duality**: for any two `n`-qudit operators `P, Q` and any
subset `T ⊆ Fin n`,
`q^{n - |T|} ∑_{U ⊆ T} dual(P, Q; U) = q^{|T|} ∑_{V ⊆ Tᶜ} primal(P, Q; V)`. -/
theorem quantumDualSubsetSum_subset_duality {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (T : Finset (Fin n)) :
    (q : ℂ) ^ (n - T.card) * ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U =
      (q : ℂ) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V := by
  have hlhs_pow : (q : ℂ) ^ (n - T.card) * (q : ℂ) ^ T.card = (q : ℂ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (by simpa using Finset.card_le_univ T)]
  have hrhs_pow : (q : ℂ) ^ T.card * (q : ℂ) ^ Tᶜ.card = (q : ℂ) ^ n := by
    rw [← pow_add, show T.card + Tᶜ.card = n by simp [Finset.card_add_card_compl]]
  have hlhs :
      (q : ℂ) ^ (n - T.card) * ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U =
      (q : ℂ) ^ n *
        ∑ x : QuditConfig n q, ∑ y : QuditConfig n q,
          ∑ u : QuditConfig n q, ∑ v : QuditConfig n q,
            if (∀ i ∈ T, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ T → x i = y i ∧ u i = v i) then
              P y v * Q u x
            else 0 := by
    simp only [quantumDualSubsetSum]
    rw [sum_powerset_filter_errorSupport]
    have hexpand (σ : Fin n → Fin q × Fin q) :
        (weylHeisenbergN n q σ * P * (weylHeisenbergN n q σ)ᴴ * Q).trace =
          ∑ x, ∑ y, ∑ u, ∑ v,
            (weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v)) *
              (P y v * Q u x) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_assoc]
      sum_ring [Matrix.mul_apply, conjTranspose_apply]
    simp_rw [hexpand]
    exact sum_weylHeisenbergN_subset_quad T _ (fun x y u v => P y v * Q u x) hlhs_pow
  have hrhs :
      (q : ℂ) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V =
      (q : ℂ) ^ n *
        ∑ x : QuditConfig n q, ∑ y : QuditConfig n q,
          ∑ u : QuditConfig n q, ∑ v : QuditConfig n q,
            if (∀ i ∈ Tᶜ, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ Tᶜ → x i = y i ∧ u i = v i) then
              P y x * Q u v
            else 0 := by
    simp only [quantumPrimalSubsetSum]
    rw [sum_powerset_filter_errorSupport]
    have hexpand (σ : Fin n → Fin q × Fin q) :
        (weylHeisenbergN n q σ * P).trace * ((weylHeisenbergN n q σ)ᴴ * Q).trace =
          ∑ x, ∑ y, ∑ u, ∑ v,
            (weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v)) *
              (P y x * Q u v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    simp_rw [hexpand]
    exact sum_weylHeisenbergN_subset_quad Tᶜ _ (fun x y u v => P y x * Q u v) hrhs_pow
  rw [hlhs, hrhs]
  congr 1
  -- Swap outer `x` with inner `v` via `Finset.sum_comm` and match conditions term-for-term.
  let f (x y u v : QuditConfig n q) : ℂ :=
    if (∀ i ∈ T, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ T → x i = y i ∧ u i = v i) then
      P y v * Q u x
    else 0
  have hswap :
      (∑ x, ∑ y, ∑ u, ∑ v, f x y u v) = ∑ v, ∑ y, ∑ u, ∑ x, f x y u v := by
    calc (∑ x, ∑ y, ∑ u, ∑ v, f x y u v)
        = ∑ x, ∑ y, ∑ v, ∑ u, f x y u v :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x, ∑ v, ∑ y, ∑ u, f x y u v := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v, ∑ x, ∑ y, ∑ u, f x y u v := Finset.sum_comm
      _ = ∑ v, ∑ y, ∑ x, ∑ u, f x y u v := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v, ∑ y, ∑ u, ∑ x, f x y u v :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change (∑ x, ∑ y, ∑ u, ∑ v, f x y u v) = _
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hiff :
      ((∀ i ∈ T, v i = u i ∧ y i = x i) ∧ (∀ i, i ∉ T → v i = y i ∧ u i = x i)) ↔
        ((∀ i ∈ Tᶜ, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ Tᶜ → x i = y i ∧ u i = v i)) := by
    simp only [Finset.mem_compl, not_not]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => ⟨(h2 i hi).2.symm, (h2 i hi).1.symm⟩,
        fun i hi => ⟨(h1 i hi).2.symm, (h1 i hi).1.symm⟩⟩,
      fun ⟨h1, h2⟩ => ⟨fun i hi => ⟨(h2 i hi).2.symm, (h2 i hi).1.symm⟩,
        fun i hi => ⟨(h1 i hi).2.symm, (h1 i hi).1.symm⟩⟩⟩
  exact if_congr hiff rfl rfl

private theorem sum_powerset_pow_sdiff_mul_pow {α : Type*} [DecidableEq α]
    (A : Finset α) (a b : ℂ) :
    ∑ T ∈ A.powerset, a ^ (A \ T).card * b ^ T.card = (a + b) ^ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.empty_sdiff,
      Finset.card_empty, pow_zero, mul_one]
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 :
          ∑ T ∈ s.powerset, a ^ ((insert x s \ T).card) * b ^ T.card =
            a * ∑ T ∈ s.powerset, a ^ (s \ T).card * b ^ T.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
        have hsdiff : insert x s \ T = insert x (s \ T) := Finset.insert_sdiff_of_notMem s hxT
        have hxs : x ∉ s \ T := fun h => hx (Finset.mem_sdiff.mp h).left
        rw [hsdiff, Finset.card_insert_of_notMem hxs, pow_succ']
        ring
      have h2 :
          ∑ T ∈ s.powerset.image (insert x), a ^ ((insert x s \ T).card) * b ^ T.card =
            b * ∑ T ∈ s.powerset, a ^ (s \ T).card * b ^ T.card := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
          have hsdiff : insert x s \ insert x T = s \ T := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hy, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hy, hnot⟩
              refine ⟨Or.inr hy, ?_⟩
              rintro (rfl | h)
              · exact hx hy
              · exact hnot h
          rw [hsdiff, Finset.card_insert_of_notMem hxT, pow_succ']
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have hx₁ : x ∉ T₁ := fun h => hx (Finset.mem_powerset.mp hT₁ h)
          have hx₂ : x ∉ T₂ := fun h => hx (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun u => u.erase x) heq
          simpa only [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro T hT hTimg
      rw [Finset.mem_image] at hTimg
      obtain ⟨U, _, rfl⟩ := hTimg
      exact hx (Finset.mem_powerset.mp hT (Finset.mem_insert_self x U))

private theorem boolean_mobius_inversion {α : Type*} [DecidableEq α]
    (f : Finset α → ℂ) (W : Finset α) :
    ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card * ∑ U ∈ T.powerset, f U = f W := by
  have hswap :
      ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card * ∑ U ∈ T.powerset, f U =
        ∑ U ∈ W.powerset, f U *
          ∑ T ∈ W.powerset.filter (fun T => U ⊆ T), (-1 : ℂ) ^ (W \ T).card := by
    have hfilt : ∀ T ∈ W.powerset,
        (-1 : ℂ) ^ (W \ T).card * ∑ U ∈ T.powerset, f U =
          ∑ U ∈ W.powerset, if U ⊆ T then f U * (-1 : ℂ) ^ (W \ T).card else 0 := by
      intro T hT
      have hTW : T ⊆ W := Finset.mem_powerset.mp hT
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfeq : W.powerset.filter (fun U => U ⊆ T) = T.powerset := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.right, fun h => ⟨h.trans hTW, h⟩⟩
      rw [hfeq]
      refine Finset.sum_congr rfl fun U _ => mul_comm _ _
    rw [Finset.sum_congr rfl hfilt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap, Finset.sum_eq_single W]
  · have hfilt : W.powerset.filter (fun T => W ⊆ T) = {W} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun h => Finset.Subset.antisymm h.left h.right,
        fun h => by subst h; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one]
  · intro U hUW hne
    have hsub : U ⊆ W := Finset.mem_powerset.mp hUW
    have hbij : W.powerset.filter (fun T => U ⊆ T) = (W \ U).powerset.image (fun S => W \ S) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hTW, hUT⟩
        refine ⟨W \ T, Finset.sdiff_subset_sdiff (Finset.Subset.refl W) hUT, ?_⟩
        exact Finset.sdiff_sdiff_eq_self hTW
      · rintro ⟨S, hS, rfl⟩
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro x hxU
        rw [Finset.mem_sdiff]
        exact ⟨hsub hxU, fun hxS => (Finset.mem_sdiff.mp (hS hxS)).right hxU⟩
    rw [hbij, Finset.sum_image]
    · have hinner : ∑ S ∈ (W \ U).powerset, (-1 : ℂ) ^ (W \ (W \ S)).card =
          ∑ S ∈ (W \ U).powerset, (-1 : ℂ) ^ ((W \ U) \ S).card * (1 : ℂ) ^ S.card := by
        have h1 : ∑ S ∈ (W \ U).powerset, (-1 : ℂ) ^ (W \ (W \ S)).card =
            ∑ S ∈ (W \ U).powerset, (1 : ℂ) ^ ((W \ U) \ S).card * (-1 : ℂ) ^ S.card := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSW : S ⊆ W := (Finset.mem_powerset.mp hS).trans Finset.sdiff_subset
          rw [Finset.sdiff_sdiff_eq_self hSW, one_pow, one_mul]
        rw [h1, sum_powerset_pow_sdiff_mul_pow, sum_powerset_pow_sdiff_mul_pow, add_comm]
      rw [hinner, sum_powerset_pow_sdiff_mul_pow, neg_add_cancel]
      have hpos : 0 < (W \ U).card := by
        rw [Finset.card_pos, Finset.sdiff_nonempty]
        intro hWU
        exact hne (Finset.Subset.antisymm hsub hWU)
      rw [zero_pow (Nat.ne_of_gt hpos), mul_zero]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁ ⊆ W := (Finset.mem_powerset.mp hS₁).trans Finset.sdiff_subset
      have h2 : S₂ ⊆ W := (Finset.mem_powerset.mp hS₂).trans Finset.sdiff_subset
      have := congrArg (fun R => W \ R) heq
      simpa only [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
  · intro hW; exact absurd (Finset.mem_powerset_self W) hW

/-- **Closed-form subset-level quantum MacWilliams transform**: for any two `n`-qudit operators
`P, Q` and any subset `W : Finset (Fin n)`,
`dual(P, Q; W) = q^{-n} ∑_V primal(P, Q; V) * (-1)^{|V ∩ W|} * (q^2 - 1)^{|W \ V|}`. -/
theorem quantumDualSubsetSum_eq {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (W : Finset (Fin n)) :
    quantumDualSubsetSum P Q W =
      ((q : ℂ) ^ n)⁻¹ * ∑ V : Finset (Fin n),
        quantumPrimalSubsetSum P Q V * (-1 : ℂ) ^ (V ∩ W).card *
          ((q : ℂ) ^ 2 - 1) ^ (W \ V).card := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqn0 : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n hq0
  have hscaled : ∀ T : Finset (Fin n),
      (q : ℂ) ^ n * ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U =
        ((q : ℂ) ^ 2) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V := by
    intro T
    have hTle : T.card ≤ n := by
      have := Finset.card_le_univ T
      simpa only [Fintype.card_fin] using this
    have hpow : (q : ℂ) ^ n = (q : ℂ) ^ T.card * (q : ℂ) ^ (n - T.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hTle]
    rw [hpow, mul_assoc, quantumDualSubsetSum_subset_duality P Q T, ← mul_assoc, ← mul_pow, ← sq]
  have hmob : (q : ℂ) ^ n * quantumDualSubsetSum P Q W =
      ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card *
        (((q : ℂ) ^ 2) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V) := by
    calc (q : ℂ) ^ n * quantumDualSubsetSum P Q W
        = (q : ℂ) ^ n *
            ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card *
              ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U := by
          rw [boolean_mobius_inversion]
      _ = ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card *
            ((q : ℂ) ^ n * ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U) := by
          sum_ring
      _ = ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card *
            (((q : ℂ) ^ 2) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V) := by
          refine Finset.sum_congr rfl fun T _ => by rw [hscaled T]
  have hrhs :
      ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card *
        (((q : ℂ) ^ 2) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V) =
      ∑ V : Finset (Fin n),
        quantumPrimalSubsetSum P Q V * (-1 : ℂ) ^ (V ∩ W).card *
          ((q : ℂ) ^ 2 - 1) ^ (W \ V).card := by
    have hrewrite : ∀ T ∈ W.powerset,
        (-1 : ℂ) ^ (W \ T).card *
          (((q : ℂ) ^ 2) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V) =
        ∑ V : Finset (Fin n),
          if V ⊆ Tᶜ then
            quantumPrimalSubsetSum P Q V * ((-1 : ℂ) ^ (W \ T).card * ((q : ℂ) ^ 2) ^ T.card)
          else 0 := by
      intro T _
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
      have hfeq :
          (Finset.univ : Finset (Finset (Fin n))).filter (fun V => V ⊆ Tᶜ) = Tᶜ.powerset := by
        ext V
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      rw [hfeq]
      refine Finset.sum_congr rfl fun V _ => mul_comm _ _
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [← Finset.sum_filter]
    have hdom : W.powerset.filter (fun T => V ⊆ Tᶜ) = (W \ V).powerset := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hTW, hVTc⟩ x hxT => Finset.mem_sdiff.mpr ⟨hTW hxT,
          fun hxV => Finset.mem_compl.mp (hVTc hxV) hxT⟩,
        fun hTWV => ⟨hTWV.trans Finset.sdiff_subset,
          fun x hxV => Finset.mem_compl.mpr fun hxT => (Finset.mem_sdiff.mp (hTWV hxT)).2 hxV⟩⟩
    rw [hdom, ← Finset.mul_sum]
    have hinner :
        ∑ T ∈ (W \ V).powerset, (-1 : ℂ) ^ (W \ T).card * ((q : ℂ) ^ 2) ^ T.card =
          (-1 : ℂ) ^ (V ∩ W).card * ((q : ℂ) ^ 2 - 1) ^ (W \ V).card := by
      have hcard (T : Finset (Fin n)) (hT : T ∈ (W \ V).powerset) :
          (W \ T).card = (V ∩ W).card + ((W \ V) \ T).card := by
        have hTWV : T ⊆ W \ V := Finset.mem_powerset.mp hT
        have hdisj : Disjoint (V ∩ W) ((W \ V) \ T) :=
          Finset.disjoint_left.mpr fun x h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_inter.mp h1).1
        have hunion : W \ T = (V ∩ W) ∪ ((W \ V) \ T) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          exact ⟨fun ⟨hxW, hxT⟩ => by
              by_cases hxV : x ∈ V
              · exact Or.inl ⟨hxV, hxW⟩
              · exact Or.inr ⟨⟨hxW, hxV⟩, hxT⟩,
            fun h => h.elim (fun ⟨hxV, hxW⟩ =>
              ⟨hxW, fun hxT => (Finset.mem_sdiff.mp (hTWV hxT)).2 hxV⟩) fun ⟨⟨hxW, _⟩, hxT⟩ =>
              ⟨hxW, hxT⟩⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hsplit :
          ∑ T ∈ (W \ V).powerset, (-1 : ℂ) ^ (W \ T).card * ((q : ℂ) ^ 2) ^ T.card =
          (-1 : ℂ) ^ (V ∩ W).card *
            ∑ T ∈ (W \ V).powerset, (-1 : ℂ) ^ ((W \ V) \ T).card * ((q : ℂ) ^ 2) ^ T.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun T hT => by rw [hcard T hT, pow_add, mul_assoc]
      rw [hsplit, sum_powerset_pow_sdiff_mul_pow]
      congr 2
      ring
    rw [hinner, mul_assoc]
  rw [hrhs] at hmob
  have hmul := congrArg (((q : ℂ) ^ n)⁻¹ * ·) hmob
  simpa only [← mul_assoc, inv_mul_cancel₀ hqn0, one_mul] using hmul

/-- Weight-`j` primal two-operator Weyl-Heisenberg sum:
`∑_{|S| = j} quantumPrimalSubsetSum P Q S = ∑_{wt(σ) = j} Tr(E_σ P) Tr(E_σᴴ Q)`. -/
@[expose] noncomputable def quantumPrimalWeightSum {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (j : ℕ) : ℂ :=
  ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), quantumPrimalSubsetSum P Q S

/-- Weight-`k` dual two-operator Weyl-Heisenberg sum:
`∑_{|W| = k} quantumDualSubsetSum P Q W = ∑_{wt(σ) = k} Tr(E_σ P E_σᴴ Q)`. -/
@[expose] noncomputable def quantumDualWeightSum {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (k : ℕ) : ℂ :=
  ∑ W ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), quantumDualSubsetSum P Q W

/-- **Two-operator quantum MacWilliams-Krawtchouk transform**: for any two `n`-qudit operators
`P, Q` and every weight `k`,
`dualWeight(P, Q; k) = q^{-n} ∑_{j = 0}^n primalWeight(P, Q; j) · K_k(j; n, q^2)`. -/
theorem quantumDualWeightSum_eq_krawtchouk {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (k : ℕ) :
    quantumDualWeightSum P Q k =
      ((q : ℂ) ^ n)⁻¹ * ∑ j ∈ Finset.range (n + 1),
        quantumPrimalWeightSum P Q j *
          (Polynomial.krawtchoukPoly ℂ ((q : ℂ) ^ 2) n k).eval (j : ℂ) := by
  rw [quantumDualWeightSum]
  simp_rw [quantumDualSubsetSum_eq]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hinner : ∀ V : Finset (Fin n),
      ∑ W ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        quantumPrimalSubsetSum P Q V * (-1 : ℂ) ^ (V ∩ W).card *
          ((q : ℂ) ^ 2 - 1) ^ (W \ V).card =
      quantumPrimalSubsetSum P Q V *
        (Polynomial.krawtchoukPoly ℂ ((q : ℂ) ^ 2) n k).eval (V.card : ℂ) := by
    intro V
    have hmul :
        ∑ W ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          quantumPrimalSubsetSum P Q V * (-1 : ℂ) ^ (V ∩ W).card *
            ((q : ℂ) ^ 2 - 1) ^ (W \ V).card =
        quantumPrimalSubsetSum P Q V *
          ∑ W ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            (-1 : ℂ) ^ (V ∩ W).card * ((q : ℂ) ^ 2 - 1) ^ (k - (V ∩ W).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW => ?_
      have hWcard : W.card = k := (Finset.mem_powersetCard.mp hW).right
      have hsplit : (V ∩ W).card + (W \ V).card = W.card := by
        rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
      rw [show (W \ V).card = k - (V ∩ W).card by omega, mul_assoc]
    rw [hmul]
    congr 1
    simpa only [Fintype.card_fin] using
      Polynomial.sum_powersetCard_eq_eval_krawtchoukPoly ((q : ℂ) ^ 2) V k
  simp_rw [hinner]
  have hmaps : ∀ V ∈ (Finset.univ : Finset (Finset (Fin n))), V.card ∈ Finset.range (n + 1) := by
    intro V _
    have hle : V.card ≤ n := by
      have := Finset.card_le_univ V
      simpa only [Fintype.card_fin] using this
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [quantumPrimalWeightSum, Finset.sum_mul]
  have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun V => V.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
  rw [hfilt]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [(Finset.mem_powersetCard.mp hV).right]

end SubsetDuality

/-! ### Shor-Laflamme weight enumerators, inequality, and distance characterization -/

section ShorLaflamme

/-- The primal Shor-Laflamme quantum weight enumerator `A_j(P)` of a code projector `P` on `n`
qudits of local dimension `q` ([Shor and Laflamme][ShorLaflamme1997]):
`A_j(P) = K^{-2} ∑_{wt(σ) = j} |Tr(E_σ P)|^2`. -/
@[expose] noncomputable def shorLaflammeA {n q : ℕ} [NeZero q] (P : QuditOp n q) (j : ℕ) : ℝ :=
  ((codeDim P : ℝ) ^ 2)⁻¹ *
    ∑ σ ∈ Finset.univ.filter (fun σ => errorWeight σ = j),
      ‖(weylHeisenbergN n q σ * P).trace‖ ^ 2

/-- The dual Shor-Laflamme quantum weight enumerator `B_j(P)` of a code projector `P` on `n`
qudits of local dimension `q` ([Shor and Laflamme][ShorLaflamme1997]):
`B_j(P) = K^{-1} ∑_{wt(σ) = j} Re Tr(E_σ P E_σᴴ P)`. -/
@[expose] noncomputable def shorLaflammeB {n q : ℕ} [NeZero q] (P : QuditOp n q) (j : ℕ) : ℝ :=
  (codeDim P : ℝ)⁻¹ *
    ∑ σ ∈ Finset.univ.filter (fun σ => errorWeight σ = j),
      ((weylHeisenbergN n q σ * P * (weylHeisenbergN n q σ)ᴴ * P).trace).re

/-- Homogeneous bivariate primal Shor-Laflamme weight enumerator polynomial
`A(x, y) = ∑_{j=0}^n A_j(P) x^{n - j} y^j`. -/
@[expose] noncomputable def shorLaflammeAPoly {n q : ℕ} [NeZero q]
    (P : QuditOp n q) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), shorLaflammeA P j * x ^ (n - j) * y ^ j

/-- Homogeneous bivariate dual Shor-Laflamme weight enumerator polynomial
`B(x, y) = ∑_{j=0}^n B_j(P) x^{n - j} y^j`. -/
@[expose] noncomputable def shorLaflammeBPoly {n q : ℕ} [NeZero q]
    (P : QuditOp n q) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), shorLaflammeB P j * x ^ (n - j) * y ^ j

private theorem trace_conjTranspose_mul_of_isHermitian {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (E : Matrix ι ι ℂ) :
    (Eᴴ * P).trace = star ((E * P).trace) := by
  calc (Eᴴ * P).trace = (P * Eᴴ).trace := trace_mul_comm _ _
    _ = (Pᴴ * Eᴴ).trace := by rw [hP.eq]
    _ = ((E * P)ᴴ).trace := by rw [conjTranspose_mul]
    _ = star ((E * P).trace) := trace_conjTranspose _

private theorem trace_mul_conjTranspose_eq_sum_norm_sq {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) :
    (M * Mᴴ).trace = ((∑ x : ι, ∑ y : ι, ‖M x y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_apply, mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private theorem trace_sandwich_two_projectors {ι : Type*} [Fintype ι] {P Q : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) (hQ : IsCodeProjector Q) (E : Matrix ι ι ℂ) :
    (E * P * Eᴴ * Q).trace = ((∑ x : ι, ∑ y : ι, ‖(Q * E * P) x y‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : (Q * E * P) * (Q * E * P)ᴴ = Q * E * P * Eᴴ * Q := by
    simp only [conjTranspose_mul, hP.conjTranspose_eq, hQ.conjTranspose_eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP.idempotent]
  have htr : (E * P * Eᴴ * Q).trace = ((Q * E * P) * (Q * E * P)ᴴ).trace := by
    rw [hmul]
    calc (E * P * Eᴴ * Q).trace = (E * P * Eᴴ * (Q * Q)).trace := by rw [hQ.idempotent]
      _ = ((E * P * Eᴴ * Q) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (E * P * Eᴴ * Q)).trace := trace_mul_comm _ _
      _ = (Q * E * P * Eᴴ * Q).trace := by simp only [Matrix.mul_assoc]
  rw [htr, trace_mul_conjTranspose_eq_sum_norm_sq]

private theorem sum_filter_errorWeight_eq {n q : ℕ} [NeZero q] {α : Type*} [AddCommMonoid α]
    (f : (Fin n → Fin q × Fin q) → α) (j : ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ => errorWeight σ = j), f σ =
      ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ = S), f σ := by
  have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q × Fin q => errorWeight σ = j),
      errorSupport σ ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    intro σ hσ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).right⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).right
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact h.right
  · intro h; exact ⟨by rw [errorWeight, h, hScard], h⟩

private theorem filter_errorWeight_eq_zero (n q : ℕ) [NeZero q] :
    (Finset.univ : Finset (Fin n → Fin q × Fin q)).filter (fun σ => errorWeight σ = 0) =
      {fun _ => (0, 0)} := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    errorWeight_eq_zero_iff]

/-- Normalization of the primal Shor-Laflamme enumerator at weight `0`: `A_0(P) = 1`. -/
theorem shorLaflammeA_zero {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) :
    shorLaflammeA P 0 = 1 := by
  have hK0 : (codeDim P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  rw [shorLaflammeA, filter_errorWeight_eq_zero, Finset.sum_singleton, weylHeisenbergN_zero,
    Matrix.one_mul, hP.trace_eq_codeDim, Complex.norm_natCast, inv_mul_cancel₀ (pow_ne_zero 2 hK0)]

/-- Normalization of the dual Shor-Laflamme enumerator at weight `0`: `B_0(P) = 1`. -/
theorem shorLaflammeB_zero {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) :
    shorLaflammeB P 0 = 1 := by
  have hK0 : (codeDim P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  rw [shorLaflammeB, filter_errorWeight_eq_zero, Finset.sum_singleton, weylHeisenbergN_zero,
    conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hP.idempotent, hP.trace_eq_codeDim,
    Complex.natCast_re, inv_mul_cancel₀ hK0]

private theorem shorLaflammeA_eq_complex {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (j : ℕ) :
    (shorLaflammeA P j : ℂ) =
      ((codeDim P : ℂ) ^ 2)⁻¹ *
        ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          quantumPrimalSubsetSum P P S := by
  simp only [shorLaflammeA, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  rw [sum_filter_errorWeight_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [quantumPrimalSubsetSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [trace_conjTranspose_mul_of_isHermitian hP.isHermitian, mul_comm, Complex.star_def,
    Complex.conj_mul']

private theorem shorLaflammeB_eq_complex {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (j : ℕ) :
    (shorLaflammeB P j : ℂ) =
      (codeDim P : ℂ)⁻¹ *
        ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          quantumDualSubsetSum P P S := by
  simp only [shorLaflammeB, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  congr 1
  rw [sum_filter_errorWeight_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [quantumDualSubsetSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [trace_sandwich_two_projectors hP hP, Complex.ofReal_re]

/-- **Shor-Laflamme quantum MacWilliams identity (Krawtchouk coefficient form)**
([Shor and Laflamme][ShorLaflamme1997]; [Rains][Rains1998]): for every nonempty code projector `P`
on `n` qudits of local dimension `q`,
`B_k(P) = (K / q^n) ∑_{j = 0}^n A_j(P) · K_k(j; n, q^2)`. -/
theorem quantumMacWilliams_krawtchouk {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (k : ℕ) :
    shorLaflammeB P k =
      ((codeDim P : ℝ) / (q : ℝ) ^ n) *
        ∑ j ∈ Finset.range (n + 1),
          shorLaflammeA P j *
            (Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval (j : ℝ) := by
  have hK0 : (codeDim P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  apply Complex.ofReal_injective
  rw [shorLaflammeB_eq_complex hP k]
  change (codeDim P : ℂ)⁻¹ * quantumDualWeightSum P P k = _
  rw [quantumDualWeightSum_eq_krawtchouk P P k]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_sum]
  have hKraw : ∀ j : ℕ,
      (Polynomial.krawtchoukPoly ℂ ((q : ℂ) ^ 2) n k).eval (j : ℂ) =
        (((Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval (j : ℝ) : ℝ) : ℂ) := fun j => by
    have h := (Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval_map_apply
      Complex.ofRealHom (j : ℝ)
    rw [Polynomial.map_krawtchoukPoly] at h
    simpa using h
  have hA : ∀ j : ℕ, quantumPrimalWeightSum P P j = (codeDim P : ℂ) ^ 2 * (shorLaflammeA P j : ℂ) :=
    by
    intro j
    rw [shorLaflammeA_eq_complex hP j]
    change quantumPrimalWeightSum P P j =
      (codeDim P : ℂ) ^ 2 * (((codeDim P : ℂ) ^ 2)⁻¹ * quantumPrimalWeightSum P P j)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hK0), one_mul]
  simp_rw [hA, hKraw]
  have hpull :
      ∑ j ∈ Finset.range (n + 1),
        (codeDim P : ℂ) ^ 2 * (shorLaflammeA P j : ℂ) *
          (((Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval (j : ℝ) : ℝ) : ℂ) =
      (codeDim P : ℂ) ^ 2 *
        ∑ j ∈ Finset.range (n + 1),
          (shorLaflammeA P j : ℂ) *
            (((Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval (j : ℝ) : ℝ) : ℂ) := by
    sum_ring
  rw [hpull, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [div_eq_mul_inv, sq]
  calc (codeDim P : ℂ)⁻¹ * ((q : ℂ) ^ n)⁻¹ * ((codeDim P : ℂ) * (codeDim P : ℂ))
      = ((codeDim P : ℂ)⁻¹ * (codeDim P : ℂ)) * (codeDim P : ℂ) * ((q : ℂ) ^ n)⁻¹ := by ring
    _ = (codeDim P : ℂ) * ((q : ℂ) ^ n)⁻¹ := by rw [inv_mul_cancel₀ hK0, one_mul]

/-- **Shor-Laflamme quantum MacWilliams identity (polynomial form)**
([Shor and Laflamme][ShorLaflamme1997]; [Rains][Rains1998]): for every nonempty code projector `P`
on `n` qudits of local dimension `q` and all `x, y : ℝ`,
`B(x, y) = (K / q^n) · A(x + (q^2 - 1) y, x - y)`. -/
theorem quantumMacWilliams_transform {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (x y : ℝ) :
    shorLaflammeBPoly P x y =
      ((codeDim P : ℝ) / (q : ℝ) ^ n) *
        shorLaflammeAPoly P (x + ((q : ℝ) ^ 2 - 1) * y) (x - y) := by
  rw [shorLaflammeBPoly, shorLaflammeAPoly]
  simp_rw [quantumMacWilliams_krawtchouk hP hK]
  have hpull :
      ∑ k ∈ Finset.range (n + 1),
        (((codeDim P : ℝ) / (q : ℝ) ^ n) *
          ∑ j ∈ Finset.range (n + 1),
            shorLaflammeA P j *
              (Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval (j : ℝ)) *
          x ^ (n - k) * y ^ k =
      ((codeDim P : ℝ) / (q : ℝ) ^ n) * ∑ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1),
          shorLaflammeA P j *
            ((Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval (j : ℝ) *
              x ^ (n - k) * y ^ k) := by
    sum_ring
  rw [hpull, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_sum,
    Polynomial.krawtchoukPoly_genfun_eval ((q : ℝ) ^ 2)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x y, mul_assoc]

private theorem frobenius_norm_sq_proj_mul_sub {n q : ℕ} {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (E : QuditOp n q) :
    let c : ℂ := (codeDim P : ℂ)⁻¹ * (E * P).trace
    ∑ x : QuditConfig n q, ∑ y : QuditConfig n q, ‖(P * E * P - c • P) x y‖ ^ 2 =
      ((E * P * Eᴴ * P).trace).re - (codeDim P : ℝ)⁻¹ * ‖(E * P).trace‖ ^ 2 := by
  intro c
  have hK0 : (codeDim P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  let R : QuditOp n q := P * E * P - c • P
  have hRR : (R * Rᴴ).trace =
      (E * P * Eᴴ * P).trace - (codeDim P : ℂ)⁻¹ * ((‖(E * P).trace‖ ^ 2 : ℝ) : ℂ) := by
    have hRconj : Rᴴ = P * Eᴴ * P - star c • P := by
      simp only [R, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hP.conjTranspose_eq,
        Matrix.mul_assoc]
    have hprod : R * Rᴴ =
        P * E * P * Eᴴ * P - star c • (P * E * P) - c • (P * Eᴴ * P) + (c * star c) • P := by
      rw [hRconj]
      simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub, smul_smul, Matrix.mul_assoc]
      have h1 : P * (E * (P * (P * (Eᴴ * P)))) = P * (E * (P * (Eᴴ * P))) := by
        rw [← Matrix.mul_assoc P P, hP.idempotent]
      have h2 : P * (E * (P * P)) = P * (E * P) := by rw [hP.idempotent]
      have h3 : P * (P * (Eᴴ * P)) = P * (Eᴴ * P) := by
        rw [← Matrix.mul_assoc P P, hP.idempotent]
      rw [h1, h2, h3, hP.idempotent, mul_comm (star c) c]
      abel
    have htrP (A : QuditOp n q) : (P * A * P).trace = (A * P).trace := by
      calc (P * A * P).trace = (P * (A * P)).trace := by simp only [Matrix.mul_assoc]
        _ = ((A * P) * P).trace := trace_mul_comm _ _
        _ = (A * (P * P)).trace := by simp only [Matrix.mul_assoc]
        _ = (A * P).trace := by rw [hP.idempotent]
    have htr1 : (P * E * P * Eᴴ * P).trace = (E * P * Eᴴ * P).trace := by
      simpa only [Matrix.mul_assoc] using htrP (E * P * Eᴴ)
    have htr3 : (P * Eᴴ * P).trace = star ((E * P).trace) :=
      (htrP Eᴴ).trans (trace_conjTranspose_mul_of_isHermitian hP.isHermitian E)
    rw [hprod, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul,
      htr1, htrP E, htr3, hP.trace_eq_codeDim]
    simp only [smul_eq_mul]
    have hstarc : star c = (codeDim P : ℂ)⁻¹ * star ((E * P).trace) := by
      simp only [c, star_mul', star_inv₀, star_natCast, mul_comm]
    have hnorm : star ((E * P).trace) * (E * P).trace = ((‖(E * P).trace‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hstarc]
    have hcancel : (codeDim P : ℂ)⁻¹ * (codeDim P : ℂ) = 1 := inv_mul_cancel₀ hK0
    calc (E * P * Eᴴ * P).trace -
            (codeDim P : ℂ)⁻¹ * star ((E * P).trace) * (E * P).trace -
            c * star ((E * P).trace) +
            c * ((codeDim P : ℂ)⁻¹ * star ((E * P).trace)) * (codeDim P : ℂ)
        = (E * P * Eᴴ * P).trace -
            (codeDim P : ℂ)⁻¹ * (star ((E * P).trace) * (E * P).trace) -
            (codeDim P : ℂ)⁻¹ * (star ((E * P).trace) * (E * P).trace) +
            (codeDim P : ℂ)⁻¹ * (star ((E * P).trace) * (E * P).trace) *
              ((codeDim P : ℂ)⁻¹ * (codeDim P : ℂ)) := by
          simp only [c]; ring
      _ = (E * P * Eᴴ * P).trace -
            (codeDim P : ℂ)⁻¹ * ((‖(E * P).trace‖ ^ 2 : ℝ) : ℂ) := by
          rw [hcancel, hnorm]; ring
  have hre := congrArg Complex.re hRR
  rw [trace_mul_conjTranspose_eq_sum_norm_sq, Complex.ofReal_re, Complex.sub_re] at hre
  have hterm_re : ((codeDim P : ℂ)⁻¹ * ((‖(E * P).trace‖ ^ 2 : ℝ) : ℂ)).re =
      (codeDim P : ℝ)⁻¹ * ‖(E * P).trace‖ ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hterm_re] at hre
  exact hre

private theorem inv_codeDim_mul_norm_sq_trace_le {n q : ℕ} {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (E : QuditOp n q) :
    (codeDim P : ℝ)⁻¹ * ‖(E * P).trace‖ ^ 2 ≤ ((E * P * Eᴴ * P).trace).re := by
  have hid := frobenius_norm_sq_proj_mul_sub hP hK E
  have hnonneg : 0 ≤ ∑ x : QuditConfig n q, ∑ y : QuditConfig n q,
      ‖(P * E * P - ((codeDim P : ℂ)⁻¹ * (E * P).trace) • P) x y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private theorem inv_codeDim_mul_norm_sq_trace_eq_iff {n q : ℕ} {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (E : QuditOp n q) :
    (codeDim P : ℝ)⁻¹ * ‖(E * P).trace‖ ^ 2 = ((E * P * Eᴴ * P).trace).re ↔
      ∃ c : ℂ, P * E * P = c • P := by
  have hK0 : (codeDim P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  let c₀ : ℂ := (codeDim P : ℂ)⁻¹ * (E * P).trace
  have hid := frobenius_norm_sq_proj_mul_sub hP hK E
  constructor
  · intro heq
    have hzero : ∑ x : QuditConfig n q, ∑ y : QuditConfig n q,
        ‖(P * E * P - c₀ • P) x y‖ ^ 2 = 0 := by
      dsimp only [c₀]
      linarith
    refine ⟨c₀, sub_eq_zero.mp (Matrix.ext fun x y => ?_)⟩
    have hxy : ‖(P * E * P - c₀ • P) x y‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hzero x (Finset.mem_univ x))
        y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxy)
  · rintro ⟨c, hc⟩
    have hc_eq : c = c₀ := by
      have htr := congrArg Matrix.trace hc
      have hlhs : (P * E * P).trace = (E * P).trace := by
        rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hP.idempotent]
      rw [hlhs, trace_smul, hP.trace_eq_codeDim, smul_eq_mul] at htr
      dsimp only [c₀]
      rw [htr, ← mul_assoc, mul_comm (codeDim P : ℂ)⁻¹ c, mul_assoc, inv_mul_cancel₀ hK0, mul_one]
    have hzero : ∑ x : QuditConfig n q, ∑ y : QuditConfig n q,
        ‖(P * E * P - c₀ • P) x y‖ ^ 2 = 0 := by
      rw [← hc_eq, hc, sub_self]
      simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero]
    dsimp only [c₀] at hzero
    linarith

/-- **Shor-Laflamme inequality** ([Shor and Laflamme][ShorLaflamme1997]): for every code projector
`P` with `0 < codeDim P` and every weight `j`, `0 ≤ A_j(P) ≤ B_j(P)`. -/
theorem shorLaflamme_ineq {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (j : ℕ) :
    0 ≤ shorLaflammeA P j ∧ shorLaflammeA P j ≤ shorLaflammeB P j := by
  have hKpos : (0 : ℝ) < (codeDim P : ℝ) := by exact_mod_cast hK
  have hKinv : (0 : ℝ) ≤ (codeDim P : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hKpos)
  constructor
  · exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [shorLaflammeA, shorLaflammeB, sq, mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hKinv
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ =>
      inv_codeDim_mul_norm_sq_trace_le hP hK (weylHeisenbergN n q σ)

/-- **Exact QECC distance characterization** ([Shor and Laflamme][ShorLaflamme1997]): a nontrivial
quantum code `P` (`2 ≤ codeDim P`) has distance at least `d` if and only if its primal and dual
Shor-Laflamme weight enumerators agree on all weights strictly below `d`. -/
theorem hasDistance_iff_weightEnumerator_eq {n q d : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK2 : 2 ≤ codeDim P) :
    HasDistance P d ↔ ∀ j < d, shorLaflammeA P j = shorLaflammeB P j := by
  have hK : 0 < codeDim P := by omega
  have hKpos : (0 : ℝ) < (codeDim P : ℝ) := by exact_mod_cast hK
  constructor
  · intro hd j hj
    rw [shorLaflammeA, shorLaflammeB, sq, mul_inv, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hwt : errorWeight σ = j := (Finset.mem_filter.mp hσ).right
    have hcard : (errorSupport σ).card < d := by rwa [← errorWeight, hwt]
    have hkl := hd.detects (errorSupport σ) hcard (weylHeisenbergN n q σ)
      (weylHeisenbergN_isSupportedOn σ)
    exact (inv_codeDim_mul_norm_sq_trace_eq_iff hP hK (weylHeisenbergN n q σ)).mpr hkl
  · intro heq
    refine ⟨hP, hK2, fun S hS O hO => ?_⟩
    have hweyl_kl : ∀ σ : Fin n → Fin q × Fin q, errorWeight σ < d →
        ∃ c : ℂ, P * weylHeisenbergN n q σ * P = c • P := by
      intro σ hσ
      have hAB := heq (errorWeight σ) hσ
      have hdiff :
          ∑ τ ∈ Finset.univ.filter (fun τ => errorWeight τ = errorWeight σ),
            (((weylHeisenbergN n q τ * P * (weylHeisenbergN n q τ)ᴴ * P).trace).re -
              (codeDim P : ℝ)⁻¹ * ‖(weylHeisenbergN n q τ * P).trace‖ ^ 2) = 0 := by
        have h1 : (codeDim P : ℝ) * (shorLaflammeB P (errorWeight σ) -
            shorLaflammeA P (errorWeight σ)) = 0 := by
          rw [hAB, sub_self, mul_zero]
        rw [shorLaflammeA, shorLaflammeB, sq, mul_inv, mul_assoc, ← mul_sub, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt hKpos), one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          at h1
        exact h1
      have hσ_mem : σ ∈ Finset.univ.filter (fun τ => errorWeight τ = errorWeight σ) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
        sub_nonneg.mpr (inv_codeDim_mul_norm_sq_trace_le hP hK (weylHeisenbergN n q τ))).mp
        hdiff σ hσ_mem
      exact (inv_codeDim_mul_norm_sq_trace_eq_iff hP hK (weylHeisenbergN n q σ)).mp
        (sub_eq_zero.mp hterm0).symm
    obtain ⟨A, rfl⟩ := hO
    obtain ⟨coeff, hsupp, hdecomp⟩ := liftOp_eq_sum_weylHeisenbergN S A
    have hkl_each : ∀ σ : Fin n → Fin q × Fin q,
        ∃ c : ℂ, coeff σ • (P * weylHeisenbergN n q σ * P) = c • P := by
      intro σ
      by_cases hc0 : coeff σ = 0
      · exact ⟨0, by simp only [hc0, zero_smul]⟩
      · have hlt : errorWeight σ < d :=
          lt_of_le_of_lt (Finset.card_le_card (hsupp σ hc0)) hS
        obtain ⟨c, hc⟩ := hweyl_kl σ hlt
        exact ⟨coeff σ * c, by rw [hc, smul_smul]⟩
    choose c hc using hkl_each
    refine ⟨∑ σ, c σ, ?_⟩
    rw [hdecomp, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hc σ]

end ShorLaflamme

end Cslib.Quantum.ErrorCorrection
