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
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (m : ℂ) = (k : ℂ) * q :=
    mul_left_cancel₀ hpi (by linear_combination (div_eq_iff hq0).mp hk)
  have hm_int : (m : ℤ) = k * q := by exact_mod_cast hmul
  have hdvd : (q : ℤ) ≤ m := Int.le_of_dvd (by omega) ⟨k, by linarith⟩
  omega

/-- Trace of a single-qudit Weyl-Heisenberg operator: `Tr(X^a Z^b) = q` if `(a, b) = (0, 0)` and
`0` otherwise. -/
theorem trace_weylHeisenberg (q : ℕ) [NeZero q] (a b : Fin q) :
    (weylHeisenberg q a b).trace = if a = 0 ∧ b = 0 then (q : ℂ) else 0 := by
  have hcomm (c d : Fin q) :
      Complex.exp (2 * Real.pi * Complex.I * ((d.val : ℂ) * (a - c).val) / q) *
        (weylHeisenberg q a b).trace =
      Complex.exp (2 * Real.pi * Complex.I * (((b - d).val : ℂ) * c.val) / q) *
        (weylHeisenberg q a b).trace := by
    simpa only [weylHeisenberg_mul, trace_smul, smul_eq_mul, add_sub_cancel, sub_add_cancel] using
      trace_mul_comm (weylHeisenberg q c d) (weylHeisenberg q (a - c) (b - d))
  split_ifs with h
  · simp only [h.1, h.2, weylHeisenberg_zero_zero, trace_one, Fintype.card_fin]
  · by_contra htr
    by_cases ha : a = 0
    · have hb : 0 < b.val := Nat.pos_of_ne_zero fun h0 => h ⟨ha, Fin.ext h0⟩
      exact exp_two_pi_I_mul_div_ne_one hb b.isLt <| mul_right_cancel₀ htr <| by
        simpa [sub_zero] using (hcomm ⟨1, lt_of_le_of_lt hb b.isLt⟩ 0).symm
    · have ha0 : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (Fin.ext h0)
      exact exp_two_pi_I_mul_div_ne_one ha0 a.isLt <| mul_right_cancel₀ htr <| by
        simpa [sub_zero] using hcomm 0 ⟨1, lt_of_le_of_lt ha0 a.isLt⟩

private theorem trace_weylHeisenberg_conjTranspose_mul (q : ℕ) [NeZero q] (a₁ b₁ a₂ b₂ : Fin q) :
    ((weylHeisenberg q a₁ b₁)ᴴ * weylHeisenberg q a₂ b₂).trace =
      if a₁ = a₂ ∧ b₁ = b₂ then (q : ℂ) else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hunit := mem_unitaryGroup_iff'.mp (weylHeisenberg_mem_unitaryGroup q a₁ b₁)
    rw [star_eq_conjTranspose] at hunit
    simp only [hunit, trace_one, Fintype.card_fin]
  · rw [weylHeisenberg_conjTranspose, Matrix.smul_mul, weylHeisenberg_mul, smul_smul,
      trace_smul, smul_eq_mul, trace_weylHeisenberg, ite_eq_right, mul_zero]
    rintro ⟨ha, hb⟩
    exact h ⟨neg_add_eq_zero.mp ha, neg_add_eq_zero.mp hb⟩

/-- Single-qudit Weyl-Heisenberg completeness / twirling identity:
`∑_{a, b} (X^a Z^b)_{x, y} * star ((X^a Z^b)_{u, v}) = q · δ_{x, u} δ_{y, v}`. -/
theorem sum_weylHeisenberg_mul_conj (q : ℕ) [NeZero q] (x y u v : Fin q) :
    ∑ p : Fin q × Fin q,
      weylHeisenberg q p.fst p.snd x y * star (weylHeisenberg q p.fst p.snd u v) =
      if x = u ∧ y = v then (q : ℂ) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
    fun p xy => weylHeisenberg q p.fst p.snd xy.fst xy.snd
  have hMN : M * ((q : ℂ)⁻¹ • Mᴴ) = 1 := by
    ext ⟨p₁, p₂⟩ ⟨r₁, r₂⟩
    have htr : (M * ((q : ℂ)⁻¹ • Mᴴ)) (p₁, p₂) (r₁, r₂) =
        (q : ℂ)⁻¹ * ((weylHeisenberg q r₁ r₂)ᴴ * weylHeisenberg q p₁ p₂).trace := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.smul_apply, conjTranspose_apply, smul_eq_mul]
      dsimp only [M]
      sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [htr, trace_weylHeisenberg_conjTranspose_mul, Matrix.one_apply]
    by_cases h : p₁ = r₁ ∧ p₂ = r₂ <;> simp [Prod.ext_iff, eq_comm, h, hq0]
  have hNM : (q : ℂ)⁻¹ • (Mᴴ * M) = 1 := by
    simpa only [Matrix.smul_mul] using mul_eq_one_comm.mp hMN
  have hentry := congrArg ((q : ℂ) * ·) (congrFun (congrFun hNM (u, v)) (x, y))
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul,
    Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hentry
  dsimp only [M] at hentry
  rw [show (∑ p : Fin q × Fin q,
        weylHeisenberg q p.1 p.2 x y * star (weylHeisenberg q p.1 p.2 u v)) =
      ∑ p : Fin q × Fin q,
        star (weylHeisenberg q p.1 p.2 u v) * weylHeisenberg q p.1 p.2 x y from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, hentry]
  by_cases h : x = u ∧ y = v <;> simp [Prod.ext_iff, eq_comm, h]

private theorem weylHeisenbergN_zero (n q : ℕ) [NeZero q] :
    weylHeisenbergN n q (fun _ => (0, 0)) = 1 := by
  simp only [weylHeisenbergN, weylHeisenberg_zero_zero, transversalMatrix_one]

private theorem errorSupport_eq_empty_iff {n q : ℕ} [NeZero q] (σ : Fin n → Fin q × Fin q) :
    errorSupport σ = ∅ ↔ σ = fun _ => (0, 0) := by
  simp only [errorSupport, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, ne_eq,
    Decidable.not_not, funext_iff]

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
  let s : Fin n → Finset (Fin q × Fin q) := fun i => if i ∈ T then Finset.univ else {(0, 0)}
  have hfilt : Finset.univ.filter (fun σ : Fin n → Fin q × Fin q => errorSupport σ ⊆ T) =
      Fintype.piFinset s := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, s,
      Finset.subset_iff, errorSupport]
    refine ⟨fun h i => by
        split_ifs with hi
        · exact Finset.mem_univ _
        · simp [not_imp_comm.mp (h (x := i)) hi],
      fun h i hi => by by_contra hnot; exact hi (by simpa [hnot] using h i)⟩
  rw [hfilt]
  simp only [weylHeisenbergN, transversalMatrix, star_prod, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (t := s) (f := fun i p =>
    weylHeisenberg q p.1 p.2 (x i) (y i) * star (weylHeisenberg q p.1 p.2 (u i) (v i)))]
  have hterm (i : Fin n) :
      ∑ p ∈ s i, weylHeisenberg q p.1 p.2 (x i) (y i) *
          star (weylHeisenberg q p.1 p.2 (u i) (v i)) =
        if i ∈ T then (if x i = u i ∧ y i = v i then (q : ℂ) else 0)
        else (if x i = y i ∧ u i = v i then 1 else 0) := by
    by_cases hi : i ∈ T
    · simp only [s, hi, ↓reduceIte, sum_weylHeisenberg_mul_conj]
    · simp only [s, hi, ↓reduceIte, Finset.sum_singleton, weylHeisenberg_zero_zero,
        Matrix.one_apply]
      by_cases hxy : x i = y i <;> by_cases huv : u i = v i <;> simp [hxy, huv]
  simp_rw [hterm]
  split_ifs with h
  · rw [Finset.prod_ite, Finset.prod_congr rfl fun i hi =>
        ite_eq_left (h.1 i (Finset.mem_filter.mp hi).2),
      Finset.prod_congr rfl fun i hi =>
        ite_eq_left (h.2 i (Finset.mem_filter.mp hi).2),
      Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  · push Not at h
    by_cases hT : ∀ i ∈ T, x i = u i ∧ y i = v i
    · obtain ⟨i, hiT, hne⟩ := h hT
      exact Finset.prod_eq_zero (Finset.mem_univ i) <| by
        rw [ite_eq_right hiT, ite_eq_right fun h' => hne h'.1 h'.2]
    · push Not at hT
      obtain ⟨i, hiT, hne⟩ := hT
      exact Finset.prod_eq_zero (Finset.mem_univ i) <| by
        rw [ite_eq_left hiT, ite_eq_right fun h' => hne h'.1 h'.2]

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
      ∑ σ ∈ Finset.univ.filter (errorSupport · ⊆ S),
        ((q : ℂ) ^ n)⁻¹ * ((weylHeisenbergN n q σ)ᴴ * liftOp S A).trace *
          weylHeisenbergN n q σ x y =
      ((q : ℂ) ^ n)⁻¹ * ∑ u, ∑ v, liftOp S A u v *
        ∑ σ ∈ Finset.univ.filter (errorSupport · ⊆ S),
          weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v) := by
    sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [hswap]
  simp_rw [sum_weylHeisenbergN_mul_conj_of_subset]
  rw [liftOp_apply]
  split_ifs with hout
  · have hv (u : QuditConfig n q) :
        ∑ v : QuditConfig n q, liftOp S A u v *
            (if (∀ i ∈ S, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ S → x i = y i ∧ u i = v i) then
              (q : ℂ) ^ S.card else 0) =
          if ∀ i ∈ S, u i = x i then
            A (fun i => x i.val) (fun i => y i.val) * (q : ℂ) ^ S.card else 0 := by
      let v₀ : QuditConfig n q := fun i => if i ∈ S then y i else u i
      rw [Finset.sum_eq_single_of_mem v₀ (Finset.mem_univ v₀) fun v _ hne =>
        mul_eq_zero_of_right _ (ite_eq_right fun ⟨h1, h2⟩ => hne <| funext fun i => by
          by_cases hi : i ∈ S
          · simp [v₀, hi, (h1 i hi).2]
          · simp [v₀, hi, (h2 i hi).2])]
      by_cases hu : ∀ i ∈ S, u i = x i
      · rw [ite_eq_left hu, ite_eq_left ⟨fun i hi => ⟨(hu i hi).symm, by simp [v₀, hi]⟩,
            fun i hi => ⟨hout i hi, by simp [v₀, hi]⟩⟩,
          liftOp_apply, ite_eq_left fun i hi => by simp [v₀, hi]]
        congr 2 <;> funext ⟨i, hi⟩ <;> simp [v₀, hi, hu i hi]
      · rw [ite_eq_right hu, ite_eq_right fun h => hu fun i hi => (h.1 i hi).1.symm, mul_zero]
    simp_rw [hv]
    rw [← Fintype.sum_equiv (configSplitEquiv S).symm _ _ fun _ => rfl, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [show ∀ (uS : S → Fin q) (w : (Sᶜ : Finset (Fin n)) → Fin q),
        (∀ i ∈ S, (configSplitEquiv S).symm (uS, w) i = x i) ↔ uS = fun i => x i.val from
        fun _ _ => ⟨fun h => funext fun ⟨i, hi⟩ => by simpa [configSplitEquiv, hi] using h i hi,
          fun h i hi => by simp [configSplitEquiv, hi, h]⟩,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    have hpow : (q : ℂ) ^ Sᶜ.card * (q : ℂ) ^ S.card = (q : ℂ) ^ n := by
      rw [← pow_add, show Sᶜ.card + S.card = n by simp [Finset.card_compl_add_card]]
    calc A (fun i => x i.val) (fun i => y i.val)
        = ((q : ℂ) ^ n)⁻¹ * ((q : ℂ) ^ n * A (fun i => x i.val) (fun i => y i.val)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hqn0, one_mul]
      _ = _ := by rw [← hpow]; ring
  · symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      mul_eq_zero_of_right _ (ite_eq_right fun h => hout fun i hi => (h.2 i hi).1))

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
  rw [← Finset.sum_fiberwise_of_maps_to (g := errorSupport) fun _ hσ =>
    Finset.mem_powerset.mpr (Finset.mem_filter.mp hσ).2]
  refine Finset.sum_congr rfl fun U hU => Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ Finset.mem_powerset.mp hU, h⟩, And.right⟩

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
  trans ∑ x, ∑ y, ∑ u, ∑ v,
      c * (∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ ⊆ U),
        weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v)) * F x y u v
  · sum_ring
  · simp_rw [sum_weylHeisenbergN_mul_conj_of_subset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> simp [hc]

/-- **Exact subset-level Weyl-Heisenberg duality**: for any two `n`-qudit operators `P, Q` and any
subset `T ⊆ Fin n`,
`q^{n - |T|} ∑_{U ⊆ T} dual(P, Q; U) = q^{|T|} ∑_{V ⊆ Tᶜ} primal(P, Q; V)`. -/
theorem quantumDualSubsetSum_subset_duality {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (T : Finset (Fin n)) :
    (q : ℂ) ^ (n - T.card) * ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U =
      (q : ℂ) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V := by
  have hlhs :
      (q : ℂ) ^ (n - T.card) * ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U =
      (q : ℂ) ^ n * ∑ x, ∑ y, ∑ u, ∑ v,
        if (∀ i ∈ T, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ T → x i = y i ∧ u i = v i) then
          P y v * Q u x else 0 := by
    simp only [quantumDualSubsetSum, sum_powerset_filter_errorSupport]
    have hexpand (σ : Fin n → Fin q × Fin q) :
        (weylHeisenbergN n q σ * P * (weylHeisenbergN n q σ)ᴴ * Q).trace =
          ∑ x, ∑ y, ∑ u, ∑ v,
            (weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v)) * (P y v * Q u x) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_assoc]
      sum_ring [Matrix.mul_apply, conjTranspose_apply]
    simp_rw [hexpand]
    exact sum_weylHeisenbergN_subset_quad T _ (fun x y u v => P y v * Q u x) <| by
      rw [← pow_add, Nat.sub_add_cancel (by simpa using Finset.card_le_univ T)]
  have hrhs :
      (q : ℂ) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V =
      (q : ℂ) ^ n * ∑ x, ∑ y, ∑ u, ∑ v,
        if (∀ i ∈ Tᶜ, x i = u i ∧ y i = v i) ∧ (∀ i, i ∉ Tᶜ → x i = y i ∧ u i = v i) then
          P y x * Q u v else 0 := by
    simp only [quantumPrimalSubsetSum, sum_powerset_filter_errorSupport]
    have hexpand (σ : Fin n → Fin q × Fin q) :
        (weylHeisenbergN n q σ * P).trace * ((weylHeisenbergN n q σ)ᴴ * Q).trace =
          ∑ x, ∑ y, ∑ u, ∑ v,
            (weylHeisenbergN n q σ x y * star (weylHeisenbergN n q σ u v)) * (P y x * Q u v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
      conv_lhs => rhs; rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hexpand]
    exact sum_weylHeisenbergN_subset_quad Tᶜ _ (fun x y u v => P y x * Q u v) <| by
      rw [← pow_add, show T.card + Tᶜ.card = n by simp [Finset.card_add_card_compl]]
  rw [hlhs, hrhs]
  congr 1
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun ⟨x, y, u, v⟩ => ⟨v, y, u, x⟩,
    fun ⟨v, y, u, x⟩ => ⟨x, y, u, v⟩, fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩ _ _
    fun ⟨x, y, u, v⟩ => ?_
  refine if_congr ?_ rfl rfl
  simp only [Finset.mem_compl, not_not]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => ⟨(h2 i hi).2.symm, (h2 i hi).1.symm⟩,
      fun i hi => ⟨(h1 i hi).2.symm, (h1 i hi).1.symm⟩⟩,
    fun ⟨h1, h2⟩ => ⟨fun i hi => ⟨(h2 i hi).2.symm, (h2 i hi).1.symm⟩,
      fun i hi => ⟨(h1 i hi).2.symm, (h1 i hi).1.symm⟩⟩⟩

private theorem sum_powerset_pow_sdiff_mul_pow {α : Type*} [DecidableEq α]
    (A : Finset α) (a b : ℂ) :
    ∑ T ∈ A.powerset, a ^ (A \ T).card * b ^ T.card = (a + b) ^ A.card := by
  simpa only [Finset.prod_const, mul_comm, add_comm] using
    (Finset.prod_add (fun _ => b) (fun _ => a) A).symm

private theorem boolean_mobius_inversion {α : Type*} [DecidableEq α]
    (f : Finset α → ℂ) (W : Finset α) :
    ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card * ∑ U ∈ T.powerset, f U = f W := by
  have hswap :
      ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card * ∑ U ∈ T.powerset, f U =
        ∑ U ∈ W.powerset, f U *
          ∑ T ∈ W.powerset.filter (U ⊆ ·), (-1 : ℂ) ^ (W \ T).card := by
    trans ∑ T ∈ W.powerset, ∑ U ∈ W.powerset,
        if U ⊆ T then f U * (-1 : ℂ) ^ (W \ T).card else 0
    · refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter,
        show W.powerset.filter (· ⊆ T) = T.powerset by
          ext U
          simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
          exact fun h => h.trans (Finset.mem_powerset.mp hT)]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_filter, Finset.mul_sum]
  have hinner (U : Finset α) (hUW : U ∈ W.powerset) :
      ∑ T ∈ W.powerset.filter (U ⊆ ·), (-1 : ℂ) ^ (W \ T).card = (0 : ℂ) ^ (W \ U).card := by
    have hsub : U ⊆ W := Finset.mem_powerset.mp hUW
    have hbij :
        ∑ T ∈ W.powerset.filter (U ⊆ ·), (-1 : ℂ) ^ (W \ T).card =
          ∑ S ∈ (W \ U).powerset, (-1 : ℂ) ^ ((W \ U) \ S).card * (1 : ℂ) ^ S.card :=
      (Finset.sum_bij (fun S _ => S ∪ U)
        (fun S hS => Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr <| Finset.union_subset
            ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset) hsub,
            Finset.subset_union_right⟩)
        (fun S₁ h₁ S₂ h₂ h => by
          have hd₁ : Disjoint S₁ U := Finset.disjoint_of_subset_left
            (Finset.mem_powerset.mp h₁) disjoint_sdiff_self_left
          have hd₂ : Disjoint S₂ U := Finset.disjoint_of_subset_left
            (Finset.mem_powerset.mp h₂) disjoint_sdiff_self_left
          simpa only [Finset.union_sdiff_cancel_right hd₁, Finset.union_sdiff_cancel_right hd₂]
            using congrArg (· \ U) h)
        (fun T hT => ⟨T \ U,
          Finset.mem_powerset.mpr <| Finset.sdiff_subset_sdiff
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) Subset.rfl,
          Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT).2⟩)
        (fun S _ => by
          rw [one_pow, mul_one, show W \ (S ∪ U) = (W \ U) \ S by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; grind])).symm
    rw [hbij, sum_powerset_pow_sdiff_mul_pow, neg_add_cancel]
  rw [hswap, Finset.sum_congr rfl fun U hU => by rw [hinner U hU], Finset.sum_eq_single W]
  · simp only [Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one]
  · intro U hUW hne
    rw [zero_pow (Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr fun h =>
      hne ((Finset.mem_powerset.mp hUW).antisymm h))), mul_zero]
  · simp

/-- **Closed-form subset-level quantum MacWilliams transform**: for any two `n`-qudit operators
`P, Q` and any subset `W : Finset (Fin n)`,
`dual(P, Q; W) = q^{-n} ∑_V primal(P, Q; V) * (-1)^{|V ∩ W|} * (q^2 - 1)^{|W \ V|}`. -/
theorem quantumDualSubsetSum_eq {n q : ℕ} [NeZero q]
    (P Q : QuditOp n q) (W : Finset (Fin n)) :
    quantumDualSubsetSum P Q W =
      ((q : ℂ) ^ n)⁻¹ * ∑ V : Finset (Fin n),
        quantumPrimalSubsetSum P Q V * (-1 : ℂ) ^ (V ∩ W).card *
          ((q : ℂ) ^ 2 - 1) ^ (W \ V).card := by
  have hqn0 : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))
  refine (eq_inv_mul_iff_mul_eq₀ hqn0).mpr ?_
  have hscaled (T : Finset (Fin n)) :
      (q : ℂ) ^ n * ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U =
        ((q : ℂ) ^ 2) ^ T.card * ∑ V ∈ Tᶜ.powerset, quantumPrimalSubsetSum P Q V := by
    have hpow : (q : ℂ) ^ n = (q : ℂ) ^ T.card * (q : ℂ) ^ (n - T.card) := by
      rw [← pow_add, Nat.add_sub_cancel'
        (by simpa only [Fintype.card_fin] using Finset.card_le_univ T)]
    rw [hpow, mul_assoc, quantumDualSubsetSum_subset_duality P Q T, ← mul_assoc, ← mul_pow, ← sq]
  calc (q : ℂ) ^ n * quantumDualSubsetSum P Q W
      = ∑ T ∈ W.powerset, (-1 : ℂ) ^ (W \ T).card *
          ((q : ℂ) ^ n * ∑ U ∈ T.powerset, quantumDualSubsetSum P Q U) := by
        conv_lhs => rw [← boolean_mobius_inversion (quantumDualSubsetSum P Q) W]
        sum_ring
    _ = ∑ T ∈ W.powerset, ∑ V : Finset (Fin n),
          if V ⊆ Tᶜ then
            quantumPrimalSubsetSum P Q V * ((-1 : ℂ) ^ (W \ T).card * ((q : ℂ) ^ 2) ^ T.card)
          else 0 :=
        Finset.sum_congr rfl fun T _ => by
          rw [hscaled T, ← mul_assoc, Finset.mul_sum, ← Finset.sum_filter,
            show (Finset.univ : Finset (Finset (Fin n))).filter (· ⊆ Tᶜ) = Tᶜ.powerset by
              ext; simp]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum,
          show W.powerset.filter (V ⊆ ·ᶜ) = (W \ V).powerset by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
              Finset.mem_compl, Finset.mem_sdiff]; grind]
        have hcard (T : Finset (Fin n)) (hT : T ∈ (W \ V).powerset) :
            (W \ T).card = (V ∩ W).card + ((W \ V) \ T).card := by
          have hTWV : T ⊆ W \ V := Finset.mem_powerset.mp hT
          rw [← Finset.card_inter_add_card_sdiff (W \ T) V,
            show (W \ T) ∩ V = V ∩ W by
              ext x
              simp only [Finset.mem_inter, Finset.mem_sdiff]
              exact ⟨fun ⟨⟨hW, _⟩, hV⟩ => ⟨hV, hW⟩,
                fun ⟨hV, hW⟩ => ⟨⟨hW, fun hxT => (Finset.mem_sdiff.mp (hTWV hxT)).2 hV⟩, hV⟩⟩,
            show (W \ T) \ V = (W \ V) \ T by ext x; simp only [Finset.mem_sdiff]; grind]
        rw [show ∑ T ∈ (W \ V).powerset, (-1 : ℂ) ^ (W \ T).card * ((q : ℂ) ^ 2) ^ T.card =
              (-1 : ℂ) ^ (V ∩ W).card *
                ∑ T ∈ (W \ V).powerset, (-1 : ℂ) ^ ((W \ V) \ T).card * ((q : ℂ) ^ 2) ^ T.card by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun T hT => by rw [hcard T hT, pow_add, mul_assoc],
          sum_powerset_pow_sdiff_mul_pow, ← mul_assoc]
        congr 2
        ring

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
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have hinner (V : Finset (Fin n)) :
      ∑ W ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        quantumPrimalSubsetSum P Q V * (-1 : ℂ) ^ (V ∩ W).card *
          ((q : ℂ) ^ 2 - 1) ^ (W \ V).card =
      quantumPrimalSubsetSum P Q V *
        (Polynomial.krawtchoukPoly ℂ ((q : ℂ) ^ 2) n k).eval (V.card : ℂ) := by
    have hkraw := Polynomial.sum_powersetCard_eq_eval_krawtchoukPoly ((q : ℂ) ^ 2) V k
    rw [Fintype.card_fin] at hkraw
    rw [← hkraw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hcard : (W \ V).card = k - (V ∩ W).card := by
      have := Finset.card_inter_add_card_sdiff W V
      rw [Finset.inter_comm, (Finset.mem_powersetCard.mp hW).2] at this
      omega
    rw [hcard, mul_assoc]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) fun V _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa only [Fintype.card_fin] using Finset.card_le_univ V))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [quantumPrimalWeightSum, Finset.sum_mul,
    show (Finset.univ : Finset (Finset (Fin n))).filter (·.card = j) =
      Finset.powersetCard j Finset.univ by ext; simp [Finset.mem_powersetCard]]
  exact Finset.sum_congr rfl fun V hV => by rw [(Finset.mem_powersetCard.mp hV).2]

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
  rw [← trace_conjTranspose, conjTranspose_mul, hP.eq, trace_mul_comm]

private theorem trace_mul_conjTranspose_eq_sum_norm_sq {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) :
    (M * Mᴴ).trace = ((∑ x : ι, ∑ y : ι, ‖M x y‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj']

private theorem trace_sandwich_two_projectors {ι : Type*} [Fintype ι] {P Q : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) (hQ : IsCodeProjector Q) (E : Matrix ι ι ℂ) :
    (E * P * Eᴴ * Q).trace = ((∑ x : ι, ∑ y : ι, ‖(Q * E * P) x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [← trace_mul_conjTranspose_eq_sum_norm_sq]
  calc (E * P * Eᴴ * Q).trace
      = (E * P * Eᴴ * (Q * Q)).trace := by rw [hQ.idempotent]
    _ = (Q * (E * P * Eᴴ * Q)).trace := by rw [← Matrix.mul_assoc, trace_mul_comm]
    _ = ((Q * E * P) * (Q * E * P)ᴴ).trace := by
        simp only [conjTranspose_mul, hP.conjTranspose_eq, hQ.conjTranspose_eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P P, hP.idempotent]

private theorem sum_filter_errorWeight_eq {n q : ℕ} [NeZero q] {α : Type*} [AddCommMonoid α]
    (f : (Fin n → Fin q × Fin q) → α) (j : ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ => errorWeight σ = j), f σ =
      ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∑ σ ∈ Finset.univ.filter (fun σ => errorSupport σ = S), f σ := by
  have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q × Fin q => errorWeight σ = j),
      errorSupport σ ∈ Finset.powersetCard j Finset.univ := fun _ hσ =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS => Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨by rw [errorWeight, h, (Finset.mem_powersetCard.mp hS).2], h⟩⟩

private theorem filter_errorWeight_eq_zero (n q : ℕ) [NeZero q] :
    (Finset.univ : Finset (Fin n → Fin q × Fin q)).filter (fun σ => errorWeight σ = 0) =
      {fun _ => (0, 0)} := by
  ext σ
  simp [errorWeight_eq_zero_iff]

/-- Normalization of the primal Shor-Laflamme enumerator at weight `0`: `A_0(P) = 1`. -/
theorem shorLaflammeA_zero {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) :
    shorLaflammeA P 0 = 1 := by
  have hK0 : (codeDim P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [shorLaflammeA, filter_errorWeight_eq_zero, Finset.sum_singleton, weylHeisenbergN_zero,
    Matrix.one_mul, hP.trace_eq_codeDim, Complex.norm_natCast, inv_mul_cancel₀ (pow_ne_zero 2 hK0)]

/-- Normalization of the dual Shor-Laflamme enumerator at weight `0`: `B_0(P) = 1`. -/
theorem shorLaflammeB_zero {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) :
    shorLaflammeB P 0 = 1 := by
  have hK0 : (codeDim P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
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
    Complex.ofReal_natCast, Complex.ofReal_sum, sum_filter_errorWeight_eq, quantumPrimalSubsetSum]
  simp_rw [trace_conjTranspose_mul_of_isHermitian hP.isHermitian, Complex.star_def,
    Complex.mul_conj']

private theorem shorLaflammeB_eq_complex {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (j : ℕ) :
    (shorLaflammeB P j : ℂ) =
      (codeDim P : ℂ)⁻¹ *
        ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          quantumDualSubsetSum P P S := by
  simp only [shorLaflammeB, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, sum_filter_errorWeight_eq, quantumDualSubsetSum]
  simp_rw [trace_sandwich_two_projectors hP hP, Complex.ofReal_re]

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
  have hK0 : (codeDim P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Complex.ofReal_injective
  rw [shorLaflammeB_eq_complex hP k]
  change (codeDim P : ℂ)⁻¹ * quantumDualWeightSum P P k = _
  rw [quantumDualWeightSum_eq_krawtchouk P P k]
  have hKraw (j : ℕ) : (Polynomial.krawtchoukPoly ℂ ((q : ℂ) ^ 2) n k).eval (j : ℂ) =
      (((Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval (j : ℝ) : ℝ) : ℂ) := by
    have h := (Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval_map_apply
      Complex.ofRealHom (j : ℝ)
    rw [Polynomial.map_krawtchoukPoly] at h
    simpa using h
  have hA (j : ℕ) : quantumPrimalWeightSum P P j =
      (codeDim P : ℂ) ^ 2 * (shorLaflammeA P j : ℂ) := by
    rw [shorLaflammeA_eq_complex hP j]
    change quantumPrimalWeightSum P P j = _ * (_ * quantumPrimalWeightSum P P j)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hK0), one_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_sum]
  simp_rw [hA, hKraw, mul_assoc]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
  congr 1
  field_simp [hK0]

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
  trans ((codeDim P : ℝ) / (q : ℝ) ^ n) * ∑ j ∈ Finset.range (n + 1),
      shorLaflammeA P j * ∑ k ∈ Finset.range (n + 1),
        (Polynomial.krawtchoukPoly ℝ ((q : ℝ) ^ 2) n k).eval (j : ℝ) * x ^ (n - k) * y ^ k
  · sum_ring
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.krawtchoukPoly_genfun_eval ((q : ℝ) ^ 2)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x y, mul_assoc]

private theorem frobenius_norm_sq_proj_mul_sub {n q : ℕ} {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (E : QuditOp n q) :
    let c : ℂ := (codeDim P : ℂ)⁻¹ * (E * P).trace
    ∑ x : QuditConfig n q, ∑ y : QuditConfig n q, ‖(P * E * P - c • P) x y‖ ^ 2 =
      ((E * P * Eᴴ * P).trace).re - (codeDim P : ℝ)⁻¹ * ‖(E * P).trace‖ ^ 2 := by
  intro c
  have hK0 : (codeDim P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPsub : P * (E - c • 1) * P = P * E * P - c • P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hP.idempotent]
  have htr :
      (((∑ x : QuditConfig n q, ∑ y : QuditConfig n q, ‖(P * E * P - c • P) x y‖ ^ 2 : ℝ) : ℂ)) =
      (E * P * Eᴴ * P).trace - (codeDim P : ℂ)⁻¹ * ((‖(E * P).trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hPsub, ← trace_sandwich_two_projectors hP hP]
    have hexp : (E - c • 1) * P * (E - c • 1)ᴴ * P =
        E * P * Eᴴ * P - star c • (E * P) - c • (P * Eᴴ * P) + (c * star c) • P := by
      simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc, hP.idempotent, mul_comm (star c) c]
      abel
    have htr3 : (P * Eᴴ * P).trace = star ((E * P).trace) := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hP.idempotent,
        trace_conjTranspose_mul_of_isHermitian hP.isHermitian]
    rw [hexp, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, htr3,
      hP.trace_eq_codeDim]
    simp only [smul_eq_mul, c, star_mul', star_inv₀, star_natCast, Complex.star_def,
      ← Complex.mul_conj', Complex.ofReal_pow]
    field_simp [hK0]
    ring
  have hre := congrArg Complex.re htr
  simpa only [Complex.ofReal_re, Complex.sub_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul] using hre

private theorem inv_codeDim_mul_norm_sq_trace_le {n q : ℕ} {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (E : QuditOp n q) :
    (codeDim P : ℝ)⁻¹ * ‖(E * P).trace‖ ^ 2 ≤ ((E * P * Eᴴ * P).trace).re := by
  have hid := frobenius_norm_sq_proj_mul_sub hP hK E
  have hnonneg : 0 ≤ ∑ x, ∑ y, ‖(P * E * P - ((codeDim P : ℂ)⁻¹ * (E * P).trace) • P) x y‖ ^ 2 :=
    by positivity
  linarith

private theorem inv_codeDim_mul_norm_sq_trace_eq_iff {n q : ℕ} {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (E : QuditOp n q) :
    (codeDim P : ℝ)⁻¹ * ‖(E * P).trace‖ ^ 2 = ((E * P * Eᴴ * P).trace).re ↔
      ∃ c : ℂ, P * E * P = c • P := by
  have hK0 : (codeDim P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c₀ : ℂ := (codeDim P : ℂ)⁻¹ * (E * P).trace
  have hid := frobenius_norm_sq_proj_mul_sub hP hK E
  constructor
  · intro heq
    have hzero : ∑ x, ∑ y, ‖(P * E * P - c₀ • P) x y‖ ^ 2 = 0 := by dsimp only [c₀]; linarith
    refine ⟨c₀, sub_eq_zero.mp (Matrix.ext fun x y => ?_)⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at hzero
    have hx := hzero x (Finset.mem_univ x)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hx y (Finset.mem_univ y)))
  · rintro ⟨c, hc⟩
    have hc_eq : c = c₀ := by
      have htr := congrArg Matrix.trace hc
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hP.idempotent, trace_smul,
        hP.trace_eq_codeDim, smul_eq_mul] at htr
      dsimp only [c₀]
      rw [htr, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
    have hzero : ∑ x, ∑ y, ‖(P * E * P - c₀ • P) x y‖ ^ 2 = 0 := by simp [← hc_eq, hc]
    dsimp only [c₀] at hzero
    linarith

/-- **Shor-Laflamme inequality** ([Shor and Laflamme][ShorLaflamme1997]): for every code projector
`P` with `0 < codeDim P` and every weight `j`, `0 ≤ A_j(P) ≤ B_j(P)`. -/
theorem shorLaflamme_ineq {n q : ℕ} [NeZero q] {P : QuditOp n q}
    (hP : IsCodeProjector P) (hK : 0 < codeDim P) (j : ℕ) :
    0 ≤ shorLaflammeA P j ∧ shorLaflammeA P j ≤ shorLaflammeB P j := by
  refine ⟨by rw [shorLaflammeA]; positivity, ?_⟩
  rw [shorLaflammeA, shorLaflammeB, sq, mul_inv, mul_assoc, Finset.mul_sum]
  gcongr with σ
  exact inv_codeDim_mul_norm_sq_trace_le hP hK (weylHeisenbergN n q σ)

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
    rw [shorLaflammeA, shorLaflammeB, sq, mul_inv, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hcard : (errorSupport σ).card < d := by
      simpa only [errorWeight] using (Finset.mem_filter.mp hσ).2.trans_lt hj
    exact (inv_codeDim_mul_norm_sq_trace_eq_iff hP hK _).mpr
      (hd.detects _ hcard _ (weylHeisenbergN_isSupportedOn σ))
  · intro heq
    refine ⟨hP, hK2, fun S hS O hO => ?_⟩
    have hweyl (σ : Fin n → Fin q × Fin q) (hσ : errorWeight σ < d) :
        ∃ c : ℂ, P * weylHeisenbergN n q σ * P = c • P := by
      have hAB := heq (errorWeight σ) hσ
      rw [shorLaflammeA, shorLaflammeB, sq, mul_inv, mul_assoc, Finset.mul_sum] at hAB
      have hsum := mul_left_cancel₀ (inv_ne_zero hKpos.ne') hAB
      exact (inv_codeDim_mul_norm_sq_trace_eq_iff hP hK _).mp <|
        (Finset.sum_eq_sum_iff_of_le fun τ _ =>
          inv_codeDim_mul_norm_sq_trace_le hP hK _).mp hsum σ (by simp)
    obtain ⟨A, rfl⟩ := hO
    obtain ⟨coeff, hsupp, hdecomp⟩ := liftOp_eq_sum_weylHeisenbergN S A
    have hkl (σ : Fin n → Fin q × Fin q) :
        ∃ c : ℂ, coeff σ • (P * weylHeisenbergN n q σ * P) = c • P := by
      by_cases hc0 : coeff σ = 0
      · exact ⟨0, by simp [hc0]⟩
      · obtain ⟨c, hc⟩ := hweyl σ (lt_of_le_of_lt (Finset.card_le_card (hsupp σ hc0)) hS)
        exact ⟨coeff σ * c, by rw [hc, smul_smul]⟩
    choose c hc using hkl
    exact ⟨∑ σ, c σ, by simp [hdecomp, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul, hc]⟩

end ShorLaflamme

end Cslib.Quantum.ErrorCorrection
