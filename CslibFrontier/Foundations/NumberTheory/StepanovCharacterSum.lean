/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.InformationTheory.Hamming
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Tactic.NatDegree

/-!
# Stepanov polynomial-method character sum bounds

Over a finite field `F` of cardinality `q = p ^ n`, Stepanov's univariate polynomial method
(Stepanov 1969; Bombieri 1973; [LidlNiederreiter1997]) bounds both multiplicative quadratic
character sums on squarefree products `∏ y ∈ U, (x - y)` (`ringChar F ≠ 2`) and additive
Artin–Schreier trace character sums `∑ x : F, ω ^ (∑ y : F, Tr((x - y)⁻¹) * u y)` for every prime
`p ≥ 2` without algebraic-curve genus theory, Riemann–Roch, or `ℓ`-adic cohomology.

The proof constructs a nonzero auxiliary polynomial in `F[X]` combining `q`-expanded blocks
`expand F q (A_{e, j})` with local powers `(X - C α) ^ j` (`j < E`) and Frobenius-annihilated curve
factors (`f ^ ((q - 1) / 2)` in the quadratic case, or the trace polynomial
`G = ∑_{i < n} A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)` in the Artin–Schreier case). Because
`hasseDeriv k (expand F q a) = 0` for `1 ≤ k < q`, Hasse derivatives of order `< M` reduce on each
level set `S_c` to polynomial combinations of degree strictly smaller than `d + E + O(M * |U|)`.
Rank-nullity guarantees a nontrivial choice of block coefficients, while Taylor expansion at a
simple pole `α ∈ U` separates the `p` (or `2`) summands modulo `q` across disjoint valuation
residue classes `[e * E, (e + 1) * E)`.

## Main results

* `Polynomial.hasseDeriv_expand_char_pow`, `Polynomial.hasseDeriv_pow_char_pow`: Hasse derivatives
  of `expand R (p ^ i) f` and `f ^ (p ^ i)` in characteristic `p`.
* `FiniteField.abs_sum_quadraticChar_prod_sub_le`: Stepanov quadratic character sum bound
  `|∑ x : F, χ(∏ y ∈ U, (x - y))| ≤ 16 * |U| * √|F|` for odd-characteristic `F` and nonempty `U`.
* `FiniteField.norm_sum_stdAddChar_of_isSquare_sub`: `ZMod 2` additive character bias bound for
  Paley quadratic-residue kernels over any odd-characteristic finite field `F`.
* `FiniteField.norm_sum_stdAddChar_trace_inv_sub_le`: Artin–Schreier Stepanov additive character
  bias bound `‖∑ x : F, ω ^ (∑ y : F, Tr((x - y)⁻¹) * u y)‖ ≤ 16 * p ^ 3 * wt(u) * (√|F| + 1)`
  for every prime `p ≥ 2` and finite `ZMod p`-field `F`.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997]
-/

public section

open Finset Polynomial

namespace Polynomial

private theorem natCast_choose_char_pow_mul {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (i c b : ℕ) :
    (((p ^ i * c).choose b : ℕ) : R) =
      if p ^ i ∣ b then ((c.choose (b / p ^ i) : ℕ) : R) else 0 := by
  have hp_pos : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
  have hbase : (X : R[X]) ^ (p ^ i) + 1 = (X + 1 : R[X]) ^ (p ^ i) := by
    simpa only [one_pow] using (add_pow_char_pow (X : R[X]) 1 p i).symm
  have hpoly : expand R (p ^ i) ((X + 1 : R[X]) ^ c) = (X + 1 : R[X]) ^ (p ^ i * c) := by
    rw [map_pow, map_add, expand_X, map_one, hbase, ← pow_mul]
  have hcoeff := congrArg (fun P : R[X] => P.coeff b) hpoly
  rw [coeff_expand hp_pos, coeff_X_add_one_pow] at hcoeff
  symm
  simpa only [coeff_X_add_one_pow] using hcoeff

/-- In characteristic `p`, the `b`-th Hasse derivative of `expand R (p ^ i) f` vanishes unless
`p ^ i ∣ b`, in which case it equals `expand R (p ^ i) (hasseDeriv (b / p ^ i) f)`. -/
theorem hasseDeriv_expand_char_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (i b : ℕ) (f : R[X]) :
    hasseDeriv b (expand R (p ^ i) f) =
      if p ^ i ∣ b then expand R (p ^ i) (hasseDeriv (b / p ^ i) f) else 0 := by
  have hp_pos : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
  by_cases hpb : p ^ i ∣ b
  · rw [ite_eq_left hpb]
    ext m
    rw [hasseDeriv_coeff, coeff_expand hp_pos, coeff_expand hp_pos]
    by_cases hpm : p ^ i ∣ m
    · obtain ⟨k, rfl⟩ := hpb
      obtain ⟨j, rfl⟩ := hpm
      have hpmb : p ^ i ∣ p ^ i * j + p ^ i * k := dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
      have hsum : p ^ i * j + p ^ i * k = p ^ i * (j + k) := (Nat.mul_add (p ^ i) j k).symm
      rw [ite_eq_left hpmb, ite_eq_left (dvd_mul_right _ _), hsum,
        Nat.mul_div_cancel_left _ hp_pos, Nat.mul_div_cancel_left _ hp_pos,
        Nat.mul_div_cancel_left _ hp_pos, natCast_choose_char_pow_mul,
        ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp_pos, hasseDeriv_coeff]
    · have hnotmb : ¬(p ^ i ∣ m + b) := fun hmb => hpm ((Nat.dvd_add_iff_left hpb).mpr hmb)
      rw [ite_eq_right hnotmb, ite_eq_right hpm, mul_zero]
  · rw [ite_eq_right hpb]
    ext m
    rw [hasseDeriv_coeff, coeff_expand hp_pos, coeff_zero]
    by_cases hpmb : p ^ i ∣ m + b
    · obtain ⟨c, hc⟩ := hpmb
      rw [ite_eq_left ⟨c, hc⟩, hc, natCast_choose_char_pow_mul, ite_eq_right hpb, zero_mul]
    · rw [ite_eq_right hpmb, mul_zero]

/-- In characteristic `p`, the `b`-th Hasse derivative of `f ^ (p ^ i)` vanishes unless
`p ^ i ∣ b`, in which case it equals `(hasseDeriv (b / p ^ i) f) ^ (p ^ i)`. -/
theorem hasseDeriv_pow_char_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (i b : ℕ) (f : R[X]) :
    hasseDeriv b (f ^ (p ^ i)) =
      if p ^ i ∣ b then (hasseDeriv (b / p ^ i) f) ^ (p ^ i) else 0 := by
  have : ExpChar R p := ExpChar.prime Fact.out
  rw [← map_iterateFrobenius_expand p f i, hasseDeriv_map, hasseDeriv_expand_char_pow]
  split_ifs with hpb
  · rw [map_iterateFrobenius_expand]
  · exact Polynomial.map_zero _

end Polynomial

namespace FiniteField

/-! ### Shared polynomial-method primitives -/

private theorem card_le_mul_sqrt_of_le_sq {q C : ℕ} (hq : q ≤ C ^ 2) :
    (q : ℝ) ≤ (C : ℝ) * Real.sqrt q := by
  have hsqrt_le : Real.sqrt q ≤ (C : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg C)]
    exact_mod_cast hq
  calc (q : ℝ) = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
    _ ≤ (C : ℝ) * Real.sqrt q := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg q)

private theorem hasseDeriv_expand_card_eq_zero {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k < Fintype.card F) (a : F[X]) :
    hasseDeriv k (expand F (Fintype.card F) a) = 0 := by
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP F p := ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  rw [hn, hasseDeriv_expand_char_pow, ite_eq_right]
  rw [← hn]
  exact Nat.not_dvd_of_pos_of_lt hk1 hkq

private theorem hasseDeriv_expand_card_mul {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hkq : k < Fintype.card F) (a g : F[X]) :
    hasseDeriv k (expand F (Fintype.card F) a * g) =
      expand F (Fintype.card F) a * hasseDeriv k g := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, k)]
  · simp only [hasseDeriv_zero, LinearMap.id_apply]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hij1_ne : ij.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
    have hij1_pos : 1 ≤ ij.1 := by omega
    have hij1_lt : ij.1 < Fintype.card F := by omega
    rw [hasseDeriv_expand_card_eq_zero hij1_pos hij1_lt, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add k)) hnot

private theorem eval_expand_card {F : Type*} [Field F] [Fintype F] (a : F[X]) (x : F) :
    (expand F (Fintype.card F) a).eval x = a.eval x := by
  rw [expand_eval, FiniteField.pow_card]

private theorem taylor_expand_card {F : Type*} [Field F] [Fintype F] (α : F) (a : F[X]) :
    taylor α (expand F (Fintype.card F) a) = expand F (Fintype.card F) (taylor α a) := by
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP F p := ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  have hpow : (X + C α : F[X]) ^ Fintype.card F = X ^ Fintype.card F + C α := by
    rw [hn, add_pow_char_pow _ _ p n, ← C_pow, ← hn, FiniteField.pow_card]
  rw [taylor_apply, expand_eq_comp_X_pow, comp_assoc, X_pow_comp, hpow,
    expand_eq_comp_X_pow, taylor_apply, comp_assoc, add_comp, X_comp, C_comp]

private theorem exists_hasseDeriv_pow_term {R : Type*} [CommRing R] {f : R[X]} {t N k : ℕ}
    (hf : f.natDegree ≤ t) (hkN : k + 1 ≤ N)
    (ih : ∀ {j : ℕ}, j ≤ N →
      ∃ U : R[X], hasseDeriv j (f ^ N) = f ^ (N - j) * U ∧ U.natDegree ≤ j * t)
    (ij : ℕ × ℕ) (hij : ij.1 + ij.2 = k + 1) :
    ∃ W : R[X], hasseDeriv ij.1 (f ^ N) * hasseDeriv ij.2 f = f ^ (N + 1 - (k + 1)) * W ∧
      W.natDegree ≤ (k + 1) * t := by
  obtain ⟨U₁, hU₁, hdeg₁⟩ := ih (by omega : ij.1 ≤ N)
  by_cases hij2 : ij.2 = 0
  · refine ⟨U₁, ?_, hdeg₁.trans (Nat.mul_le_mul_right t (by omega))⟩
    have hexp : N - ij.1 + 1 = N + 1 - (k + 1) := by omega
    rw [hU₁, hij2, hasseDeriv_zero, LinearMap.id_apply, ← hexp, pow_succ]
    ring
  · refine ⟨f ^ (ij.2 - 1) * U₁ * hasseDeriv ij.2 f, ?_, ?_⟩
    · have hexp : N - ij.1 = (N + 1 - (k + 1)) + (ij.2 - 1) := by omega
      rw [hU₁, hexp, pow_add]
      ring
    · have hdeg_hd : (hasseDeriv ij.2 f).natDegree ≤ t :=
        (natDegree_hasseDeriv_le f ij.2).trans ((Nat.sub_le _ _).trans hf)
      have h : (ij.2 - 1) + ij.1 + 1 = k + 1 := by omega
      nat_degree
      nlinarith

private theorem exists_hasseDeriv_pow {R : Type*} [CommRing R] (f : R[X]) {t : ℕ}
    (hf : f.natDegree ≤ t) :
    ∀ {N k : ℕ}, k ≤ N →
      ∃ U : R[X], hasseDeriv k (f ^ N) = f ^ (N - k) * U ∧ U.natDegree ≤ k * t
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨1, by simp, by simp⟩
  | N + 1, 0, _ => ⟨1, by simp, by simp⟩
  | N + 1, k + 1, hk => by
    by_cases hkN : k + 1 ≤ N
    · rw [pow_succ, hasseDeriv_mul]
      have hterm : ∀ ij : ℕ × ℕ, ∃ W : R[X],
          (ij ∈ Finset.antidiagonal (k + 1) →
            hasseDeriv ij.1 (f ^ N) * hasseDeriv ij.2 f = f ^ (N + 1 - (k + 1)) * W ∧
              W.natDegree ≤ (k + 1) * t) := fun ij => by
        by_cases hij : ij ∈ Finset.antidiagonal (k + 1)
        · obtain ⟨W, hW⟩ := exists_hasseDeriv_pow_term hf hkN
            (fun hj => exists_hasseDeriv_pow f hf hj) ij (Finset.mem_antidiagonal.mp hij)
          exact ⟨W, fun _ => hW⟩
        · exact ⟨0, fun h => absurd h hij⟩
      choose W hW using hterm
      refine ⟨∑ ij ∈ Finset.antidiagonal (k + 1), W ij, ?_,
        natDegree_sum_le_of_forall_le _ _ fun ij hij => (hW ij hij).2⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ij hij => (hW ij hij).1
    · obtain rfl : k = N := by omega
      refine ⟨hasseDeriv (k + 1) (f ^ (k + 1)), by simp, ?_⟩
      exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hf)))

private theorem exists_hasseDeriv_mul_pow {R : Type*} [CommRing R] {g f : R[X]}
    {J t N k : ℕ} (hg : g.natDegree < J) (hf : f.natDegree ≤ t) (hk : k ≤ N) :
    ∃ W : R[X], hasseDeriv k (g * f ^ N) = f ^ (N - k) * W ∧ W.natDegree < J + k * t := by
  have hJ_pos : 0 < J := (Nat.zero_le _).trans_lt hg
  rw [hasseDeriv_mul]
  have hterm : ∀ ij : ℕ × ℕ, ∃ W : R[X],
      (ij ∈ Finset.antidiagonal k →
        hasseDeriv ij.1 g * hasseDeriv ij.2 (f ^ N) = f ^ (N - k) * W ∧
          W.natDegree < J + k * t) := fun ij => by
    by_cases hij : ij ∈ Finset.antidiagonal k
    · rw [Finset.mem_antidiagonal] at hij
      obtain ⟨U, hU, hU_deg⟩ := exists_hasseDeriv_pow f hf (by omega : ij.2 ≤ N)
      have hexp : N - ij.2 = (N - k) + ij.1 := by omega
      refine ⟨f ^ ij.1 * U * hasseDeriv ij.1 g, fun _ => ⟨?_, ?_⟩⟩
      · rw [hU, hexp, pow_add]; ring
      · have hdeg_g : (hasseDeriv ij.1 g).natDegree < J :=
          (natDegree_hasseDeriv_le g ij.1).trans_lt ((Nat.sub_le _ _).trans_lt hg)
        nat_degree
        nlinarith
    · exact ⟨0, fun h => absurd h hij⟩
  choose W hW using hterm
  have hWdeg (ij) (hij : ij ∈ Finset.antidiagonal k) := (hW ij hij).2
  refine ⟨∑ ij ∈ Finset.antidiagonal k, W ij, ?_, by nat_degree⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ij hij => (hW ij hij).1

private theorem exists_hasseDeriv_pow_mod_self_term {R : Type*} [CommRing R] {G Q : R[X]}
    {t M E e k : ℕ} (h2M : 2 * M ≤ E) (hk : k < M)
    (hG : ∀ b, 1 ≤ b → b < M →
      ∃ Z : R[X], hasseDeriv b G = Q ^ (E - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t)
    (ih : ∀ {j : ℕ}, j < M →
      ∃ A B : R[X],
        hasseDeriv j (G ^ (e + 1)) = G * A + Q ^ ((e + 1) * E - 2 * j) * B ∧
          B.natDegree ≤ 2 * j * t)
    (ab : ℕ × ℕ) (hab : ab.1 + ab.2 = k) :
    ∃ A B : R[X],
      hasseDeriv ab.1 (G ^ (e + 1)) * hasseDeriv ab.2 G =
        G * A + Q ^ ((e + 2) * E - 2 * k) * B ∧ B.natDegree ≤ 2 * k * t := by
  by_cases hb0 : ab.2 = 0
  · refine ⟨hasseDeriv ab.1 (G ^ (e + 1)), 0, ?_, by simp⟩
    rw [hb0, hasseDeriv_zero, LinearMap.id_apply, mul_comm, mul_zero, add_zero]
  · obtain ⟨A₁, B₁, hAB₁, hdeg₁⟩ := ih (by omega : ab.1 < M)
    obtain ⟨Z₂, hZ₂, hdeg₂⟩ := hG ab.2 (by omega) (by omega)
    refine ⟨A₁ * (Q ^ (E - 2 * ab.2) * Z₂), B₁ * Z₂, ?_, ?_⟩
    · have hle1 : 2 * ab.1 ≤ (e + 1) * E :=
        (by omega : 2 * ab.1 ≤ 2 * M).trans
          ((by simpa using h2M : 2 * M ≤ 1 * E).trans (Nat.mul_le_mul_right E (Nat.succ_pos e)))
      have hexp : ((e + 1) * E - 2 * ab.1) + (E - 2 * ab.2) = (e + 2) * E - 2 * k := by
        have hle2 : 2 * ab.2 ≤ E := by omega
        have h1 : (e + 1) * E + E = (e + 2) * E := by ring
        omega
      rw [hAB₁, hZ₂, add_mul, ← hexp, pow_add]
      ring
    · nat_degree
      nlinarith

private theorem exists_sum_antidiagonal_mod_le {R : Type*} [CommRing R]
    {G Q : R[X]} {r k D : ℕ} {f : ℕ × ℕ → R[X]}
    (h : ∀ ab ∈ Finset.antidiagonal k,
      ∃ A B : R[X], f ab = G * A + Q ^ r * B ∧ B.natDegree ≤ D) :
    ∃ A B : R[X], (∑ ab ∈ Finset.antidiagonal k, f ab) = G * A + Q ^ r * B ∧ B.natDegree ≤ D := by
  have hterm : ∀ ab : ℕ × ℕ, ∃ A B : R[X],
      (ab ∈ Finset.antidiagonal k → f ab = G * A + Q ^ r * B ∧ B.natDegree ≤ D) := fun ab => by
    by_cases hab : ab ∈ Finset.antidiagonal k
    · obtain ⟨A, B, hAB⟩ := h ab hab
      exact ⟨A, B, fun _ => hAB⟩
    · exact ⟨0, 0, fun h' => absurd h' hab⟩
  choose A B hAB using hterm
  refine ⟨∑ ab ∈ Finset.antidiagonal k, A ab, ∑ ab ∈ Finset.antidiagonal k, B ab, ?_,
    natDegree_sum_le_of_forall_le _ _ fun ab hab => (hAB ab hab).2⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ab hab => (hAB ab hab).1

private theorem exists_hasseDeriv_pow_mod_self {R : Type*} [CommRing R] {G Q : R[X]} {t M E : ℕ}
    (h2M : 2 * M ≤ E)
    (hG : ∀ b, 1 ≤ b → b < M →
      ∃ Z : R[X], hasseDeriv b G = Q ^ (E - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t) :
    ∀ (e : ℕ) {k : ℕ}, k < M →
      ∃ A B : R[X],
        hasseDeriv k (G ^ e) = G * A + Q ^ (e * E - 2 * k) * B ∧ B.natDegree ≤ 2 * k * t
  | 0, k, _ => by
    rcases k with _ | k'
    · exact ⟨0, 1, by simp, by simp⟩
    · refine ⟨0, 0, ?_, by simp⟩
      rw [pow_zero, hasseDeriv_apply_one (k' + 1) (Nat.succ_pos k')]
      ring
  | 1, k, hk => by
    rcases k with _ | k'
    · exact ⟨1, 0, by simp, by simp⟩
    · obtain ⟨Z, hZ, hdeg⟩ := hG (k' + 1) (Nat.succ_pos k') hk
      refine ⟨0, Z, ?_, hdeg⟩
      rw [pow_one, hZ, one_mul, mul_zero, zero_add]
  | e + 2, k, hk => by
    rw [show G ^ (e + 2) = G ^ (e + 1) * G from pow_succ G (e + 1), hasseDeriv_mul]
    exact exists_sum_antidiagonal_mod_le fun ab hab =>
      exists_hasseDeriv_pow_mod_self_term h2M hk hG
        (fun hj => exists_hasseDeriv_pow_mod_self h2M hG (e + 1) hj) ab
        (Finset.mem_antidiagonal.mp hab)

private theorem pow_sub_C_dvd_of_hasseDeriv_eval_eq_zero {R : Type*} [CommRing R]
    {P : R[X]} {x : R} {M : ℕ} (h : ∀ k < M, (hasseDeriv k P).eval x = 0) :
    (X - C x) ^ M ∣ P := by
  have hX : X ^ M ∣ taylor x P := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [taylor_coeff]
    exact h d hd
  obtain ⟨Q, hQ⟩ := hX
  have hinv : taylor (-x) (taylor x P) = P := by
    rw [taylor_taylor, neg_add_cancel, taylor_zero]
  refine ⟨taylor (-x) Q, ?_⟩
  rw [← hinv, hQ, taylor_mul, taylor_pow, taylor_X, C_neg, sub_eq_add_neg]

/-- Multiplicity root bound: a nonzero polynomial whose first `M` Hasse derivatives vanish on `S`
satisfies `M * #S ≤ P.natDegree`. -/
theorem mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero {F : Type*} [Field F]
    {P : F[X]} {S : Finset F} {M : ℕ} (hP : P ≠ 0)
    (h : ∀ x ∈ S, ∀ k < M, (hasseDeriv k P).eval x = 0) :
    M * S.card ≤ P.natDegree := by
  classical
  have hdvd : (∏ x ∈ S, (X - C x) ^ M) ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_)
      (fun x hx => pow_sub_C_dvd_of_hasseDeriv_eval_eq_zero (h x hx))
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  have hdeg_prod : (∏ x ∈ S, (X - C x) ^ M).natDegree = M * S.card := by
    rw [natDegree_prod_of_monic _ _ fun x _ => (monic_X_sub_C x).pow M]
    simp [Nat.mul_comm]
  exact hdeg_prod ▸ natDegree_le_of_dvd hdvd hP

/-- Rank-nullity kernel vector for a system of `M` degree-`< D` polynomial linear combinations
with more than `M * D` unknowns. -/
theorem exists_ne_zero_ker_poly {F Idx : Type*} [Field F] [Fintype Idx]
    {M D : ℕ} (hdim : M * D < Fintype.card Idx)
    (Φ : Fin M → Idx → F[X]) (hdeg : ∀ k i, (Φ k i).natDegree < D) :
    ∃ v : Idx → F, (∃ i, v i ≠ 0) ∧ ∀ k : Fin M, ∑ i : Idx, C (v i) * Φ k i = 0 := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Idx)
    exact ⟨fun _ => 1, ⟨i₀, one_ne_zero⟩, fun k => absurd (hdeg k i₀) (Nat.not_lt_zero _)⟩
  let L : (Idx → F) →ₗ[F] (Fin M → Fin D → F) :=
    { toFun := fun v k d => ∑ i : Idx, v i * (Φ k i).coeff (d : ℕ)
      map_add' := fun v w => by ext k d; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by ext k d; simp [mul_assoc, Finset.mul_sum] }
  have hdom : Module.finrank F (Idx → F) = Fintype.card Idx :=
    Module.finrank_fintype_fun_eq_card F
  have hcod : Module.finrank F (Fin M → Fin D → F) = M * D := by
    simp [Module.finrank_pi_fintype]
  have hrange : Module.finrank F (LinearMap.range L) ≤ M * D :=
    hcod ▸ Submodule.finrank_le (LinearMap.range L)
  have hker_eq := L.finrank_range_add_finrank_ker
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, Nat.add_zero, hdom] at hker_eq
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  rw [LinearMap.mem_ker] at hv_mem
  have hv_ex : ∃ i, v i ≠ 0 := by
    by_contra! hall
    exact hv_ne (funext hall)
  refine ⟨v, hv_ex, fun k => ?_⟩
  have hsum_deg : (∑ i : Idx, C (v i) * Φ k i).natDegree < D := by nat_degree
  ext m
  rw [coeff_zero]
  by_cases hm : m < D
  · have hval := congrFun (congrFun hv_mem k) ⟨m, hm⟩
    simpa [L, finsetSum_coeff] using hval
  · exact coeff_eq_zero_of_natDegree_lt (hsum_deg.trans_le (Nat.le_of_not_lt hm))

private noncomputable def blockExpand {R : Type*} [CommSemiring R] (q : ℕ) {J : ℕ}
    (c : Fin J → R[X]) : R[X] :=
  ∑ j : Fin J, expand R q (c j) * X ^ (j : ℕ)

private theorem coeff_expand_mul_X_pow {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (a : R[X]) (j : Fin J) (m : ℕ) :
    (expand R q a * X ^ (j : ℕ)).coeff m =
      if m % q = (j : ℕ) then a.coeff (m / q) else 0 := by
  have hj_lt_q : (j : ℕ) < q := j.isLt.trans_le hJq
  rw [coeff_mul_X_pow']
  by_cases hjm : (j : ℕ) ≤ m
  · rw [ite_eq_left hjm, coeff_expand hq]
    by_cases hdiv : q ∣ m - (j : ℕ)
    · obtain ⟨d, hd⟩ := hdiv
      have hm_eq : m = q * d + (j : ℕ) := by omega
      have hmod : m % q = (j : ℕ) := by
        rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt_q]
      have hquot : m / q = d := by
        rw [hm_eq, Nat.mul_add_div hq, Nat.div_eq_of_lt hj_lt_q, Nat.add_zero]
      have hsub_quot : (m - (j : ℕ)) / q = d := by rw [hd, Nat.mul_div_cancel_left d hq]
      rw [ite_eq_left ⟨d, hd⟩, ite_eq_left hmod, hsub_quot, hquot]
    · have hne : m % q ≠ (j : ℕ) := fun heq => hdiv ⟨m / q, by have := Nat.div_add_mod m q; omega⟩
      rw [ite_eq_right hdiv, ite_eq_right hne]
  · have hne : m % q ≠ (j : ℕ) := by
      rw [Nat.mod_eq_of_lt (by omega : m < q)]
      omega
    rw [ite_eq_right hjm, ite_eq_right hne]

private theorem coeff_blockExpand {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (c : Fin J → R[X]) (m : ℕ) :
    (blockExpand q c).coeff m =
      if h : m % q < J then (c ⟨m % q, h⟩).coeff (m / q) else 0 := by
  rw [blockExpand, finsetSum_coeff]
  simp_rw [coeff_expand_mul_X_pow hq hJq]
  split_ifs with hlt
  · rw [Finset.sum_eq_single ⟨m % q, hlt⟩]
    · simp
    · intro j _ hj_ne
      rw [ite_eq_right]
      exact fun heq => hj_ne (Fin.ext heq.symm)
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    exact fun heq => hlt (heq ▸ j.isLt)

private theorem blockExpand_eq_zero_iff {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (c : Fin J → R[X]) :
    blockExpand q c = 0 ↔ ∀ j : Fin J, c j = 0 := by
  refine ⟨fun h0 j => ?_, fun h => ?_⟩
  · ext d
    have hj_lt_q : (j : ℕ) < q := j.isLt.trans_le hJq
    have hm_mod : (q * d + (j : ℕ)) % q = (j : ℕ) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt_q]
    have hm_div : (q * d + (j : ℕ)) / q = d := by
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hj_lt_q, Nat.add_zero]
    have hm_lt : (q * d + (j : ℕ)) % q < J := hm_mod.symm ▸ j.isLt
    have hc := congrArg (fun P : R[X] => P.coeff (q * d + (j : ℕ))) h0
    rw [coeff_blockExpand hq hJq, dite_eq_left hm_lt, coeff_zero] at hc
    have hfin : (⟨(q * d + (j : ℕ)) % q, hm_lt⟩ : Fin J) = j := Fin.ext hm_mod
    rwa [hfin, hm_div] at hc
  · simp [blockExpand, h]

private theorem coeff_mul_X_pow_eq_zero_of_lt_min {F : Type*} [Field F] {U V : F[X]}
    {s m₀ k : ℕ} (hmin : ∀ a < m₀, U.coeff a = 0) (hk : k < m₀ + s) :
    (U * X ^ s * V).coeff k = 0 := by
  rw [mul_right_comm, coeff_mul_X_pow']
  by_cases hks : s ≤ k
  · rw [ite_eq_left hks, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [hmin ab.1 (by omega), zero_mul]
  · rw [ite_eq_right hks]

private theorem coeff_mul_X_pow_ne_zero_at_min {F : Type*} [Field F] {U V : F[X]}
    {s m₀ : ℕ} (hm₀ : U.coeff m₀ ≠ 0) (hmin : ∀ a < m₀, U.coeff a = 0) (hV0 : V.coeff 0 ≠ 0) :
    (U * X ^ s * V).coeff (m₀ + s) ≠ 0 := by
  rw [mul_right_comm, coeff_mul_X_pow', ite_eq_left (Nat.le_add_left s m₀),
    Nat.add_sub_cancel, coeff_mul, Finset.sum_eq_single (m₀, 0)]
  · exact mul_ne_zero hm₀ hV0
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hab1 : ab.1 < m₀ := by
      have : ab.2 ≠ 0 := fun h2 => hne (Prod.ext (by omega) h2)
      omega
    rw [hmin ab.1 hab1, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero m₀)) hnot

private theorem min_shift_mod_div_eq {q J E B m₀ : ℕ} {e : Fin B}
    (hE_pos : 0 < E) (hJE : J ≤ E) (hBE : B * E ≤ q) (hm₀_mod : m₀ % q < J) :
    ((m₀ + (e : ℕ) * E) % q) / E = (e : ℕ) := by
  have hm₀_split : m₀ = q * (m₀ / q) + m₀ % q := (Nat.div_add_mod m₀ q).symm
  have hrem_lt_E : m₀ % q < E := hm₀_mod.trans_le hJE
  have hrem_lt_q : m₀ % q + (e : ℕ) * E < q :=
    calc m₀ % q + (e : ℕ) * E < E + (e : ℕ) * E := Nat.add_lt_add_right hrem_lt_E _
      _ = ((e : ℕ) + 1) * E := by ring
      _ ≤ B * E := Nat.mul_le_mul_right E e.isLt
      _ ≤ q := hBE
  have hmod : (m₀ + (e : ℕ) * E) % q = m₀ % q + (e : ℕ) * E := by
    have harg : m₀ + (e : ℕ) * E = q * (m₀ / q) + (m₀ % q + (e : ℕ) * E) := by omega
    rw [harg, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_q]
  rw [hmod, add_comm, mul_comm (e : ℕ) E, Nat.mul_add_div hE_pos,
    Nat.div_eq_of_lt hrem_lt_E, Nat.add_zero]

private theorem sum_mul_X_pow_ne_zero_of_mod_lt {F : Type*} [Field F] {q J E B : ℕ}
    (hJE : J ≤ E) (hBE : B * E ≤ q)
    (U V : Fin B → F[X])
    (hU_mod : ∀ (e : Fin B) (m : ℕ), (U e).coeff m ≠ 0 → m % q < J)
    (hV0 : ∀ e : Fin B, (V e).coeff 0 ≠ 0)
    (hU_ne : ∃ e : Fin B, U e ≠ 0) :
    ∑ e : Fin B, U e * X ^ ((e : ℕ) * E) * V e ≠ 0 := by
  classical
  have hex_min : ∀ e : Fin B, U e ≠ 0 → ∃ m : ℕ, (U e).coeff m ≠ 0 := fun e he => by
    by_contra! hall
    exact he (by ext m; simpa using hall m)
  have hE_pos : 0 < E := by
    obtain ⟨e₀, he₀⟩ := hU_ne
    obtain ⟨m, hm⟩ := hex_min e₀ he₀
    exact (Nat.zero_le _).trans_lt ((hU_mod e₀ m hm).trans_le hJE)
  let L : Fin B → ℕ := fun e =>
    if h : U e ≠ 0 then Nat.find (hex_min e h) + (e : ℕ) * E else 0
  have hL_quot : ∀ (e : Fin B) (he : U e ≠ 0), (L e % q) / E = (e : ℕ) := fun e he => by
    rw [show L e = Nat.find (hex_min e he) + (e : ℕ) * E from dite_eq_left he]
    exact min_shift_mod_div_eq hE_pos hJE hBE (hU_mod e _ (Nat.find_spec (hex_min e he)))
  let S_ne := Finset.univ.filter fun e : Fin B => U e ≠ 0
  have hS_nonempty : S_ne.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hU_ne
    exact ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩⟩
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := S_ne.exists_min_image L hS_nonempty
  have he₀_ne : U e₀ ≠ 0 := (Finset.mem_filter.mp he₀_mem).2
  intro hsum_zero
  have hcoeff := congrArg (fun P : F[X] => P.coeff (L e₀)) hsum_zero
  rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single e₀] at hcoeff
  · rw [show L e₀ = Nat.find (hex_min e₀ he₀_ne) + (e₀ : ℕ) * E from dite_eq_left he₀_ne] at hcoeff
    exact coeff_mul_X_pow_ne_zero_at_min (Nat.find_spec (hex_min e₀ he₀_ne))
      (fun a ha => not_ne_iff.mp (Nat.find_min (hex_min e₀ he₀_ne) ha)) (hV0 e₀) hcoeff
  · intro e _ he_ne
    by_cases heU : U e = 0
    · simp [heU]
    · have hle : L e₀ ≤ L e := he₀_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heU⟩)
      have hneq : L e₀ ≠ L e := fun heq => by
        have hq_eq := congrArg (fun x => (x % q) / E) heq
        rw [hL_quot e₀ he₀_ne, hL_quot e heU] at hq_eq
        exact he_ne (Fin.ext hq_eq.symm)
      have hlt : L e₀ < Nat.find (hex_min e heU) + (e : ℕ) * E := by
        simpa only [L, dite_eq_left heU] using lt_of_le_of_ne hle hneq
      exact coeff_mul_X_pow_eq_zero_of_lt_min
        (fun a ha => not_ne_iff.mp (Nat.find_min (hex_min e heU) ha)) hlt
  · intro hnot
    exact absurd (Finset.mem_univ e₀) hnot

private theorem exists_taylor_prod_sub_eq_X_mul {F : Type*} [Field F]
    {U : Finset F} {α : F} (hα : α ∈ U) :
    ∃ g : F[X], taylor α (∏ y ∈ U, (X - C y)) = X * g ∧ g.coeff 0 ≠ 0 := by
  classical
  let f_rest : F[X] := ∏ y ∈ U.erase α, (X - C y)
  have hf_split : (∏ y ∈ U, (X - C y)) = (X - C α) * f_rest :=
    (Finset.mul_prod_erase U (fun y => X - C y) hα).symm
  refine ⟨taylor α f_rest, ?_, ?_⟩
  · rw [hf_split, taylor_mul, taylor_X_sub_C]
  · rw [taylor_coeff_zero]
    simp only [f_rest, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro y hy
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm

/-- Named index type for the `B * E * d` auxiliary-polynomial coefficients in Stepanov's method. -/
private structure BlockIdx (B E d : ℕ) where
  blk : Fin B
  shift : Fin E
  deg : Fin d
  deriving DecidableEq

private def blockIdxEquiv (B E d : ℕ) : BlockIdx B E d ≃ Fin B × Fin E × Fin d where
  toFun i := (i.blk, i.shift, i.deg)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeBlockIdx (B E d : ℕ) : Fintype (BlockIdx B E d) :=
  Fintype.ofEquiv _ (blockIdxEquiv B E d).symm

private theorem card_blockIdx (B E d : ℕ) :
    Fintype.card (BlockIdx B E d) = B * E * d := by
  rw [Fintype.card_congr (blockIdxEquiv B E d)]
  simp [Nat.mul_assoc]

private noncomputable def fiberBlockPoly {F : Type*} [CommRing F] {B E d : ℕ}
    (v : BlockIdx B E d → F) (e : Fin B) (j : Fin E) : F[X] :=
  ∑ r : Fin d, C (v ⟨e, j, r⟩) * X ^ (r : ℕ)

private theorem exists_fiberBlockPoly_ne_zero {F : Type*} [CommRing F] {B E d : ℕ}
    {v : BlockIdx B E d → F} (hv : ∃ i, v i ≠ 0) :
    ∃ e j, fiberBlockPoly v e j ≠ 0 := by
  obtain ⟨⟨e₀, j₀, r₀⟩, hv₀⟩ := hv
  refine ⟨e₀, j₀, fun h0 => hv₀ ?_⟩
  have hc := congrArg (fun P : F[X] => P.coeff (r₀ : ℕ)) h0
  rw [coeff_zero, fiberBlockPoly, finsetSum_coeff, Finset.sum_eq_single r₀] at hc
  · simpa [coeff_C_mul, coeff_X_pow] using hc
  · intro r _ hr_ne
    have hne_val : (r₀ : ℕ) ≠ (r : ℕ) := fun heq => hr_ne (Fin.ext heq.symm)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne_val, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ r₀) hnot

private theorem blockExpand_taylor_sum_mul_ne_zero {F : Type*} [Field F] [Fintype F]
    {B E d : ℕ} {α : F} (hE_pos : 0 < E) (hEq : E ≤ Fintype.card F)
    (hBE : B * E ≤ Fintype.card F) {v : BlockIdx B E d → F}
    (hv : ∃ i, v i ≠ 0) (V : Fin B → F[X]) (hV0 : ∀ e : Fin B, (V e).coeff 0 ≠ 0) :
    ∑ e : Fin B,
      blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j)) *
        X ^ ((e : ℕ) * E) * V e ≠ 0 := by
  let U_blk : Fin B → F[X] := fun e =>
    blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j))
  have hU_mod : ∀ (e : Fin B) (m : ℕ),
      (U_blk e).coeff m ≠ 0 → m % Fintype.card F < E := by
    intro e m hm
    rw [coeff_blockExpand (by omega) hEq] at hm
    by_contra hnot
    exact hm (dite_eq_right hnot)
  have hU_ne : ∃ e : Fin B, U_blk e ≠ 0 := by
    obtain ⟨e₀, j₀, hA₀⟩ := exists_fiberBlockPoly_ne_zero hv
    refine ⟨e₀, fun h0 => hA₀ ?_⟩
    have hj0 := (blockExpand_eq_zero_iff (by omega) hEq _).mp h0 j₀
    exact (taylor_eq_zero α _).mp hj0
  exact sum_mul_X_pow_ne_zero_of_mod_lt le_rfl hBE U_blk V hU_mod hV0 hU_ne

private theorem eval_sum_fiberBlockPoly_mul_eq_kernel {F : Type*} [CommRing F] {B E d : ℕ}
    (v : BlockIdx B E d → F) (W : Fin B → Fin E → F[X]) (w : Fin B → F) (x : F) :
    (∑ e : Fin B, ∑ j : Fin E, (fiberBlockPoly v e j).eval x * (w e * (W e j).eval x)) =
      (∑ i : BlockIdx B E d,
        C (v i) * (C (w i.blk) * X ^ (i.deg : ℕ) * W i.blk i.shift)).eval x := by
  rw [eval_finsetSum, ← (blockIdxEquiv B E d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockIdxEquiv, Equiv.coe_fn_symm_mk, fiberBlockPoly, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

private theorem mul_card_le_fiberBlock_natDegree {F : Type*} [Field F] [Fintype F]
    {B E d M D_R : ℕ} {α : F} (hE_pos : 0 < E) (v : BlockIdx B E d → F)
    (R : Fin B → F[X]) (hR : ∀ e : Fin B, (R e).natDegree ≤ D_R)
    {S : Finset F} {P : F[X]}
    (hP_eq : P = ∑ e : Fin B, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) * ((X - C α) ^ (j : ℕ) * R e))
    (hP_ne : P ≠ 0) (hP_vanish : ∀ x ∈ S, ∀ m < M, (hasseDeriv m P).eval x = 0) :
    M * S.card ≤ (d - 1) * Fintype.card F + (E - 1) + D_R := by
  refine (mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne hP_vanish).trans ?_
  have h1 (e : Fin B) (j : Fin E) :
      (expand F (Fintype.card F) (fiberBlockPoly v e j)).natDegree ≤ (d - 1) * Fintype.card F := by
    rw [natDegree_expand]
    refine Nat.mul_le_mul_right _ ?_
    unfold fiberBlockPoly
    nat_degree
  rw [hP_eq]
  nat_degree

/-! ### Quadratic character Stepanov bound -/

private theorem exists_quadratic_stepanov_nat_params {q t E : ℕ}
    (ht1 : 1 ≤ t) (htq : t ≤ q) (h2E : 2 * E + 1 = q) (hlarge : 16 * t ≤ Nat.sqrt q) :
    ∃ d M : ℕ, 1 ≤ d ∧ 1 ≤ M ∧ M < q ∧ 256 ≤ q ∧ Nat.sqrt q + 1 ≤ 5 * M ∧
      M * (d + E + M * t) < 2 * E * d ∧
      2 * ((d - 1) * q + (E - 1) + (M + E) * t) ≤ M * (q - t) + 2 * t * q + 3 * M * t := by
  have hq_ge : 256 ≤ q := by have hsq := Nat.sqrt_le q; nlinarith
  have hE_pos : 0 < E := by omega
  set d : ℕ := Nat.sqrt q / 4
  have h4d_le : 4 * d ≤ Nat.sqrt q := Nat.mul_div_le (Nat.sqrt q) 4
  have h8d2_E : 8 * d ^ 2 ≤ E := by have hsq := Nat.sqrt_le q; nlinarith
  set k : ℕ := (2 * d ^ 2 + 4 * d ^ 2 * t) / E + 1
  have hk_le : k ≤ t + 1 := by
    have hdiv : (2 * d ^ 2 + 4 * d ^ 2 * t) / E < t + 1 :=
      (Nat.div_lt_iff_lt_mul hE_pos).mpr (by nlinarith)
    omega
  set M : ℕ := 2 * d - k
  have hM_add_k : M + k = 2 * d := by omega
  have hdim : M * (d + E + M * t) < 2 * E * d := by
    have hMD : M * d + M ^ 2 * t ≤ 2 * d ^ 2 + 4 * d ^ 2 * t := by
      have hM2t : M ^ 2 * t ≤ 4 * d ^ 2 * t := Nat.mul_le_mul_right t (by nlinarith)
      nlinarith
    have hkE : 2 * d ^ 2 + 4 * d ^ 2 * t < k * E := by
      rw [mul_comm k E]; exact Nat.lt_mul_div_succ _ hE_pos
    calc M * (d + E + M * t) = M * E + (M * d + M ^ 2 * t) := by ring
      _ < M * E + k * E := Nat.add_lt_add_left (hMD.trans_lt hkE) _
      _ = (M + k) * E := (Nat.add_mul M k E).symm
      _ = 2 * E * d := by rw [hM_add_k]; ring
  refine ⟨d, M, by omega, by omega, by nlinarith, hq_ge, by omega, hdim, ?_⟩
  have h2dq : (2 * (d - 1) + 1) * q ≤ (M + t) * q := Nat.mul_le_mul_right q (by omega)
  have hMq : M * (q - t) + M * t = M * q := by rw [← Nat.mul_add, Nat.sub_add_cancel htq]
  have h2Et : 2 * E * t ≤ q * t := Nat.mul_le_mul_right t (by omega)
  calc 2 * ((d - 1) * q + (E - 1) + (M + E) * t)
      = (2 * (d - 1) * q + 2 * (E - 1)) + 2 * M * t + 2 * E * t := by ring
    _ ≤ (2 * (d - 1) * q + q) + 2 * M * t + q * t := by omega
    _ = (2 * (d - 1) + 1) * q + 2 * M * t + q * t := by ring
    _ ≤ (M + t) * q + 2 * M * t + q * t := by omega
    _ = M * q + 2 * t * q + 2 * M * t := by ring
    _ = M * (q - t) + 2 * t * q + 3 * M * t := by rw [← hMq]; ring

private theorem quadratic_stepanov_real_bound {q t E d M : ℕ}
    (htq : t ≤ q) (hq_ge : 256 ≤ q) (h5M : Nat.sqrt q + 1 ≤ 5 * M)
    (h2deg_nat : 2 * ((d - 1) * q + (E - 1) + (M + E) * t) ≤
      M * (q - t) + 2 * t * q + 3 * M * t) :
    (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ) ≤
      (M : ℝ) * (((q : ℝ) - (t : ℝ)) / 2 + 8 * (t : ℝ) * Real.sqrt q) := by
  have h2deg_real : 2 * (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ) ≤
      (M : ℝ) * ((q : ℝ) - (t : ℝ)) + 2 * (t : ℝ) * (q : ℝ) + 3 * (M : ℝ) * (t : ℝ) := by
    calc 2 * (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ)
        = ((2 * ((d - 1) * q + (E - 1) + (M + E) * t) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ ((M * (q - t) + 2 * t * q + 3 * M * t : ℕ) : ℝ) := Nat.cast_le.mpr h2deg_nat
      _ = (M : ℝ) * ((q : ℝ) - (t : ℝ)) + 2 * (t : ℝ) * (q : ℝ) + 3 * (M : ℝ) * (t : ℝ) := by
          push_cast [htq]; ring
  have hq_le_5M : (q : ℝ) ≤ 5 * (M : ℝ) * Real.sqrt q := by
    have h5M_nat : q ≤ (5 * M) ^ 2 := by nlinarith [Nat.lt_succ_sqrt q]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using card_le_mul_sqrt_of_le_sq h5M_nat
  have hsqrt_ge_16 : (16 : ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg q)]
    calc (16 : ℝ) ^ 2 = ((256 : ℕ) : ℝ) := by norm_num
      _ ≤ (q : ℝ) := Nat.cast_le.mpr hq_ge
  have hprod1 : 2 * (t : ℝ) * (q : ℝ) ≤ 10 * (M : ℝ) * (t : ℝ) * Real.sqrt q :=
    calc 2 * (t : ℝ) * (q : ℝ) ≤ 2 * (t : ℝ) * (5 * (M : ℝ) * Real.sqrt q) :=
          mul_le_mul_of_nonneg_left hq_le_5M (by positivity)
      _ = 10 * (M : ℝ) * (t : ℝ) * Real.sqrt q := by ring
  have hprod2 : 3 * (M : ℝ) * (t : ℝ) ≤ 6 * (M : ℝ) * (t : ℝ) * Real.sqrt q := by
    have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt q := by linarith
    calc 3 * (M : ℝ) * (t : ℝ) = (3 * (M : ℝ) * (t : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (3 * (M : ℝ) * (t : ℝ)) * (2 * Real.sqrt q) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 6 * (M : ℝ) * (t : ℝ) * Real.sqrt q := by ring
  have h2_final : 2 * (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ) ≤
      2 * ((M : ℝ) * (((q : ℝ) - (t : ℝ)) / 2 + 8 * (t : ℝ) * Real.sqrt q)) := by
    linarith
  exact le_of_mul_le_mul_left h2_final (by norm_num)

private theorem quadraticChar_auxPoly_ne_zero {F : Type*} [Field F] [Fintype F]
    {U : Finset F} {α : F} (hα : α ∈ U) {E d M : ℕ}
    (hE_pos : 0 < E) (h2E : 2 * E ≤ Fintype.card F)
    {v : BlockIdx 2 E d → F} (hv : ∃ i, v i ≠ 0) :
    (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * (∏ y ∈ U, (X - C y)) ^ (M + (e : ℕ) * E))) ≠ 0 := by
  set f : F[X] := ∏ y ∈ U, (X - C y)
  intro hP0
  have htaylor0 : taylor α (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E))) = 0 := by rw [hP0, map_zero]
  obtain ⟨g, htf, hg0⟩ := exists_taylor_prod_sub_eq_X_mul hα
  change taylor α f = X * g at htf
  have htf_ne : (taylor α f) ^ M ≠ 0 := by
    rw [htf]
    refine pow_ne_zero M (mul_ne_zero X_ne_zero fun hg => hg0 ?_)
    have hc := congrArg (fun Q : F[X] => Q.coeff 0) hg
    simpa using hc
  let V_blk : Fin 2 → F[X] := fun e => g ^ ((e : ℕ) * E)
  have htaylor_eq : taylor α (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E))) =
      (taylor α f) ^ M * ∑ e : Fin 2,
        blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j)) *
          X ^ ((e : ℕ) * E) * V_blk e := by
    simp only [map_sum, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_expand_card,
      V_blk, blockExpand, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add (taylor α f) M ((e : ℕ) * E), htf, mul_pow X g ((e : ℕ) * E)]
    ring
  rw [htaylor_eq, mul_eq_zero] at htaylor0
  have hV0 : ∀ e : Fin 2, (V_blk e).coeff 0 ≠ 0 := fun e => by
    simp only [V_blk, coeff_zero_eq_eval_zero, eval_pow]
    exact pow_ne_zero _ (by simpa only [coeff_zero_eq_eval_zero] using hg0)
  exact blockExpand_taylor_sum_mul_ne_zero hE_pos (by omega) h2E hv V_blk hV0
    (htaylor0.resolve_left htf_ne)

private theorem quadraticChar_auxPoly_vanish {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} {α : F} {d M : ℕ} (hMq : M < Fintype.card F)
    (c : ℤ) (v : BlockIdx 2 (Fintype.card F / 2) d → F)
    (W : Fin M → Fin 2 → Fin (Fintype.card F / 2) → F[X])
    (hW_eq : ∀ (m : Fin M) (e : Fin 2) (j : Fin (Fintype.card F / 2)),
      hasseDeriv (m : ℕ) ((X - C α) ^ (j : ℕ) *
        (∏ y ∈ U, (X - C y)) ^ (M + (e : ℕ) * (Fintype.card F / 2))) =
        (∏ y ∈ U, (X - C y)) ^ (M + (e : ℕ) * (Fintype.card F / 2) - (m : ℕ)) * W m e j)
    (hv_ker : ∀ m : Fin M,
      ∑ i : BlockIdx 2 (Fintype.card F / 2) d,
        C (v i) * (C ((c : F) ^ (i.blk : ℕ)) * X ^ (i.deg : ℕ) * W m i.blk i.shift) = 0)
    {x : F} (hxc : quadraticChar F (∏ y ∈ U, (x - y)) = c) {m : ℕ} (hm : m < M) :
    (hasseDeriv m (∑ e : Fin 2, ∑ j : Fin (Fintype.card F / 2),
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) *
          (∏ y ∈ U, (X - C y)) ^ (M + (e : ℕ) * (Fintype.card F / 2))))).eval x = 0 := by
  let E := Fintype.card F / 2
  set f : F[X] := ∏ y ∈ U, (X - C y)
  have hfx_E : (f.eval x) ^ E = (c : F) := by
    rw [← quadraticChar_eq_pow_of_char_ne_two' hF (f.eval x)]
    simpa [f, eval_prod] using congrArg (Int.cast (R := F)) hxc
  let m_fin : Fin M := ⟨m, hm⟩
  have hhd : hasseDeriv m (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E))) =
      ∑ e : Fin 2, ∑ j : Fin E,
        expand F (Fintype.card F) (fiberBlockPoly v e j) *
          (f ^ (M + (e : ℕ) * E - m) * W m_fin e j) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hasseDeriv_expand_card_mul (hm.trans hMq), hW_eq m_fin e j]
  have hsplit : ∀ e : Fin 2, ∀ j : Fin E,
      (expand F (Fintype.card F) (fiberBlockPoly v e j) *
        (f ^ (M + (e : ℕ) * E - m) * W m_fin e j)).eval x =
        (f.eval x) ^ (M - m) *
          ((fiberBlockPoly v e j).eval x * ((c : F) ^ (e : ℕ) * (W m_fin e j).eval x)) := by
    intro e j
    have hexp : M + (e : ℕ) * E - m = (M - m) + (e : ℕ) * E := by omega
    rw [eval_mul, eval_expand_card, eval_mul, eval_pow, hexp, pow_add,
      pow_mul' (f.eval x) (e : ℕ) E, hfx_E]
    ring
  change (hasseDeriv m (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E)))).eval x = 0
  rw [hhd, eval_finsetSum]
  simp_rw [eval_finsetSum, hsplit, ← Finset.mul_sum]
  rw [eval_sum_fiberBlockPoly_mul_eq_kernel v (W m_fin) (fun e => (c : F) ^ (e : ℕ)) x,
    hv_ker m_fin, eval_zero, mul_zero]

private theorem mul_card_quadraticChar_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} {α : F} (hα : α ∈ U)
    {d M : ℕ} (hMq : M < Fintype.card F)
    (hE_pos : 0 < Fintype.card F / 2) (h2E : 2 * (Fintype.card F / 2) ≤ Fintype.card F)
    (hdim : M * (d + Fintype.card F / 2 + M * U.card) < 2 * (Fintype.card F / 2) * d)
    (c : ℤ) :
    M * (Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card ≤
      (d - 1) * Fintype.card F + (Fintype.card F / 2 - 1) +
        (M + Fintype.card F / 2) * U.card := by
  set E := Fintype.card F / 2
  set t := U.card
  set D := d + E + M * t
  set f : F[X] := ∏ y ∈ U, (X - C y)
  have hf_deg : f.natDegree = t := by
    rw [natDegree_prod_of_monic _ _ fun y _ => monic_X_sub_C y]; simp [t]
  have hw_ex : ∀ (m : Fin M) (e : Fin 2) (j : Fin E),
      ∃ W : F[X],
        hasseDeriv (m : ℕ) ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E)) =
          f ^ (M + (e : ℕ) * E - (m : ℕ)) * W ∧ W.natDegree < E + M * t := fun m e j => by
    have hj_deg : ((X - C α) ^ (j : ℕ)).natDegree < E := by
      have _ := j.isLt
      nat_degree
    obtain ⟨W, hW, hW_deg⟩ :=
      exists_hasseDeriv_mul_pow (N := M + (e : ℕ) * E) (k := (m : ℕ)) hj_deg hf_deg.le (by omega)
    exact ⟨W, hW, hW_deg.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right t m.isLt.le) E)⟩
  choose W hW_eq hW_deg using hw_ex
  let Φ : Fin M → BlockIdx 2 E d → F[X] := fun m i =>
    C ((c : F) ^ (i.blk : ℕ)) * X ^ (i.deg : ℕ) * W m i.blk i.shift
  have hΦ_deg : ∀ m i, (Φ m i).natDegree < D := fun m i => by
    have := hW_deg m i.blk i.shift
    nat_degree
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_ne_zero_ker_poly ((card_blockIdx 2 E d).symm ▸ hdim) Φ hΦ_deg
  have hR_deg : ∀ e : Fin 2, (f ^ (M + (e : ℕ) * E)).natDegree ≤ (M + E) * t := fun e => by
    have he1 : (e : ℕ) ≤ 1 := Nat.le_of_lt_succ e.isLt
    nat_degree
    exact Nat.mul_le_mul_right t (by nlinarith)
  exact mul_card_le_fiberBlock_natDegree hE_pos v (fun e => f ^ (M + (e : ℕ) * E)) hR_deg rfl
    (quadraticChar_auxPoly_ne_zero hα hE_pos h2E hv_ne)
    (fun x hx m hm =>
      quadraticChar_auxPoly_vanish hF hMq c v W hW_eq hv_ker (Finset.mem_filter.mp hx).2.2 hm)

private theorem card_quadraticChar_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} {α : F} (hα : α ∈ U)
    (hlarge : 16 * U.card ≤ Nat.sqrt (Fintype.card F)) (c : ℤ) :
    ((Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card : ℝ) ≤
      (Fintype.card F - U.card : ℝ) / 2 + 8 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
  have hp_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨n_card, _, hn_card⟩ := FiniteField.card F (ringChar F)
  have hq_odd : Odd (Fintype.card F) := hn_card ▸ (hp_prime.odd_of_ne_two hF).pow
  have h2E : 2 * (Fintype.card F / 2) + 1 = Fintype.card F := by obtain ⟨m, hm⟩ := hq_odd; omega
  have ht1 : 1 ≤ U.card := Finset.card_pos.mpr ⟨α, hα⟩
  have htq : U.card ≤ Fintype.card F := Finset.card_le_univ U
  obtain ⟨d, M, _, hM1, hMq, hq_ge, h5M, hdim, h2deg_nat⟩ :=
    exists_quadratic_stepanov_nat_params ht1 htq h2E hlarge
  have hdeg_real := quadratic_stepanov_real_bound htq hq_ge h5M h2deg_nat
  have hnat := mul_card_quadraticChar_fiber_le hF hα hMq (by omega) (by omega) hdim c
  have hreal : (M : ℝ) * ((Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card : ℝ) ≤
      (((d - 1) * Fintype.card F + (Fintype.card F / 2 - 1) +
        (M + Fintype.card F / 2) * U.card : ℕ) : ℝ) := by exact_mod_cast hnat
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  exact le_of_mul_le_mul_left (hreal.trans hdeg_real) hM_pos

private theorem sum_quadraticChar_prod_sub_eq_card_sub {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (U : Finset F) :
    let S_pos := Finset.univ.filter fun x : F => x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = 1
    let S_neg := Finset.univ.filter fun x : F => x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = -1
    (S_pos.card : ℝ) + (S_neg.card : ℝ) = (Fintype.card F : ℝ) - (U.card : ℝ) ∧
      (∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)) =
        (S_pos.card : ℝ) - (S_neg.card : ℝ) := by
  intro S_pos S_neg
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hunion : S_pos ∪ S_neg = Finset.univ \ U := by
    ext x
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    refine ⟨fun h => h.elim And.left And.left, fun hxU => ?_⟩
    have hprod_ne : ∏ y ∈ U, (x - y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy =>
      sub_ne_zero.mpr fun heq => hxU (heq ▸ hy)
    rcases quadraticChar_dichotomy hprod_ne with h1 | h2
    · exact Or.inl ⟨hxU, h1⟩
    · exact Or.inr ⟨hxU, h2⟩
  have hcard_sum : S_pos.card + S_neg.card = Fintype.card F - U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_sdiff]; simp
  refine ⟨?_, ?_⟩
  · have hc : ((S_pos.card + S_neg.card : ℕ) : ℝ) =
        ((Fintype.card F - U.card : ℕ) : ℝ) := by exact_mod_cast hcard_sum
    push_cast [Finset.card_le_univ U] at hc
    exact hc
  · have hsplit : (Finset.univ : Finset F) = U ∪ (Finset.univ \ U) := by ext x; simp
    have hU_zero : ∑ x ∈ U, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Finset.prod_eq_zero hx (sub_self x), quadraticChar_zero, Int.cast_zero]
    rw [hsplit, Finset.sum_union disjoint_sdiff_self_right, hU_zero, zero_add,
      ← hunion, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ S_pos, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = S_pos.card := by
      have hcongr : ∀ x ∈ S_pos, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = 1 := fun x hx => by
        obtain ⟨_, _, hxc⟩ := Finset.mem_filter.mp hx
        exact_mod_cast hxc
      rw [Finset.sum_congr rfl hcongr]; simp
    have h2 : ∑ x ∈ S_neg, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = -(S_neg.card : ℝ) := by
      have hcongr : ∀ x ∈ S_neg, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = -1 := fun x hx => by
        obtain ⟨_, _, hxc⟩ := Finset.mem_filter.mp hx
        exact_mod_cast hxc
      rw [Finset.sum_congr rfl hcongr]; simp
    rw [h1, h2, sub_eq_add_neg]

/-- **Stepanov quadratic character sum bound** [LidlNiederreiter1997]: over any finite field `F` of
odd characteristic and any nonempty subset `U : Finset F`, the character sum of
`∏ y ∈ U, (x - y)` satisfies `|∑ x : F, χ(∏ y ∈ U, (x - y))| ≤ 16 * |U| * √|F|`. -/
theorem abs_sum_quadraticChar_prod_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} (hU : U.Nonempty) :
    |(∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ))| ≤
      16 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
  by_cases h_small : Nat.sqrt (Fintype.card F) < 16 * U.card
  · have hq_le : Fintype.card F ≤ (16 * U.card) ^ 2 := by
      have hlt := Nat.lt_succ_sqrt (Fintype.card F)
      have hle : Nat.sqrt (Fintype.card F) + 1 ≤ 16 * U.card := by omega
      nlinarith
    have hsum_le_q : |(∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ))| ≤
        (Fintype.card F : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ x : F, |(quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)| ≤ 1 := fun x => by
        by_cases hz : ∏ y ∈ U, (x - y) = 0
        · simp [hz]
        · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]
      exact (Finset.sum_le_sum fun x _ => h1 x).trans (by simp)
    exact hsum_le_q.trans (by simpa [Nat.cast_mul, Nat.cast_ofNat] using
      card_le_mul_sqrt_of_le_sq hq_le)
  · obtain ⟨α, hα⟩ := hU
    have hlarge : 16 * U.card ≤ Nat.sqrt (Fintype.card F) := Nat.le_of_not_lt h_small
    have hpos_le := card_quadraticChar_fiber_le hF hα hlarge 1
    have hneg_le := card_quadraticChar_fiber_le hF hα hlarge (-1)
    obtain ⟨hcard_real, hsum_eq⟩ := sum_quadraticChar_prod_sub_eq_card_sub U
    rw [hsum_eq, abs_le]
    constructor <;> linarith

private theorem stdAddChar_zmod2_zero : ZMod.stdAddChar (0 : ZMod 2) = 1 :=
  ZMod.stdAddChar.map_zero_eq_one

private theorem stdAddChar_zmod2_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hne : (ZMod.stdAddChar : AddChar (ZMod 2) ℂ) ≠ 1 := by
    simpa using (ZMod.isPrimitive_stdAddChar 2) (by decide : (1 : ZMod 2) ≠ 0)
  have hsum : ∑ c : ZMod 2, ZMod.stdAddChar c = 0 := AddChar.sum_eq_zero_of_ne_one hne
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), stdAddChar_zmod2_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private theorem stdAddChar_paley_eq_outside {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : F → F → ZMod 2) (hK : ∀ x y : F, x ≠ y → (K x y = 1 ↔ IsSquare (y - x)))
    (u : F → ZMod 2) {x : F} (hxU : x ∉ Finset.univ.filter fun y : F => u y ≠ 0) :
    let U := Finset.univ.filter fun y : F => u y ≠ 0
    (ZMod.stdAddChar (∑ y : F, K x y * u y) : ℂ) =
      (-(quadraticChar F (-1) : ℂ)) ^ U.card * (quadraticChar F (∏ y ∈ U, (x - y)) : ℂ) := by
  intro U
  set sgn : ℂ := -(quadraticChar F (-1) : ℂ)
  have hsum_U : (∑ y : F, K x y * u y) = ∑ y ∈ U, K x y :=
    Cslib.ForMathlib.dotProduct_zmodTwo_eq_sum_filter (K x) u
  have hsum_prod : ZMod.stdAddChar (∑ y ∈ U, K x y) = ∏ y ∈ U, ZMod.stdAddChar (K x y) := by
    have h := map_prod (ZMod.stdAddChar (N := 2)).toMonoidHom
      (fun y => Multiplicative.ofAdd (K x y)) U
    rwa [← ofAdd_sum] at h
  rw [hsum_U, hsum_prod, map_prod]
  have hfactor : ∀ y ∈ U, ZMod.stdAddChar (K x y) = sgn * (quadraticChar F (x - y) : ℂ) := by
    intro y hy
    have hxy : x ≠ y := fun heq => hxU (heq ▸ hy)
    have hchi_neg : (quadraticChar F (y - x) : ℂ) = -sgn * (quadraticChar F (x - y) : ℂ) := by
      rw [show y - x = (-1 : F) * (x - y) by ring, map_mul, Int.cast_mul]; simp [sgn]
    rcases ZMod.eq_zero_or_one (K x y) with hK0 | hK1
    · have hq_neg : quadraticChar F (y - x) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr fun hsq =>
          zero_ne_one (hK0 ▸ (hK x y hxy).mpr hsq)
      rw [hK0, stdAddChar_zmod2_zero]
      linear_combination -hchi_neg + (by exact_mod_cast hq_neg : (quadraticChar F (y - x) : ℂ) = -1)
    · have hq1 : quadraticChar F (y - x) = 1 :=
        (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy.symm)).mpr ((hK x y hxy).mp hK1)
      rw [hK1, stdAddChar_zmod2_one]
      linear_combination -hchi_neg + (by exact_mod_cast hq1 : (quadraticChar F (y - x) : ℂ) = 1)
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, Int.cast_prod]

/-- **`ZMod 2` additive character Stepanov bound for Paley quadratic-residue kernels**
[LidlNiederreiter1997]: for any finite field `F` of odd characteristic, any kernel
`K : F → F → ZMod 2` agreeing off-diagonal with `1[y - x ∈ (Fˣ)²]`, and any nonzero weight vector
`u : F → ZMod 2`, `‖∑ x : F, (-1) ^ (∑ y : F, K x y * u y)‖ ≤ 17 * wt(u) * (√|F| + 1)`. -/
theorem norm_sum_stdAddChar_of_isSquare_sub {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (K : F → F → ZMod 2)
    (hK : ∀ x y : F, x ≠ y → (K x y = 1 ↔ IsSquare (y - x)))
    (u : F → ZMod 2) (hu : 1 ≤ hammingNorm u) :
    ‖∑ x : F, (ZMod.stdAddChar (∑ y : F, K x y * u y) : ℂ)‖ ≤
      17 * (hammingNorm u : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
  classical
  let U := Finset.univ.filter fun y : F => u y ≠ 0
  have hU_card : U.card = hammingNorm u := rfl
  have hU_ne : U.Nonempty := Finset.card_pos.mp (hU_card.symm ▸ hu)
  let g : F → ℂ := fun x => ZMod.stdAddChar (∑ y : F, K x y * u y)
  have hg_norm : ∀ x : F, ‖g x‖ = 1 := fun x => by
    dsimp only [g]; rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  let sgn : ℂ := -(quadraticChar F (-1) : ℂ)
  have hsgn_norm : ‖sgn‖ = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F))) with h | h <;>
      simp [sgn, h]
  have huniv : (Finset.univ : Finset F) = U ∪ (Finset.univ \ U) := by ext x; simp
  have hU_chi : ∑ x ∈ U, quadraticChar F (∏ y ∈ U, (x - y)) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [Finset.prod_eq_zero hx (sub_self x), quadraticChar_zero]
  have hsplit_sum : (∑ x : F, g x) =
      (∑ x ∈ U, g x) +
        sgn ^ U.card * ((∑ x : F, quadraticChar F (∏ y ∈ U, (x - y)) : ℤ) : ℂ) := by
    have hg_split : (∑ x : F, g x) = (∑ x ∈ U, g x) + (∑ x ∈ Finset.univ \ U, g x) := by
      conv_lhs => rw [huniv]
      exact Finset.sum_union disjoint_sdiff_self_right
    have hchi_split : (∑ x : F, quadraticChar F (∏ y ∈ U, (x - y))) =
        ∑ x ∈ Finset.univ \ U, quadraticChar F (∏ y ∈ U, (x - y)) := by
      conv_lhs => rw [huniv]
      rw [Finset.sum_union disjoint_sdiff_self_right, hU_chi, zero_add]
    rw [hg_split, hchi_split, Int.cast_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x hx =>
      stdAddChar_paley_eq_outside K hK u (Finset.mem_sdiff.mp hx).2
  have hnorm_U : ‖∑ x ∈ U, g x‖ ≤ (U.card : ℝ) :=
    (norm_sum_le U g).trans (by simp [hg_norm])
  have hnorm_rest :
      ‖sgn ^ U.card * ((∑ x : F, quadraticChar F (∏ y ∈ U, (x - y)) : ℤ) : ℂ)‖ ≤
        16 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
    rw [norm_mul, norm_pow, hsgn_norm, one_pow, one_mul, Complex.norm_intCast]
    simpa [Int.cast_sum] using abs_sum_quadraticChar_prod_sub_le hF hU_ne
  calc ‖∑ x : F, g x‖
      ≤ ‖∑ x ∈ U, g x‖ +
          ‖sgn ^ U.card * ((∑ x : F, quadraticChar F (∏ y ∈ U, (x - y)) : ℤ) : ℂ)‖ := by
        rw [hsplit_sum]; exact norm_add_le _ _
    _ ≤ (U.card : ℝ) + 16 * (U.card : ℝ) * Real.sqrt (Fintype.card F) :=
        add_le_add hnorm_U hnorm_rest
    _ ≤ 17 * (hammingNorm u : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
        rw [hU_card]
        have hu_nn : (0 : ℝ) ≤ (hammingNorm u : ℝ) := Nat.cast_nonneg _
        nlinarith [Real.sqrt_nonneg (Fintype.card F)]

/-! ### Artin–Schreier Cauchy-trace character Stepanov bound -/

private theorem artinSchreier_stepanov_d_bounds {p q t E : ℕ}
    (hp2 : 2 ≤ p) (ht1 : 1 ≤ t) (hpE : p * E = q)
    (hlarge : 16 * p ^ 3 * t ≤ Nat.sqrt q) :
    let d : ℕ := Nat.sqrt q / (2 * p ^ 2)
    let k : ℕ := (p * d ^ 2 + 2 * (p * d) ^ 2 * t) / E + 1
    16 ≤ d ∧ 0 < E ∧ 4 * p ^ 3 * d ^ 2 ≤ E ∧ Nat.sqrt q < 2 * p ^ 2 * (d + 1) ∧
      t + 1 ≤ d ∧ k ≤ t + 1 := by
  intro d k
  have hp2_pos : 0 < 2 * p ^ 2 := by positivity
  have hd16 : 16 ≤ d := by
    have hge : 16 * (2 * p ^ 2) ≤ Nat.sqrt q := by
      calc 16 * (2 * p ^ 2) = 16 * (2 * p ^ 2) * 1 := (mul_one _).symm
        _ ≤ 16 * (p * p ^ 2) * t :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right (p ^ 2) hp2)) ht1
        _ = 16 * p ^ 3 * t := by ring
        _ ≤ Nat.sqrt q := hlarge
    have hdiv := Nat.div_le_div_right (c := 2 * p ^ 2) hge
    rwa [Nat.mul_div_cancel _ hp2_pos] at hdiv
  have h2p2d_le : 2 * p ^ 2 * d ≤ Nat.sqrt q := Nat.mul_div_le (Nat.sqrt q) (2 * p ^ 2)
  have h2p2d_gt : Nat.sqrt q < 2 * p ^ 2 * (d + 1) := Nat.lt_mul_div_succ (Nat.sqrt q) hp2_pos
  have h4p3d2_E : 4 * p ^ 3 * d ^ 2 ≤ E := by
    have hmul : p * (4 * p ^ 3 * d ^ 2) ≤ p * E :=
      calc p * (4 * p ^ 3 * d ^ 2) = (2 * p ^ 2 * d) * (2 * p ^ 2 * d) := by ring
        _ ≤ Nat.sqrt q * Nat.sqrt q := Nat.mul_le_mul h2p2d_le h2p2d_le
        _ ≤ q := Nat.sqrt_le q
        _ = p * E := hpE.symm
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hE_pos : 0 < E := lt_of_lt_of_le (by positivity : 0 < 4 * p ^ 3 * d ^ 2) h4p3d2_E
  have hk_le : k ≤ t + 1 := by
    have h1 : p * d ^ 2 < 4 * p ^ 3 * d ^ 2 := by
      have hp_lt : p * 1 < p * (4 * p ^ 2) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
      calc p * d ^ 2 = (p * 1) * d ^ 2 := by ring
        _ < (p * (4 * p ^ 2)) * d ^ 2 := Nat.mul_lt_mul_of_pos_right hp_lt (by positivity)
        _ = 4 * p ^ 3 * d ^ 2 := by ring
    have h2 : 2 * (p * d) ^ 2 * t ≤ (4 * p ^ 3 * d ^ 2) * t := by
      have hp_le : 2 * p ^ 2 ≤ 4 * p ^ 3 :=
        (by nlinarith : 2 * p ^ 2 ≤ 4 * p ^ 2 * 1).trans
          ((Nat.mul_le_mul_left _ (by omega : 1 ≤ p)).trans_eq (by ring))
      calc 2 * (p * d) ^ 2 * t = (2 * p ^ 2) * (d ^ 2 * t) := by ring
        _ ≤ (4 * p ^ 3) * (d ^ 2 * t) := Nat.mul_le_mul_right _ hp_le
        _ = (4 * p ^ 3 * d ^ 2) * t := by ring
    have hlt : p * d ^ 2 + 2 * (p * d) ^ 2 * t < (t + 1) * E :=
      (Nat.add_lt_add_of_lt_of_le h1 h2).trans_le
        ((by ring : 4 * p ^ 3 * d ^ 2 + 4 * p ^ 3 * d ^ 2 * t = (t + 1) * (4 * p ^ 3 * d ^ 2)) ▸
          Nat.mul_le_mul_left _ h4p3d2_E)
    have hdiv : (p * d ^ 2 + 2 * (p * d) ^ 2 * t) / E < t + 1 :=
      (Nat.div_lt_iff_lt_mul hE_pos).mpr hlt
    omega
  have ht1_le_d : t + 1 ≤ d := by
    have hmul_lt : 2 * p ^ 2 * (8 * p * t) < 2 * p ^ 2 * (d + 1) :=
      calc 2 * p ^ 2 * (8 * p * t) = 16 * p ^ 3 * t := by ring
        _ ≤ Nat.sqrt q := hlarge
        _ < 2 * p ^ 2 * (d + 1) := h2p2d_gt
    have h8pt : 8 * p * t < d + 1 := lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)
    have h2t : 2 * t ≤ 8 * p * t := Nat.mul_le_mul_right t (by omega)
    omega
  exact ⟨hd16, hE_pos, h4p3d2_E, h2p2d_gt, ht1_le_d, hk_le⟩

private theorem exists_artinSchreier_stepanov_dim {p q t E : ℕ}
    (hp2 : 2 ≤ p) (ht1 : 1 ≤ t) (hpE : p * E = q)
    (hlarge : 16 * p ^ 3 * t ≤ Nat.sqrt q) :
    ∃ d M : ℕ, 16 ≤ d ∧ d ≤ M ∧ M ≤ p * d ∧ 2 * M ≤ E ∧
      Nat.sqrt q < 2 * p ^ 2 * (d + 1) ∧ p * (d - 1) ≤ M + t ∧
      M * (d + E + 2 * M * t) < p * E * d := by
  let d : ℕ := Nat.sqrt q / (2 * p ^ 2)
  let k : ℕ := (p * d ^ 2 + 2 * (p * d) ^ 2 * t) / E + 1
  obtain ⟨hd16, hE_pos, h4p3d2_E, h2p2d_gt, ht1_le_d, hk_le⟩ :=
    artinSchreier_stepanov_d_bounds hp2 ht1 hpE hlarge
  change 16 ≤ d at hd16
  change 4 * p ^ 3 * d ^ 2 ≤ E at h4p3d2_E
  change Nat.sqrt q < 2 * p ^ 2 * (d + 1) at h2p2d_gt
  change t + 1 ≤ d at ht1_le_d
  change k ≤ t + 1 at hk_le
  set M : ℕ := p * d - k
  have hpd_ge : 2 * d ≤ p * d := Nat.mul_le_mul_right d hp2
  have hM_le_pd : M ≤ p * d := Nat.sub_le _ _
  have hM_add_k : M + k = p * d := by omega
  have h2M_le_E : 2 * M ≤ E := by
    have h1 : 2 * p ≤ 4 * p ^ 3 :=
      (by omega : 2 * p ≤ 4 * p * 1).trans
        ((Nat.mul_le_mul_left _ (by nlinarith : 1 ≤ p ^ 2)).trans_eq (by ring))
    have hp_d : 2 * (p * d) ≤ 4 * p ^ 3 * d ^ 2 := by
      calc 2 * (p * d) = (2 * p) * d := by ring
        _ ≤ (4 * p ^ 3) * d ^ 2 := Nat.mul_le_mul h1 (Nat.le_self_pow (by decide) d)
        _ = 4 * p ^ 3 * d ^ 2 := by ring
    exact (Nat.mul_le_mul_left 2 hM_le_pd).trans (hp_d.trans h4p3d2_E)
  have hpd1 : p * (d - 1) ≤ M + t := by
    have : p * (d - 1) + p = p * d := by
      calc p * (d - 1) + p = p * (d - 1 + 1) := by ring
        _ = p * d := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hdim : M * (d + E + 2 * M * t) < p * E * d := by
    have hM2t : 2 * M ^ 2 * t ≤ 2 * (p * d) ^ 2 * t :=
      calc 2 * M ^ 2 * t = 2 * (M ^ 2 * t) := by ring
        _ ≤ 2 * ((p * d) ^ 2 * t) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right t (Nat.pow_le_pow_left hM_le_pd 2))
        _ = 2 * (p * d) ^ 2 * t := by ring
    have hMd : M * d ≤ p * d ^ 2 := (Nat.mul_le_mul_right d hM_le_pd).trans_eq (by ring)
    have hkE : p * d ^ 2 + 2 * (p * d) ^ 2 * t < k * E := by
      rw [mul_comm k E]
      exact Nat.lt_mul_div_succ _ hE_pos
    calc M * (d + E + 2 * M * t) = M * E + (M * d + 2 * M ^ 2 * t) := by ring
      _ < M * E + k * E := Nat.add_lt_add_left ((Nat.add_le_add hMd hM2t).trans_lt hkE) _
      _ = (M + k) * E := (Nat.add_mul M k E).symm
      _ = p * E * d := by rw [hM_add_k]; ring
  exact ⟨d, M, hd16, by omega, hM_le_pd, h2M_le_E, h2p2d_gt, hpd1, hdim⟩

private theorem artinSchreier_stepanov_deg_bound {p q t E d M : ℕ}
    (hp2 : 2 ≤ p) (ht1 : 1 ≤ t) (hpE : p * E = q) (hd16 : 16 ≤ d) (hM_ge_d : d ≤ M)
    (h2p2d_gt : Nat.sqrt q < 2 * p ^ 2 * (d + 1)) (hpd1 : p * (d - 1) ≤ M + t) :
    (((d - 1) * q + (E - 1) + (p - 1) * E * t : ℕ) : ℝ) ≤
      (M : ℝ) * ((q : ℝ) / (p : ℝ) + 9 * (p : ℝ) ^ 2 * (t : ℝ) * Real.sqrt q) := by
  have hpdeg_nat : p * ((d - 1) * q + (E - 1) + (p - 1) * E * t) ≤
      M * q + 3 * p * t * q := by
    have hpd1_q : p * (d - 1) * q ≤ (M + t) * q := Nat.mul_le_mul_right q hpd1
    have hpE_le_qt : p * (E - 1) ≤ t * q :=
      (Nat.mul_le_mul_left p (Nat.sub_le E 1)).trans
        ((by rw [hpE, one_mul] : p * E = 1 * q) ▸ Nat.mul_le_mul_right q ht1)
    have hp1Et : (p - 1) * E * t ≤ t * q :=
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_right E (Nat.sub_le p 1))).trans_eq
        (by rw [hpE, Nat.mul_comm])
    have hp_hp1Et : p * ((p - 1) * E * t) ≤ p * (t * q) := Nat.mul_le_mul_left p hp1Et
    calc p * ((d - 1) * q + (E - 1) + (p - 1) * E * t)
        = p * (d - 1) * q + p * (E - 1) + p * ((p - 1) * E * t) := by ring
      _ ≤ (M + t) * q + t * q + p * (t * q) :=
          Nat.add_le_add (Nat.add_le_add hpd1_q hpE_le_qt) hp_hp1Et
      _ = M * q + (p + 2) * (t * q) := by ring
      _ ≤ M * q + (3 * p) * (t * q) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = M * q + 3 * p * t * q := by ring
  have hpdeg_real : (p : ℝ) * (((d - 1) * q + (E - 1) + (p - 1) * E * t : ℕ) : ℝ) ≤
      (M : ℝ) * (q : ℝ) + 3 * (p : ℝ) * (t : ℝ) * (q : ℝ) := by exact_mod_cast hpdeg_nat
  have hq_le_3p2M : (q : ℝ) ≤ 3 * (p : ℝ) ^ 2 * (M : ℝ) * Real.sqrt q := by
    have h3p2M_ge : Nat.sqrt q + 1 ≤ 3 * p ^ 2 * M :=
      calc Nat.sqrt q + 1 ≤ 2 * p ^ 2 * (d + 1) := h2p2d_gt
        _ = p ^ 2 * (2 * (d + 1)) := by ring
        _ ≤ p ^ 2 * (3 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * p ^ 2 * M := by ring
    have hnat : q ≤ (3 * p ^ 2 * M) ^ 2 :=
      (Nat.lt_succ_sqrt q).le.trans (by rw [sq]; exact Nat.mul_le_mul h3p2M_ge h3p2M_ge)
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using card_le_mul_sqrt_of_le_sq hnat
  have hp_pos_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hmul_p : (p : ℝ) * (((d - 1) * q + (E - 1) + (p - 1) * E * t : ℕ) : ℝ) ≤
      (p : ℝ) * ((M : ℝ) * ((q : ℝ) / (p : ℝ) + 9 * (p : ℝ) ^ 2 * (t : ℝ) * Real.sqrt q)) := by
    have hdiv : (p : ℝ) * ((M : ℝ) * ((q : ℝ) / (p : ℝ))) = (M : ℝ) * (q : ℝ) := by field_simp
    have hprod := mul_le_mul_of_nonneg_left hq_le_3p2M (by positivity : (0 : ℝ) ≤ 3 * p * t)
    linarith
  exact le_of_mul_le_mul_left hmul_p hp_pos_real

private theorem hasseDeriv_artinSchreier_term_dvd {F : Type*} [Field F] {p n t M b i s : ℕ}
    [Fact p.Prime] [CharP F p] (h2M : 2 * M ≤ p ^ (n - 1))
    {A_c Q : F[X]} (hA_deg : A_c.natDegree ≤ t) (hQ_deg : Q.natDegree ≤ t)
    (hb1 : 1 ≤ b) (hbM : b < M) (hexp_split : p ^ (n - 1) = p ^ i * p ^ (n - 1 - i))
    (hs_eq : b = p ^ i * s) :
    ∃ Z : F[X],
      hasseDeriv b ((A_c * Q ^ (p ^ (n - 1 - i) - 1)) ^ (p ^ i)) =
        Q ^ (p ^ (n - 1) - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t := by
  have hp_prime : p.Prime := Fact.out
  set E := p ^ (n - 1)
  have hs1 : 1 ≤ s := by
    rcases s with _ | s'
    · omega
    · exact Nat.succ_pos s'
  have h2s_lt : 2 * s < p ^ (n - 1 - i) := by
    have hmul : p ^ i * (2 * s) < p ^ i * p ^ (n - 1 - i) :=
      calc p ^ i * (2 * s) = 2 * b := by rw [hs_eq]; ring
        _ < 2 * M := by omega
        _ ≤ E := h2M
        _ = p ^ i * p ^ (n - 1 - i) := hexp_split
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
  obtain ⟨W, hW_eq, hW_lt⟩ := exists_hasseDeriv_mul_pow
    (Nat.lt_succ_of_le hA_deg) hQ_deg (by omega : s ≤ p ^ (n - 1 - i) - 1)
  have hW_deg : W.natDegree ≤ (s + 1) * t := by
    have hle : W.natDegree ≤ t + s * t := Nat.le_of_lt_succ (by
      simpa [Nat.add_assoc, Nat.add_comm 1 (s * t)] using hW_lt)
    calc W.natDegree ≤ t + s * t := hle
      _ = (s + 1) * t := by ring
  have hpi_le_b : p ^ i ≤ b := hs_eq ▸ Nat.le_mul_of_pos_right _ hs1
  refine ⟨Q ^ (b - p ^ i) * W ^ (p ^ i), ?_, ?_⟩
  · have hdiv_s : b / p ^ i = s := by
      rw [hs_eq, Nat.mul_div_cancel_left s (pow_pos hp_prime.pos i)]
    have hexp_Q : (p ^ (n - 1 - i) - 1 - s) * p ^ i = (E - 2 * b) + (b - p ^ i) := by
      have h1 : (p ^ (n - 1 - i) - 1 - s) * p ^ i =
          p ^ i * p ^ (n - 1 - i) - p ^ i - p ^ i * s := by
        rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one]
      rw [h1, ← hexp_split, ← hs_eq]
      omega
    rw [hasseDeriv_pow_char_pow, ite_eq_left ⟨s, hs_eq⟩, hdiv_s, hW_eq,
      mul_pow, ← pow_mul, hexp_Q, pow_add]
    ring
  · have hadd : (b - p ^ i) + p ^ i * (s + 1) = 2 * b := by
      have hps : p ^ i * (s + 1) = b + p ^ i := by
        rw [hs_eq]
        ring
      omega
    nat_degree
    nlinarith [Nat.mul_le_mul_left (b - p ^ i) hQ_deg, Nat.mul_le_mul_left (p ^ i) hW_deg]

private theorem hasseDeriv_artinSchreier_term {F : Type*} [Field F] {p n t M b i : ℕ}
    [Fact p.Prime] [CharP F p] (h2M : 2 * M ≤ p ^ (n - 1))
    {A_c Q : F[X]} (hA_deg : A_c.natDegree ≤ t) (hQ_deg : Q.natDegree ≤ t)
    (hb1 : 1 ≤ b) (hbM : b < M) (hi : i < n) :
    ∃ Z : F[X],
      hasseDeriv b (A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)) =
        Q ^ (p ^ (n - 1) - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t := by
  set E := p ^ (n - 1)
  have hexp_split : E = p ^ i * p ^ (n - 1 - i) := by
    dsimp [E]
    rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
  have hfactor_pow : A_c ^ (p ^ i) * Q ^ (E - p ^ i) =
      (A_c * Q ^ (p ^ (n - 1 - i) - 1)) ^ (p ^ i) := by
    rw [mul_pow, ← pow_mul]
    congr 2
    calc E - p ^ i = p ^ i * p ^ (n - 1 - i) - p ^ i * 1 := by rw [hexp_split, mul_one]
      _ = p ^ i * (p ^ (n - 1 - i) - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = (p ^ (n - 1 - i) - 1) * p ^ i := Nat.mul_comm _ _
  rw [hfactor_pow]
  by_cases hdiv : p ^ i ∣ b
  · obtain ⟨s, hs_eq⟩ := hdiv
    exact hasseDeriv_artinSchreier_term_dvd h2M hA_deg hQ_deg hb1 hbM hexp_split hs_eq
  · refine ⟨0, ?_, by simp⟩
    rw [hasseDeriv_pow_char_pow, ite_eq_right hdiv, mul_zero]

private theorem hasseDeriv_artinSchreier_gen {F : Type*} [Field F] {p n t M : ℕ}
    [Fact p.Prime] [CharP F p] (h2M : 2 * M ≤ p ^ (n - 1))
    {A_c Q : F[X]} (hA_deg : A_c.natDegree ≤ t) (hQ_deg : Q.natDegree ≤ t) :
    ∀ b, 1 ≤ b → b < M →
      ∃ Z : F[X],
        hasseDeriv b (∑ i ∈ Finset.range n, A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)) =
          Q ^ (p ^ (n - 1) - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t := by
  intro b hb1 hbM
  rw [map_sum]
  have hterm : ∀ i : ℕ, ∃ Z : F[X],
      (i ∈ Finset.range n →
        hasseDeriv b (A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)) =
          Q ^ (p ^ (n - 1) - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t) := fun i => by
    by_cases hi : i ∈ Finset.range n
    · obtain ⟨Z, hZ⟩ := hasseDeriv_artinSchreier_term h2M hA_deg hQ_deg hb1 hbM
        (Finset.mem_range.mp hi)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Z hZ using hterm
  refine ⟨∑ i ∈ Finset.range n, Z i, ?_,
    natDegree_sum_le_of_forall_le _ _ fun i hi => (hZ i hi).2⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (hZ i hi).1

private theorem artinSchreier_gen_eval_alpha {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [DecidableEq F] [Algebra (ZMod p) F]
    (u : F → ZMod p) {U : Finset F} {α : F} (hα : α ∈ U) (huα : u α ≠ 0)
    (γ_c : F) {n : ℕ} (hn2 : 2 ≤ n) :
    let Q : F[X] := ∏ y ∈ U, (X - C y)
    let P₀ : F[X] := ∑ y ∈ U, C (algebraMap (ZMod p) F (u y)) * ∏ y' ∈ U.erase y, (X - C y')
    let A_c : F[X] := P₀ - C γ_c * Q
    let G : F[X] := ∑ i ∈ Finset.range n, A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)
    G.eval α ≠ 0 := by
  intro Q P₀ A_c G
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hQα : Q.eval α = 0 := by
    simp [Q, eval_prod, Finset.prod_eq_zero hα (sub_self α)]
  have hP₀α : P₀.eval α = algebraMap (ZMod p) F (u α) * ∏ y' ∈ U.erase α, (α - y') := by
    dsimp only [P₀]
    rw [eval_finsetSum, Finset.sum_eq_single α]
    · simp [eval_prod]
    · intro y _ hy_ne
      have hmem : α ∈ U.erase y := Finset.mem_erase.mpr ⟨hy_ne.symm, hα⟩
      rw [eval_mul, eval_C, eval_prod, Finset.prod_eq_zero hmem, mul_zero]; simp
    · intro hnot; exact absurd hα hnot
  have hA_eval_α : A_c.eval α ≠ 0 := by
    have halg_ne : algebraMap (ZMod p) F (u α) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (ZMod p) F) (RingHom.injective _)).mpr huα
    have hprod_ne : ∏ y' ∈ U.erase α, (α - y') ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y' hy' => sub_ne_zero.mpr (Finset.ne_of_mem_erase hy').symm
    simp only [A_c, eval_sub, eval_mul, eval_C, hQα, mul_zero, sub_zero, hP₀α]
    exact mul_ne_zero halg_ne hprod_ne
  have hG_eval_α : G.eval α = (A_c.eval α) ^ (p ^ (n - 1)) := by
    dsimp only [G]
    rw [eval_finsetSum, Finset.sum_eq_single (n - 1)]
    · rw [Nat.sub_self, pow_zero, mul_one, eval_pow]
    · intro i hi hi_ne
      rw [Finset.mem_range] at hi
      have hlt_pow : p ^ i < p ^ (n - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [eval_mul, eval_pow, eval_pow, hQα, zero_pow (by omega : p ^ (n - 1) - p ^ i ≠ 0),
        mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hG_eval_α]
  exact pow_ne_zero _ hA_eval_α

private theorem artinSchreier_gen_eval_eq_zero {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (u : F → ZMod p) {U : Finset F} (hU_def : U = Finset.univ.filter fun y => u y ≠ 0)
    {c : ZMod p} {γ_c : F} (htr_γ : Algebra.trace (ZMod p) F γ_c = c)
    {x : F} (hxU : x ∉ U) (hxc : ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y = c) :
    let n := Module.finrank (ZMod p) F
    let Q : F[X] := ∏ y ∈ U, (X - C y)
    let P₀ : F[X] := ∑ y ∈ U, C (algebraMap (ZMod p) F (u y)) * ∏ y' ∈ U.erase y, (X - C y')
    let A_c : F[X] := P₀ - C γ_c * Q
    (∑ i ∈ Finset.range n, A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)).eval x = 0 := by
  intro n Q P₀ A_c
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set E := p ^ (n - 1)
  have hQx_ne : Q.eval x ≠ 0 := by
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro y hy
    exact sub_ne_zero.mpr fun heq => hxU (heq ▸ hy)
  have hP₀_div : P₀.eval x * (Q.eval x)⁻¹ =
      ∑ y ∈ U, algebraMap (ZMod p) F (u y) * (x - y)⁻¹ := by
    have hP₀_mul : P₀.eval x =
        Q.eval x * ∑ y ∈ U, algebraMap (ZMod p) F (u y) * (x - y)⁻¹ := by
      dsimp only [P₀]
      rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [eval_mul, eval_C]
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun heq => hxU (heq ▸ hy)
      have hQ_er : Q.eval x = (x - y) * (∏ y' ∈ U.erase y, (X - C y')).eval x := by
        have h := congrArg (eval x) (Finset.mul_prod_erase U (fun z => X - C z) hy).symm
        change Q.eval x = ((X - C y) * ∏ y' ∈ U.erase y, (X - C y')).eval x at h
        rw [eval_mul, eval_sub, eval_X, eval_C] at h
        exact h
      calc algebraMap (ZMod p) F (u y) * (∏ y' ∈ U.erase y, (X - C y')).eval x
          = algebraMap (ZMod p) F (u y) * ((x - y)⁻¹ * Q.eval x) := by
              rw [hQ_er, inv_mul_cancel_left₀ hxy]
        _ = Q.eval x * (algebraMap (ZMod p) F (u y) * (x - y)⁻¹) := by ring
    rw [hP₀_mul, mul_right_comm, mul_inv_cancel₀ hQx_ne, one_mul]
  have htr_zero : Algebra.trace (ZMod p) F (A_c.eval x * (Q.eval x)⁻¹) = 0 := by
    have hA_div : A_c.eval x * (Q.eval x)⁻¹ =
        (∑ y ∈ U, algebraMap (ZMod p) F (u y) * (x - y)⁻¹) - γ_c := by
      simp only [A_c, eval_sub, eval_mul, eval_C, sub_mul, mul_inv_cancel_right₀ hQx_ne, hP₀_div]
    have hsum_U : (∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y) =
        Algebra.trace (ZMod p) F (∑ y ∈ U, algebraMap (ZMod p) F (u y) * (x - y)⁻¹) := by
      rw [map_sum, ← Finset.sum_subset (Finset.subset_univ U)]
      · exact Finset.sum_congr rfl fun y _ => by
          rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]
      · intro y _ hyU
        have hy0 : u y = 0 := by rw [hU_def] at hyU; simpa using hyU
        rw [hy0, mul_zero]
    rw [hA_div, map_sub, ← hsum_U, hxc, htr_γ, sub_self]
  have hpow_sum := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F (A_c.eval x * (Q.eval x)⁻¹)
  rw [htr_zero, map_zero, Nat.card_zmod] at hpow_sum
  have hmul_QE : (Q.eval x) ^ E *
      ∑ i ∈ Finset.range n, (A_c.eval x * (Q.eval x)⁻¹) ^ (p ^ i) = 0 := by
    rw [← hpow_sum, mul_zero]
  rw [Finset.mul_sum] at hmul_QE
  rw [eval_finsetSum, ← hmul_QE]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hpi_le : p ^ i ≤ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hQ_split : (Q.eval x) ^ E = (Q.eval x) ^ (E - p ^ i) * (Q.eval x) ^ (p ^ i) := by
    rw [← pow_add, Nat.sub_add_cancel hpi_le]
  rw [eval_mul, eval_pow, eval_pow, mul_pow, inv_pow, hQ_split]
  calc (A_c.eval x) ^ (p ^ i) * (Q.eval x) ^ (E - p ^ i)
      = (Q.eval x) ^ (E - p ^ i) * ((Q.eval x) ^ (p ^ i) * ((Q.eval x) ^ (p ^ i))⁻¹) *
          (A_c.eval x) ^ (p ^ i) := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hQx_ne), mul_one, mul_comm]
    _ = (Q.eval x) ^ (E - p ^ i) * (Q.eval x) ^ (p ^ i) *
          ((A_c.eval x) ^ (p ^ i) * ((Q.eval x) ^ (p ^ i))⁻¹) := by ring

private theorem artinSchreier_hasseDeriv_GQ_term {F : Type*} [Field F] {G Q : F[X]}
    {p t M E k₂ : ℕ} (e : Fin p) (h2M : 2 * M ≤ E) (hQ_deg : Q.natDegree ≤ t) (hk₂ : k₂ < M)
    (hG_hd : ∀ b, 1 ≤ b → b < M →
      ∃ Z : F[X], hasseDeriv b G = Q ^ (E - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t)
    (ab : ℕ × ℕ) (hab : ab.1 + ab.2 = k₂) :
    ∃ A₃ B₃ : F[X],
      hasseDeriv ab.1 (G ^ (p - 1 - (e : ℕ))) * hasseDeriv ab.2 (Q ^ ((e : ℕ) * E)) =
        G * A₃ + Q ^ ((p - 1) * E - 2 * k₂) * B₃ ∧ B₃.natDegree ≤ 2 * k₂ * t := by
  obtain ⟨AG, BG, hBG_eq, hBG_deg⟩ :=
    exists_hasseDeriv_pow_mod_self h2M hG_hd (p - 1 - (e : ℕ)) (k := ab.1) (by omega)
  by_cases he0 : (e : ℕ) = 0
  · by_cases hab2 : ab.2 = 0
    · refine ⟨AG, BG, ?_, hBG_deg.trans (Nat.mul_le_mul_right t (by omega))⟩
      rw [hBG_eq, he0, Nat.zero_mul, pow_zero, hab2, hasseDeriv_zero, LinearMap.id_apply,
        mul_one, Nat.sub_zero, show ab.1 = k₂ by omega]
    · refine ⟨0, 0, ?_, by simp⟩
      rw [he0, Nat.zero_mul, pow_zero, hasseDeriv_apply_one ab.2 (Nat.pos_of_ne_zero hab2)]; ring
  · have he_pos : 1 ≤ (e : ℕ) := Nat.pos_of_ne_zero he0
    have h2ab2_le : 2 * ab.2 ≤ (e : ℕ) * E :=
      (by omega : 2 * ab.2 ≤ 2 * M).trans
        ((by simpa only [one_mul] using h2M : 2 * M ≤ 1 * E).trans (Nat.mul_le_mul_right E he_pos))
    obtain ⟨UQ, hUQ_eq, hUQ_deg⟩ := exists_hasseDeriv_pow Q hQ_deg (by omega : ab.2 ≤ (e : ℕ) * E)
    by_cases he_top : (e : ℕ) = p - 1
    · by_cases hab1 : ab.1 = 0
      · refine ⟨0, Q ^ ab.2 * UQ, ?_, ?_⟩
        · have hk₂_eq : ab.2 = k₂ := by omega
          have h2k_le : 2 * k₂ ≤ (p - 1) * E := by rwa [← hk₂_eq, ← he_top]
          have hexp : (p - 1) * E - ab.2 = ((p - 1) * E - 2 * k₂) + ab.2 := by omega
          rw [hUQ_eq, he_top, Nat.sub_self, pow_zero, hab1, hasseDeriv_zero,
            LinearMap.id_apply, one_mul, hexp, pow_add]; ring
        · nat_degree
          nlinarith
      · refine ⟨0, 0, ?_, by simp⟩
        rw [he_top, Nat.sub_self, pow_zero, hasseDeriv_apply_one ab.1 (Nat.pos_of_ne_zero hab1)]
        ring
    · have hp1e_pos : 1 ≤ p - 1 - (e : ℕ) := by have := e.isLt; omega
      have h2ab1_le : 2 * ab.1 ≤ (p - 1 - (e : ℕ)) * E :=
        (by omega : 2 * ab.1 ≤ 2 * M).trans
          ((by simpa only [one_mul] using h2M : 2 * M ≤ 1 * E).trans
            (Nat.mul_le_mul_right E hp1e_pos))
      refine ⟨AG * (Q ^ ((e : ℕ) * E - ab.2) * UQ), BG * (Q ^ ab.2 * UQ), ?_, ?_⟩
      · have hexp_e : (e : ℕ) * E - ab.2 = ((e : ℕ) * E - 2 * ab.2) + ab.2 := by omega
        have hsumE : (p - 1 - (e : ℕ)) * E + (e : ℕ) * E = (p - 1) * E := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by have := e.isLt; omega)]
        have hexp_tot : ((p - 1 - (e : ℕ)) * E - 2 * ab.1) + ((e : ℕ) * E - 2 * ab.2) =
            (p - 1) * E - 2 * k₂ := by omega
        rw [hBG_eq, hUQ_eq, add_mul, hexp_e, pow_add Q ((e : ℕ) * E - 2 * ab.2) ab.2]
        have hpow_comb : Q ^ ((p - 1 - (e : ℕ)) * E - 2 * ab.1) * BG *
            (Q ^ ((e : ℕ) * E - 2 * ab.2) * Q ^ ab.2 * UQ) =
            Q ^ ((p - 1) * E - 2 * k₂) * (BG * (Q ^ ab.2 * UQ)) := by
          calc Q ^ ((p - 1 - (e : ℕ)) * E - 2 * ab.1) * BG *
                (Q ^ ((e : ℕ) * E - 2 * ab.2) * Q ^ ab.2 * UQ)
              = (Q ^ ((p - 1 - (e : ℕ)) * E - 2 * ab.1) * Q ^ ((e : ℕ) * E - 2 * ab.2)) *
                  (BG * (Q ^ ab.2 * UQ)) := by ring
            _ = Q ^ ((p - 1) * E - 2 * k₂) * (BG * (Q ^ ab.2 * UQ)) := by
                  rw [← pow_add, hexp_tot]
        rw [hpow_comb]; ring
      · nat_degree
        nlinarith

private theorem artinSchreier_hasseDeriv_GQ {F : Type*} [Field F] {G Q : F[X]}
    {p t M E : ℕ} (e : Fin p) (h2M : 2 * M ≤ E) (hQ_deg : Q.natDegree ≤ t)
    (hG_hd : ∀ b, 1 ≤ b → b < M →
      ∃ Z : F[X], hasseDeriv b G = Q ^ (E - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t)
    {k₂ : ℕ} (hk₂ : k₂ < M) :
    ∃ A₂ B₂ : F[X],
      hasseDeriv k₂ (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E)) =
        G * A₂ + Q ^ ((p - 1) * E - 2 * k₂) * B₂ ∧ B₂.natDegree ≤ 2 * k₂ * t := by
  rw [hasseDeriv_mul]
  exact exists_sum_antidiagonal_mod_le fun ab hab =>
    artinSchreier_hasseDeriv_GQ_term e h2M hQ_deg hk₂ hG_hd ab (Finset.mem_antidiagonal.mp hab)

private theorem artinSchreier_hasseDeriv_shift_GQ {F : Type*} [Field F] {G Q : F[X]}
    {p t M E : ℕ} (hp2 : 2 ≤ p) (hE_pos : 0 < E) (h2M : 2 * M ≤ E) (hQ_deg : Q.natDegree ≤ t)
    (hG_hd : ∀ b, 1 ≤ b → b < M →
      ∃ Z : F[X], hasseDeriv b G = Q ^ (E - 2 * b) * Z ∧ Z.natDegree ≤ 2 * b * t)
    (α : F) (m : Fin M) (e : Fin p) (j : Fin E) :
    ∃ R_g W : F[X],
      hasseDeriv (m : ℕ) ((X - C α) ^ (j : ℕ) * (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E))) =
        G * R_g + Q ^ ((p - 1) * E - 2 * (m : ℕ)) * W ∧ W.natDegree < E + 2 * M * t := by
  rw [hasseDeriv_mul]
  have hfull : ∀ k₁₂ : ℕ × ℕ, ∃ R₄ W₄ : F[X],
      (k₁₂ ∈ Finset.antidiagonal (m : ℕ) →
        hasseDeriv k₁₂.1 ((X - C α) ^ (j : ℕ)) *
          hasseDeriv k₁₂.2 (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E)) =
          G * R₄ + Q ^ ((p - 1) * E - 2 * (m : ℕ)) * W₄ ∧ W₄.natDegree < E + 2 * M * t) := by
    intro k₁₂
    by_cases hk₁₂ : k₁₂ ∈ Finset.antidiagonal (m : ℕ)
    · rw [Finset.mem_antidiagonal] at hk₁₂
      obtain ⟨A₂, B₂, hB₂_eq, hB₂_deg⟩ :=
        artinSchreier_hasseDeriv_GQ e h2M hQ_deg hG_hd (by omega : k₁₂.2 < M)
      have h2m_le : 2 * (m : ℕ) ≤ (p - 1) * E :=
        (by omega : 2 * (m : ℕ) ≤ 2 * M).trans
          ((by simpa only [one_mul] using h2M : 2 * M ≤ 1 * E).trans
            (Nat.mul_le_mul_right E (by omega : 1 ≤ p - 1)))
      have hexp_m : (p - 1) * E - 2 * k₁₂.2 = ((p - 1) * E - 2 * (m : ℕ)) + 2 * k₁₂.1 := by omega
      let J_poly := hasseDeriv k₁₂.1 ((X - C α) ^ (j : ℕ))
      refine ⟨J_poly * A₂, Q ^ (2 * k₁₂.1) * B₂ * J_poly, fun _ => ⟨?_, ?_⟩⟩
      · change J_poly * _ = _
        rw [hB₂_eq, mul_add, hexp_m, pow_add]; ring
      · have hj_deg : J_poly.natDegree < E := by
          have hpow_j : ((X - C α) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by nat_degree
          exact (natDegree_hasseDeriv_le _ _).trans_lt
            ((Nat.sub_le _ _).trans_lt (hpow_j.trans_lt j.isLt))
        have hm_le : (m : ℕ) ≤ M := m.isLt.le
        nat_degree
        nlinarith
    · exact ⟨0, 0, fun h => absurd h hk₁₂⟩
  choose R₄ W₄ hRW₄ using hfull
  have hW₄deg (k₁₂) (hk₁₂ : k₁₂ ∈ Finset.antidiagonal (m : ℕ)) := (hRW₄ k₁₂ hk₁₂).2
  refine ⟨∑ k₁₂ ∈ Finset.antidiagonal (m : ℕ), R₄ k₁₂,
    ∑ k₁₂ ∈ Finset.antidiagonal (m : ℕ), W₄ k₁₂, ?_, by nat_degree⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k₁₂ hk₁₂ => (hRW₄ k₁₂ hk₁₂).1

private theorem artinSchreier_auxPoly_ne_zero {F : Type*} [Field F] [Fintype F]
    {U : Finset F} {α : F} (hα : α ∈ U) {p E d : ℕ}
    (hp_pos : 0 < p) (hE_pos : 0 < E) (hpE : p * E = Fintype.card F)
    {G : F[X]} (hGα : G.eval α ≠ 0) {v : BlockIdx p E d → F} (hv : ∃ i, v i ≠ 0) :
    (∑ e : Fin p, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) *
          (G ^ (p - 1 - (e : ℕ)) * (∏ y ∈ U, (X - C y)) ^ ((e : ℕ) * E)))) ≠ 0 := by
  set Q : F[X] := ∏ y ∈ U, (X - C y)
  intro hP0
  have htaylor0 : taylor α (∑ e : Fin p, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E)))) = 0 := by
    rw [hP0, map_zero]
  obtain ⟨g_Q, htQ, hg0⟩ := exists_taylor_prod_sub_eq_X_mul hα
  change taylor α Q = X * g_Q at htQ
  let V_blk : Fin p → F[X] := fun e => (taylor α G) ^ (p - 1 - (e : ℕ)) * g_Q ^ ((e : ℕ) * E)
  have htaylor_eq : taylor α (∑ e : Fin p, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E)))) =
      ∑ e : Fin p, blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j)) *
        X ^ ((e : ℕ) * E) * V_blk e := by
    simp only [map_sum, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_expand_card,
      V_blk, blockExpand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    rw [htQ, mul_pow X g_Q ((e : ℕ) * E)]; ring
  rw [htaylor_eq] at htaylor0
  have hEq : E ≤ Fintype.card F := (Nat.le_mul_of_pos_left E hp_pos).trans_eq hpE
  have hV0 : ∀ e : Fin p, (V_blk e).coeff 0 ≠ 0 := fun e => by
    simp only [V_blk, coeff_zero_eq_eval_zero, eval_mul, eval_pow]
    have htG0 : (taylor α G).eval 0 ≠ 0 := by
      rwa [← coeff_zero_eq_eval_zero, taylor_coeff_zero]
    exact mul_ne_zero (pow_ne_zero _ htG0)
      (pow_ne_zero _ (by simpa only [coeff_zero_eq_eval_zero] using hg0))
  exact blockExpand_taylor_sum_mul_ne_zero hE_pos hEq hpE.le hv V_blk hV0 htaylor0

private theorem artinSchreier_auxPoly_vanish {F : Type*} [Field F] [Fintype F]
    {p E d M : ℕ} (hMq : M < Fintype.card F) (α : F) (G Q : F[X])
    (v : BlockIdx p E d → F) (R_g W : Fin M → Fin p → Fin E → F[X])
    (hRW : ∀ (m : Fin M) (e : Fin p) (j : Fin E),
      hasseDeriv (m : ℕ) ((X - C α) ^ (j : ℕ) * (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E))) =
        G * R_g m e j + Q ^ ((p - 1) * E - 2 * (m : ℕ)) * W m e j)
    (hv_ker : ∀ m : Fin M,
      ∑ i : BlockIdx p E d, C (v i) * (X ^ (i.deg : ℕ) * W m i.blk i.shift) = 0)
    {x : F} (hGx0 : G.eval x = 0) {m : ℕ} (hm : m < M) :
    (hasseDeriv m (∑ e : Fin p, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E))))).eval x = 0 := by
  let m_fin : Fin M := ⟨m, hm⟩
  have hhd : hasseDeriv m (∑ e : Fin p, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E)))) =
      ∑ e : Fin p, ∑ j : Fin E,
        expand F (Fintype.card F) (fiberBlockPoly v e j) *
          (G * R_g m_fin e j + Q ^ ((p - 1) * E - 2 * m) * W m_fin e j) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hasseDeriv_expand_card_mul (hm.trans hMq), hRW m_fin e j]
  have hsplit : ∀ e : Fin p, ∀ j : Fin E,
      (expand F (Fintype.card F) (fiberBlockPoly v e j) *
        (G * R_g m_fin e j + Q ^ ((p - 1) * E - 2 * m) * W m_fin e j)).eval x =
        (Q.eval x) ^ ((p - 1) * E - 2 * m) *
          ((fiberBlockPoly v e j).eval x * (W m_fin e j).eval x) := fun e j => by
    rw [eval_mul, eval_expand_card, eval_add, eval_mul, hGx0, zero_mul, zero_add,
      eval_mul, eval_pow]
    ring
  rw [hhd, eval_finsetSum]
  simp_rw [eval_finsetSum, hsplit, ← Finset.mul_sum]
  have hinner := eval_sum_fiberBlockPoly_mul_eq_kernel v (W m_fin) (fun _ => (1 : F)) x
  simp only [map_one, one_mul] at hinner
  rw [hinner, hv_ker m_fin, eval_zero, mul_zero]

private theorem artinSchreier_gen_natDegree_le {p n : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [DecidableEq F] [Algebra (ZMod p) F] (u : F → ZMod p) (U : Finset F) (γ_c : F) :
    let Q : F[X] := ∏ y ∈ U, (X - C y)
    let P₀ : F[X] := ∑ y ∈ U, C (algebraMap (ZMod p) F (u y)) * ∏ y' ∈ U.erase y, (X - C y')
    let A_c : F[X] := P₀ - C γ_c * Q
    let G : F[X] := ∑ i ∈ Finset.range n, A_c ^ (p ^ i) * Q ^ (p ^ (n - 1) - p ^ i)
    Q.natDegree = U.card ∧ A_c.natDegree ≤ U.card ∧ G.natDegree ≤ p ^ (n - 1) * U.card := by
  intro Q P₀ A_c G
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hQ_deg : Q.natDegree = U.card := by
    rw [natDegree_prod_of_monic _ _ fun y _ => monic_X_sub_C y]
    simp
  have hA_deg : A_c.natDegree ≤ U.card := by
    nat_degree
    exact Finset.card_erase_le
  have hG_deg : G.natDegree ≤ p ^ (n - 1) * U.card :=
    natDegree_sum_le_of_forall_le _ _ fun i hi => by
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hpi_le : p ^ i ≤ p ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hadd : p ^ i + (p ^ (n - 1) - p ^ i) = p ^ (n - 1) := by omega
      nat_degree
      nlinarith [Nat.mul_le_mul_left (p ^ i) hA_deg]
  exact ⟨hQ_deg, hA_deg, hG_deg⟩

private theorem mul_card_artinSchreier_fiber_le {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (u : F → ZMod p) {U : Finset F} (hU_def : U = Finset.univ.filter fun y => u y ≠ 0)
    {α : F} (hα : α ∈ U) (hn2 : 2 ≤ Module.finrank (ZMod p) F)
    {d M : ℕ} (hM1 : 1 ≤ M)
    (h2M : 2 * M ≤ p ^ (Module.finrank (ZMod p) F - 1))
    (hdim : M * (d + p ^ (Module.finrank (ZMod p) F - 1) + 2 * M * U.card) <
      p * p ^ (Module.finrank (ZMod p) F - 1) * d)
    (c : ZMod p) :
    M * (Finset.univ.filter fun x : F =>
        x ∉ U ∧ ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y = c).card ≤
      (d - 1) * Fintype.card F + (p ^ (Module.finrank (ZMod p) F - 1) - 1) +
        (p - 1) * p ^ (Module.finrank (ZMod p) F - 1) * U.card := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  set n := Module.finrank (ZMod p) F
  set E := p ^ (n - 1)
  let t := U.card
  have hq_eq : Fintype.card F = p ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_zmod]
  have hpE : p * E = Fintype.card F := by
    rw [hq_eq, show E = p ^ (n - 1) from rfl, ← pow_succ', show n - 1 + 1 = n by omega]
  have hE_pos : 0 < E := pow_pos hp_prime.pos _
  have hMq : M < Fintype.card F :=
    (by omega : M < 2 * M).trans_le
      (h2M.trans ((Nat.le_mul_of_pos_left E hp_prime.pos).trans_eq hpE))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : F, Algebra.trace (ZMod p) F x₀ ≠ 0 := by
    by_contra! hall; exact Algebra.trace_ne_zero (ZMod p) F (LinearMap.ext hall)
  let γ_c : F := (c * (Algebra.trace (ZMod p) F x₀)⁻¹) • x₀
  have htr_γ : Algebra.trace (ZMod p) F γ_c = c := by
    simp only [γ_c, LinearMap.map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀]
  let Q : F[X] := ∏ y ∈ U, (X - C y)
  let P₀ : F[X] := ∑ y ∈ U, C (algebraMap (ZMod p) F (u y)) * ∏ y' ∈ U.erase y, (X - C y')
  let G : F[X] := ∑ i ∈ Finset.range n, (P₀ - C γ_c * Q) ^ (p ^ i) * Q ^ (E - p ^ i)
  obtain ⟨hQ_deg, hA_deg, hG_deg⟩ := artinSchreier_gen_natDegree_le (n := n) u U γ_c
  have hG_hd := hasseDeriv_artinSchreier_gen (n := n) h2M hA_deg hQ_deg.le
  choose R_g W hRW using artinSchreier_hasseDeriv_shift_GQ hp2 hE_pos h2M hQ_deg.le hG_hd α
  let Φ : Fin M → BlockIdx p E d → F[X] := fun m i => X ^ (i.deg : ℕ) * W m i.blk i.shift
  have hΦ_deg : ∀ m i, (Φ m i).natDegree < d + E + 2 * M * t := fun m i => by
    have := (hRW m i.blk i.shift).2
    dsimp only [t]
    nat_degree
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_ne_zero_ker_poly ((card_blockIdx p E d).symm ▸ hdim) Φ hΦ_deg
  have huα : u α ≠ 0 := by rw [hU_def] at hα; exact (Finset.mem_filter.mp hα).2
  have hR_deg : ∀ e : Fin p, (G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E)).natDegree ≤
      (p - 1) * E * t := fun e => by
    have he_le : (e : ℕ) ≤ p - 1 := Nat.le_sub_one_of_lt e.isLt
    nat_degree
    dsimp only [E, t]
    nlinarith [Nat.sub_add_cancel he_le]
  exact mul_card_le_fiberBlock_natDegree hE_pos v
    (fun e => G ^ (p - 1 - (e : ℕ)) * Q ^ ((e : ℕ) * E)) hR_deg rfl
    (artinSchreier_auxPoly_ne_zero hα hp_prime.pos hE_pos hpE
      (artinSchreier_gen_eval_alpha u hα huα γ_c hn2) hv_ne)
    (fun x hx m hm => by
      obtain ⟨_, hxU, hxc⟩ := Finset.mem_filter.mp hx
      exact artinSchreier_auxPoly_vanish hMq α G Q v R_g W (fun m e j => (hRW m e j).1) hv_ker
        (artinSchreier_gen_eval_eq_zero u hU_def htr_γ hxU hxc) hm)

private theorem norm_sum_stdAddChar_outside_le_of_fiber_bound {p : ℕ} [Fact p.Prime] {F : Type*}
    [Fintype F] [DecidableEq F] (U : Finset F) (f : F → ZMod p) {B_upper : ℝ}
    (hfiber : ∀ c : ZMod p,
      ((Finset.univ.filter fun x : F => x ∉ U ∧ f x = c).card : ℝ) ≤ B_upper) :
    ‖∑ x ∈ Finset.univ \ U, (ZMod.stdAddChar (f x) : ℂ)‖ ≤
      (p : ℝ) * B_upper - ((Fintype.card F : ℝ) - (U.card : ℝ)) := by
  have hp_prime : p.Prime := Fact.out
  let S_fiber : ZMod p → Finset F := fun c => Finset.univ.filter fun x : F => x ∉ U ∧ f x = c
  have hfib_eq : ∀ c : ZMod p, S_fiber c = (Finset.univ \ U).filter (fun x : F => f x = c) :=
    fun c => by ext x; simp [S_fiber]
  have hsum_outside : (∑ x ∈ Finset.univ \ U, (ZMod.stdAddChar (f x) : ℂ)) =
      ∑ c : ZMod p, ((S_fiber c).card : ℂ) * ZMod.stdAddChar c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hfib_eq c]
    have hconst : ∀ x ∈ S_fiber c, (ZMod.stdAddChar (f x) : ℂ) = ZMod.stdAddChar c := fun x hx => by
      obtain ⟨_, _, hxc⟩ := Finset.mem_filter.mp hx
      exact congrArg ZMod.stdAddChar hxc
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_fibers : (∑ c : ZMod p, ((S_fiber c).card : ℝ)) =
      (Fintype.card F : ℝ) - (U.card : ℝ) := by
    have hnat_sum : (∑ c : ZMod p, (S_fiber c).card) = Fintype.card F - U.card := by
      simp_rw [hfib_eq]
      rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.card_sdiff]
      simp
    have hc : ((∑ c : ZMod p, (S_fiber c).card : ℕ) : ℝ) =
        ((Fintype.card F - U.card : ℕ) : ℝ) := by exact_mod_cast hnat_sum
    push_cast [Finset.card_le_univ U] at hc
    exact hc
  have hchar_zero : ∑ c : ZMod p, ZMod.stdAddChar c = 0 := by
    have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
    exact AddChar.sum_eq_zero_of_ne_one (by
      simpa using (ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hshift : (∑ c : ZMod p, ((S_fiber c).card : ℂ) * ZMod.stdAddChar c) =
      -∑ c : ZMod p, ((B_upper - ((S_fiber c).card : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar c := by
    have hB0 : ∑ c : ZMod p, (B_upper : ℂ) * ZMod.stdAddChar c = 0 := by
      rw [← Finset.mul_sum, hchar_zero, mul_zero]
    calc (∑ c : ZMod p, ((S_fiber c).card : ℂ) * ZMod.stdAddChar c)
        = (∑ c : ZMod p, ((S_fiber c).card : ℂ) * ZMod.stdAddChar c) -
            ∑ c : ZMod p, (B_upper : ℂ) * ZMod.stdAddChar c := by rw [hB0, sub_zero]
      _ = -∑ c : ZMod p, ((B_upper - ((S_fiber c).card : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar c := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ => by push_cast; ring
  rw [hsum_outside, hshift, norm_neg]
  calc ‖∑ c : ZMod p, ((B_upper - ((S_fiber c).card : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar c‖
      ≤ ∑ c : ZMod p, ‖((B_upper - ((S_fiber c).card : ℝ) : ℝ) : ℂ) * ZMod.stdAddChar c‖ :=
        norm_sum_le _ _
    _ = ∑ c : ZMod p, (B_upper - ((S_fiber c).card : ℝ)) :=
        Finset.sum_congr rfl fun c _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hfiber c)),
            ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    _ = (p : ℝ) * B_upper - ∑ c : ZMod p, ((S_fiber c).card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ = (p : ℝ) * B_upper - ((Fintype.card F : ℝ) - (U.card : ℝ)) := by rw [hcard_fibers]

private theorem norm_sum_artinSchreier_small {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (f : F → ZMod p) {t : ℕ} (ht1 : 1 ≤ t)
    (h_small : Module.finrank (ZMod p) F < 2 ∨ Nat.sqrt (Fintype.card F) < 16 * p ^ 3 * t) :
    ‖∑ x : F, (ZMod.stdAddChar (f x) : ℂ)‖ ≤
      16 * (p : ℝ) ^ 3 * (t : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
  have hq_eq : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_zmod]
  have hq_le : Fintype.card F ≤ (16 * p ^ 3 * t) ^ 2 := by
    rcases h_small with hn1 | hlt_sq
    · have hn_pos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
      have hn_eq : Module.finrank (ZMod p) F = 1 := by omega
      rw [hq_eq, hn_eq, pow_one]
      have hp3 : p ≤ 16 * p ^ 3 * t :=
        calc p = 1 * p * 1 := by ring
          _ ≤ 16 * p ^ 3 * t :=
              Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) p)) ht1
      exact hp3.trans (Nat.le_self_pow (by decide) _)
    · have hle : Nat.sqrt (Fintype.card F) + 1 ≤ 16 * p ^ 3 * t := by omega
      exact (Nat.lt_succ_sqrt _).le.trans (by rw [sq]; exact Nat.mul_le_mul hle hle)
  have hnorm_all : ‖∑ x : F, (ZMod.stdAddChar (f x) : ℂ)‖ ≤ (Fintype.card F : ℝ) :=
    (norm_sum_le _ _).trans (by simp [ZMod.stdAddChar_apply, Circle.norm_coe])
  have hq_real : (Fintype.card F : ℝ) ≤
      16 * (p : ℝ) ^ 3 * (t : ℝ) * Real.sqrt (Fintype.card F) := by
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using card_le_mul_sqrt_of_le_sq hq_le
  calc ‖∑ x : F, (ZMod.stdAddChar (f x) : ℂ)‖
      ≤ 16 * (p : ℝ) ^ 3 * (t : ℝ) * Real.sqrt (Fintype.card F) := hnorm_all.trans hq_real
    _ ≤ 16 * (p : ℝ) ^ 3 * (t : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
        nlinarith [show (0 : ℝ) ≤ 16 * (p : ℝ) ^ 3 * (t : ℝ) by positivity]

private theorem card_artinSchreier_fiber_le {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (u : F → ZMod p) {U : Finset F} (hU_def : U = Finset.univ.filter fun y => u y ≠ 0)
    {α : F} (hα : α ∈ U) (hn2 : 2 ≤ Module.finrank (ZMod p) F)
    (hlarge : 16 * p ^ 3 * U.card ≤ Nat.sqrt (Fintype.card F)) (c : ZMod p) :
    ((Finset.univ.filter fun x : F =>
        x ∉ U ∧ ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y = c).card : ℝ) ≤
      (Fintype.card F : ℝ) / (p : ℝ) +
        9 * (p : ℝ) ^ 2 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ht1 : 1 ≤ U.card := Finset.card_pos.mpr ⟨α, hα⟩
  have hq_eq : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_zmod]
  have hpE : p * p ^ (Module.finrank (ZMod p) F - 1) = Fintype.card F := by
    rw [hq_eq, ← pow_succ', show Module.finrank (ZMod p) F - 1 + 1 =
      Module.finrank (ZMod p) F by omega]
  obtain ⟨d, M, hd16, hMd, _, h2M, h2p2d_gt, hpd1, hdim⟩ :=
    exists_artinSchreier_stepanov_dim hp2 ht1 hpE hlarge
  have hdeg_real := artinSchreier_stepanov_deg_bound hp2 ht1 hpE hd16 hMd h2p2d_gt hpd1
  have hnat := mul_card_artinSchreier_fiber_le u hU_def hα hn2 (by omega) h2M hdim c
  have hreal : (M : ℝ) * ((Finset.univ.filter fun x : F =>
      x ∉ U ∧ ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y = c).card : ℝ) ≤
      (((d - 1) * Fintype.card F + (p ^ (Module.finrank (ZMod p) F - 1) - 1) +
        (p - 1) * p ^ (Module.finrank (ZMod p) F - 1) * U.card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact le_of_mul_le_mul_left (hreal.trans hdeg_real) (by exact_mod_cast (by omega : 0 < M))

/-- **Artin–Schreier Stepanov additive character sum bound** [LidlNiederreiter1997]: for every
prime `p`, every finite extension field `F` over `ZMod p`, and every nonzero weight vector
`u : F → ZMod p`,
`‖∑ x : F, ω ^ (∑ y : F, Tr((x - y)⁻¹) * u y)‖ ≤ 16 * p ^ 3 * wt(u) * (√|F| + 1)`. -/
theorem norm_sum_stdAddChar_trace_inv_sub_le {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F]
    (u : F → ZMod p) (hu : 1 ≤ hammingNorm u) :
    ‖∑ x : F, (ZMod.stdAddChar
        (∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y) : ℂ)‖ ≤
      16 * (p : ℝ) ^ 3 * (hammingNorm u : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  let U := Finset.univ.filter fun y : F => u y ≠ 0
  have hU_card : U.card = hammingNorm u := rfl
  let f : F → ZMod p := fun x => ∑ y : F, Algebra.trace (ZMod p) F ((x - y)⁻¹) * u y
  by_cases h_small : Module.finrank (ZMod p) F < 2 ∨
      Nat.sqrt (Fintype.card F) < 16 * p ^ 3 * U.card
  · exact hU_card ▸ norm_sum_artinSchreier_small f (hU_card.symm ▸ hu) h_small
  · push Not at h_small
    obtain ⟨hn2, hlarge⟩ := h_small
    obtain ⟨α, hα⟩ : U.Nonempty := Finset.card_pos.mp (hU_card.symm ▸ hu)
    have hnorm_out : ‖∑ x ∈ Finset.univ \ U, (ZMod.stdAddChar (f x) : ℂ)‖ ≤
        9 * (p : ℝ) ^ 3 * (U.card : ℝ) * Real.sqrt (Fintype.card F) + (U.card : ℝ) := by
      refine (norm_sum_stdAddChar_outside_le_of_fiber_bound U f
        (card_artinSchreier_fiber_le u rfl hα hn2 hlarge)).trans_eq ?_
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      field_simp
      ring
    have hsplit_all : (∑ x : F, (ZMod.stdAddChar (f x) : ℂ)) =
        (∑ x ∈ U, (ZMod.stdAddChar (f x) : ℂ)) +
          (∑ x ∈ Finset.univ \ U, (ZMod.stdAddChar (f x) : ℂ)) := by
      conv_lhs => rw [show (Finset.univ : Finset F) = U ∪ (Finset.univ \ U) by ext x; simp]
      exact Finset.sum_union disjoint_sdiff_self_right
    have hnorm_U : ‖∑ x ∈ U, (ZMod.stdAddChar (f x) : ℂ)‖ ≤ (U.card : ℝ) :=
      (norm_sum_le U _).trans (by simp [ZMod.stdAddChar_apply, Circle.norm_coe])
    have hp3_ge : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      have hnat : 8 ≤ p ^ 3 := (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_left hp2 3
      exact_mod_cast hnat
    calc ‖∑ x : F, (ZMod.stdAddChar (f x) : ℂ)‖
        ≤ ‖∑ x ∈ U, (ZMod.stdAddChar (f x) : ℂ)‖ +
            ‖∑ x ∈ Finset.univ \ U, (ZMod.stdAddChar (f x) : ℂ)‖ :=
          hsplit_all ▸ norm_add_le _ _
      _ ≤ (U.card : ℝ) +
            (9 * (p : ℝ) ^ 3 * (U.card : ℝ) * Real.sqrt (Fintype.card F) + (U.card : ℝ)) :=
          add_le_add hnorm_U hnorm_out
      _ ≤ 16 * (p : ℝ) ^ 3 * (hammingNorm u : ℝ) * (Real.sqrt (Fintype.card F) + 1) := by
          rw [hU_card]
          have h1 : (0 : ℝ) ≤ (p : ℝ) ^ 3 * (hammingNorm u : ℝ) * Real.sqrt (Fintype.card F) := by
            positivity
          have h2 : (2 : ℝ) * (hammingNorm u : ℝ) ≤ 16 * (p : ℝ) ^ 3 * (hammingNorm u : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          linarith

end FiniteField

end
