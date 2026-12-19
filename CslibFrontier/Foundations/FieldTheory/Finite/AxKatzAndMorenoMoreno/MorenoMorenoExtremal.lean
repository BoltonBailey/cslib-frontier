/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.PWeightDegree
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.Nat.DigitSum
import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.Divisibility
import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.Internal
import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.KatzExtremal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Ring

/-!
# Unit-Exact Moreno–Moreno Extremals and Bidirectional Katz vs. Moreno–Moreno Separations

Constructs `p`-linearized coordinate-projection extremals attaining the exact `p`-adic valuation of
Moreno–Moreno's theorem (1995) over every finite field `F` (`|F| = p ^ f`), together with explicit
Frobenius diagonal forms and extension-field quadratic norm forms certifying strict bidirectional
incomparability between Ax–Katz and Moreno–Moreno, strictly without `Real` or `p`-adic completion
imports.

## Main results

* `Cslib.FieldTheory.Finite.exists_common_zeros_exact_morenoMoreno_valuation`: unit-exact
  `p`-linearized extremal attaining Moreno–Moreno's `p`-adic valuation over every finite field.
* `Cslib.FieldTheory.Finite.exists_frobenius_morenoMoreno_beats_katz`: Frobenius diagonal forms
  where Moreno–Moreno strictly beats Ax–Katz.
* `Cslib.FieldTheory.Finite.exists_norm_katz_beats_morenoMoreno`: extension-field quadratic norm
  forms where Ax–Katz strictly beats Moreno–Moreno (`f ≥ 2`).

## References

* J. Ax, *Zeroes of polynomials over finite fields*, Amer. J. Math. 86 (1964), 255–261.
* N. M. Katz, *On a theorem of Ax*, Amer. J. Math. 93 (1971), 485–499.
* O. Moreno and C. J. Moreno, *Improvements of the Chevalley–Warning and the Ax–Katz theorems*,
  Amer. J. Math. 117 (1995), 241–244.
-/

assert_not_exists Real

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

universe u

section MorenoMorenoExtremalHelpers

private theorem pWeightDegree_map_ringEquiv {F K : Type*} [CommSemiring F]
    [CommSemiring K] (e : F ≃+* K) (p : ℕ) {σ : Type*} (P : MvPolynomial σ F) :
    pWeightDegree p (P.map e.toRingHom) = pWeightDegree p P := by
  classical
  simp only [pWeightDegree,
    MvPolynomial.support_map_of_injective (f := e.toRingHom) P e.injective]

@[local simp]
private theorem pWeightDegree_C_eq_zero {σ R : Type*} [CommSemiring R] (p : ℕ) (c : R) :
    pWeightDegree p (C c : MvPolynomial σ R) = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun m hm => by
    have hm0 : m = 0 := by
      by_contra h
      exact MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_C, h])
    simp [hm0, frobeniusPWeight]

private theorem pWeightDegree_finset_sum_le {ι σ R : Type*} [CommSemiring R] (p B : ℕ)
    (s : Finset ι) (g : ι → MvPolynomial σ R) (hg : ∀ i ∈ s, pWeightDegree p (g i) ≤ B) :
    pWeightDegree p (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pWeightDegree]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (pWeightDegree_add_le p _ _).trans
      (Nat.max_le.mpr ⟨hg a (mem_insert_self a s), ih fun i hi => hg i (mem_insert_of_mem hi)⟩)

private theorem pWeightDegree_pow_le {σ R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (P : MvPolynomial σ R) :
    ∀ k : ℕ, pWeightDegree p (P ^ k) ≤ k * pWeightDegree p P
  | 0 => by rw [pow_zero, zero_mul, ← C_1, pWeightDegree_C_eq_zero]
  | k + 1 => by
    rw [pow_succ', add_mul, one_mul, add_comm (k * pWeightDegree p P)]
    exact (pWeightDegree_mul_le hp.two_le P (P ^ k)).trans
      (Nat.add_le_add_left (pWeightDegree_pow_le hp P k) _)

private theorem pWeightDegree_finset_prod_le {ι σ R : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) (s : Finset ι) (g : ι → MvPolynomial σ R) (b : ι → ℕ)
    (hb : ∀ i ∈ s, pWeightDegree p (g i) ≤ b i) :
    pWeightDegree p (∏ i ∈ s, g i) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, ← C_1, pWeightDegree_C_eq_zero]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (pWeightDegree_mul_le hp.two_le _ _).trans
      (Nat.add_le_add (hb a (mem_insert_self a s)) (ih fun i hi => hb i (mem_insert_of_mem hi)))

/-- Build `p`-linearized coordinate polynomials of `pWeightDegree ≤ 1` realizing the `ZMod p`-basis
coordinates `x ↦ algebraMap (ZMod p) K (b.repr x j)` on `K = GaloisField p f`. -/
private theorem exists_linearized_coord_polys (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f)
    [CharP (GaloisField p f) p]
    (b : Module.Basis (Fin f) (ZMod p) (GaloisField p f)) :
    ∃ c_coord : Fin f → Fin f → GaloisField p f,
      ∀ (j : Fin f) (x : GaloisField p f),
        (∑ ℓ : Fin f, c_coord j ℓ * x ^ (p ^ ℓ.val)) =
          algebraMap (ZMod p) (GaloisField p f) (b.repr x j) := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  have hcard_K : Fintype.card K = p ^ f :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card p f (by omega))
  let ev (c : Fin f → K) : Fin f → K := fun m => ∑ ℓ : Fin f, c ℓ * (b m) ^ (p ^ ℓ.val)
  have hev_lin (c : Fin f → K) (x : K) :
      (∑ ℓ : Fin f, c ℓ * x ^ (p ^ ℓ.val)) =
        ∑ m : Fin f, algebraMap (ZMod p) K (b.repr x m) * ev c m := by
    conv_lhs => rw [← b.sum_repr x]
    have hpow_sum (ℓ : Fin f) :
        (∑ m : Fin f, b.repr x m • b m) ^ (p ^ ℓ.val) =
          ∑ m : Fin f, algebraMap (ZMod p) K (b.repr x m) * (b m) ^ (p ^ ℓ.val) := by
      rw [← iterateFrobenius_def (R := K) p ℓ.val, map_sum]
      exact Finset.sum_congr rfl fun m _ => by
        rw [Algebra.smul_def, map_mul, iterateFrobenius_def, iterateFrobenius_def, ← map_pow,
          ZMod.pow_card_pow]
    simp_rw [hpow_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => by
      dsimp only [ev]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hev_bij : Function.Bijective ev := by
    refine Finite.injective_iff_bijective.mp fun c₁ c₂ h => ?_
    let d_c : Fin f → K := fun ℓ => c₁ ℓ - c₂ ℓ
    have hd_all (x : K) : (∑ ℓ : Fin f, d_c ℓ * x ^ (p ^ ℓ.val)) = 0 := by
      simpa only [d_c, sub_mul, Finset.sum_sub_distrib] using
        sub_eq_zero.mpr ((hev_lin c₁ x).trans (h ▸ (hev_lin c₂ x).symm))
    let g : Polynomial K := ∑ ℓ : Fin f, Polynomial.C (d_c ℓ) * Polynomial.X ^ (p ^ ℓ.val)
    have hg0 : g = 0 := by
      by_contra hg_ne
      have hdeg_le : g.natDegree ≤ p ^ (f - 1) :=
        Polynomial.natDegree_sum_le_of_forall_le univ _ fun ℓ _ =>
          (Polynomial.natDegree_C_mul_X_pow_le (d_c ℓ) (p ^ ℓ.val)).trans
            (Nat.pow_le_pow_right hp.pos (by omega : ℓ.val ≤ f - 1))
      have hdeg_lt : g.natDegree < Fintype.card K :=
        hcard_K ▸ hdeg_le.trans_lt (Nat.pow_lt_pow_right hp.one_lt (by omega : f - 1 < f))
      have hcard_le := Polynomial.card_filter_eval_eq_zero_le hg_ne univ
      rw [show (univ.filter fun x : K => g.eval x = 0) = univ by
        ext x
        simp only [mem_filter, mem_univ, true_and, iff_true, g, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact hd_all x, card_univ] at hcard_le
      omega
    funext ℓ
    have hcoeff : g.coeff (p ^ ℓ.val) = d_c ℓ := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ℓ
        (fun ℓ' _ hne => ite_eq_right fun hpeq =>
          hne (Fin.ext (Nat.pow_right_injective hp.two_le hpeq)).symm)
        (fun hnot => absurd (mem_univ ℓ) hnot), ite_eq_left rfl]
    rw [hg0, Polynomial.coeff_zero] at hcoeff
    exact sub_eq_zero.mp hcoeff.symm
  have hcoord (j : Fin f) : ∃ c : Fin f → K,
      ∀ x : K, (∑ ℓ : Fin f, c ℓ * x ^ (p ^ ℓ.val)) = algebraMap (ZMod p) K (b.repr x j) := by
    obtain ⟨c, hc⟩ := hev_bij.surjective (fun m => if m = j then 1 else 0)
    exact ⟨c, fun x => by
      rw [hev_lin c x, hc]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]⟩
  choose c_coord hc_coord using hcoord
  exact ⟨c_coord, hc_coord⟩

private theorem pack_basis_system {p f n r : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    [CharP (GaloisField p f) p]
    (b : Module.Basis (Fin f) (ZMod p) (GaloisField p f))
    (Q : Fin (r * f) → MvPolynomial (Fin (n * f)) (ZMod p)) (w : Fin r → ℕ)
    (hQ_deg : ∀ ik : Fin (r * f), (Q ik).totalDegree ≤ w (finProdFinEquiv.symm ik).fst) :
    ∃ P_K : Fin r → MvPolynomial (Fin n) (GaloisField p f),
      (∀ i : Fin r, pWeightDegree p (P_K i) ≤ w i) ∧
      Set.ncard {x : Fin n → GaloisField p f | ∀ i : Fin r, eval x (P_K i) = 0} =
        Set.ncard {y : Fin (n * f) → ZMod p | ∀ ik : Fin (r * f), eval y (Q ik) = 0} := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨c_coord, hc_coord⟩ := exists_linearized_coord_polys p f hf b
  let LPoly (v : Fin n) (j : Fin f) : MvPolynomial (Fin n) K :=
    ∑ ℓ : Fin f, C (c_coord j ℓ) * (X v) ^ (p ^ ℓ.val)
  have hL_wt (v : Fin n) (j : Fin f) : pWeightDegree p (LPoly v j) ≤ 1 :=
    pWeightDegree_finset_sum_le p 1 univ _ fun ℓ _ =>
      (pWeightDegree_mul_le hp.two_le _ _).trans <| by
        simp [pWeightDegree_X_pow_prime_pow hp.two_le v ℓ.val]
  let g_sub (vj : Fin (n * f)) : MvPolynomial (Fin n) K :=
    LPoly (finProdFinEquiv.symm vj).fst (finProdFinEquiv.symm vj).snd
  let substQ (ik : Fin (r * f)) : MvPolynomial (Fin n) K :=
    ∑ m ∈ (Q ik).support,
      C (algebraMap (ZMod p) K ((Q ik).coeff m)) * ∏ vj ∈ m.support, (g_sub vj) ^ (m vj)
  have hsubst_wt (ik : Fin (r * f)) :
      pWeightDegree p (substQ ik) ≤ w (finProdFinEquiv.symm ik).fst :=
    pWeightDegree_finset_sum_le p _ (Q ik).support _ fun m hm =>
      (pWeightDegree_mul_le hp.two_le _ _).trans <| by
        rw [pWeightDegree_C_eq_zero, zero_add]
        exact (pWeightDegree_finset_prod_le hp m.support _ (fun vj => m vj) fun vj _ =>
          (pWeightDegree_pow_le hp (g_sub vj) (m vj)).trans <|
            (Nat.mul_le_mul_left (m vj) (hL_wt _ _)).trans (Nat.mul_one _).le).trans
          ((MvPolynomial.le_totalDegree hm).trans (hQ_deg ik))
  let yEquiv : (Fin n → K) ≃ (Fin (n * f) → ZMod p) :=
    (Equiv.arrowCongr (Equiv.refl (Fin n)) b.equivFun.toEquiv).trans
      ((Equiv.curry (Fin n) (Fin f) (ZMod p)).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod p))))
  have hsubst_eval (x : Fin n → K) (ik : Fin (r * f)) :
      eval x (substQ ik) = algebraMap (ZMod p) K (eval (yEquiv x) (Q ik)) := by
    dsimp only [substQ]
    rw [map_sum]
    conv_rhs => rw [(Q ik).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, eval_C, map_prod, MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    exact congrArg _ <| Finset.prod_congr rfl fun vj _ => by
      rw [map_pow, map_pow]
      congr 1
      simp only [g_sub, LPoly, map_sum, map_mul, eval_C, map_pow, eval_X, hc_coord]
      rfl
  let P_K (i : Fin r) : MvPolynomial (Fin n) K :=
    ∑ k : Fin f, C (b k) * substQ (finProdFinEquiv (i, k))
  refine ⟨P_K, fun i => pWeightDegree_finset_sum_le p (w i) univ _ fun k _ =>
      (pWeightDegree_mul_le hp.two_le _ _).trans <| by
        rw [pWeightDegree_C_eq_zero, zero_add]
        simpa only [Equiv.symm_apply_apply] using hsubst_wt (finProdFinEquiv (i, k)),
    ncard_setOf_congr_equiv yEquiv fun x => ?_⟩
  have heval_PK (i : Fin r) :
      eval x (P_K i) = 0 ↔ ∀ k : Fin f, eval (yEquiv x) (Q (finProdFinEquiv (i, k))) = 0 := by
    have hsum_eq_b : eval x (P_K i) =
        ∑ k : Fin f, eval (yEquiv x) (Q (finProdFinEquiv (i, k))) • b k :=
      (map_sum _ _ _).trans <| Finset.sum_congr rfl fun k _ => by
        rw [map_mul, eval_C, hsubst_eval, Algebra.smul_def, mul_comm]
    rw [hsum_eq_b]
    refine ⟨fun h0 k => ?_, fun hall => Finset.sum_eq_zero fun k _ => by rw [hall k, zero_smul]⟩
    simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply] using
      congrArg (fun u => b.repr u k) h0
  refine ⟨fun hx ik => ?_, fun hy i => (heval_PK i).mpr fun k => hy _⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective ik
  exact (heval_PK i).mp (hx i) k

end MorenoMorenoExtremalHelpers

/-! ### Unit-exact Moreno–Moreno optimality and bidirectional separations -/

/-- **Unit-exact optimality of Moreno–Moreno's theorem (1995):** for every finite field `F` of
cardinality `p ^ f`, every `n : ℕ`, every `r ≥ 1`, and every positive `p`-weight tuple
`w : Fin r → ℕ`, there exists a system `P` with `pWeightDegree p (P i) ≤ w i`, nonempty zero set,
and exact `p`-adic valuation `μ = (f * (n - ∑ i, w i) + W - 1) / W` (`p ^ μ ∣ #Z` and
`¬ p ^ (μ + 1) ∣ #Z`). In particular, `p ^ μ` cannot be strengthened to `q ^ ⌈(n - ∑ w i) / W⌉`
over any non-prime finite field `F` (`f ≥ 2`). -/
theorem exists_common_zeros_exact_morenoMoreno_valuation (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f)
    (n r : ℕ) (hr : 1 ≤ r) (w : Fin r → ℕ) (hw : ∀ i : Fin r, 1 ≤ w i) :
    let W := univ.sup w
    let μ := (f * (n - ∑ i : Fin r, w i) + W - 1) / W
    ∃ P : Fin r → MvPolynomial (Fin n) F,
      (∀ i : Fin r, pWeightDegree p (P i) ≤ w i) ∧
      1 ≤ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      p ^ μ ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      ¬ p ^ (μ + 1) ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  dsimp only
  have hf : 1 ≤ f := Nat.pos_of_ne_zero fun hf0 =>
    Fintype.one_lt_card.ne' (by simpa [hf0] using hcard)
  have : CharP F p := charP_of_card_eq_prime_pow hcard
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := galoisFieldRingEquiv F hcard
  have : CharP K p := ⟨fun m => by
    rw [← map_natCast e, map_eq_zero_iff e e.injective, CharP.cast_eq_zero_iff F p m]⟩
  set W := univ.sup w
  set μ := (f * (n - ∑ i : Fin r, w i) + W - 1) / W
  let b : Module.Basis (Fin f) (ZMod p) K :=
    (Module.finBasis (ZMod p) K).reindex (finCongr (GaloisField.finrank p (by omega)))
  let d' : Fin (r * f) → ℕ := fun ik => w (finProdFinEquiv.symm ik).fst
  obtain ⟨Q, hQ_deg, hQ_pos, hQ_dvd, hQ_ndvd⟩ :=
    exists_common_zeros_exact_katz_valuation (ZMod p) (n * f) (r * f) (Nat.mul_le_mul hr hf) d'
      (fun ik => hw _)
  have hsup_eq : univ.sup d' = W := le_antisymm
    (Finset.sup_le fun ik _ => Finset.le_sup (f := w) (mem_univ (finProdFinEquiv.symm ik).fst))
    (Finset.sup_le fun i _ => by
      have h1 : w i = d' (finProdFinEquiv (i, ⟨0, hf⟩)) := by
        dsimp only [d']
        rw [Equiv.symm_apply_apply]
      exact h1 ▸ Finset.le_sup (f := d') (mem_univ _))
  have hsum_eq : ∑ ik : Fin (r * f), d' ik = f * ∑ i : Fin r, w i := by
    dsimp only [d']
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun p_ik : Fin r × Fin f => w p_ik.fst),
      Fintype.sum_prod_type]
    simp only [sum_const, card_fin, smul_eq_mul, ← Finset.mul_sum]
  have hμ_match : (n * f - ∑ ik : Fin (r * f), d' ik + univ.sup d' - 1) / univ.sup d' = μ := by
    rw [hsup_eq, hsum_eq, mul_comm n f, ← Nat.mul_sub_left_distrib]
  rw [ZMod.card p, hμ_match] at hQ_dvd hQ_ndvd
  obtain ⟨P_K, hPK_wt, hPK_ncard⟩ := pack_basis_system hf b Q w hQ_deg
  refine ⟨fun i => (P_K i).map e.symm.toRingHom,
    fun i => (pWeightDegree_map_ringEquiv e.symm p (P_K i)).le.trans (hPK_wt i), ?_⟩
  dsimp only
  rw [← common_zeros_congr_ringEquiv e.symm P_K, hPK_ncard]
  exact ⟨hQ_pos, hQ_dvd, hQ_ndvd⟩

/-- **Bidirectional strict separation (Moreno–Moreno strictly beats Ax–Katz):** for every finite
field `F` (`|F| = p ^ f`), every `n ≥ 2`, and every `a` with `n ≤ p ^ a`, the Frobenius diagonal
polynomial `∑ v, X v ^ (p ^ a)` has `totalDegree = p ^ a` (so Ax–Katz yields the trivial exponent
`0`) and `pWeightDegree = 1`, while its zero set has exact cardinality `|F| ^ (n - 1)` (matching
Moreno–Moreno's divisibility `p ^ (f * (n - 1)) ∣ #Z`). -/
theorem exists_frobenius_morenoMoreno_beats_katz (F : Type u) [Field F] [Fintype F]
    {p f n a : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hn : 2 ≤ n) (ha : n ≤ p ^ a) :
    ∃ P : MvPolynomial (Fin n) F,
      P.totalDegree = p ^ a ∧
      pWeightDegree p P = 1 ∧
      (n + P.totalDegree - 1) / P.totalDegree - 1 = 0 ∧
      Set.ncard {x : Fin n → F | eval x P = 0} = Fintype.card F ^ (n - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_card_eq_prime_pow hcard
  let P : MvPolynomial (Fin n) F := ∑ v : Fin n, (X v : MvPolynomial (Fin n) F) ^ (p ^ a)
  let v₀ : Fin n := ⟨0, by omega⟩
  let m₀ : Fin n →₀ ℕ := Finsupp.single v₀ (p ^ a)
  have hm₀_mem : m₀ ∈ P.support := MvPolynomial.mem_support_iff.mpr <| by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single v₀ (fun v _ hv => by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        refine ite_eq_right fun h_eq => hv ?_
        have hval := Finsupp.ext_iff.mp h_eq v
        simp only [m₀, Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right hv] at hval
        omega) (fun hnot => absurd (mem_univ v₀) hnot)]
    simp [m₀, MvPolynomial.X_pow_eq_monomial]
  have hdeg : P.totalDegree = p ^ a := le_antisymm
    (MvPolynomial.totalDegree_finsetSum_le fun v _ => by rw [MvPolynomial.totalDegree_X_pow])
    (by simpa [m₀] using MvPolynomial.le_totalDegree hm₀_mem)
  have hwt : pWeightDegree p P = 1 := le_antisymm
    (pWeightDegree_finset_sum_le p 1 univ _ fun v _ =>
      (pWeightDegree_X_pow_prime_pow hp.two_le v a).le)
    ((by rw [frobeniusPWeight, Finsupp.sum_single_index (by simp)]
         exact Nat.sum_digits_pow hp.pos a : frobeniusPWeight p m₀ = 1) ▸
      Finset.le_sup (f := frobeniusPWeight p) hm₀_mem)
  have hkatz0 : (n + P.totalDegree - 1) / P.totalDegree - 1 = 0 := by
    have hle1 : (n + p ^ a - 1) / p ^ a ≤ 1 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p ^ a)).mpr (by omega)
    rw [hdeg]
    omega
  have hbij_pow : Function.Bijective (fun c : F => c ^ (p ^ a)) :=
    Finite.injective_iff_bijective.mp fun c₁ c₂ hc =>
      (iterateFrobenius F p a).injective (by simpa only [iterateFrobenius_def] using hc)
  let epow : F ≃ F := Equiv.ofBijective (fun c : F => c ^ (p ^ a)) hbij_pow
  have hepow (c : F) : epow c = c ^ (p ^ a) := rfl
  have hncard : Set.ncard {x : Fin n → F | eval x P = 0} = Fintype.card F ^ (n - 1) := by
    have hn_eq : (n - 1) + 1 = n := by omega
    have hshift : Set.ncard {x : Fin n → F | eval x P = 0} =
        Set.ncard {x : Fin ((n - 1) + 1) → F | ∑ v : Fin ((n - 1) + 1), x v ^ (p ^ a) = 0} :=
      ncard_setOf_congr_equiv (Equiv.arrowCongr (finCongr hn_eq).symm (Equiv.refl F)) fun x => by
        simp only [P, map_sum, map_pow, eval_X, Equiv.arrowCongr_apply, Equiv.refl_apply,
          Equiv.symm_symm, Function.comp_apply]
        rw [(finCongr hn_eq).sum_comp (fun v : Fin n => x v ^ p ^ a)]
    have hbij : Set.ncard {x : Fin ((n - 1) + 1) → F |
          ∑ v : Fin ((n - 1) + 1), x v ^ (p ^ a) = 0} =
        Set.ncard (Set.univ : Set (Fin (n - 1) → F)) := by
      refine Set.ncard_congr (fun x _ j => x j.succ) (fun _ _ => Set.mem_univ _)
        (fun x₁ x₂ hx₁ hx₂ h => ?_) (fun y _ => ?_)
      · rw [Set.mem_ofPred_eq, Fin.sum_univ_succ] at hx₁ hx₂
        have h0 : x₁ 0 = x₂ 0 := epow.injective <| by
          simp only [hepow]
          have htail : ∑ i : Fin (n - 1), x₁ i.succ ^ p ^ a =
              ∑ i : Fin (n - 1), x₂ i.succ ^ p ^ a :=
            Finset.sum_congr rfl fun i _ => congrArg (· ^ p ^ a) (congrFun h i)
          linear_combination hx₁ - hx₂ - htail
        exact funext (Fin.cases h0 fun i => congrFun h i)
      · refine ⟨Fin.cases (epow.symm (-∑ j : Fin (n - 1), y j ^ (p ^ a))) y, ?_,
          funext fun _ => Fin.cases_succ _⟩
        rw [Set.mem_ofPred_eq, Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, ← hepow, epow.apply_symm_apply, neg_add_cancel]
    rw [hshift, hbij, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  exact ⟨P, hdeg, hwt, hkatz0, hncard⟩

/-- **Bidirectional strict separation (Ax–Katz strictly beats Moreno–Moreno over every extension
field `f ≥ 2`):** for every finite field `F` with `|F| = p ^ f` and `2 ≤ f`, there exists a
homogeneous quadratic norm form `P : MvPolynomial (Fin 3) F` with `totalDegree = 2` and
`pWeightDegree p P = 2` whose exact zero count is `p ^ f` (matching Ax–Katz's `v_p ≥ f`, strictly
exceeding Moreno–Moreno's `(f + 1) / 2 < f`). -/
theorem exists_norm_katz_beats_morenoMoreno (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hf : 2 ≤ f) :
    ∃ P : MvPolynomial (Fin 3) F,
      P.totalDegree = 2 ∧
      pWeightDegree p P = 2 ∧
      (f * (3 - 2) + 2 - 1) / 2 < f ∧
      Set.ncard {x : Fin 3 → F | eval x P = 0} = p ^ f := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := galoisFieldRingEquiv F hcard
  obtain ⟨N_2, hN2_deg, hN2_zero, _⟩ :=
    exists_normPoly_galoisField p f 2 (by omega) (by omega)
  let P_K : MvPolynomial (Fin 3) K := MvPolynomial.rename (Fin.castAdd 1) N_2
  let P : MvPolynomial (Fin 3) F := P_K.map e.symm.toRingHom
  have hdeg_le2 : P.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_map_le _ _).trans
      ((MvPolynomial.totalDegree_rename_le _ _).trans hN2_deg)
  have hncard : Set.ncard {x : Fin 3 → F | eval x P = 0} = p ^ f := by
    have hcongr := common_zeros_congr_ringEquiv e.symm (fun _ : Fin 1 => P_K)
    have hcast := ncard_common_zeros_castAdd (k := 1) (fun _ : Fin 1 => N_2)
    simp only [Fin.forall_fin_one, pow_one] at hcongr hcast
    rw [← hcongr, hcast, (Fintype.card_congr e.toEquiv).symm.trans hcard,
      ncard_setOf_eq_one hN2_zero, mul_one]
  have hwt_ge2 : 2 ≤ pWeightDegree p P := by
    by_contra hlt2
    have hdvd := prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F hcard
      (n := 3) (r := 1) (W := 1) le_rfl (fun _ => P) (fun _ => 1)
      (fun _ => by omega) (fun _ => le_rfl)
    simp only [Fin.forall_fin_one, hncard, sum_const, card_fin, smul_eq_mul, mul_one,
      Nat.add_sub_cancel, Nat.div_one] at hdvd
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hwt_le_deg : pWeightDegree p P ≤ P.totalDegree := pWeightDegree_le_totalDegree hp.two_le P
  exact ⟨P, by omega, by omega, by omega, hncard⟩

end Cslib.FieldTheory.Finite
