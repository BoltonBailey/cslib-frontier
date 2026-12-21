/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unimodal Layer-Cake Lemma and Product-Binomial Diagonal-Peak Bounds

Elementary finite-combinatorics inequalities used to bound diagonal-chain block restrictions of
real-weight threshold gates without wire-count overhead.

## Main definitions

- `IsUnimodalOn`: unimodality of a real sequence `μ : ℕ → ℝ` on a discrete interval `[L, R]`.
- `binomP1`: one-dimensional symmetric Binomial PMF on `ℓ - 1` trials, zero outside `[0, ℓ - 1]`.
- `binomProd`: product of `k` independent copies of `binomP1 ℓ`.
- `diagBases`: base vectors in `{0, ..., ℓ - 1}^k` with at least one zero coordinate.
- `diagMaxCoord`: maximum coordinate of a diagonal base vector `d : Fin k → Fin ℓ`.
- `diagLen`: length `(ℓ - 1) - diagMaxCoord d` of the diagonal ray starting at `d`.
- `diagWeight`: product Binomial PMF evaluated at step `t` along diagonal `d`.
- `diagPeak`: maximum value of `diagWeight k ℓ d` along diagonal `d`.
- `diagPeakSum`: sum of diagonal peaks `∑ d ∈ diagBases k ℓ, diagPeak k ℓ d`.

## Main results

- `sum_mul_le_of_subinterval_le`: finite unimodal layer-cake inequality lifting uniform
  subinterval bounds to unimodal weighted sums.
- `isUnimodalOn_of_logConcave`: positive log-concave sequences on `[L, R]` are unimodal.
- `two_mul_peak_eq_endpoints_add_sum_abs_diff`: exact unimodal peak-to-variation identity.
- `two_mul_diagPeakSum_eq_tv`: exact identity equating `2 * diagPeakSum k ℓ` to the
  `ℓ₁` total variation of `binomProd k ℓ` along the all-ones shift.
- `diagPeakSum_sq_le`: closed-form Cauchy–Schwarz upper bound
  `(diagPeakSum k ℓ) ^ 2 ≤ ((1 + 1 / ℓ) ^ k - (1 - 1 / ℓ) ^ k) / 2`.
- `diagPeakSum_le_two_sqrt`: universal bound `diagPeakSum k ℓ ≤ 2 * √(k / ℓ)` for all
  `0 < k` and `0 < ℓ`.

## References

* [P. Erdős, *On a lemma of Littlewood and Offord*][Erdos1945]
* [D. M. Kane and R. Williams, *Super-Linear Gate and Super-Quadratic Wire Lower Bounds for
  Depth-Two and Depth-Three Threshold Circuits*][KaneWilliams2016]
-/

set_option autoImplicit false

namespace Cslib.Combinatorics.UnimodalLayerCake

open scoped BigOperators

section UnimodalSequences

/-- A real sequence `μ : ℕ → ℝ` is unimodal on `Finset.Icc L R` if every intermediate value
is at least the minimum of any two flanking values. -/
@[expose] public def IsUnimodalOn (μ : ℕ → ℝ) (L R : ℕ) : Prop :=
  ∀ i j k, L ≤ i → i ≤ j → j ≤ k → k ≤ R → min (μ i) (μ k) ≤ μ j

/-- **Unimodal Layer-Cake Lemma** (finite-sum induction on `R - L`):
if `μ` is nonnegative, unimodal on `[L, R]`, and bounded by `M`, and `f, g` satisfy a uniform
subinterval bound `∑_{t ∈ [a, b]} f t ≤ C + D * ∑_{t ∈ [a, b]} g t` with `0 ≤ C`, then
`∑_{t ∈ [L, R]} μ t * f t ≤ C * M + D * ∑_{t ∈ [L, R]} μ t * g t`. -/
public theorem sum_mul_le_of_subinterval_le {f g : ℕ → ℝ} {C D : ℝ}
    (hC : 0 ≤ C) :
    ∀ (d L R : ℕ), R - L = d → L ≤ R →
      ∀ (μ : ℕ → ℝ) (M : ℝ),
        (∀ t ∈ Finset.Icc L R, 0 ≤ μ t) →
        IsUnimodalOn μ L R →
        (∀ t ∈ Finset.Icc L R, μ t ≤ M) →
        (∀ a b, L ≤ a → a ≤ b → b ≤ R →
          ∑ t ∈ Finset.Icc a b, f t ≤ C + D * ∑ t ∈ Finset.Icc a b, g t) →
        ∑ t ∈ Finset.Icc L R, μ t * f t ≤ C * M + D * ∑ t ∈ Finset.Icc L R, μ t * g t := by
  intro d
  induction d with
  | zero =>
      intro L R hd hLR μ M hnonneg _ hM hsub
      have hRL : R = L := by omega
      subst R
      have hL : L ∈ Finset.Icc L L := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
      simp only [Finset.Icc_self, Finset.sum_singleton]
      nlinarith [hnonneg L hL, hM L hL,
        show f L ≤ C + D * g L by simpa using hsub L L le_rfl le_rfl le_rfl]
  | succ d ih =>
      intro L R hd hLR μ M hnonneg huni hM hsub
      let m : ℝ := min (μ L) (μ R)
      have hm_nn : 0 ≤ m :=
        le_min (hnonneg L (Finset.left_mem_Icc.mpr hLR))
          (hnonneg R (Finset.right_mem_Icc.mpr hLR))
      have hm_le : ∀ t ∈ Finset.Icc L R, m ≤ μ t := fun t ht =>
        huni L t R le_rfl (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 le_rfl
      let μ' : ℕ → ℝ := fun t => μ t - m
      have hdecomp (h : ℕ → ℝ) :
          ∑ t ∈ Finset.Icc L R, μ t * h t =
            m * ∑ t ∈ Finset.Icc L R, h t + ∑ t ∈ Finset.Icc L R, μ' t * h t := by
        sum_ring [μ', sub_mul]
      have hfull : m * ∑ t ∈ Finset.Icc L R, f t ≤ m * (C + D * ∑ t ∈ Finset.Icc L R, g t) :=
        mul_le_mul_of_nonneg_left (hsub L R le_rfl hLR le_rfl) hm_nn
      have hstep (e L' R' : ℕ) (hL' : L ≤ L') (hR' : R' ≤ R) (hLR' : L' ≤ R') (hd' : R' - L' = d)
          (he : μ' e = 0) (hdiff : ∀ t ∈ Finset.Icc L R, t ∉ Finset.Icc L' R' → t = e) :
          ∑ t ∈ Finset.Icc L R, μ t * f t ≤ C * M + D * ∑ t ∈ Finset.Icc L R, μ t * g t := by
        have hsub_Icc : Finset.Icc L' R' ⊆ Finset.Icc L R := Finset.Icc_subset_Icc hL' hR'
        have hsum (h : ℕ → ℝ) :
            ∑ t ∈ Finset.Icc L R, μ' t * h t = ∑ t ∈ Finset.Icc L' R', μ' t * h t := by
          refine (Finset.sum_subset hsub_Icc fun t ht ht' => ?_).symm
          rw [hdiff t ht ht', he, zero_mul]
        have hrec := ih L' R' hd' hLR' μ' (M - m)
          (fun t ht => sub_nonneg.mpr (hm_le t (hsub_Icc ht)))
          (fun i j k hi hij hjk hk => by
            dsimp only [μ']
            rw [min_sub_sub_right]
            exact sub_le_sub_right (huni i j k (hL'.trans hi) hij hjk (hk.trans hR')) m)
          (fun t ht => sub_le_sub_right (hM t (hsub_Icc ht)) m)
          (fun a b ha hab hb => hsub a b (hL'.trans ha) hab (hb.trans hR'))
        rw [hdecomp f, hdecomp g, hsum f, hsum g]
        nlinarith
      rcases le_total (μ L) (μ R) with hμ | hμ
      · refine hstep L (L + 1) R (by omega) le_rfl (by omega) (by omega)
          (by simp [μ', m, min_eq_left hμ]) fun t ht ht' => ?_
        simp only [Finset.mem_Icc] at ht ht'
        omega
      · refine hstep R L (R - 1) le_rfl (by omega) (by omega) (by omega)
          (by simp [μ', m, min_eq_right hμ]) fun t ht ht' => ?_
        simp only [Finset.mem_Icc] at ht ht'
        omega

/-- Convenient specialization of `sum_mul_le_of_subinterval_le` to intervals `[0, T]`. -/
public theorem sum_mul_le_of_subinterval_le_zero {f g μ : ℕ → ℝ} {T : ℕ} {C D M : ℝ}
    (hC : 0 ≤ C)
    (hnonneg : ∀ t ≤ T, 0 ≤ μ t)
    (huni : IsUnimodalOn μ 0 T)
    (hM : ∀ t ≤ T, μ t ≤ M)
    (hsub : ∀ a b, a ≤ b → b ≤ T →
      ∑ t ∈ Finset.Icc a b, f t ≤ C + D * ∑ t ∈ Finset.Icc a b, g t) :
    ∑ t ∈ Finset.Icc 0 T, μ t * f t ≤ C * M + D * ∑ t ∈ Finset.Icc 0 T, μ t * g t := by
  exact sum_mul_le_of_subinterval_le hC T 0 T (Nat.sub_zero T) (Nat.zero_le T) μ M
    (fun t ht => hnonneg t (Finset.mem_Icc.mp ht).2)
    huni
    (fun t ht => hM t (Finset.mem_Icc.mp ht).2)
    (fun a b _ hab hb => hsub a b hab hb)

/-- Positive log-concave sequences on `[L, R]` are unimodal on `[L, R]`. -/
public theorem isUnimodalOn_of_logConcave {a : ℕ → ℝ} {L R : ℕ}
    (hpos : ∀ t ∈ Finset.Icc L R, 0 < a t)
    (hlogc : ∀ t, L ≤ t → t + 2 ≤ R → a t * a (t + 2) ≤ a (t + 1) * a (t + 1)) :
    IsUnimodalOn a L R := by
  have hinc : ∀ d u, L ≤ u → u + d + 1 ≤ R → a (u + d) < a (u + d + 1) → a u < a (u + 1) := by
    intro d
    induction d with
    | zero => exact fun _ _ _ h => h
    | succ d ih =>
      intro u hu hR h
      have h1 : a (u + 1) < a (u + 2) :=
        ih (u + 1) (by omega) (by omega) (by simpa only [Nat.add_assoc, Nat.add_comm 1 d] using h)
      nlinarith [hpos u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        hpos (u + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hlogc u hu (by omega)]
  have hchain : ∀ {f : ℕ → ℝ} {p q : ℕ}, p ≤ q →
      (∀ t, p ≤ t → t < q → f t ≤ f (t + 1)) → f p ≤ f q := by
    intro f p q hpq h
    induction q, hpq using Nat.le_induction with
    | base => exact le_rfl
    | succ q hpq ih => exact (ih fun t ht1 ht2 => h t ht1 (by omega)).trans (h q hpq (by omega))
  intro i j k hi hij hjk hk
  by_cases hdec : ∀ t, j ≤ t → t < k → a (t + 1) ≤ a t
  · exact (min_le_right _ _).trans <|
      neg_le_neg_iff.mp (hchain hjk fun t ht1 ht2 => neg_le_neg (hdec t ht1 ht2))
  · push Not at hdec
    rcases hdec with ⟨v, hjv, hvk, hv⟩
    refine (min_le_left _ _).trans (hchain hij fun t ht1 ht2 => le_of_lt ?_)
    exact hinc (v - t) t (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel' (by omega : t ≤ v)] using hv)

/-- **Exact Unimodal Peak-to-Variation Identity**: for any unimodal sequence `a` on `[0, T]`
attaining its maximum at `t₀ ≤ T`, `2 * a t₀ = a 0 + a T + ∑_{t < T} |a (t + 1) - a t|`. -/
public theorem two_mul_peak_eq_endpoints_add_sum_abs_diff {a : ℕ → ℝ} {T t₀ : ℕ}
    (huni : IsUnimodalOn a 0 T) (ht₀ : t₀ ≤ T) (hmax : ∀ t ≤ T, a t ≤ a t₀) :
    2 * a t₀ = a 0 + a T + ∑ t ∈ Finset.range T, |a (t + 1) - a t| := by
  have hleft : ∀ t < t₀, a t ≤ a (t + 1) := fun t ht => by
    simpa [min_eq_left (hmax t (by omega))] using
      huni t (t + 1) t₀ (Nat.zero_le _) (Nat.le_succ _) ht ht₀
  have hright : ∀ t, t₀ ≤ t → t < T → a (t + 1) ≤ a t := fun t h1 h2 => by
    simpa [min_eq_right (hmax (t + 1) h2)] using
      huni t₀ t (t + 1) (Nat.zero_le _) h1 (Nat.le_succ _) h2
  have hsum_left : ∑ t ∈ Finset.range t₀, |a (t + 1) - a t| = a t₀ - a 0 := by
    rw [Finset.sum_congr rfl fun t ht =>
      abs_of_nonneg (sub_nonneg.mpr (hleft t (Finset.mem_range.mp ht))),
      Finset.sum_range_sub]
  have hsum_right : ∑ t ∈ Finset.Ico t₀ T, |a (t + 1) - a t| = a t₀ - a T := by
    rw [Finset.sum_congr rfl fun t ht => by
      rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (hright t h1 h2)), neg_sub]]
    rw [Finset.sum_Ico_eq_sum_range]
    simpa [Nat.add_assoc, Nat.add_sub_cancel' ht₀] using
      Finset.sum_range_sub' (fun k => a (t₀ + k)) (T - t₀)
  rw [← Finset.sum_range_add_sum_Ico _ ht₀, hsum_left, hsum_right]
  ring

end UnimodalSequences

section BinomialDiagonalPeak

/-- 1D Binomial PMF on `ℓ - 1` trials, extended by `0` outside `{0, ..., ℓ - 1}`. -/
@[expose] public noncomputable def binomP1 (ℓ : ℕ) (r : ℤ) : ℝ :=
  if 0 ≤ r ∧ r < (ℓ : ℤ) then
    ((Nat.choose (ℓ - 1) r.toNat : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ - 1)
  else 0

private noncomputable def binomQ1 (ℓ s : ℕ) : ℝ :=
  ((Nat.choose ℓ s : ℕ) : ℝ) / (2 : ℝ) ^ ℓ

/-- Product Binomial PMF on `k` independent coordinates of `{0, ..., ℓ - 1}`. -/
@[expose] public noncomputable def binomProd (k ℓ : ℕ) (r : Fin k → ℤ) : ℝ :=
  ∏ i : Fin k, binomP1 ℓ (r i)

private noncomputable def binomQProd (k ℓ : ℕ) (s : Fin k → Fin (ℓ + 1)) : ℝ :=
  ∏ i : Fin k, binomQ1 ℓ (s i : ℕ)

private lemma binomP1_nonneg (ℓ : ℕ) (r : ℤ) : 0 ≤ binomP1 ℓ r := by
  unfold binomP1
  split_ifs <;> positivity

private lemma binomP1_pos {ℓ : ℕ} {r : ℕ} (hr : r < ℓ) : 0 < binomP1 ℓ (r : ℤ) := by
  unfold binomP1
  split_ifs <;> try omega
  rw [Int.toNat_natCast]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)

private lemma binomP1_eq_zero_of_lt_zero (ℓ : ℕ) {r : ℤ} (hr : r < 0) : binomP1 ℓ r = 0 := by
  unfold binomP1
  split_ifs <;> first | omega | rfl

private lemma binomP1_eq_zero_of_ge (ℓ : ℕ) {r : ℤ} (hr : (ℓ : ℤ) ≤ r) : binomP1 ℓ r = 0 := by
  unfold binomP1
  split_ifs <;> first | omega | rfl

private lemma binomQ1_nonneg (ℓ s : ℕ) : 0 ≤ binomQ1 ℓ s := by
  unfold binomQ1
  positivity

private lemma binomP1_eq_binomQ1 {n r : ℕ} (hr : r ≤ n) :
    binomP1 (n + 1) (r : ℤ) = binomQ1 n r := by
  unfold binomP1 binomQ1
  split_ifs <;> try omega
  rw [Int.toNat_natCast, Nat.add_sub_cancel]

private lemma binomP1_logConcave {ℓ r : ℕ} (hr : r + 2 < ℓ) :
    binomP1 ℓ (r : ℤ) * binomP1 ℓ ((r + 2 : ℕ) : ℤ) ≤
      binomP1 ℓ ((r + 1 : ℕ) : ℤ) * binomP1 ℓ ((r + 1 : ℕ) : ℤ) := by
  unfold binomP1
  split_ifs <;> try omega
  simp only [Int.toNat_natCast]
  rw [div_mul_div_comm, div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  set m := ℓ - 1
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (by omega : 0 < m - r) (by omega : 0 < r + 2))
  have hcoeff : (r + 1) * (m - (r + 1)) ≤ (m - r) * (r + 2) := by
    have : m - (r + 1) + 1 = m - r := by omega
    nlinarith
  calc Nat.choose m r * Nat.choose m (r + 2) * ((m - r) * (r + 2))
    _ = (Nat.choose m r * (m - r)) * (Nat.choose m (r + 2) * (r + 2)) := by ring
    _ = (Nat.choose m (r + 1) * (r + 1)) * (Nat.choose m (r + 1) * (m - (r + 1))) := by
        rw [← Nat.choose_succ_right_eq m r, Nat.choose_succ_right_eq m (r + 1)]
    _ = Nat.choose m (r + 1) * Nat.choose m (r + 1) * ((r + 1) * (m - (r + 1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcoeff

private lemma binomP1_sub_one_eq {ℓ s : ℕ} (hℓ : 0 < ℓ) (hs : s ≤ ℓ) :
    binomP1 ℓ ((s : ℤ) - 1) = (2 * (s : ℝ) / (ℓ : ℝ)) * binomQ1 ℓ s := by
  cases s with
  | zero => simp [binomP1_eq_zero_of_lt_zero]
  | succ s =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    have hchoose : ((m + 1 : ℕ) : ℝ) * (Nat.choose m s : ℝ) =
        ((s + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (s + 1) : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m s).trans (mul_comm _ _)
    have hcast : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by omega
    rw [hcast, binomP1_eq_binomQ1 (by omega)]
    unfold binomQ1
    rw [pow_succ]
    field_simp
    linarith

private lemma binomP1_eq {ℓ s : ℕ} (hℓ : 0 < ℓ) (hs : s ≤ ℓ) :
    binomP1 ℓ (s : ℤ) = (2 * ((ℓ - s : ℕ) : ℝ) / (ℓ : ℝ)) * binomQ1 ℓ s := by
  have hsym : binomP1 ℓ (s : ℤ) = binomP1 ℓ (((ℓ - s : ℕ) : ℤ) - 1) := by
    unfold binomP1
    split_ifs <;> try omega
    · congr 2
      rw [show (((ℓ - s : ℕ) : ℤ) - 1).toNat = (ℓ - 1) - s by omega, Int.toNat_natCast,
        Nat.choose_symm (by omega)]
    · rfl
  rw [hsym, binomP1_sub_one_eq hℓ (Nat.sub_le ℓ s)]
  simp only [binomQ1, Nat.choose_symm hs]

private lemma sum_binomQ1 (ℓ : ℕ) : ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) = 1 := by
  unfold binomQ1
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun s => ((Nat.choose ℓ s : ℕ) : ℝ))]
  have hsum : (∑ s ∈ Finset.range (ℓ + 1), (Nat.choose ℓ s : ℝ)) = (2 : ℝ) ^ ℓ := by
    exact_mod_cast Nat.sum_range_choose ℓ
  rw [hsum, div_self (by positivity)]

private lemma sum_binomQ1_mul_first (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * (s : ℝ) / (ℓ : ℝ)) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  trans ∑ s : Fin (m + 2), binomP1 (m + 1) ((s : ℤ) - 1)
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm, ← binomP1_sub_one_eq hℓ (Nat.lt_succ_iff.mp s.isLt)]
  · rw [Fin.sum_univ_succ, binomP1_eq_zero_of_lt_zero _ (by simp), zero_add]
    have hstep :
        ∑ i : Fin (m + 1), binomP1 (m + 1) (((i.succ : Fin (m + 2)) : ℤ) - 1) =
          ∑ i : Fin (m + 1), binomQ1 m (i : ℕ) :=
      Finset.sum_congr rfl fun i _ => by
        simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
          binomP1_eq_binomQ1 (Nat.lt_succ_iff.mp i.isLt)
    rw [hstep, sum_binomQ1]

private lemma sum_binomQ1_mul_cross (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ s : Fin (ℓ + 1),
        binomQ1 ℓ (s : ℕ) * (2 * ((ℓ - (s : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) *
          (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) = 1 - 1 / (ℓ : ℝ) := by
  rcases ℓ with _ | _ | m
  · omega
  · simp [Fin.sum_univ_two]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add,
      Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero, mul_zero, zero_div, Fin.val_castSucc]
    have hterm (r : Fin (m + 1)) :
        binomQ1 (m + 2) (r + 1) * (2 * ((m + 1 - (r : ℕ) : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
            (2 * (((r : ℕ) + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
          (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * binomQ1 m r := by
      have h1 : binomQ1 (m + 2) (r + 1) * (2 * (((r : ℕ) + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) =
          binomQ1 (m + 1) r := by
        rw [mul_comm, ← binomP1_sub_one_eq (by omega) (by omega : (r : ℕ) + 1 ≤ m + 2)]
        simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
          binomP1_eq_binomQ1 (n := m + 1) (r := r) (by omega)
      have h2 : binomQ1 (m + 1) r * (2 * ((m + 1 - (r : ℕ) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          binomQ1 m r := by
        rw [mul_comm, ← binomP1_eq (by omega) (by omega : (r : ℕ) ≤ m + 1)]
        exact binomP1_eq_binomQ1 (Nat.lt_succ_iff.mp r.isLt)
      rw [mul_right_comm, h1, ← h2]
      field_simp
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_binomQ1]
    push_cast
    field_simp
    ring

private lemma sum_binomQ1_mul_sq_right (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2 =
      1 + 1 / (ℓ : ℝ) := by
  have hsplit :
      ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2 =
        2 * (∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ))) -
        ∑ s : Fin (ℓ + 1),
          binomQ1 ℓ (s : ℕ) * (2 * ((ℓ - (s : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) *
            (2 * ((s : ℕ) : ℝ) / (ℓ : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp s.isLt)]
    field_simp
    ring
  rw [hsplit, sum_binomQ1_mul_first ℓ hℓ, sum_binomQ1_mul_cross ℓ hℓ]
  ring

private lemma sum_binomQ1_mul_sq_left (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ s : Fin (ℓ + 1), binomQ1 ℓ (s : ℕ) * (2 * ((ℓ - (s : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2 =
      1 + 1 / (ℓ : ℝ) := by
  rw [← sum_binomQ1_mul_sq_right ℓ hℓ]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun s => ?_
  have hrev : ((Fin.revPerm s : Fin (ℓ + 1)) : ℕ) = ℓ - (s : ℕ) := by
    simp [Fin.revPerm_apply]
  simp only [binomQ1, hrev, Nat.choose_symm (Nat.lt_succ_iff.mp s.isLt)]

/-- Diagonal base vectors in `{0, ..., ℓ - 1}^k` with at least one coordinate equal to `0`. -/
@[expose] public def diagBases (k ℓ : ℕ) : Finset (Fin k → Fin ℓ) :=
  Finset.univ.filter fun d => ∃ i : Fin k, (d i : ℕ) = 0

/-- Maximum coordinate of a diagonal base vector `d : Fin k → Fin ℓ`. -/
@[expose] public def diagMaxCoord {k ℓ : ℕ} (d : Fin k → Fin ℓ) : ℕ :=
  Finset.univ.sup fun i : Fin k => (d i : ℕ)

/-- Maximum step index `T(d) = (ℓ - 1) - max_i d_i` along diagonal `d` in `{0, ..., ℓ - 1}^k`. -/
@[expose] public def diagLen {k ℓ : ℕ} (d : Fin k → Fin ℓ) : ℕ :=
  (ℓ - 1) - diagMaxCoord d

/-- Every coordinate of `d` is bounded above by `diagMaxCoord d`. -/
public lemma val_le_diagMaxCoord {k ℓ : ℕ} (d : Fin k → Fin ℓ) (i : Fin k) :
    (d i : ℕ) ≤ diagMaxCoord d :=
  Finset.le_sup (f := fun j : Fin k => (d j : ℕ)) (Finset.mem_univ i)

/-- The maximum coordinate of `d : Fin k → Fin ℓ` is strictly less than `ℓ` when `0 < ℓ`. -/
public lemma diagMaxCoord_lt {k ℓ : ℕ} (hℓ : 0 < ℓ) (d : Fin k → Fin ℓ) :
    diagMaxCoord d < ℓ :=
  (Finset.sup_lt_iff hℓ).mpr fun i _ => (d i).isLt

/-- When `0 < k`, some coordinate of `d : Fin k → Fin ℓ` attains `diagMaxCoord d`. -/
public lemma exists_eq_diagMaxCoord {k ℓ : ℕ} (hk : 0 < k) (d : Fin k → Fin ℓ) :
    ∃ i : Fin k, (d i : ℕ) = diagMaxCoord d := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j : Fin k => (d j : ℕ))
  exact ⟨i, hi.symm⟩

/-- Value of the product Binomial PMF at step `t` along diagonal `d`. -/
@[expose] public noncomputable def diagWeight (k ℓ : ℕ) (d : Fin k → Fin ℓ) (t : ℕ) : ℝ :=
  binomProd k ℓ (fun i => ((d i : ℕ) + t : ℕ))

/-- Maximum of the product Binomial PMF along diagonal `d`. -/
@[expose] public noncomputable def diagPeak (k ℓ : ℕ) (d : Fin k → Fin ℓ) : ℝ :=
  (Finset.Icc 0 (diagLen d)).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le _)) (diagWeight k ℓ d)

/-- Sum of diagonal peaks `M_sum(k, ℓ) = ∑_{d : min d = 0} max_t p(d + t·1)`. -/
@[expose] public noncomputable def diagPeakSum (k ℓ : ℕ) : ℝ :=
  ∑ d ∈ diagBases k ℓ, diagPeak k ℓ d

/-- Every value of `diagWeight k ℓ d` is nonnegative. -/
public lemma diagWeight_nonneg (k ℓ : ℕ) (d : Fin k → Fin ℓ) (t : ℕ) :
    0 ≤ diagWeight k ℓ d t := by
  unfold diagWeight binomProd
  exact Finset.prod_nonneg fun _ _ => binomP1_nonneg ℓ _

private lemma diagWeight_pos {k ℓ : ℕ} (hℓ : 0 < ℓ) (d : Fin k → Fin ℓ) {t : ℕ}
    (ht : t ≤ diagLen d) : 0 < diagWeight k ℓ d t := by
  unfold diagWeight binomProd
  refine Finset.prod_pos fun i _ => binomP1_pos ?_
  have h1 := val_le_diagMaxCoord d i
  have h2 := diagMaxCoord_lt hℓ d
  unfold diagLen at ht
  omega

/-- The product Binomial weights along diagonal `d` form a unimodal sequence on `[0, diagLen d]`. -/
public lemma diagWeight_unimodal {k ℓ : ℕ} (hℓ : 0 < ℓ) (d : Fin k → Fin ℓ) :
    IsUnimodalOn (diagWeight k ℓ d) 0 (diagLen d) := by
  refine isUnimodalOn_of_logConcave
    (fun t ht => diagWeight_pos hℓ d (Finset.mem_Icc.mp ht).2) fun t _ ht2 => ?_
  unfold diagWeight binomProd
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun _ _ => mul_nonneg (binomP1_nonneg ℓ _) (binomP1_nonneg ℓ _)) fun i _ => ?_
  have := val_le_diagMaxCoord d i
  have := diagMaxCoord_lt hℓ d
  unfold diagLen at ht2
  simpa only [Nat.add_assoc] using binomP1_logConcave (ℓ := ℓ) (r := (d i : ℕ) + t) (by omega)

/-- Every weight along diagonal `d` is bounded above by `diagPeak k ℓ d`. -/
public lemma diagWeight_le_diagPeak {k ℓ : ℕ} (d : Fin k → Fin ℓ) {t : ℕ} (ht : t ≤ diagLen d) :
    diagWeight k ℓ d t ≤ diagPeak k ℓ d :=
  Finset.le_sup' (diagWeight k ℓ d) (Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩)

/-- Every diagonal peak `diagPeak k ℓ d` is nonnegative. -/
public lemma diagPeak_nonneg (k ℓ : ℕ) (d : Fin k → Fin ℓ) : 0 ≤ diagPeak k ℓ d :=
  le_trans (diagWeight_nonneg k ℓ d 0) (diagWeight_le_diagPeak d (Nat.zero_le _))

/-- The sum of diagonal peaks `diagPeakSum k ℓ` is nonnegative. -/
public lemma diagPeakSum_nonneg (k ℓ : ℕ) : 0 ≤ diagPeakSum k ℓ :=
  Finset.sum_nonneg fun d _ => diagPeak_nonneg k ℓ d

private lemma sum_diagBases_Icc {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (δ : ℕ)
    (F : (Fin k → ℕ) → ℝ) :
    ∑ d ∈ diagBases k ℓ, ∑ t ∈ Finset.Icc 0 (diagLen d + δ), F (fun i => (d i : ℕ) + t) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin k → Fin (ℓ + δ) =>
          ∀ i j, (s i : ℕ) < (s j : ℕ) + ℓ),
        F (fun i => (s i : ℕ)) := by
  rw [Finset.sum_sigma' (diagBases k ℓ) (fun d => Finset.Icc 0 (diagLen d + δ))
    (fun d t => F (fun i => (d i : ℕ) + t))]
  refine Finset.sum_bij
    (fun (p : Σ _d : Fin k → Fin ℓ, ℕ)
        (hp : p ∈ (diagBases k ℓ).sigma fun d => Finset.Icc 0 (diagLen d + δ)) =>
      fun i : Fin k => (⟨(p.1 i : ℕ) + p.2, by
        have := val_le_diagMaxCoord p.1 i
        have := diagMaxCoord_lt hℓ p.1
        have := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).2).2
        unfold diagLen at this
        omega⟩ : Fin (ℓ + δ)))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i j
    have := (p.1 i).isLt
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2 with ⟨i₁, hi₁⟩
    rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).2 with ⟨i₂, hi₂⟩
    have hval : ∀ i, (p₁.1 i : ℕ) + p₁.2 = (p₂.1 i : ℕ) + p₂.2 := fun i =>
      congrArg Fin.val (congrFun heq i)
    have ht : p₁.2 = p₂.2 := by
      have := hval i₁
      have := hval i₂
      omega
    have hd : p₁.1 = p₂.1 := funext fun i => Fin.ext (Nat.add_right_cancel (ht ▸ hval i))
    exact Sigma.ext hd (heq_of_eq ht)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let t : ℕ := Finset.univ.inf' hne fun i : Fin k => (s i : ℕ)
    have ht_le : ∀ i : Fin k, t ≤ (s i : ℕ) := fun i =>
      Finset.inf'_le (fun j : Fin k => (s j : ℕ)) (Finset.mem_univ i)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne fun i : Fin k => (s i : ℕ)
    have hi₀' : t = (s i₀ : ℕ) := hi₀
    let d : Fin k → Fin ℓ := fun i =>
      ⟨(s i : ℕ) - t, Nat.sub_lt_left_of_lt_add (ht_le i) (hi₀' ▸ hs i i₀)⟩
    have hd_mem : d ∈ diagBases k ℓ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, Nat.sub_eq_zero_of_le hi₀.ge⟩
    have ht_mem : t ∈ Finset.Icc 0 (diagLen d + δ) := by
      refine Finset.mem_Icc.mpr ⟨Nat.zero_le t, ?_⟩
      obtain ⟨i₁, hi₁⟩ := exists_eq_diagMaxCoord hk d
      have := diagMaxCoord_lt hℓ d
      have := (s i₁).isLt
      have := ht_le i₁
      have : (d i₁ : ℕ) = (s i₁ : ℕ) - t := rfl
      unfold diagLen
      omega
    exact ⟨⟨d, t⟩, Finset.mem_sigma.mpr ⟨hd_mem, ht_mem⟩,
      funext fun i => Fin.ext (Nat.sub_add_cancel (ht_le i))⟩

/-- **Exact Diagonal-Peak to Total-Variation Identity**:
`2 * diagPeakSum k ℓ = ∑_{s : Fin k → Fin (ℓ + 1)} |binomProd k ℓ s - binomProd k ℓ (s - 1)|`. -/
public theorem two_mul_diagPeakSum_eq_tv {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    2 * diagPeakSum k ℓ =
      ∑ s : Fin k → Fin (ℓ + 1),
        |binomProd k ℓ (fun i => ((s i : ℕ) : ℤ)) -
          binomProd k ℓ (fun i => ((s i : ℕ) : ℤ) - 1)| := by
  have hdiag_eq : ∀ d ∈ diagBases k ℓ,
      2 * diagPeak k ℓ d =
        ∑ t ∈ Finset.Icc 0 (diagLen d + 1),
          |binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ)) -
            binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ) - 1)| := by
    intro d hd
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.zero_le (diagLen d)))
        (diagWeight k ℓ d)
    have hpeak := two_mul_peak_eq_endpoints_add_sum_abs_diff (diagWeight_unimodal hℓ d)
      (Finset.mem_Icc.mp ht₀_mem).2 fun t ht => ht₀_eq ▸ diagWeight_le_diagPeak d ht
    have hzero_prev : binomProd k ℓ (fun i => (((d i : ℕ) + 0 : ℕ) : ℤ) - 1) = 0 := by
      rcases (Finset.mem_filter.mp hd).2 with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, binomP1_eq_zero_of_lt_zero])
    have htop_curr : binomProd k ℓ (fun i => (((d i : ℕ) + (diagLen d + 1) : ℕ) : ℤ)) = 0 := by
      rcases exists_eq_diagMaxCoord hk d with ⟨i₁, hi₁⟩
      have := diagMaxCoord_lt hℓ d
      unfold diagLen
      exact Finset.prod_eq_zero (Finset.mem_univ i₁)
        (binomP1_eq_zero_of_ge ℓ
          (r := (((d i₁ : ℕ) + ((ℓ - 1) - diagMaxCoord d + 1) : ℕ) : ℤ)) (by omega))
    have hshift (t : ℕ) :
        binomProd k ℓ (fun i => (((d i : ℕ) + (t + 1) : ℕ) : ℤ) - 1) = diagWeight k ℓ d t := by
      unfold diagWeight
      congr 1
      funext i
      omega
    rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ', Finset.sum_range_succ]
    simp_rw [hshift]
    rw [hzero_prev, sub_zero, htop_curr, zero_sub, abs_neg]
    simp only [show ∀ t, binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ)) =
      diagWeight k ℓ d t from fun _ => rfl,
      abs_of_nonneg (diagWeight_nonneg k ℓ d 0),
      abs_of_nonneg (diagWeight_nonneg k ℓ d (diagLen d)),
      show diagPeak k ℓ d = diagWeight k ℓ d t₀ from ht₀_eq, hpeak]
    ring
  unfold diagPeakSum
  rw [Finset.mul_sum, Finset.sum_congr rfl hdiag_eq]
  rw [sum_diagBases_Icc hk hℓ 1
    (fun r => |binomProd k ℓ (fun i => (r i : ℤ)) - binomProd k ℓ (fun i => (r i : ℤ) - 1)|)]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hs
  rcases hs with ⟨i₁, i₀, hle⟩
  have hi₁ := (s i₁).isLt
  have h1 : binomProd k ℓ (fun i => ((s i : ℕ) : ℤ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₁)
      (binomP1_eq_zero_of_ge ℓ (r := ((s i₁ : ℕ) : ℤ)) (by omega))
  have h2 : binomProd k ℓ (fun i => ((s i : ℕ) : ℤ) - 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀)
      (binomP1_eq_zero_of_lt_zero ℓ (r := ((s i₀ : ℕ) : ℤ) - 1) (by omega))
  rw [h1, h2, sub_self, abs_zero]

/-- **Closed-Form Cauchy–Schwarz Bound on `diagPeakSum`**:
`(diagPeakSum k ℓ) ^ 2 ≤ ((1 + 1 / ℓ) ^ k - (1 - 1 / ℓ) ^ k) / 2`. -/
public theorem diagPeakSum_sq_le {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (diagPeakSum k ℓ) ^ 2 ≤
      ((1 + 1 / (ℓ : ℝ)) ^ k - (1 - 1 / (ℓ : ℝ)) ^ k) / 2 := by
  let Q : (Fin k → Fin (ℓ + 1)) → ℝ := binomQProd k ℓ
  let A : (Fin k → Fin (ℓ + 1)) → ℝ := fun s =>
    ∏ i : Fin k, (2 * ((ℓ - (s i : ℕ) : ℕ) : ℝ) / (ℓ : ℝ))
  let B : (Fin k → Fin (ℓ + 1)) → ℝ := fun s =>
    ∏ i : Fin k, (2 * ((s i : ℕ) : ℝ) / (ℓ : ℝ))
  have hQ_nn : ∀ s, 0 ≤ Q s := fun s => Finset.prod_nonneg fun i _ => binomQ1_nonneg ℓ (s i : ℕ)
  have hprod_sum (f : Fin (ℓ + 1) → ℝ) :
      ∑ s : Fin k → Fin (ℓ + 1), ∏ i : Fin k, f (s i) = (∑ r : Fin (ℓ + 1), f r) ^ k := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) => f), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have htv :
      2 * diagPeakSum k ℓ =
        ∑ s : Fin k → Fin (ℓ + 1), Real.sqrt (Q s) * (Real.sqrt (Q s) * |A s - B s|) := by
    rw [two_mul_diagPeakSum_eq_tv hk hℓ]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hA : binomProd k ℓ (fun i => ((s i : ℕ) : ℤ)) = A s * Q s := by
      dsimp only [binomProd, A, Q, binomQProd]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => binomP1_eq hℓ (Nat.lt_succ_iff.mp (s i).isLt)
    have hB : binomProd k ℓ (fun i => ((s i : ℕ) : ℤ) - 1) = B s * Q s := by
      dsimp only [binomProd, B, Q, binomQProd]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => binomP1_sub_one_eq hℓ (Nat.lt_succ_iff.mp (s i).isLt)
    rw [hA, hB, ← sub_mul, abs_mul, abs_of_nonneg (hQ_nn s),
      ← mul_assoc, Real.mul_self_sqrt (hQ_nn s), mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin (ℓ + 1)))
    (fun s => Real.sqrt (Q s)) (fun s => Real.sqrt (Q s) * |A s - B s|)
  rw [← htv] at hcs
  have hsum_Q : ∑ s : Fin k → Fin (ℓ + 1), (Real.sqrt (Q s)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hQ_nn _)]
    rw [show (∑ s : Fin k → Fin (ℓ + 1), Q s) = _ from
      hprod_sum (fun r => binomQ1 ℓ (r : ℕ)), sum_binomQ1, one_pow]
  have hsum_diff :
      ∑ s : Fin k → Fin (ℓ + 1), (Real.sqrt (Q s) * |A s - B s|) ^ 2 =
        2 * (1 + 1 / (ℓ : ℝ)) ^ k - 2 * (1 - 1 / (ℓ : ℝ)) ^ k := by
    have h1 (s : Fin k → Fin (ℓ + 1)) : (Real.sqrt (Q s) * |A s - B s|) ^ 2 =
        Q s * (A s) ^ 2 + Q s * (B s) ^ 2 - 2 * (Q s * A s * B s) := by
      rw [mul_pow, Real.sq_sqrt (hQ_nn s), sq_abs]
      ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Q, A, B, binomQProd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    rw [hprod_sum (fun r => binomQ1 ℓ (r : ℕ) * (2 * ((ℓ - (r : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2),
      hprod_sum (fun r => binomQ1 ℓ (r : ℕ) * (2 * ((r : ℕ) : ℝ) / (ℓ : ℝ)) ^ 2),
      hprod_sum (fun r => binomQ1 ℓ (r : ℕ) * (2 * ((ℓ - (r : ℕ) : ℕ) : ℝ) / (ℓ : ℝ)) *
        (2 * ((r : ℕ) : ℝ) / (ℓ : ℝ))),
      sum_binomQ1_mul_sq_left ℓ hℓ, sum_binomQ1_mul_sq_right ℓ hℓ, sum_binomQ1_mul_cross ℓ hℓ]
    ring
  rw [hsum_Q, hsum_diff, one_mul] at hcs
  linarith

/-- Upper bound `diagPeakSum k ℓ ≤ 1` (each diagonal peak is bounded by its diagonal sum). -/
public theorem diagPeakSum_le_one {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    diagPeakSum k ℓ ≤ 1 := by
  have hle_sum :
      diagPeakSum k ℓ ≤
        ∑ d ∈ diagBases k ℓ, ∑ t ∈ Finset.Icc 0 (diagLen d), diagWeight k ℓ d t := by
    refine Finset.sum_le_sum fun d _ => ?_
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.zero_le (diagLen d)))
        (diagWeight k ℓ d)
    rw [diagPeak, ht₀_eq]
    exact Finset.single_le_sum (fun t _ => diagWeight_nonneg k ℓ d t) ht₀_mem
  have hbiject :
      ∑ d ∈ diagBases k ℓ, ∑ t ∈ Finset.Icc 0 (diagLen d), diagWeight k ℓ d t =
        ∑ r : Fin k → Fin ℓ, binomProd k ℓ (fun i => ((r i : ℕ) : ℤ)) := by
    change ∑ d ∈ diagBases k ℓ, ∑ t ∈ Finset.Icc 0 (diagLen d + 0),
        binomProd k ℓ (fun i => (((d i : ℕ) + t : ℕ) : ℤ)) = _
    rw [sum_diagBases_Icc hk hℓ 0 (fun r => binomProd k ℓ (fun i => (r i : ℤ)))]
    exact Finset.sum_congr
      (Finset.filter_eq_self.mpr fun s _ i j => Nat.lt_add_left (s j : ℕ) (s i).isLt)
      fun _ _ => rfl
  have hsum_one : ∑ r : Fin k → Fin ℓ, binomProd k ℓ (fun i => ((r i : ℕ) : ℤ)) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    unfold binomProd
    rw [← Fintype.prod_sum (fun (_ : Fin k) (r : Fin (m + 1)) => binomP1 (m + 1) ((r : ℕ) : ℤ))]
    have h1 : ∑ r : Fin (m + 1), binomP1 (m + 1) ((r : ℕ) : ℤ) = 1 := by
      rw [Finset.sum_congr rfl fun r _ => binomP1_eq_binomQ1 (Nat.lt_succ_iff.mp r.isLt),
        sum_binomQ1]
    simp [h1]
  linarith

/-- Universal closed-form bound `diagPeakSum k ℓ ≤ 2 * Real.sqrt (k / ℓ)` for all `0 < k`
and `0 < ℓ` (no restriction on `k ≤ ℓ`). -/
public theorem diagPeakSum_le_two_sqrt {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    diagPeakSum k ℓ ≤ 2 * Real.sqrt ((k : ℝ) / (ℓ : ℝ)) := by
  by_cases hkl : k ≤ ℓ
  · have hsq := diagPeakSum_sq_le hk hℓ
    set a : ℝ := 1 + 1 / (ℓ : ℝ)
    set b : ℝ := 1 - 1 / (ℓ : ℝ)
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b := sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hℓ) (by positivity))
    have hb_le_a : b ≤ a := by linarith [show (0 : ℝ) ≤ 1 / (ℓ : ℝ) by positivity]
    have hdiff : a ^ k - b ^ k ≤ (2 / (ℓ : ℝ)) * (k : ℝ) * a ^ (k - 1) := by
      rw [← geom_sum₂_mul a b k, mul_comm, show a - b = 2 / (ℓ : ℝ) by ring, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)
        _ ≤ ∑ _j ∈ Finset.range k, a ^ (k - 1) := Finset.sum_le_sum fun j hj => by
            have hjk : j ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
            calc a ^ j * b ^ (k - 1 - j)
              _ ≤ a ^ j * a ^ (k - 1 - j) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb_nn hb_le_a _) (pow_nonneg ha_nn j)
              _ = a ^ (k - 1) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
        _ = (k : ℝ) * a ^ (k - 1) := by simp
    have ha_pow : a ^ (k - 1) ≤ 4 :=
      calc a ^ (k - 1)
        _ ≤ (Real.exp (1 / (ℓ : ℝ))) ^ (k - 1) :=
            pow_le_pow_left₀ ha_nn (by linarith [Real.add_one_le_exp (1 / (ℓ : ℝ))]) _
        _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / (ℓ : ℝ))) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr <| by
            rw [mul_one_div, div_le_one (by positivity)]
            exact_mod_cast (by omega : k - 1 ≤ ℓ)
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hbound_sq : (diagPeakSum k ℓ) ^ 2 ≤ 4 * ((k : ℝ) / (ℓ : ℝ)) := by
      have : (0 : ℝ) ≤ (k : ℝ) / (ℓ : ℝ) := by positivity
      nlinarith [show (2 / (ℓ : ℝ)) * (k : ℝ) * a ^ (k - 1) / 2 =
        ((k : ℝ) / (ℓ : ℝ)) * a ^ (k - 1) by ring]
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) / (ℓ : ℝ)),
      diagPeakSum_nonneg k ℓ, Real.sqrt_nonneg ((k : ℝ) / (ℓ : ℝ))]
  · have h1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) / (ℓ : ℝ)) :=
      Real.one_le_sqrt.mpr ((one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : ℓ ≤ k)))
    linarith [diagPeakSum_le_one hk hℓ]

end BinomialDiagonalPeak

end Cslib.Combinatorics.UnimodalLayerCake
