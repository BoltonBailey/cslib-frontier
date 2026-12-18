/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.GeometricTail
public import CslibFrontier.Probability.FlagInsertion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.ColumnRank
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.InsertionCount
import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# One Vandermonde matrix with small integrated rank loss

This is the random-insertion step of the proof of [OpenAI2026HamiltonianPermanent, Theorem 8.1]
(Section 10.3), for any dimension calculus with `dim_* X = 1`. Work over an infinite field with
`b > 0` and `M ≥ 0`. Take `N = 2b` events `H_i(s)` and
compare the column rank `r_s(C) = dim_*(Σ_i v(t_i) H_i(s))` of
the Vandermonde columns `v(t) = (1, t, …, t^{b-1})` with the *rank loss* above zero,
`Σ_i dim_* H_i(s) - r_s(C)`, and the *missing dimension* below zero, `b - r_s(C)`.

Suppose that for every choice of parameters the rank loss and the missing dimension are antitone
in `|s|`, as they are for events decreasing in `s`, and that the centered indicators
`1_{H_i(s)} - c_s`, `c_s = 1/2 - σ/2^(j+1)`, are centered against every point of the flag
completion up to `ε` at the dyadic thresholds `s = σ M / 2^j` for `σ = ±1`,
`1 ≤ j ≤ L`, with `2b ≤ 2^L`. Then one Vandermonde matrix with pairwise distinct parameters has
integrated rank loss on `[0, 2M]` and integrated missing dimension on `[-2M, 0]` at most
`2 M (3 + (L + 2) (√(5N) + ε N)² / (2N))` (`Cslib.SubspaceExpr.exists_vandermonde_rankLoss_le`).
With exponential tails of the event dimensions beyond `± 2M`, the losses over all thresholds add
at most `(N + b) e^{-M}` (`Cslib.SubspaceExpr.exists_vandermonde_rankLoss_le_of_tails`); a basis of
the columns puts its events in direct sum below `-2M`.

For each insertion order `π`, Lemma 9.4 along the Vandermonde curve gives parameters whose rank
at all the dyadic thresholds is at least `𝔼 min(b, S_π(s)) - 1`, where `S_π(s)` is the insertion
sum. The rank loss is then at most `1 + 𝔼 (S_π(s) - b)₊`, and the missing dimension at most
`1 + 𝔼 (b - S_π(s))₊`; the shift `S_π(s) - N c_s` is the insertion sum of the centered indicators,
so both are at most `1 + ‖Z_π(s)‖² / (4 b / 2^j)` by `(x - v)₊ ≤ x² / (4v)`. Random insertion
bounds the average of `‖Z_π(s)‖²` over `π` by `(√(5N) + ε N)²`, dyadic integration bounds the
average integrated losses, and some order is no worse than the average.

## Main definitions

* `Cslib.SubspaceExpr.vandRank`.

## Main results

* `Cslib.SubspaceExpr.exists_vandermonde_rankLoss_le` bounds both losses on the central window.
* `Cslib.SubspaceExpr.exists_vandermonde_rankLoss_le_of_tails` extends the bound to larger windows.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 10.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset MeasureTheory Set
open Cslib.ForMathlib.Real (max_sub_zero_le_sq_div)
open Cslib.ForMathlib.AntitoneOn (intervalIntegrable_of_ici)
open scoped BigOperators

namespace Cslib.SubspaceExpr

/-- An exponential tail `K t ≤ D e^{M - t}` beyond `2M` integrates to at most `D e^{-M}`. -/
private theorem intervalIntegral_le_of_exp_tail {K : ℝ → ℝ} {M D T : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hT : 2 * M ≤ T)
    (hK : AntitoneOn K (Ici 0)) (htail : ∀ t, 2 * M ≤ t → K t ≤ D * Real.exp (M - t)) :
    ∫ t in 2 * M..T, K t ≤ D * Real.exp (-M) := by
  have hint := intervalIntegrable_of_ici hK (by positivity : 0 ≤ 2 * M) hT
  calc ∫ t in 2 * M..T, K t ≤ ∫ t in 2 * M..T, D * Real.exp (M - t) :=
        intervalIntegral.integral_mono_on hT hint
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          fun t ht => htail t ht.1
    _ = D * (Real.exp (-M) - Real.exp (M - T)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun x => Real.exp x), integral_exp]
        ring_nf
    _ ≤ D * Real.exp (-M) := mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hD

variable {K J : Type} [Field K] (D : DimCalculus K J)

/-- The rank of the Vandermonde columns `v(t_i)` on the events `H_i(s)`. -/
@[expose] noncomputable def vandRank {N : ℕ} (b : ℕ) (H : Fin N → ℝ → PPExpr K J Unit)
    (t : Fin N → K) (s : ℝ) : ℝ :=
  D.dim (PPExpr.addImg (PPExpr.zero (Fin b)) (fun i => H i s) fun i => powVec b (t i))

/-- The first `b` thresholds of `N + 1`: the same sum as the `b` thresholds of `b`. -/
private theorem sum_dim_thresholds_lt {N b : ℕ} (hb : b ≤ N + 1) (H : Fin N → PPExpr K J Unit) :
    ∑ j : Fin b, D.dim (thresholds (m := b) H j) =
      ∑ j : Fin (N + 1), if (j : ℕ) < b then D.dim (thresholds (m := N + 1) H j) else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun j _ => (Fin.castLE hb j : Fin (N + 1))) (fun j _ => ?_)
    (fun _ _ _ _ h => Fin.castLE_injective hb h) (fun j hj => ?_) (fun j _ => ?_)
  · simp [j.isLt]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, by ext; simp⟩
  · exact congrArg D.dim (thresholds_val H j j.isLt (by have := j.isLt; omega))

private theorem expect_le_second_moment (F : Flag K J) {g : ℝ → ℝ} {v : ℝ}
    (hg : ∀ x, g x ≤ x ^ 2 / (4 * v)) :
    F.expect D g ≤ F.expect D (fun x => x ^ 2) / (4 * v) := by
  refine (F.expect_mono hg).trans (le_of_eq ?_)
  rw [Flag.expect, Flag.expect, sum_div]
  exact sum_congr rfl fun k _ => by ring

variable {N b : ℕ}

/-- **The rank loss of one order is at most one plus the excess of its insertion sum.** -/
private theorem rankLoss_le_excess (hb : b ≤ N + 1) (π : Equiv.Perm (Fin N))
    (H' : Fin N → PPExpr K J Unit)
    (c r : ℝ) (hr : ∑ j : Fin b, D.dim (thresholds (m := b) (fun k => H' (π k)) j) - 1 ≤ r) :
    ∑ i, D.dim (H' i) - r ≤
      1 + (Flag.prefixFlag H' π c N le_rfl).expect D (fun x => max (x + N * c - b) 0) := by
  have h1 : ∑ i, D.dim (H' i) = ∑ j : Fin (N + 1),
      D.dim (thresholds (m := N + 1) (fun k => H' (π k)) j) := by
    rw [sum_dim_thresholds D (fun k => H' (π k)) (by omega)]
    exact (Equiv.sum_comp π fun i => D.dim (H' i)).symm
  have h2 := sum_dim_thresholds_lt D hb fun k => H' (π k)
  have h3 := Flag.expect_excess (D := D) (Flag.prefixThr H' π N le_rfl)
    (Flag.nested_prefixThr H' π N le_rfl) (N * c) b
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) => j.val < b)
    (fun j => D.dim (thresholds (m := N + 1) (fun k => H' (π k)) j))
  simp only [Finset.sum_filter, not_lt] at hsplit
  change _ ≤ 1 + (Flag.intFlag (Flag.prefixThr H' π N le_rfl) _ (N * c)).expect D _
  rw [h3]
  change _ ≤ 1 + ∑ j : Fin (N + 1), if b ≤ (j : ℕ) then
    D.dim (thresholds (m := N + 1) (fun k => H' (π k)) j) else 0
  linarith

/-- **The missing dimension of one order is at most one plus the shortfall of its insertion
sum.** -/
private theorem deficit_le_shortfall (hD : D.dim (PPExpr.top : PPExpr K J Unit) = 1)
    (hb : b ≤ N + 1)
    (π : Equiv.Perm (Fin N))
    (H' : Fin N → PPExpr K J Unit) (c r : ℝ)
    (hr : ∑ j : Fin b, D.dim (thresholds (m := b) (fun k => H' (π k)) j) - 1 ≤ r) :
    b - r ≤ 1 + (Flag.prefixFlag H' π c N le_rfl).expect D (fun x => max (b - (x + N * c)) 0) := by
  have h2 := sum_dim_thresholds_lt D hb fun k => H' (π k)
  have h3 := Flag.expect_shortfall (D := D) (Flag.prefixThr H' π N le_rfl)
    (Flag.nested_prefixThr H' π N le_rfl) (N * c) b
  change _ ≤ 1 + (Flag.intFlag (Flag.prefixThr H' π N le_rfl) _ (N * c)).expect D _
  rw [h3, hD, mul_one]
  change _ ≤ 1 + (b - ∑ j : Fin (N + 1), if (j : ℕ) < b then
    D.dim (thresholds (m := N + 1) (fun k => H' (π k)) j) else 0)
  linarith

/-- The second moment of the centered insertion sums, averaged over orders, at a threshold where
the indicators are centered. -/
private theorem expect_pos_part_avg_le (hD : D.dim (PPExpr.top : PPExpr K J Unit) = 1)
    (H' : Fin N → PPExpr K J Unit) {c ε v : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hv : 0 < v)
    (hcenter : ∀ Q : FlagCompletion D, 𝔼 i, (FlagCompletion.insertionSpace D).pair Q
      (Flag.centeredInd H' D c i ()) ≤ ε * dist Q (FlagCompletion.insertionSpace D).base)
    (g : ℝ → ℝ) (hg : ∀ x, g x ≤ x ^ 2 / (4 * v)) :
    𝔼 π : Equiv.Perm (Fin N), (Flag.prefixFlag H' π c N le_rfl).expect D g ≤
      (√(5 * N) + ε * N) ^ 2 / (4 * v) := by
  have h := Flag.expect_sq_prefixFlag_le H' D c hD.le hc0 hc1 hcenter
  calc 𝔼 π : Equiv.Perm (Fin N), (Flag.prefixFlag H' π c N le_rfl).expect D g
      ≤ 𝔼 π : Equiv.Perm (Fin N),
          (Flag.prefixFlag H' π c N le_rfl).expect D (fun x => x ^ 2) / (4 * v) :=
        Finset.expect_le_expect fun π _ => expect_le_second_moment D _ hg
    _ = (𝔼 π : Equiv.Perm (Fin N),
          (Flag.prefixFlag H' π c N le_rfl).expect D (fun x => x ^ 2)) / (4 * v) := by
        rw [Finset.expect_div]
    _ ≤ (√(5 * N) + ε * N) ^ 2 / (4 * v) := div_le_div_of_nonneg_right h (by positivity)

/-- A positive threshold measures rank loss and a negative one measures missing dimension.
Both errors are positive parts at distance `b / 2 ^ j` from the centered insertion sum. -/
private theorem dyadic_rank_gap_le (hD : D.dim (PPExpr.top : PPExpr K J Unit) = 1)
    (hNb : N = 2 * b) (hb : 0 < b) {ε : ℝ} (j : ℕ) (positive : Bool)
    (H : Fin N → PPExpr K J Unit)
    (rank : Equiv.Perm (Fin N) → ℝ)
    (hrank : ∀ π, ∑ k : Fin b, D.dim (thresholds (m := b) (fun i => H (π i)) k) - 1 ≤ rank π)
    (hcenter : ∀ Q : FlagCompletion D, 𝔼 i, (FlagCompletion.insertionSpace D).pair Q
      (Flag.centeredInd H D (1 / 2 - (if positive then 1 else -1) / 2 ^ (j + 1)) i ()) ≤
        ε * dist Q (FlagCompletion.insertionSpace D).base) :
    𝔼 π, ((if positive then ∑ i, D.dim (H i) else (b : ℝ)) - rank π) ≤
      1 + (√(5 * (N : ℝ)) + ε * N) ^ 2 / (2 * (N : ℝ)) * 2 ^ j := by
  let σ : ℝ := if positive then 1 else -1
  let c := 1 / 2 - σ / 2 ^ (j + 1)
  let v := (b : ℝ) / 2 ^ j
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hN : (N : ℝ) = 2 * b := by exact_mod_cast hNb
  have hv : 0 < v := by unfold v; positivity
  have hc : 0 ≤ c ∧ c ≤ 1 := by
    have small : (1 : ℝ) / 2 ^ (j + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show 1 ≤ j + 1 by omega))
    have pos : 0 < (1 : ℝ) / 2 ^ (j + 1) := by positivity
    cases positive <;> simp only [c, σ, Bool.false_eq_true, ↓reduceIte, neg_div] <;>
      constructor <;> linarith only [pos, small]
  let g := fun x : ℝ => max (σ * (x + N * c - b)) 0
  have bound (x : ℝ) : g x ≤ x ^ 2 / (4 * v) := by
    have offset : (N : ℝ) * c = b - σ * v := by
      rw [hN]
      dsimp only [c, v]
      rw [pow_succ]
      field_simp
    have hsq : σ ^ 2 = 1 := by cases positive <;> norm_num [σ]
    have shift : σ * (x + N * c - b) = σ * x - v := by
      rw [offset]
      linear_combination -v * hsq
    simpa only [g, shift, mul_pow, hsq, one_mul] using max_sub_zero_le_sq_div (σ * x) hv
  have per (π : Equiv.Perm (Fin N)) :
      (if positive then ∑ i, D.dim (H i) else (b : ℝ)) - rank π ≤
        1 + (Flag.prefixFlag H π c N le_rfl).expect D g := by
    have hbN : b ≤ N + 1 := by omega
    cases positive
    · simpa only [g, σ, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_sub] using
        deficit_le_shortfall D hD hbN π H c _ (hrank π)
    · simpa only [g, σ, one_mul, ↓reduceIte] using rankLoss_le_excess D hbN π H c _ (hrank π)
  refine (Finset.expect_le_expect (fun π _ => per π)).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const]
  have avg := expect_pos_part_avg_le D hD H hc.1 hc.2 hv hcenter g bound
  refine (add_le_add_right avg 1).trans ?_
  rw [hN]
  dsimp only [v]
  apply le_of_eq
  field_simp
  ring

/-- **One Vandermonde matrix with small integrated rank loss** [OpenAI2026HamiltonianPermanent,
proof of Theorem 8.1, Section 10.3]: if the centered indicators are centered up to `ε` at the
dyadic thresholds `± M / 2^j`, `1 ≤ j ≤ L`, some pairwise distinct parameters give integrated rank
loss on `[0, 2M]` and integrated missing dimension on `[-2M, 0]` at most
`2 M (3 + (L + 2) (√(5N) + ε N)² / (2N))`, `N = 2b`. -/
theorem exists_vandermonde_rankLoss_le [Infinite K] (hD : D.dim (PPExpr.top : PPExpr K J Unit) = 1)
    {N b : ℕ} (hNb : N = 2 * b) (hb : 0 < b) {M ε : ℝ} (hM : 0 ≤ M) {L : ℕ}
    (hNL : (N : ℝ) ≤ 2 ^ L) (H : Fin N → ℝ → PPExpr K J Unit)
    (hanti : ∀ t : Fin N → K,
      AntitoneOn (fun s => ∑ i, D.dim (H i s) - vandRank D b H t s) (Ici 0) ∧
        AntitoneOn (fun u => (b : ℝ) - vandRank D b H t (-u)) (Ici 0))
    (hcenter : ∀ j : ℕ, 1 ≤ j → j ≤ L → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ Q : FlagCompletion D,
      𝔼 i, (FlagCompletion.insertionSpace D).pair Q
        (Flag.centeredInd (fun i => H i (σ * (M / 2 ^ j))) D (1 / 2 - σ / 2 ^ (j + 1)) i ()) ≤
          ε * dist Q (FlagCompletion.insertionSpace D).base) :
    ∃ t : Fin N → K, Function.Injective t ∧
      (∫ s in (0 : ℝ)..2 * M, (∑ i, D.dim (H i s) - vandRank D b H t s)) +
        (∫ s in (0 : ℝ)..2 * M, ((b : ℝ) - vandRank D b H t (-s))) ≤
          2 * (M * (1 + 2 * 1 + (L + 2) * ((√(5 * (N : ℝ)) + ε * N) ^ 2 / (2 * (N : ℝ))))) := by
  have hL : 1 ≤ L := by
    by_contra! h
    rw [show L = 0 by omega, pow_zero] at hNL
    have : N ≤ 1 := by exact_mod_cast hNL
    omega
  -- the dyadic tests, and parameters for every order
  let sel : Bool × Fin L → ℝ := fun p => (if p.1 then 1 else -1) * (M / 2 ^ ((p.2 : ℕ) + 1))
  have hpar : ∀ π : Equiv.Perm (Fin N), ∃ t : Fin N → K, Function.Injective t ∧ ∀ p,
      ∑ j : Fin b, D.dim (thresholds (m := b) (fun k => H (π k) (sel p)) j) - 1 ≤
        D.dim (PPExpr.addImg (PPExpr.zero (Fin b)) (fun k => H (π k) (sel p))
          fun k => powVec b (t k)) := fun π => by
    obtain ⟨t, ht, -, h⟩ := D.vandermonde_insertion b N (fun p k => H (π k) (sel p)) one_pos ∅
    exact ⟨t, ht, h⟩
  choose tπ htπ hdimπ using hpar
  let t := fun π => tπ π ∘ π.symm
  let Kp := fun π s => ∑ i, D.dim (H i s) - vandRank D b H (t π) s
  let Km := fun π u => (b : ℝ) - vandRank D b H (t π) (-u)
  have hKp0 : 𝔼 π, Kp π 0 ≤ 1 * 2 ^ L := by
    rw [one_mul]
    refine Finset.expect_le Finset.univ_nonempty fun π _ => ?_
    have hsum : ∑ i, D.dim (H i 0) ≤ ∑ _i : Fin N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← hD]
      exact D.dim_mono fun _ _ _ _ => by rw [PPExpr.eval_top]; exact le_top
    exact (sub_le_self _ (D.dim_nonneg _)).trans (hsum.trans (by simpa using hNL))
  have hKm0 : 𝔼 π, Km π 0 ≤ 1 * 2 ^ L := by
    rw [one_mul]
    have hbN : (b : ℝ) ≤ N := by exact_mod_cast (show b ≤ N by omega)
    exact Finset.expect_le Finset.univ_nonempty fun π _ =>
      (sub_le_self _ (D.dim_nonneg _)).trans (hbN.trans hNL)
  have test (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) (sign : Bool) :
      𝔼 π, (if sign then Kp else Km) π (M / 2 ^ j) ≤
        1 + (√(5 * (N : ℝ)) + ε * N) ^ 2 / (2 * (N : ℝ)) * 2 ^ j := by
    let σ : ℝ := if sign then 1 else -1
    let u := σ * (M / 2 ^ j)
    have hσ : σ = 1 ∨ σ = -1 := by cases sign <;> simp [σ]
    have hrank (π : Equiv.Perm (Fin N)) :
        ∑ k : Fin b, D.dim (thresholds (m := b) (fun i => H (π i) u) k) - 1 ≤
          vandRank D b H (t π) u := by
      rw [vandRank, ← dim_addImg_comp_equiv D _ _ _ π]
      have hu : sel (sign, ⟨j - 1, by omega⟩) = u := by
        simp only [sel, Nat.sub_add_cancel hj, σ, u]
      have h := hdimπ π (sign, ⟨j - 1, by omega⟩)
      rw [hu] at h
      simpa only [t, Function.comp_def, Equiv.symm_apply_apply] using h
    have h := dyadic_rank_gap_le D hD hNb hb j sign (fun i => H i u)
      (fun π => vandRank D b H (t π) u) hrank (hcenter j hj hjL σ hσ)
    cases sign <;> simpa only [Kp, Km, u, σ, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
      one_mul] using h
  -- dyadic integration and the choice of an order
  have hIp := Fintype.expect_intervalIntegral_zero_two_mul_le (K := Kp) hM zero_le_one hL
    (fun π => (hanti (t π)).1) hKp0 (fun j hj hjL => test j hj hjL true)
  have hIm := Fintype.expect_intervalIntegral_zero_two_mul_le (K := Km) hM zero_le_one hL
    (fun π => (hanti (t π)).2) hKm0 (fun j hj hjL => test j hj hjL false)
  obtain ⟨π, -, hπ⟩ := Finset.exists_le_of_expect_le (s := Finset.univ)
    (f := fun π => (∫ s in (0 : ℝ)..2 * M, Kp π s) + ∫ s in (0 : ℝ)..2 * M, Km π s)
    (a := 2 * (M * (1 + 2 * 1 + (L + 2) * ((√(5 * (N : ℝ)) + ε * N) ^ 2 / (2 * (N : ℝ))))))
    Finset.univ_nonempty (by
      rw [Finset.expect_add_distrib]
      linarith)
  exact ⟨t π, (htπ π).comp π.symm.injective, hπ⟩

/-- **One Vandermonde matrix with small integrated rank loss at all thresholds**
[OpenAI2026HamiltonianPermanent, proof of Theorem 8.1, Section 10.3]: with exponential tails of
the event dimensions beyond `± 2M`, the integrated rank loss over `[0, T]` and missing dimension
over `[-T, 0]` are at most `2 M (3 + (L + 2) (√(5N) + ε N)² / (2N)) + (N + b) e^{-M}` for every
`T ≥ 2M`. -/
theorem exists_vandermonde_rankLoss_le_of_tails [Infinite K]
    (hD : D.dim (PPExpr.top : PPExpr K J Unit) = 1)
    {N b : ℕ} (hNb : N = 2 * b) (hb : 0 < b) {M ε : ℝ} (hM : 0 ≤ M) {L : ℕ}
    (hNL : (N : ℝ) ≤ 2 ^ L) (H : Fin N → ℝ → PPExpr K J Unit)
    (hanti : ∀ t : Fin N → K,
      AntitoneOn (fun s => ∑ i, D.dim (H i s) - vandRank D b H t s) (Ici 0) ∧
        AntitoneOn (fun u => (b : ℝ) - vandRank D b H t (-u)) (Ici 0))
    (hcenter : ∀ j : ℕ, 1 ≤ j → j ≤ L → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ Q : FlagCompletion D,
      𝔼 i, (FlagCompletion.insertionSpace D).pair Q
        (Flag.centeredInd (fun i => H i (σ * (M / 2 ^ j))) D (1 / 2 - σ / 2 ^ (j + 1)) i ()) ≤
          ε * dist Q (FlagCompletion.insertionSpace D).base)
    (htailHi : ∀ i s, 2 * M ≤ s → D.dim (H i s) ≤ Real.exp (M - s))
    (htailLo : ∀ i s, s ≤ -(2 * M) → 1 - D.dim (H i s) ≤ Real.exp (M + s)) :
    ∃ t : Fin N → K, Function.Injective t ∧ ∀ T, 2 * M ≤ T →
      (∫ s in (0 : ℝ)..T, (∑ i, D.dim (H i s) - vandRank D b H t s)) +
        (∫ s in (0 : ℝ)..T, ((b : ℝ) - vandRank D b H t (-s))) ≤
          2 * (M * (1 + 2 * 1 + (L + 2) * ((√(5 * (N : ℝ)) + ε * N) ^ 2 / (2 * (N : ℝ))))) +
            (N + b) * Real.exp (-M) := by
  obtain ⟨t, ht, hbound⟩ := exists_vandermonde_rankLoss_le D hD hNb hb hM hNL H hanti
    hcenter
  refine ⟨t, ht, fun T hT => ?_⟩
  set Kp : ℝ → ℝ := fun s => ∑ i, D.dim (H i s) - vandRank D b H t s
  set Km : ℝ → ℝ := fun u => (b : ℝ) - vandRank D b H t (-u)
  have hKp : AntitoneOn Kp (Ici 0) := (hanti t).1
  have hKm : AntitoneOn Km (Ici 0) := (hanti t).2
  have h2M : 0 ≤ 2 * M := by linarith
  have hsplit : ∀ {K' : ℝ → ℝ}, AntitoneOn K' (Ici 0) →
      ∫ s in (0 : ℝ)..T, K' s = (∫ s in (0 : ℝ)..2 * M, K' s) + ∫ s in 2 * M..T, K' s :=
    fun hK => (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_ici hK le_rfl h2M)
      (intervalIntegrable_of_ici hK h2M hT)).symm
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hbnn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hrk0 : ∀ s, 0 ≤ vandRank D b H t s := fun s => D.dim_nonneg _
  have hTp : ∫ s in 2 * M..T, Kp s ≤ N * Real.exp (-M) :=
    intervalIntegral_le_of_exp_tail hM hNnn hT hKp fun s hs => by
      have h1 : ∑ i, D.dim (H i s) ≤ ∑ _i : Fin N, Real.exp (M - s) :=
        Finset.sum_le_sum fun i _ => htailHi i s hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      simp only [Kp]
      linarith [hrk0 s]
  have hbN : b ≤ N := by omega
  have hTm : ∫ s in 2 * M..T, Km s ≤ b * Real.exp (-M) :=
    intervalIntegral_le_of_exp_tail hM hbnn hT hKm fun u hu => by
      have h1 := dim_addImg_comp_le D (PPExpr.zero (Fin b)) (fun i => H i (-u))
        (fun i => powVec b (t i)) (Fin.castLE hbN)
      have h2 := dim_addImg_zero_eq_sum_of_linearIndependent D
        (fun k : Fin b => H (Fin.castLE hbN k) (-u)) (c := fun k => powVec b (t (Fin.castLE hbN k)))
        (Matrix.linearIndependent_rows_of_det_ne_zero
          (Matrix.det_vandermonde_ne_zero_iff.mpr (ht.comp (Fin.castLE_injective hbN))))
      have h3 : ∑ k : Fin b, (1 - Real.exp (M - u)) ≤
          ∑ k : Fin b, D.dim (H (Fin.castLE hbN k) (-u)) :=
        Finset.sum_le_sum fun k _ => by
          have := htailLo (Fin.castLE hbN k) (-u) (by linarith)
          rw [show M + -u = M - u by ring] at this
          linarith
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      simp only [Km, vandRank]
      simp only [Function.comp_def] at h1 h2
      linarith
  rw [hsplit hKp, hsplit hKm]
  rw [add_mul]
  linarith only [hbound, hTp, hTm]

end Cslib.SubspaceExpr
