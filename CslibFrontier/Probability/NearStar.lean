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
  refine (intervalIntegral.integral_mono_on hT (intervalIntegrable_of_ici hK (by positivity) hT)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun _ ht => htail _ ht.1).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left Real.exp,
    integral_exp, show M - 2 * M = -M by ring]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hD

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
  refine sum_bij (fun j _ => Fin.castLE hb j) (fun j _ => by simp)
    (fun _ _ _ _ h => Fin.castLE_injective hb h)
    (fun j hj => ⟨⟨j, (mem_filter.1 hj).2⟩, mem_univ _, rfl⟩)
    fun j _ => congrArg D.dim (thresholds_val H j j.isLt (by omega))

variable {N b : ℕ}

/-- **The rank loss of one order is at most one plus the excess of its insertion sum.** -/
private theorem rankLoss_le_excess (hb : b ≤ N + 1) (π : Equiv.Perm (Fin N))
    (H' : Fin N → PPExpr K J Unit)
    (c r : ℝ) (hr : ∑ j : Fin b, D.dim (thresholds (m := b) (fun k => H' (π k)) j) - 1 ≤ r) :
    ∑ i, D.dim (H' i) - r ≤
      1 + (Flag.prefixFlag H' π c N le_rfl).expect D (fun x => max (x + N * c - b) 0) := by
  have h1 := (sum_dim_thresholds D (m := N + 1) (fun k => H' (π k)) (by omega)).trans
    (Equiv.sum_comp π fun i => D.dim (H' i))
  have h2 := sum_dim_thresholds_lt D hb fun k => H' (π k)
  have hsplit := sum_filter_add_sum_filter_not univ (fun j : Fin (N + 1) => j.val < b)
    fun j => D.dim (thresholds (m := N + 1) (fun k => H' (π k)) j)
  simp only [sum_filter, not_lt] at hsplit
  rw [Flag.prefixFlag, Flag.expect_excess]
  simp only [Flag.prefixThr, Fin.castLE_rfl, id_eq]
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
  rw [Flag.prefixFlag, Flag.expect_shortfall, hD, mul_one]
  simp only [Flag.prefixThr, Fin.castLE_rfl, id_eq]
  linarith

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
  have hN : (N : ℝ) = 2 * b := by exact_mod_cast hNb
  have hc : 0 ≤ c ∧ c ≤ 1 := by
    have small : (1 : ℝ) / 2 ^ (j + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))
    cases positive <;> simp only [c, σ, Bool.false_eq_true, ↓reduceIte, neg_div] <;>
      constructor <;> linarith [show (0 : ℝ) < 1 / 2 ^ (j + 1) by positivity]
  let g := fun x : ℝ => max (σ * (x + N * c - b)) 0
  have bound (x : ℝ) : g x ≤ x ^ 2 / (4 * v) := by
    have hsq : σ ^ 2 = 1 := by cases positive <;> norm_num [σ]
    have shift : σ * (x + N * c - b) = σ * x - v := by
      cases positive <;>
        simp only [σ, c, v, hN, Bool.false_eq_true, ↓reduceIte, pow_succ, div_mul_eq_div_div] <;>
        ring
    simpa only [g, shift, mul_pow, hsq, one_mul] using
      max_sub_zero_le_sq_div (σ * x) (by positivity)
  calc
    _ ≤ 𝔼 π, (1 + (Flag.prefixFlag H π c N le_rfl).expect D (fun x => x ^ 2) / (4 * v)) := by
      refine Finset.expect_le_expect fun π _ =>
        le_trans (b := 1 + (Flag.prefixFlag H π c N le_rfl).expect D g) ?_ (add_le_add le_rfl ?_)
      · cases positive
        · simpa only [g, σ, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_sub] using
            deficit_le_shortfall D hD (by omega) π H c _ (hrank π)
        · simpa only [g, σ, one_mul, ↓reduceIte] using
            rankLoss_le_excess D (by omega) π H c _ (hrank π)
      · exact ((Flag.prefixFlag H π c N le_rfl).expect_mono bound).trans_eq <| by
          simp only [Flag.expect, sum_div, mul_div_assoc]
    _ = 1 + (𝔼 π, (Flag.prefixFlag H π c N le_rfl).expect D (fun x => x ^ 2)) / (4 * v) := by
      rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_div]
    _ ≤ 1 + (√(5 * (N : ℝ)) + ε * N) ^ 2 / (4 * v) := by
      gcongr
      exact Flag.expect_sq_prefixFlag_le H D c hD.le hc.1 hc.2 hcenter
    _ = _ := by simp only [hN, v, div_eq_mul_inv, mul_inv, inv_inv]; ring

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
  have hL : 1 ≤ L := Nat.pos_of_ne_zero fun h => by
    have : N ≤ 1 := by exact_mod_cast (by simpa [h] using hNL : (N : ℝ) ≤ 1)
    omega
  -- the dyadic tests, and parameters for every order
  let sel : Bool × Fin L → ℝ := fun p => (if p.1 then 1 else -1) * (M / 2 ^ ((p.2 : ℕ) + 1))
  choose tπ htπ _ hdimπ using fun π : Equiv.Perm (Fin N) =>
    D.vandermonde_insertion b N (fun p k => H (π k) (sel p)) one_pos ∅
  let t := fun π => tπ π ∘ π.symm
  let Kp := fun π s => ∑ i, D.dim (H i s) - vandRank D b H (t π) s
  let Km := fun π u => (b : ℝ) - vandRank D b H (t π) (-u)
  have hKp0 : 𝔼 π, Kp π 0 ≤ 1 * 2 ^ L :=
    Finset.expect_le univ_nonempty fun π _ => (sub_le_self _ (D.dim_nonneg _)).trans <|
      (show ∑ i, D.dim (H i 0) ≤ ∑ _i : Fin N, (1 : ℝ) from sum_le_sum fun i _ =>
        hD ▸ D.dim_mono fun _ _ _ _ => by simp [PPExpr.eval_top]).trans (by simpa using hNL)
  have hKm0 : 𝔼 π, Km π 0 ≤ 1 * 2 ^ L :=
    Finset.expect_le univ_nonempty fun π _ => (sub_le_self _ (D.dim_nonneg _)).trans <|
      (show (b : ℝ) ≤ N by exact_mod_cast (by omega : b ≤ N)).trans (by simpa using hNL)
  have test (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L) (sign : Bool) :
      𝔼 π, (if sign then Kp else Km) π (M / 2 ^ j) ≤
        1 + (√(5 * (N : ℝ)) + ε * N) ^ 2 / (2 * (N : ℝ)) * 2 ^ j := by
    let σ : ℝ := if sign then 1 else -1
    have h := dyadic_rank_gap_le D hD hNb hb j sign (fun i => H i (σ * (M / 2 ^ j)))
      (fun π => vandRank D b H (t π) (σ * (M / 2 ^ j))) (fun π => by
        rw [vandRank, ← dim_addImg_comp_equiv D _ _ _ π]
        simpa only [sel, Nat.sub_add_cancel hj, t, Function.comp_def, Equiv.symm_apply_apply]
          using hdimπ π (sign, ⟨j - 1, by omega⟩))
      (hcenter j hj hjL σ (by cases sign <;> simp [σ]))
    cases sign <;> simpa only [Kp, Km, σ, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
      one_mul] using h
  -- dyadic integration and the choice of an order
  have hIp := Fintype.expect_intervalIntegral_zero_two_mul_le (K := Kp) hM zero_le_one hL
    (fun π => (hanti (t π)).1) hKp0 (fun j hj hjL => test j hj hjL true)
  have hIm := Fintype.expect_intervalIntegral_zero_two_mul_le (K := Km) hM zero_le_one hL
    (fun π => (hanti (t π)).2) hKm0 (fun j hj hjL => test j hj hjL false)
  refine (Finset.exists_le_of_expect_le univ_nonempty
    (f := fun π => (∫ s in (0 : ℝ)..2 * M, Kp π s) + ∫ s in (0 : ℝ)..2 * M, Km π s) ?_).elim
    fun π hπ => ⟨t π, (htπ π).comp π.symm.injective, hπ.2⟩
  rw [Finset.expect_add_distrib]
  linarith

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
  obtain ⟨t, ht, hbound⟩ := exists_vandermonde_rankLoss_le D hD hNb hb hM hNL H hanti hcenter
  refine ⟨t, ht, fun T hT => ?_⟩
  set Kp : ℝ → ℝ := fun s => ∑ i, D.dim (H i s) - vandRank D b H t s
  set Km : ℝ → ℝ := fun u => (b : ℝ) - vandRank D b H t (-u)
  have hsplit {K' : ℝ → ℝ} (hK : AntitoneOn K' (Ici 0)) :
      ∫ s in (0 : ℝ)..T, K' s = (∫ s in (0 : ℝ)..2 * M, K' s) + ∫ s in 2 * M..T, K' s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_ici hK le_rfl (by linarith))
      (intervalIntegrable_of_ici hK (by linarith) hT)).symm
  have hTp : ∫ s in 2 * M..T, Kp s ≤ N * Real.exp (-M) :=
    intervalIntegral_le_of_exp_tail hM (Nat.cast_nonneg _) hT (hanti t).1 fun s hs =>
      (sub_le_self _ (D.dim_nonneg _)).trans <| by
        simpa using sum_le_sum fun i (_ : i ∈ Finset.univ) => htailHi i s hs
  let f : Fin b → Fin N := Fin.castLE (by omega)
  have hTm : ∫ s in 2 * M..T, Km s ≤ b * Real.exp (-M) :=
    intervalIntegral_le_of_exp_tail hM (Nat.cast_nonneg _) hT (hanti t).2 fun u hu =>
      sub_le_comm.1 <|
        ((by simp : (b : ℝ) - b * Real.exp (M - u) = ∑ _k : Fin b, (1 - Real.exp (M - u))).trans_le
          (sum_le_sum fun k _ => sub_le_comm.1
            ((sub_eq_add_neg M u).symm ▸ htailLo (f k) (-u) (by linarith)))).trans <|
          (dim_addImg_zero_eq_sum_of_linearIndependent D _ (c := fun k => powVec b (t (f k)))
            (Matrix.linearIndependent_rows_of_det_ne_zero
              (Matrix.det_vandermonde_ne_zero_iff.mpr
                (ht.comp (Fin.castLE_injective _))))).symm.trans_le
            (dim_addImg_comp_le D _ (fun i => H i (-u)) (fun i => powVec b (t i)) f)
  rw [hsplit (hanti t).1, hsplit (hanti t).2, add_mul]
  linarith

end Cslib.SubspaceExpr
