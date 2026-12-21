/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.ShiftedHankel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An explicit family with small correlation against circuits with 2.8 binary gates per bit

Use 24 shift bits per row. The extra visible inputs cost only 26 bits per row
of 2^24 data bits. A circuit missing many data bits admits an empty crossing cut.
Otherwise the read count lowers the cycle rank enough to use a matched-pair layout.
Unary and constant gates are free.

Write `B = 2^24 = 16777216`, `l = ⌊m/10^6⌋`. The number of input bits per row
is at most `B + 27` for large `m`, allowing up to one extra padding bit per row.
With at least `5 l B` unread data bits the cut on unread positions has polar rank at least
`2 l B` outside the exceptional seeds. Otherwise a bisection attains rank at least
`499998 l B` outside its exceptional seeds. Both cases use the same deviation
`γ = 10^(-6)` and Hankel rank loss `t = l`. The last step absorbs the fixed factors
in the two tail bounds into a conservative exponential rate. This explicit shared-seed
shifted-Hankel construction and correlation bound are original to this library.

## Main definitions

* `Cslib.Circuits.Frontier.shiftedHankelFamily` is the explicit target family at length `N`.

## Main results

* `Cslib.Circuits.Frontier.eventually_abs_correlation_shiftedHankelFamily_le`
  applies to every sufficiently large input length, including visible padding.
-/

public section
namespace Cslib.Circuits.Frontier
open Asymptotics Cslib.ForMathlib.Asymptotics Filter Set

universe v

private theorem eventually_shiftedHankel_layout :
    ∀ᶠ m : ℕ in atTop, ∀ (V E : Type) [Finite V] [Finite E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → G.Loopless → G.MaxDegreeLE 3 →
      ∀ s : ℕ, 5 * s ≤ 14 * (16777243 * m) →
      G.cycleRank + 16777216 * m ≤ s + 1 + 5 * (m / 1000000) * 16777216 →
      Nat.card V ≤ 20 * s + 16 * (16777243 * m) + 11 →
      ∃ π : Layout V, G.width π + 1 + 2 * (m / 1000000) ≤
        2 ^ 24 * (499998 * (m / 1000000)) := by
  obtain ⟨C, hC⟩ := layoutBound_pairBound (1 / 100000000) (by norm_num)
  filter_upwards [eventually_const_le_mul (C + 10 ^ 14) (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (10 ^ 14)] with m hm hm'
  intro V E _ _ G hconn hloop hdeg s hs hβ hV
  obtain ⟨π, hπ⟩ := hC V E G hconn hloop hdeg
  refine ⟨π, ?_⟩
  unfold Gaussian.PairBound.pairBoundCoefficient at hπ
  have hs' : (5 : ℝ) * s ≤ 14 * (16777243 * (m : ℝ)) := by exact_mod_cast hs
  have hv : (Nat.card V : ℝ) ≤ 20 * s + 16 * (16777243 * (m : ℝ)) + 11 := by
    exact_mod_cast hV
  set l := m / 1000000
  have hc : (G.cycleRank : ℝ) + 16777216 * m ≤ s + 1 + 5 * (l : ℝ) * 16777216 := by
    exact_mod_cast hβ
  have hl : (m : ℝ) ≤ 1000000 * (l : ℝ) + 1000000 := by
    exact_mod_cast (by omega : m ≤ 1000000 * l + 1000000)
  have hm0 : (10 : ℝ) ^ 14 ≤ m := by exact_mod_cast hm'
  exact_mod_cast (show (G.width π : ℝ) + 1 + 2 * (l : ℝ) ≤
      2 ^ 24 * (499998 * (l : ℝ)) by linarith only [hπ, hs', hv, hc, hm, hl, hm0])

private theorem shiftedHankel_gap {w r t : ℕ} (hw : w + 1 + 2 * t ≤ r) :
    2 * (2 : ℝ) ^ w ≤ ((2 ^ t : ℝ)⁻¹) ^ 2 * 2 ^ r := by
  rw [inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm (2 : ℝ),
    ← pow_succ, ← pow_add, mul_comm t]
  exact pow_le_pow_right₀ (by norm_num) hw

private theorem shiftedHankel_error {m N : ℕ} (hm : 10 ^ 15 ≤ m)
    (hN : N ≤ 16777243 * m) :
    (2 ^ (m / 1000000) : ℝ)⁻¹ + 2 ^ 24 * (2 * Real.exp (-2 * m * (1 / 1000000 : ℝ) ^ 2) +
      (2 ^ (m / 1000000))⁻¹) ≤ (2 : ℝ) ^ (-(N : ℝ) / 10 ^ 19) := by
  let y : ℝ := -(N : ℝ) / 10 ^ 19
  have hn : (N : ℝ) ≤ 16777243 * (m : ℝ) := by exact_mod_cast hN
  have hm' : (10 : ℝ) ^ 15 ≤ m := by exact_mod_cast hm
  have hy : y - 26 ≤ 0 := by unfold y; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hl : (m : ℝ) ≤ 1000000 * (↑(m / 1000000 : ℕ) : ℝ) + 1000000 := by
    exact_mod_cast (by omega : m ≤ 1000000 * (m / 1000000) + 1000000)
  have ha : (2 ^ (m / 1000000) : ℝ)⁻¹ ≤ (2 : ℝ) ^ (y - 26) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold y
    linarith
  have hb : Real.exp (-2 * m * (1 / 1000000 : ℝ) ^ 2) ≤ (2 : ℝ) ^ (y - 26) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    have h := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)) hy
    unfold y at h ⊢
    linarith
  have he : (2 : ℝ) ^ (y - 26) = 2 ^ y / (2 : ℝ) ^ 26 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_ofNat]
  change _ ≤ (2 : ℝ) ^ y
  linarith only [ha, hb, he, show 0 ≤ (2 : ℝ) ^ y by positivity]

private theorem cycleRank_add_data_le_of_few_unread {σ : Signature.{v}} {n k : ℕ}
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (hfan : c.FanInAtMost 2) {d : ℕ}
    (hread : (Fin.castAdd k ⁻¹' (Compiler.network c I fun _ => Acc).read)ᶜ.ncard < d) :
    (Compiler.graph c).cycleRank + n ≤ c.multiarySize + 1 + d := by
  let R := (Compiler.network c I fun _ => Acc).read
  let Y : Set (Fin n) := Fin.castAdd k ⁻¹' R
  have hi : Y.ncard ≤ R.ncard := Set.ncard_le_ncard_of_injOn (Fin.castAdd k)
    (fun _ h => h) (Fin.castAdd_injective n k).injOn
  have hy : Y.ncard + Yᶜ.ncard = n := (ncard_add_ncard_compl Y).trans (Nat.card_fin _)
  have hb : (Compiler.graph c).cycleRank + R.ncard ≤ c.multiarySize + 1 := by
    simpa using Compiler.cycleRank_add_ncard_read_le_multiarySize I (fun _ => Acc)
      hfan (Compiler.connected c)
  change Yᶜ.ncard < d at hread
  omega

private theorem shiftedHankel_half (m : ℕ) :
    5 * (m / 1000000) * 16777216 ≤ m * 2 ^ 24 / 2 := by
  have h : 10 * (m / 1000000) ≤ m := by omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (2 ^ 24) h)

private theorem shiftedHankel_sizes {m l : ℕ} (hl : l = m / 1000000) (hm : 1000000 ≤ m) :
    ((↑(2 * l + l) + m * (1 / 1000000 : ℝ)) * 2 ^ 24 ≤
      (↑(5 * l * 16777216 : ℕ) : ℝ)) ∧
    ((↑(499998 * l + l) + m * (1 / 1000000 : ℝ)) * 2 ^ 24 ≤
      (↑(m * 2 ^ 24 / 2 : ℕ) : ℝ)) := by
  have hu : (m : ℝ) ≤ 2000000 * (l : ℝ) := by exact_mod_cast (by omega : m ≤ 2000000 * l)
  have hd : 1000000 * (l : ℝ) ≤ m := by exact_mod_cast (by omega : 1000000 * l ≤ m)
  have hh : m * 2 ^ 24 / 2 = m * 8388608 := by omega
  rw [hh]
  push_cast
  constructor <;> linarith

private theorem eventually_shiftedHankel_rows :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℕ, u ≤ m →
      let N := m * 2 ^ 24 + (m * 24 + (m + m - 1 + u))
      ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool) (c : Circuit σ N 1),
        c.FanInAtMost 2 → 5 * c.multiarySize ≤ 14 * N →
        |correlation (shiftedHankelTarget m 24 u) {x | c.eval I x 0 ∈ Acc}| ≤
          (2 : ℝ) ^ (-(N : ℝ) / 10 ^ 19) := by
  filter_upwards [eventually_shiftedHankel_layout, eventually_ge_atTop (10 ^ 15)] with m hw hm
  intro u hu N σ I Acc c hfan hs
  have hN : N ≤ 16777243 * m := by unfold N; omega
  obtain ⟨c', heval, hfan', hmulti, hsize⟩ := c.exists_eval_eq_multiarySize_size_le I
  have hf := hfan' 2 hfan
  rw [← heval]
  refine le_trans ?_ (shiftedHankel_error hm hN)
  let l := m / 1000000
  let d := 5 * l * 16777216
  let k := m * 24 + (m + m - 1 + u)
  let R : Set (Fin (m * 2 ^ 24)) := Fin.castAdd k ⁻¹' (Compiler.network c' I fun _ => Acc).read
  obtain ⟨hsmall, hlarge⟩ := shiftedHankel_sizes (m := m) (l := l) rfl (by omega)
  have hγ : (0 : ℝ) ≤ 1 / 1000000 := by norm_num
  have he : 0 ≤ (2 ^ l : ℝ)⁻¹ := by positivity
  by_cases hr : d ≤ Rᶜ.ncard
  · have hd : d ≤ m * 2 ^ 24 / 2 := shiftedHankel_half m
    have hg := shiftedHankel_gap (w := 0) (r := 2 ^ 24 * (2 * l)) (t := l) (by omega)
    exact abs_correlation_shiftedHankelTarget_le_of_unread (m := m) (b := 24) (u := u)
      c' I Acc hγ he (2 * l) l d
      hd hr hsmall (by simpa only [pow_zero, mul_one] using hg)
  · have hc := cycleRank_add_data_le_of_few_unread c' I Acc hf (lt_of_not_ge hr)
    have hv := Compiler.card_vertex_le hf
    have hi := c'.innerSize_le_size
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hsize
    obtain ⟨π, hπ⟩ := hw _ _ (Compiler.graph c') (Compiler.connected c') Compiler.loopless
      (Compiler.maxDegreeLE le_rfl hf) c.multiarySize (by omega) (by omega) (by omega)
    exact abs_correlation_shiftedHankelTarget_le c' I Acc π hγ he (499998 * l) l hlarge
      (shiftedHankel_gap hπ)

/-- Fill as many rows as fit, allowing 24 shift bits and two Hankel seed bits per row.
The last Hankel bit and any remaining positions are padding. -/
@[expose] def shiftedHankelFamily (N : ℕ) : Set (BitString N) :=
  let m := N / 16777242
  let u := N - (m * 2 ^ 24 + (m * 24 + (m + m - 1)))
  let h : m * 2 ^ 24 + (m * 24 + (m + m - 1 + u)) = N := by omega
  {x | x ∘ Fin.cast h ∈ shiftedHankelTarget m 24 u}

/-- At every sufficiently large visible length `N`, the explicit shifted Hankel family
has absolute uniform correlation at most `2^(-N/10^19)` against any fan-in-two circuit
with at most `2.8 N` binary gates. Unary and constant gates are unrestricted. -/
theorem eventually_abs_correlation_shiftedHankelFamily_le :
    ∀ᶠ N : ℕ in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ N 1), c.FanInAtMost 2 → 5 * c.multiarySize ≤ 14 * N →
        |correlation (shiftedHankelFamily N) {x | c.eval I x 0 ∈ Acc}| ≤
          (2 : ℝ) ^ (-(N : ℝ) / 10 ^ 19) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 eventually_shiftedHankel_rows.{v}
  filter_upwards [eventually_ge_atTop (16777242 * (M + 16777242))] with N hN
  suffices ∀ m u : ℕ, M ≤ m → u ≤ m → ∀ N : ℕ,
      ∀ h : m * 2 ^ 24 + (m * 24 + (m + m - 1 + u)) = N,
      ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool) (c : Circuit σ N 1),
      c.FanInAtMost 2 → 5 * c.multiarySize ≤ 14 * N →
        |correlation {x | x ∘ Fin.cast h ∈ shiftedHankelTarget m 24 u}
          {x | c.eval I x 0 ∈ Acc}| ≤ (2 : ℝ) ^ (-(N : ℝ) / 10 ^ 19) by
    let m := N / 16777242
    let u := N - (m * 2 ^ 24 + (m * 24 + (m + m - 1)))
    exact this m u (by omega) (by omega) N (by omega)
  intro m u hm hu n h
  subst n
  intro σ I Acc c hfan hsize
  simp only [Fin.cast_refl, Function.comp_id, Set.ofPred_mem_eq]
  exact hM m hm u hu σ I Acc c hfan hsize

end Cslib.Circuits.Frontier
