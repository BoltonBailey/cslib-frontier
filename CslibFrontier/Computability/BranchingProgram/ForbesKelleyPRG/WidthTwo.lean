/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.FourierLevelL1
public import CslibFrontier.Probability.Fooling
import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.Internal.MatrixTruncation
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-invariant Fourier `L_{1,k}` and small-bias fooling for width-2 ROBPs

Proves level-`k` Fourier `ℓ₁` weight properties (`fourierLevelL1_comp_perm`,
`fourierLevelL1_signVal_eq_two_mul_bitVal`, `fools_of_isSmallBias_of_fourierLevelL1`), the
unconditional order-invariant bound `L_{1,k} ≤ 1` for width-`≤ 2` read-once branching programs
(`fourierLevelL1_evalPerm_bitVal_le_one`, `fourierLevelL1_evalPerm_signVal_le_two`), small-bias
fooling (`isSmallBias_fools_widthTwo_evalPerm`), and its `Powering`-backed existential corollary
(`exists_widthTwoPRG_fools_evalPerm`).

## Main results

* `Cslib.BitString.fourierLevelL1_comp_perm`: coordinate permutations preserve `fourierLevelL1`.
* `Cslib.BitString.fourierLevelL1_signVal_eq_two_mul_bitVal`: `signVal` doubles `fourierLevelL1`
  for `k ≥ 1`.
* `Cslib.BitString.fools_of_isSmallBias_of_fourierLevelL1`: small-bias fooling from a bound on
  `∑_{k ≥ 1} fourierLevelL1 f k`.
* `Cslib.BranchingPrograms.fourierLevelL1_evalPerm_bitVal_le_one`: every width-`≤ 2` ROBP under
  any coordinate permutation has level-`k` Fourier `ℓ₁` mass at most `1` for all `k ≥ 1`.
* `Cslib.BranchingPrograms.fourierLevelL1_evalPerm_signVal_le_two`: the `±1`-valued `L_{1,k} ≤ 2`
  form.
* `Cslib.BranchingPrograms.isSmallBias_fools_widthTwo_evalPerm`: any `δ`-biased distribution
  `(L * δ)`-fools every width-`≤ 2` ROBP in arbitrary coordinate order.
* `Cslib.BranchingPrograms.exists_widthTwoPRG_fools_evalPerm`: existential `O(log(L / ε))`-seed
  width-`≤ 2` ROBP generator via `Powering`.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.BitString

section LevelL1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fourierLevelL1_one_sub (f : (ι → Bool) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => 1 - f x) k = fourierLevelL1 f k := by
  refine sum_congr rfl fun S hS => ?_
  have hSne : S ≠ ∅ := (Finset.card_pos.1 (hk.trans_eq (mem_filter.1 hS).2.symm)).ne_empty
  rw [fourierCoeff_sub, fourierCoeff_const, ite_eq_right hSne, zero_sub, abs_neg]

/-- Permuting coordinates preserves the level-`k` Fourier `ℓ₁` weight `fourierLevelL1`. -/
theorem fourierLevelL1_comp_perm (π : Equiv.Perm ι) (f : (ι → Bool) → ℝ) (k : ℕ) :
    fourierLevelL1 (fun x => f (fun i => x (π i))) k = fourierLevelL1 f k := by
  refine Finset.sum_nbij' (Finset.map π.symm.toEmbedding) (Finset.map π.toEmbedding)
    (fun _ hS => by simpa [mem_filter] using hS) (fun _ hT => by simpa [mem_filter] using hT)
    (fun _ _ => by
      ext
      simp)
    (fun _ _ => by
      ext
      simp)
    fun S _ => ?_
  rw [← fourierCoeff_comp_arrowCongr π.symm f S]
  rfl

/-- For every `k ≥ 1`, the level-`k` Fourier `ℓ₁` weight of `signVal ∘ f` is twice that of
`bitVal ℝ ∘ f`. -/
theorem fourierLevelL1_signVal_eq_two_mul_bitVal (f : (ι → Bool) → Bool) {k : ℕ}
    (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => signVal (f x)) k = 2 * fourierLevelL1 (fun x => bitVal ℝ (f x)) k := by
  rw [fourierLevelL1, fourierLevelL1, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have h := fourierCoeff_bitVal_of_nonempty f
    (Finset.card_pos.1 (hk.trans_eq (mem_filter.1 hS).2.symm))
  have h2 : fourierCoeff (fun x => signVal (f x)) S =
      -(2 * fourierCoeff (fun x => bitVal ℝ (f x)) S) := by linarith
  rw [h2, abs_neg, abs_mul, abs_of_nonneg zero_le_two]

/-- A small-bias distribution fools any real function bounded by the sum of its level-`k`
Fourier `ℓ₁` weights for `1 ≤ k ≤ Fintype.card ι`. -/
theorem fools_of_isSmallBias_of_fourierLevelL1 {X : PMF (ι → Bool)} {ε B : ℝ}
    (hε : 0 ≤ ε) (hX : IsSmallBias ε X) (f : (ι → Bool) → ℝ)
    (hsum : ∑ k ∈ Finset.Icc 1 (Fintype.card ι), fourierLevelL1 f k ≤ B) :
    Fools X (B * ε) f := by
  have htotal : ∑ S ∈ Finset.univ.erase ∅, |fourierCoeff f S| =
      ∑ k ∈ Finset.Icc 1 (Fintype.card ι), fourierLevelL1 f k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 (Fintype.card ι))
      fun S hS => mem_Icc.2 ⟨Finset.card_pos.2 (ne_empty_iff_nonempty.1 (mem_erase.1 hS).1),
        card_le_univ S⟩]
    refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨And.right, fun hcard =>
      ⟨(Finset.card_pos.1 ((mem_Icc.1 hk).1.trans_eq hcard.symm)).ne_empty, hcard⟩⟩
  rw [Fools, sum_mul_eq_sum_fourierCoeff_mul_bias,
    ← Finset.add_sum_erase univ (fun S => fourierCoeff f S * bias X S) (mem_univ ∅),
    fourierCoeff_empty, bias_empty, mul_one, add_sub_cancel_left]
  calc |∑ S ∈ Finset.univ.erase ∅, fourierCoeff f S * bias X S|
      ≤ ∑ S ∈ Finset.univ.erase ∅, |fourierCoeff f S * bias X S| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ Finset.univ.erase ∅, |fourierCoeff f S| * ε :=
        sum_le_sum fun S hS => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hX S (ne_empty_iff_nonempty.1 (mem_erase.1 hS).1))
            (abs_nonneg _)
    _ = (∑ k ∈ Finset.Icc 1 (Fintype.card ι), fourierLevelL1 f k) * ε := by
        rw [← sum_mul, htotal]
    _ ≤ B * ε := mul_le_mul_of_nonneg_right hsum hε

end LevelL1

end Cslib.BitString

namespace Cslib.BranchingPrograms

open Cslib.BitString Cslib.Probability ForbesKelleyPRG.Internal

section WidthTwoFourier

private theorem fourierCoeff_prefix_eq_zero_of_ge {L : ℕ} (P : ReadOnceProgram L (Fin 2) Bool)
    (m : ℕ) {S : Finset (Fin L)} {j : Fin L} (hjS : j ∈ S) (hjm : m ≤ j.val) :
    fourierCoeff (fun x => if prefixState P m x = 1 then (1 : ℝ) else 0) S = 0 := by
  let y0 : Fin L → Bool := fun i => decide (i = j)
  let f : (Fin L → Bool) → ℝ := fun x => if prefixState P m x = 1 then 1 else 0
  have hpref : (fun x => f (x + y0)) = f := funext fun x =>
    congrArg (fun s => if s = 1 then (1 : ℝ) else 0) <|
      prefixState_agrees_of_lt P m fun i him => by
        have hij : i ≠ j := fun h => absurd (h ▸ him) (not_lt.2 hjm)
        simp [y0, Pi.add_apply, hij, Bool.zero_eq_false]
  have hchi_y0 : chi ℝ S y0 = -1 := by
    have hprod : chi ℝ S y0 = ∏ i ∈ S, if i = j then (-1 : ℝ) else 1 :=
      prod_congr rfl fun i _ => by by_cases hi : i = j <;> simp [y0, hi]
    rw [hprod, prod_ite_eq']
    simp [hjS]
  have heq := fourierCoeff_comp_add f y0 S
  rw [hpref, hchi_y0] at heq
  linarith

private theorem width2_affine_coeff_bounds {b00 b01 b10 b11 μ : ℝ}
    (hb00 : b00 = 0 ∨ b00 = 1) (hb01 : b01 = 0 ∨ b01 = 1)
    (hb10 : b10 = 0 ∨ b10 = 1) (hb11 : b11 = 0 ∨ b11 = 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |((b10 - b00) + (b11 - b01)) / 2| + |((b10 - b00) - (b11 - b01)) / 2| ≤ 1 ∧
      |((b10 - b00) + (b11 - b01)) / 2| +
        |(b00 - b01) / 2 + (((b10 - b00) - (b11 - b01)) / 2) * μ| ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rcases hb00 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
      rcases hb10 with rfl | rfl <;> rcases hb11 with rfl | rfl <;> norm_num
  · rw [← le_sub_iff_add_le', abs_le]
    rcases hb00 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
      rcases hb10 with rfl | rfl <;> rcases hb11 with rfl | rfl <;>
      constructor <;> norm_num <;> linarith

private theorem fourierCoeff_affine_step {L : ℕ} {i : Fin L} {a : (Fin L → Bool) → ℝ}
    {c p q r : ℝ} (ha_indep : ∀ S : Finset (Fin L), i ∈ S → fourierCoeff a S = 0)
    {S : Finset (Fin L)} (hS_ne : S ≠ ∅) :
    fourierCoeff (fun x => (c + p * a x) + chi ℝ {i} x * (q + r * a x)) S =
      if i ∈ S then
        if S.erase i = ∅ then q + r * fourierCoeff a ∅ else r * fourierCoeff a (S.erase i)
      else p * fourierCoeff a S := by
  have hfc : fourierCoeff (fun x => (c + p * a x) + chi ℝ {i} x * (q + r * a x)) S =
      p * fourierCoeff a S +
        ((if symmDiff {i} S = ∅ then q else 0) + r * fourierCoeff a (symmDiff {i} S)) := by
    rw [fourierCoeff_add, fourierCoeff_add, fourierCoeff_const]
    simp only [hS_ne, ↓reduceIte, zero_add, fourierCoeff_const_mul, fourierCoeff_chi_mul,
      fourierCoeff_add, fourierCoeff_const]
  rw [hfc]
  by_cases hiS : i ∈ S
  · have hsym : symmDiff {i} S = S.erase i := by
      ext j
      by_cases hj : j = i <;> simp [mem_symmDiff, hj, hiS]
    rw [ha_indep S hiS, hsym, ite_eq_left hiS, mul_zero, zero_add]
    split_ifs with h0 <;> simp [h0]
  · have hmem : i ∈ symmDiff {i} S := mem_symmDiff.2 (Or.inl ⟨mem_singleton_self _, hiS⟩)
    rw [ite_eq_right hiS]
    simp [ne_empty_of_mem hmem, ha_indep _ hmem]

private theorem sum_filter_abs_fourierCoeff_le {L : ℕ} (a : (Fin L → Bool) → ℝ)
    (c : ℝ) (k : ℕ) (p : Finset (Fin L) → Prop) [DecidablePred p] :
    ∑ S ∈ ((Finset.univ : Finset (Finset (Fin L))).filter fun S => #S = k).filter p,
        |c| * |fourierCoeff a S| ≤ |c| * fourierLevelL1 a k := by
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _) (abs_nonneg c)

private theorem fourierLevelL1_affine_step_le {L : ℕ} {i : Fin L} {a : (Fin L → Bool) → ℝ}
    {c p q r : ℝ} (ha_indep : ∀ S : Finset (Fin L), i ∈ S → fourierCoeff a S = 0)
    (hpr : |p| + |r| ≤ 1) (hpqr : |p| + |q + r * fourierCoeff a ∅| ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (ihk : fourierLevelL1 a k ≤ 1)
    (ihkm1 : 1 < k → fourierLevelL1 a (k - 1) ≤ 1) :
    fourierLevelL1 (fun x => (c + p * a x) + chi ℝ {i} x * (q + r * a x)) k ≤ 1 := by
  classical
  let f : (Fin L → Bool) → ℝ := fun x => (c + p * a x) + chi ℝ {i} x * (q + r * a x)
  let Fk := (Finset.univ : Finset (Finset (Fin L))).filter fun S => #S = k
  have hnot_mem : ∑ S ∈ Fk.filter (fun S => i ∉ S), |fourierCoeff f S| ≤
      |p| * fourierLevelL1 a k :=
    (sum_congr rfl fun S hS => by
      simp only [Fk, mem_filter, mem_univ, true_and] at hS
      rw [fourierCoeff_affine_step ha_indep (Finset.card_ne_zero.1 (by omega)).ne_empty,
        ite_eq_right hS.2, abs_mul]).trans_le (sum_filter_abs_fourierCoeff_le a p k _)
  rw [fourierLevelL1, ← Finset.sum_filter_add_sum_filter_not Fk (fun S => i ∈ S)]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hsing : Fk.filter (fun S => i ∈ S) = {{i}} := by
      ext S
      simp only [Fk, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hc, hiS⟩ => let ⟨_, hj⟩ := card_eq_one.1 hc
          hj ▸ congrArg singleton (mem_singleton.1 (hj ▸ hiS)).symm,
        fun h => h ▸ ⟨card_singleton _, mem_singleton_self _⟩⟩
    rw [hsing, sum_singleton, fourierCoeff_affine_step ha_indep (singleton_nonempty i).ne_empty]
    simp only [mem_singleton_self, ↓reduceIte, Finset.erase_singleton]
    nlinarith [abs_nonneg p]
  · have hmem_le : ∑ S ∈ Fk.filter (fun S => i ∈ S), |fourierCoeff f S| ≤
        |r| * fourierLevelL1 a (k - 1) := by
      refine (Finset.sum_nbij' (·.erase i) (insert i)
        (fun S hS => by
          simp only [Fk, mem_filter, mem_univ, true_and] at hS ⊢
          exact ⟨by rw [card_erase_of_mem hS.2, hS.1], notMem_erase i S⟩)
        (fun T hT => by
          simp only [Fk, mem_filter, mem_univ, true_and] at hT ⊢
          refine ⟨?_, mem_insert_self i T⟩
          rw [card_insert_of_notMem hT.2, hT.1]
          omega)
        (fun S hS => insert_erase (mem_filter.1 hS).2)
        (fun T hT => erase_insert (mem_filter.1 hT).2) fun S hS => ?_).trans_le
        (sum_filter_abs_fourierCoeff_le a r (k - 1) _)
      simp only [Fk, mem_filter, mem_univ, true_and] at hS
      have hne : S.erase i ≠ ∅ := by
        rw [Finset.ne_empty_iff_nonempty, ← Finset.card_pos, card_erase_of_mem hS.2, hS.1]
        omega
      rw [fourierCoeff_affine_step ha_indep (ne_empty_of_mem hS.2), ite_eq_left hS.2,
        ite_eq_right hne, abs_mul]
    nlinarith [abs_nonneg p, abs_nonneg r, ihkm1 hk2]

private theorem fourierLevelL1_prefix_fin2_le_one {L : ℕ} (P : ReadOnceProgram L (Fin 2) Bool)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => if prefixState P m x = 1 then (1 : ℝ) else 0) k ≤ 1 := by
  induction m generalizing k with
  | zero =>
    rw [show (fun x : Fin L → Bool => if prefixState P 0 x = 1 then (1 : ℝ) else 0) =
      fun _ => if P.start = 1 then 1 else 0 from rfl, fourierLevelL1_const _ (by omega)]
    norm_num
  | succ m ih =>
    by_cases hm : m < L
    · let a : (Fin L → Bool) → ℝ := fun x => if prefixState P m x = 1 then 1 else 0
      let b00 : ℝ := if P.step ⟨m, hm⟩ 0 false = 1 then 1 else 0
      let b01 : ℝ := if P.step ⟨m, hm⟩ 0 true = 1 then 1 else 0
      let b10 : ℝ := if P.step ⟨m, hm⟩ 1 false = 1 then 1 else 0
      let b11 : ℝ := if P.step ⟨m, hm⟩ 1 true = 1 then 1 else 0
      have hstep_eq : (fun x : Fin L → Bool => if prefixState P (m + 1) x = 1 then (1 : ℝ) else 0) =
          fun x => ((b00 + b01) / 2 + ((b10 - b00) + (b11 - b01)) / 2 * a x) +
            chi ℝ {⟨m, hm⟩} x * ((b00 - b01) / 2 + ((b10 - b00) - (b11 - b01)) / 2 * a x) := by
        funext x
        simp only [prefixState_succ, hm, ↓reduceDIte]
        have hfin : prefixState P m x = 0 ∨ prefixState P m x = 1 := by
          generalize prefixState P m x = s
          fin_cases s <;> simp
        cases hxm : x ⟨m, hm⟩ <;> rcases hfin with hs | hs <;>
          · simp only [a, b00, b01, b10, b11, hs, hxm, chi_singleton, ite_true]
            simp
            ring
      have h01 {q : Prop} [Decidable q] : (if q then (1 : ℝ) else 0) = 0 ∨
          (if q then (1 : ℝ) else 0) = 1 := by split_ifs <;> simp
      have ha0 : 0 ≤ fourierCoeff a ∅ := fourierCoeff_empty a ▸
        expect_nonneg fun x _ => by
          change 0 ≤ if prefixState P m x = 1 then (1 : ℝ) else 0
          split_ifs <;> norm_num
      have ha1 : fourierCoeff a ∅ ≤ 1 := fourierCoeff_empty a ▸
        expect_le univ_nonempty fun x _ => by
          change (if prefixState P m x = 1 then (1 : ℝ) else 0) ≤ 1
          split_ifs <;> norm_num
      have hbd := width2_affine_coeff_bounds (b00 := b00) (b01 := b01) (b10 := b10) (b11 := b11)
        h01 h01 h01 h01 ha0 ha1
      rw [hstep_eq]
      exact fourierLevelL1_affine_step_le
        (fun _ hS => fourierCoeff_prefix_eq_zero_of_ge P m hS le_rfl)
        hbd.1 hbd.2 hk (ih hk) fun _ => ih (by omega)
    · rw [show (fun x : Fin L → Bool => if prefixState P (m + 1) x = 1 then (1 : ℝ) else 0) =
        fun x => if prefixState P m x = 1 then 1 else 0 from funext fun x => by simp [hm]]
      exact ih hk

/-- **Order-invariant level-`k` Fourier bound for width-2 ROBPs** (folklore; cf.
[ForbesKelley2018]): for every read-once branching program `P` of width at most `2`, every
coordinate permutation `π`, and every `k ≥ 1`, the level-`k` Fourier `ℓ₁` weight of
`x ↦ bitVal ℝ (P.evalPerm π x)` is at most `1`. This holds unconditionally for all `L` and
`k ≥ 1`. -/
theorem fourierLevelL1_evalPerm_bitVal_le_one {L : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ 2) (P : ReadOnceProgram L State Bool)
    (π : Equiv.Perm (Fin L)) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => bitVal ℝ (P.evalPerm π x)) k ≤ 1 := by
  let Q : ReadOnceProgram L (Fin 2) Bool := toFinWidth hState P
  rw [show (fun x => bitVal ℝ (P.evalPerm π x)) = fun x => bitVal ℝ (P.eval fun i => x (π i)) from
      rfl, fourierLevelL1_comp_perm π (fun y => bitVal ℝ (P.eval y)) k,
    show (fun y => bitVal ℝ (P.eval y)) = fun y => bitVal ℝ (Q.eval y) from
      funext fun y => congrArg (bitVal ℝ) (eval_toFinWidth hState P y).symm]
  let aL : (Fin L → Bool) → ℝ := fun x => if prefixState Q L x = 1 then 1 else 0
  have hL : fourierLevelL1 aL k ≤ 1 := fourierLevelL1_prefix_fin2_le_one Q L hk
  have hfin (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  cases h0 : Q.accept 0 <;> cases h1 : Q.accept 1
  · rw [show (fun x => bitVal ℝ (Q.eval x)) = fun _ => (0 : ℝ) from funext fun x => by
      rcases hfin (Q.finalState x) with hs | hs <;> simp [ReadOnceProgram.eval, hs, h0, h1],
      fourierLevelL1_const _ (by omega)]
    norm_num
  · rwa [show (fun x => bitVal ℝ (Q.eval x)) = aL from funext fun x => by
      rcases hfin (Q.finalState x) with hs | hs <;>
        simp [aL, prefixState_length, ReadOnceProgram.eval, hs, h0, h1]]
  · rwa [show (fun x => bitVal ℝ (Q.eval x)) = fun x => 1 - aL x from funext fun x => by
      rcases hfin (Q.finalState x) with hs | hs <;>
        simp [aL, prefixState_length, ReadOnceProgram.eval, hs, h0, h1],
      fourierLevelL1_one_sub aL hk]
  · rw [show (fun x => bitVal ℝ (Q.eval x)) = fun _ => (1 : ℝ) from funext fun x => by
      rcases hfin (Q.finalState x) with hs | hs <;> simp [ReadOnceProgram.eval, hs, h0, h1],
      fourierLevelL1_const _ (by omega)]
    norm_num

/-- Order-invariant level-`k` Fourier bound for `±1`-valued width-`≤ 2` ROBPs (`L_{1,k} ≤ 2`). -/
theorem fourierLevelL1_evalPerm_signVal_le_two {L : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ 2) (P : ReadOnceProgram L State Bool)
    (π : Equiv.Perm (Fin L)) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => signVal (P.evalPerm π x)) k ≤ 2 := by
  rw [fourierLevelL1_signVal_eq_two_mul_bitVal _ hk]
  linarith [fourierLevelL1_evalPerm_bitVal_le_one hState P π hk]

/-- **Distribution-level small-bias fooling for width-`≤ 2` ROBPs**: any `δ`-biased distribution
(`0 ≤ δ`) on `BitString L` fools every width-`≤ 2` read-once branching program in arbitrary
coordinate order within `L * δ`. -/
theorem isSmallBias_fools_widthTwo_evalPerm {L : ℕ} {X : PMF (BitString L)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hX : IsSmallBias δ X)
    {State : Type*} [Fintype State] (hState : Fintype.card State ≤ 2)
    (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)) :
    Fools X ((L : ℝ) * δ) (fun x => bitVal ℝ (P.evalPerm π x)) :=
  fools_of_isSmallBias_of_fourierLevelL1 hδ hX _ <| by
    rw [Fintype.card_fin]
    exact (sum_le_sum fun k hk =>
      fourierLevelL1_evalPerm_bitVal_le_one hState P π (mem_Icc.1 hk).1).trans_eq (by simp)

/-- Existential `O(log(L / ε))`-seed generator fooling every width-`≤ 2` ROBP in arbitrary
coordinate order, obtained by instantiating `isSmallBias_fools_widthTwo_evalPerm` with
`exists_isSmallBias_uniformOfFintype_map` (`Powering`).

**Scope note:** this existential corollary does not certify uniform machine-level
polynomial-time computability. The substantive statements are the distribution-level
`isSmallBias_fools_widthTwo_evalPerm` together with `fourierLevelL1_evalPerm_bitVal_le_one` and
`Powering.isSmallBias_powering`. -/
theorem exists_widthTwoPRG_fools_evalPerm (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℕ) (g : BitString s → BitString L),
      s ≤ 2 * (Nat.clog 2 (max 2 (L * L * (Nat.ceil (1 / ε) + 1)))) ∧
      ∀ {State : Type*} [Fintype State], Fintype.card State ≤ 2 →
        ∀ (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)),
          Fools ((PMF.uniformOfFintype (BitString s)).map g) ε
            (fun x => bitVal ℝ (P.evalPerm π x)) := by
  let invE : ℕ := Nat.ceil (1 / ε) + 1
  let m : ℕ := Nat.clog 2 (max 2 (L * L * invE))
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map L
    (Nat.clog_pos (b := 2) (by decide) (le_max_left 2 _)).ne'
  refine ⟨2 * m, g, le_rfl, fun hState P π =>
    (isSmallBias_fools_widthTwo_evalPerm (by positivity) hg hState P π).mono ?_⟩
  have hpowR : (L : ℝ) * L * invE ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (le_max_right 2 _).trans (Nat.le_pow_clog (by decide) _)
  have hLm1 : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
  calc (L : ℝ) * (((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
      ≤ ((L : ℝ) * L) / (2 : ℝ) ^ m := by
        rw [mul_div_assoc]
        gcongr
    _ ≤ 1 / (invE : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ ≤ ε := inv_ceil_add_one_le hε

end WidthTwoFourier

end Cslib.BranchingPrograms
