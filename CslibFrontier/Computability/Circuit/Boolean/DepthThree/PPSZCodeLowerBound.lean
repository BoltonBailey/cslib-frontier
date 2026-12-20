/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.SigmaThree
public import Cslib.Computability.Languages.Slice
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Logics.Propositional.DepthThree.SatisfiabilityCoding
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Explicit `P`-Uniform `Σ₃^k` / `Π₃^k` Lower Bounds for Extended Binary BCH Codes

This module instantiates the PPSZ `d`-isolated satisfiability coding transfer
(`Cslib.Logic.PL.card_true_le_sigmaThreeSize_mul_two_rpow` in
`CslibFrontier.Logics.Propositional.DepthThree.SatisfiabilityCoding`) and quantitative PPSZ
forcing bounds (`Cslib.Complexity.PPSZ.qbar_two`, `Cslib.Complexity.PPSZ.mu_div_sub_qbar_le_eps`,
`Cslib.Complexity.PPSZ.pi_sq_div_six_mul_le_mu_div` in
`CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Quantitative`) on an explicit binary
extended BCH / Vandermonde evaluation language defined at every input length `n`:

1. **Extended Binary BCH Evaluation Code (`bchEvalSlice`):**
   Over `BinaryField (Nat.clog 2 n)`, accepts `x : BitString n` (`n ≥ 2`) when overall parity
   `∑_i x_i = 0` (`ZMod 2`) and odd power sums `∑_{i : x i} α_i ^ (2 * r + 1) = 0` vanish for all
   `r < t`. Characteristic-2 Frobenius squaring and Vandermonde invertibility yield minimum Hamming
   distance `> 2 * t + 1` (`two_mul_add_one_lt_hammingDist_bchEvalSlice`), and linear fiber
   counting yields at least `2 ^ n / 2 ^ (Nat.clog 2 n * t + 1)` codewords
   (`two_pow_le_card_bchEvalSlice_mul`).
2. **Polarity Multiplexing and `P`-Uniformity (`muxBchEvalLang`, `ppszBchParam`):**
   Using bit `0` to select `bchEvalSlice` or its negation simultaneously bounds both `Σ₃^k` and
   `Π₃^k` below by `sigmaThreeSize k (bchEvalSlice (n - 1) (t (n - 1)))` for every `k : ℕ`
   (`sigmaThreeSize_bchEvalSlice_le_min_mux`). Evaluating the syndrome checks via
   `BinaryField.fieldTable` and `BinaryField.powerWord` places `muxBchEvalLang t ∈ P encBits`
   whenever `t` is unary-to-unary polynomial-time computable (`muxBchEvalLang_mem_P`), including
   `ppszBchParam m = ⌊√(m / (⌈log₂ m⌉ + 1))⌋` (`computableInPolyTime_ppszBchParam`).
3. **Simultaneous Depth-Three Lower Bounds for a Single `P`-Uniform Language:**
   For `L = muxBchEvalLang ppszBchParam ∈ P encBits` (and existentially in
   `exists_mem_P_sigmaThree_piThree_ppsz`), both `Σ₃^k` and `Π₃^k` size satisfy:
   * `k = 2`: `2 ^ (n - 4 * √(n * (⌈log₂ n⌉ + 1)))` (`eventually_ppsz_two_near_full_exp`,
     formalizing the `2 ^ (n - O(√(n log n)))` BCH `Σ₃^2` lower bound of [PaturiSaksZane2000],
     proved here in `P` rather than uniform `NC¹`);
   * fixed `k ≥ 3`: `2 ^ ((PPSZ.mu k / (k - 1) - ε) * n)` (`eventually_ppsz_fixed_width`,
     instantiating [PaturiPudlakSaksZane2005, Section 1, Theorem 5 (p. 344) and Section 5 (p. 363)]
     on an explicit `P`-uniform BCH code);
   * growing `k n → ∞` with `k n * √(⌈log₂ n⌉ + 1) = o(√n)`:
     `2 ^ ((π ^ 2 / 6 - ε) * (n / (k n - 1)))` (`eventually_ppsz_growing_width_pi_sq_div_six`,
     combining [PaturiPudlakSaksZane2005, Section 5, Theorem 5 and proof of Theorem 6 (p. 363)]
     in the bounded-width regime where `ppszBchParam` keeps redundancy `o(n / k n)`).

## Main definitions

* `Cslib.Circuits.Boolean.DepthThree.bchEvalSlice`: extended BCH/Vandermonde slice predicate.
* `Cslib.Circuits.Boolean.DepthThree.muxBchEvalSlice`: 1-bit polarity-multiplexed BCH slice.
* `Cslib.Circuits.Boolean.DepthThree.muxBchEvalLang`: all-slice language of `muxBchEvalSlice`.
* `Cslib.Circuits.Boolean.DepthThree.ppszBchParam`: explicit parameter `⌊√(m / (⌈log₂ m⌉ + 1))⌋`.

## Main results

* `Cslib.Circuits.Boolean.DepthThree.bchEvalSlice_all_false`,
  `Cslib.Circuits.Boolean.DepthThree.bchEvalSlice_single_true`: concrete codeword and non-codeword
  interface lemmas for `bchEvalSlice`.
* `Cslib.Circuits.Boolean.DepthThree.two_mul_add_one_lt_hammingDist_bchEvalSlice`: minimum
  Hamming distance `≥ 2 * t + 2` via characteristic-2 Frobenius squaring and Vandermonde
  invertibility.
* `Cslib.Circuits.Boolean.DepthThree.two_pow_le_card_bchEvalSlice_mul`: codeword count lower bound.
* `Cslib.Circuits.Boolean.DepthThree.sigmaThreeSize_bchEvalSlice_le_min_mux`: polarity-multiplexed
  reduction bounding both `Σ₃^k` and `Π₃^k` below by `bchEvalSlice`.
* `Cslib.Circuits.Boolean.DepthThree.slice_muxBchEvalLang`: slice characterization of
  `muxBchEvalLang`.
* `Cslib.Circuits.Boolean.DepthThree.muxBchEvalLang_mem_P`,
  `Cslib.Circuits.Boolean.DepthThree.computableInPolyTime_ppszBchParam`: polynomial-time
  decidability on `encBits` and unary poly-time certificate for `ppszBchParam`.
* `Cslib.Circuits.Boolean.DepthThree.eventually_ppsz_two_near_full_exp`:
  `2 ^ (n - 4 * √(n * (⌈log₂ n⌉ + 1)))` bound on `muxBchEvalLang ppszBchParam` for `Σ₃^2`, `Π₃^2`.
* `Cslib.Circuits.Boolean.DepthThree.eventually_ppsz_fixed_width`:
  `2 ^ ((PPSZ.mu k / (k - 1) - ε) * n)` bound on `muxBchEvalLang ppszBchParam` for fixed `k ≥ 3`.
* `Cslib.Circuits.Boolean.DepthThree.eventually_ppsz_growing_width_pi_sq_div_six`:
  `2 ^ ((π ^ 2 / 6 - ε) * (n / (k n - 1)))` bound on `muxBchEvalLang ppszBchParam` for `k n → ∞`.
* `Cslib.Circuits.Boolean.DepthThree.exists_mem_P_sigmaThree_piThree_ppsz`: unified existence of
  a single `L ∈ P encBits` simultaneously attaining all three depth-3 lower-bound regimes.

## References

* [R. Paturi, P. Pudlák, M. E. Saks, F. Zane, *An Improved Exponential-Time Algorithm for k-SAT*]
  [PaturiPudlakSaksZane2005]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential Lower Bounds for Depth 3 Boolean Circuits*]
  [PaturiSaksZane2000]
* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability Coding Lemma*][PaturiPudlakZane1999]
-/

public section

namespace Cslib.Circuits.Boolean.DepthThree

open Finset Filter Asymptotics Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open scoped ENNReal

/-! ### Extended Binary BCH Evaluation Code -/

/-- Embedded evaluation point `α_i ∈ BinaryField d` for `i : Fin n` when `d ≠ 0` and `n ≤ 2 ^ d`. -/
private noncomputable def bchPoint {n d : ℕ} (hd0 : d ≠ 0) (hd : n ≤ 2 ^ d) (i : Fin n) :
    BinaryField d :=
  (BinaryField.equivFin hd0).symm ⟨i.val, lt_of_lt_of_le i.isLt hd⟩

private theorem bchPoint_injective {n d : ℕ} (hd0 : d ≠ 0) (hd : n ≤ 2 ^ d) :
    Function.Injective (bchPoint hd0 hd) := fun _ _ hij =>
  Fin.ext <| congrArg (Fin.val (n := 2 ^ d)) ((BinaryField.equivFin hd0).symm.injective hij)

/-- Extended BCH / Vandermonde slice predicate on `BitString n` (`d = Nat.clog 2 n`):
accepts `x` when `n ≥ 2`, `∑ i, x_i = 0` in `ZMod 2`, and
`∑_{i : x i} (bchPoint _ _ i) ^ (2 * r + 1) = 0` in `BinaryField d` for all `r < t`. -/
noncomputable def bchEvalSlice (n t : ℕ) (x : BitString n) : Bool :=
  if hn : 2 ≤ n then
    let d := Nat.clog 2 n
    have hd0 : d ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
    have hd : n ≤ 2 ^ d := Nat.le_pow_clog one_lt_two n
    (decide ((∑ i : Fin n, if x i then (1 : ZMod 2) else 0) = 0)) &&
      (List.range t).all fun r =>
        decide ((∑ i : Fin n, if x i then (bchPoint hd0 hd i) ^ (2 * r + 1) else 0) = 0)
  else false

/-- The all-`false` vector is a codeword of `bchEvalSlice n t` for every `n ≥ 2`. -/
theorem bchEvalSlice_all_false {n t : ℕ} (hn : 2 ≤ n) :
    bchEvalSlice n t (fun _ => false) = true := by
  simp [bchEvalSlice, hn]

/-- Every weight-1 vector is rejected by `bchEvalSlice n t` (`n ≥ 2`) because it has odd parity. -/
theorem bchEvalSlice_single_true {n t : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    bchEvalSlice n t (Function.update (fun _ : Fin n => false) i true) = false := by
  simp [bchEvalSlice, hn, Function.update_apply]

/-- Frobenius squaring over `BinaryField d` extends vanishing odd power sums and overall parity on
the difference support `S = {i | x i ≠ y i}` to all powers `0 ≤ m ≤ 2 * t`. -/
private theorem bchEvalSlice_diff_pow_sum_eq_zero {n t : ℕ} (hn : 2 ≤ n)
    {x y : BitString n} (hx : bchEvalSlice n t x = true) (hy : bchEvalSlice n t y = true) :
    let d := Nat.clog 2 n
    have hd0 : d ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
    have hd : n ≤ 2 ^ d := Nat.le_pow_clog one_lt_two n
    ∀ m ≤ 2 * t,
      ∑ i ∈ univ.filter fun i : Fin n => x i ≠ y i, (bchPoint hd0 hd i) ^ m = 0 := by
  intro d hd0 hd
  simp only [bchEvalSlice, hn, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hx hy
  set S : Finset (Fin n) := univ.filter fun i : Fin n => x i ≠ y i
  have hdiff : ∀ {G : Type} [Ring G] [CharP G 2] (f : Fin n → G),
      (∑ i, if x i then f i else 0) = 0 → (∑ i, if y i then f i else 0) = 0 →
        ∑ i ∈ S, f i = 0 := fun {G} _ _ f hfx hfy => by
    rw [show (0 : G) = (∑ i, if x i then f i else 0) + ∑ i, if y i then f i else 0 by
        rw [hfx, hfy, add_zero],
      ← sum_add_distrib, sum_filter]
    exact sum_congr rfl fun i _ => by cases x i <;> cases y i <;> simp [CharTwo.add_self_eq_zero]
  have hS0 : ∑ i ∈ S, (1 : BinaryField d) = 0 := by
    simpa only [map_sum, map_one, map_zero] using
      congrArg (algebraMap (ZMod 2) (BinaryField d)) (hdiff (fun _ => (1 : ZMod 2)) hx.1 hy.1)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | _
    · simpa only [pow_zero] using hS0
    · rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
      · rw [show ∑ i ∈ S, (bchPoint hd0 hd i) ^ m = (∑ i ∈ S, (bchPoint hd0 hd i) ^ (m / 2)) ^ 2 by
            rw [sum_pow_char 2]
            exact sum_congr rfl fun i _ => by rw [← pow_mul, show m / 2 * 2 = m by omega],
          ih (m / 2) (by omega) (by omega), zero_pow (by decide)]
      · rw [show m = 2 * (m / 2) + 1 by omega]
        exact hdiff _ (hx.2 (m / 2) (by omega)) (hy.2 (m / 2) (by omega))

/-- **Minimum Hamming distance `≥ 2 * t + 2`** for `bchEvalSlice n t` (`n ≥ 2`), via
characteristic-2 Frobenius squaring and Vandermonde invertibility over
`BinaryField (Nat.clog 2 n)`. -/
theorem two_mul_add_one_lt_hammingDist_bchEvalSlice {n t : ℕ} (hn : 2 ≤ n)
    {x y : BitString n} (hx : bchEvalSlice n t x = true) (hy : bchEvalSlice n t y = true)
    (hne : x ≠ y) :
    2 * t + 1 < hammingDist x y := by
  have hd0 : Nat.clog 2 n ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
  have hd : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  set S : Finset (Fin n) := univ.filter fun i : Fin n => x i ≠ y i
  by_contra hle
  have hScard_le : #S ≤ 2 * t + 1 := by simpa only [hammingDist, not_lt] using hle
  have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.1 fun hemp =>
    hne <| funext fun i => by_contra fun hi => notMem_empty i (hemp ▸ mem_filter.2 ⟨mem_univ i, hi⟩)
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let V : Matrix (Fin #S) (Fin #S) (BinaryField (Nat.clog 2 n)) :=
    Matrix.vandermonde fun p => bchPoint hd0 hd (e p).val
  have hdet : V.transpose.det ≠ 0 := Matrix.det_transpose V ▸
    Matrix.det_vandermonde_ne_zero_iff.2 fun _ _ hp =>
      e.injective (Subtype.ext (bchPoint_injective hd0 hd hp))
  have hmul : V.transpose.mulVec (fun _ : Fin #S => (1 : BinaryField (Nat.clog 2 n))) = 0 :=
    funext fun j => by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
        mul_one, Pi.zero_apply]
      rw [Fintype.sum_equiv e _ (fun s : S => (bchPoint hd0 hd s.val) ^ j.val) (fun _ => rfl),
        Finset.sum_coe_sort S (fun i => (bchPoint hd0 hd i) ^ j.val)]
      exact bchEvalSlice_diff_pow_sum_eq_zero hn hx hy j.val (by omega)
  have hvec : (fun _ : Fin #S => (1 : BinaryField (Nat.clog 2 n))) = 0 := by
    simpa only [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul V.transpose (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] using congrArg V.transpose⁻¹.mulVec hmul
  exact one_ne_zero (congrFun hvec ⟨0, hSne.card_pos⟩)

/-- The `𝔽₂`-linear syndrome map defining `bchEvalSlice n t`. -/
private noncomputable def bchSyndromeHom {n d : ℕ} (hd0 : d ≠ 0) (hd : n ≤ 2 ^ d) (t : ℕ) :
    (Fin n → ZMod 2) →+ (ZMod 2 × (Fin t → BinaryField d)) where
  toFun v := (∑ i : Fin n, v i, fun r => ∑ i : Fin n, v i • (bchPoint hd0 hd i) ^ (2 * r.val + 1))
  map_zero' := by ext <;> simp
  map_add' u v := by ext <;> simp [add_smul, sum_add_distrib]

/-- **Codeword count lower bound**: `bchEvalSlice n t` (`n ≥ 2`) has at least
`2 ^ n / 2 ^ (Nat.clog 2 n * t + 1)` codewords. -/
theorem two_pow_le_card_bchEvalSlice_mul {n t : ℕ} (hn : 2 ≤ n) :
    2 ^ n ≤ #(univ.filter fun x : BitString n => bchEvalSlice n t x = true) *
      2 ^ (Nat.clog 2 n * t + 1) := by
  classical
  have hd0 : Nat.clog 2 n ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
  have hd : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  let L := bchSyndromeHom hd0 hd t
  let e : BitString n ≃ (Fin n → ZMod 2) := Equiv.piCongrRight fun _ => bitEquiv.symm.toEquiv
  have hker_eq : #(univ.filter fun v : Fin n → ZMod 2 => L v = 0) =
      #(univ.filter fun x : BitString n => bchEvalSlice n t x = true) :=
    (card_equiv e fun x => by
      have hbit (i : Fin n) : e x i = if x i then (1 : ZMod 2) else 0 := by
        cases h : x i <;> simp [e, bitEquiv, h]
      simp only [mem_filter, mem_univ, true_and, bchEvalSlice, hn, ↓reduceDIte, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, List.mem_range, L, bchSyndromeHom, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, hbit, ite_smul, one_smul,
        zero_smul]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun r => h2 r.val r.isLt⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun r hr => h2 ⟨r, hr⟩⟩⟩).symm
  have htot := AddSubgroup.card_ker_mul_card_range L
  rw [Nat.card_eq_fintype_card (α := Fin n → ZMod 2), Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.card_eq_fintype_card (α := L.ker),
    Fintype.card_of_subtype (univ.filter fun v => L v = 0) (fun _ => by simp), hker_eq] at htot
  exact htot ▸ Nat.mul_le_mul_left _
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq <| by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fun,
        BinaryField.card hd0, Fintype.card_fin, ← pow_mul, ← pow_succ'])

/-! ### Polarity Multiplexing and `Σ₃^k` / `Π₃^k` Reduction -/

/-- Polarity-multiplexed BCH slice: bit `0` selects `bchEvalSlice` (`false`) vs
`!bchEvalSlice` (`true`). -/
@[expose] noncomputable def muxBchEvalSlice (n : ℕ) (t : ℕ → ℕ) (x : BitString n) : Bool :=
  if hn : 3 ≤ n then
    let xTail : BitString (n - 1) := fun i => x ⟨i.val + 1, by omega⟩
    xor (x ⟨0, by omega⟩) (bchEvalSlice (n - 1) (t (n - 1)) xTail)
  else false

/-- Language packaging `muxBchEvalSlice` across all input lengths. -/
noncomputable def muxBchEvalLang (t : ℕ → ℕ) : Language Bool :=
  Language.ofSlices fun n => muxBchEvalSlice n t

/-- The `n`-bit slice of `muxBchEvalLang t` is `muxBchEvalSlice n t`. -/
@[simp] theorem slice_muxBchEvalLang (t : ℕ → ℕ) (n : ℕ) :
    (muxBchEvalLang t).slice n = muxBchEvalSlice n t :=
  Language.slice_ofSlices _ n

/-- Explicit designed-distance parameter `t(m) = ⌊√(m / (⌈log₂ m⌉ + 1))⌋` balancing BCH
redundancy `d * t` against PPSZ depth-truncation loss `m / t`. -/
@[expose] def ppszBchParam (m : ℕ) : ℕ :=
  Nat.sqrt (m / (Nat.clog 2 m + 1))

private def restrictZeroClause {m : ℕ} (b : Bool) (c : Clause (Fin (m + 1))) :
    Option (Clause (Fin m)) :=
  if c.any fun l => (l.fst == (0 : Fin (m + 1))) && (l.snd == b) then
    none
  else
    some (c.filterMap fun l => l.fst.cases none fun i => some (i, l.snd))

private def restrictZeroCNF {m : ℕ} (b : Bool) (F : CNF (Fin (m + 1))) : CNF (Fin m) :=
  F.filterMap (restrictZeroClause b)

private theorem eval_restrictZeroCNF {m : ℕ} (b : Bool) (F : CNF (Fin (m + 1))) (y : BitString m) :
    (restrictZeroCNF b F).eval y = F.eval (Fin.cons b y) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  refine ⟨fun h c hc => ?_, fun h c' hc' => ?_⟩
  · by_cases hsat : c.any (fun l => (l.fst == (0 : Fin (m + 1))) && (l.snd == b)) = true
    · obtain ⟨l, hl, hcond⟩ := List.any_eq_true.mp hsat
      rw [Bool.and_eq_true, beq_iff_eq, Bool.beq_to_eq] at hcond
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, by rw [hcond.1, Fin.cons_zero, hcond.2]⟩
    · obtain ⟨l', hl', hl'eq⟩ := (Clause.eval_eq_true_iff _ _).mp <|
        h (c.filterMap fun l => l.fst.cases none fun i => some (i, l.snd))
          (List.mem_filterMap.mpr ⟨c, hc, by simp [restrictZeroClause, hsat]⟩)
      obtain ⟨⟨v, b'⟩, hl, hmap⟩ := List.mem_filterMap.mp hl'
      refine (Clause.eval_eq_true_iff _ _).mpr ⟨(v, b'), hl, ?_⟩
      cases v using Fin.cases with
      | zero => simp at hmap
      | succ i =>
        simp only [Fin.cases_succ, Option.some.injEq] at hmap
        simpa only [← hmap, Fin.cons_succ] using hl'eq
  · obtain ⟨c, hc, hres⟩ := List.mem_filterMap.mp hc'
    simp only [restrictZeroClause] at hres
    split_ifs at hres with hsat
    obtain ⟨⟨v, b'⟩, hl, hleq⟩ := (Clause.eval_eq_true_iff _ _).mp (h c hc)
    rw [← Option.some.inj hres, Clause.eval_eq_true_iff]
    cases v using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hleq
      exact absurd (List.any_eq_true.mpr ⟨(0, b'), hl, by simp [hleq]⟩) hsat
    | succ i =>
      exact ⟨(i, b'), List.mem_filterMap.mpr ⟨(i.succ, b'), hl, by simp⟩,
        by simpa only [Fin.cons_succ] using hleq⟩

/-- Fixing variable `0` of `f : BitString (m + 1) → Bool` to `b` cannot increase `Σ₃^k` size. -/
private theorem sigmaThreeSize_cons_le {m k : ℕ} (b : Bool)
    (f : BitString (m + 1) → Bool) :
    sigmaThreeSize k (fun y => f (Fin.cons b y)) ≤ sigmaThreeSize k f :=
  le_sigmaThreeSize_iff.mpr fun Fs hFs => (sigmaThreeSize_le_length
    ⟨fun F' hF' c' hc' => by
        obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hF'
        have hc' : c' ∈ F.filterMap (restrictZeroClause b) := hc'
        obtain ⟨c, hc, hres⟩ := List.mem_filterMap.mp hc'
        simp only [restrictZeroClause] at hres
        split_ifs at hres
        exact (Option.some.inj hres ▸ List.length_filterMap_le _ _).trans (hFs.1 F hF c hc),
      fun y => by
        rw [hFs.2 (Fin.cons b y), List.any_map]
        exact congrArg _ (funext fun F => (eval_restrictZeroCNF b F y).symm)⟩).trans_eq
    (congrArg Nat.cast (List.length_map _))

/-- Restricting the polarity bit of `muxBchEvalSlice n t` to `false` or `true` bounds both
`Σ₃^k` and `Π₃^k` below by `sigmaThreeSize k (bchEvalSlice (n - 1) (t (n - 1)))` for every
`k : ℕ`. -/
theorem sigmaThreeSize_bchEvalSlice_le_min_mux {n k : ℕ} (hn : 3 ≤ n) (t : ℕ → ℕ) :
    sigmaThreeSize k (bchEvalSlice (n - 1) (t (n - 1))) ≤
      min (sigmaThreeSize k (muxBchEvalSlice n t)) (piThreeSize k (muxBchEvalSlice n t)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcons (b : Bool) (y : BitString m) :
      muxBchEvalSlice (m + 1) t (Fin.cons (α := fun _ => Bool) b y) =
        xor b (bchEvalSlice m (t m) y) := by
    simp only [muxBchEvalSlice, hn, ↓reduceDIte, Nat.add_sub_cancel]
    congr 2
    exact funext fun i => Fin.cons_succ (α := fun _ => Bool) b y i
  refine le_min ?_ ?_
  · exact (show bchEvalSlice m (t m) = fun y => muxBchEvalSlice (m + 1) t (Fin.cons false y) from
      funext fun y => by rw [hcons false y, Bool.false_xor]) ▸
      sigmaThreeSize_cons_le false (muxBchEvalSlice (m + 1) t)
  · rw [piThreeSize_eq_sigmaThreeSize_not]
    exact (show bchEvalSlice m (t m) = fun y => !muxBchEvalSlice (m + 1) t (Fin.cons true y) from
      funext fun y => by rw [hcons true y, Bool.true_xor, Bool.not_not]) ▸
      sigmaThreeSize_cons_le true (fun x => !muxBchEvalSlice (m + 1) t x)

/-! ### Polynomial-Time Decidability via `BinaryField.fieldTable` and `powerWord` -/

private theorem fieldOfBits_bits_eq_bchPoint {n d : ℕ} (hd0 : d ≠ 0) (hd : n ≤ 2 ^ d)
    (i : Fin n) :
    BinaryField.fieldOfBits (BinaryField.basis hd0) i.val.bits = bchPoint hd0 hd i :=
  (BinaryField.equivBits hd0).injective <| funext fun j => by
    rw [BinaryField.equivBits_fieldOfBits hd0, Turing.MultiTapeTM.BinarySub.bits_getD]
    simp only [bchPoint, BinaryField.equivFin, Equiv.symm_trans_apply]
    change i.val.testBit j.val =
      BinaryField.equivBits hd0
        ((BinaryField.equivBits hd0).symm ((BitString.equivFin d).symm ⟨i.val, _⟩)) j
    rw [AddEquiv.apply_symm_apply, BitString.equivFin_symm_apply]

private theorem sum_ite_zmod_two_eq_count (xs : List Bool) :
    (∑ i : Fin xs.length, if xs[i] then (1 : ZMod 2) else 0) = ((xs.count true : ℕ) : ZMod 2) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    rw [show (∑ i : Fin (b :: xs).length, if (b :: xs)[i] then (1 : ZMod 2) else 0) =
        (if b then (1 : ZMod 2) else 0) +
          ∑ i : Fin xs.length, if xs[i] then (1 : ZMod 2) else 0 from
      Fin.sum_univ_succ (n := xs.length) fun i => if (b :: xs)[i] then (1 : ZMod 2) else 0, ih]
    cases b <;> simp [add_comm]

private theorem fieldOfBits_eq_zero_iff_all_not {d : ℕ} (hd0 : d ≠ 0) {w : List Bool}
    (hw : w.length = d) :
    BinaryField.fieldOfBits (BinaryField.basis hd0) w = 0 ↔ w.all (fun b => !b) = true := by
  rw [← (BinaryField.equivBits hd0).map_eq_zero_iff, funext_iff, List.all_eq_true]
  simp only [BinaryField.equivBits_fieldOfBits hd0, Pi.zero_apply, Bool.zero_eq_false,
    Bool.not_eq_true', List.forall_mem_iff_getElem]
  exact ⟨fun h j hj => by simpa only [List.getD_eq_getElem w false hj] using h ⟨j, hw ▸ hj⟩,
    fun h j => by
      have hj : j.val < w.length := hw.symm ▸ j.isLt
      simpa only [List.getD_eq_getElem w false hj] using h j.val hj⟩

private def bchSyndromeTerm (tab : List (List (List Bool))) (xs : List Bool) (r i : ℕ) :
    List Bool :=
  if xs.getD i false then BinaryField.powerWord tab i.bits (2 * r + 1) else []

private def bchSyndromeZero (xs : List Bool) (r : ℕ) : Bool :=
  let d := Nat.clog 2 xs.length
  (Cslib.BitString.listXor d
    ((List.range xs.length).map (bchSyndromeTerm (BinaryField.fieldTable d) xs r))).all
    fun b => !b

private def bchEvalList (tv : ℕ) (xs : List Bool) : Bool :=
  if xs.length < 2 then false
  else decide (xs.count true % 2 = 0) && (List.range tv).all (bchSyndromeZero xs)

private def muxBchEvalList (t : ℕ → ℕ) (w : List Bool) : Bool :=
  if w.length < 3 then false
  else xor (w.headD false) (bchEvalList (t (w.length - 1)) w.tail)

private theorem bchEvalList_eq_bchEvalSlice (tv : ℕ) (xs : List Bool) :
    bchEvalList tv xs = bchEvalSlice xs.length tv (fun i => xs[i]) := by
  by_cases hn : 2 ≤ xs.length
  · simp only [bchEvalList, bchEvalSlice, show ¬ xs.length < 2 by omega, ↓reduceIte, hn,
      ↓reduceDIte]
    set d : ℕ := Nat.clog 2 xs.length
    have hd0 : d ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
    have hd : xs.length ≤ 2 ^ d := Nat.le_pow_clog one_lt_two xs.length
    congr 1
    · rw [sum_ite_zmod_two_eq_count, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall₂_congr fun r _ => ?_
      rw [bchSyndromeZero,
        ← fieldOfBits_eq_zero_iff_all_not hd0 (Cslib.BitString.length_listXor d _),
        decide_eq_true_eq, BinaryField.fieldOfBits_listXor, List.map_map, List.sum_map_range]
      refine iff_of_eq (congrArg (· = 0) (sum_congr rfl fun i _ => ?_))
      simp only [Function.comp_apply, bchSyndromeTerm, List.getD_eq_getElem xs false i.isLt,
        Fin.getElem_fin]
      split_ifs
      · rw [BinaryField.fieldOfBits_powerWord hd0, fieldOfBits_bits_eq_bchPoint hd0 hd i]
      · exact BinaryField.fieldOfBits_nil (BinaryField.basis hd0)
  · simp only [bchEvalList, bchEvalSlice, show xs.length < 2 by omega, ↓reduceIte, hn, ↓reduceDIte]

private theorem muxBchEvalList_eq_true_iff (t : ℕ → ℕ) (w : List Bool) :
    muxBchEvalList t w = true ↔ w ∈ muxBchEvalLang t := by
  rw [muxBchEvalLang, Language.mem_ofSlices]
  cases w with
  | nil => simp [muxBchEvalList, muxBchEvalSlice]
  | cons b ws =>
    simp only [muxBchEvalList, muxBchEvalSlice, List.length_cons, Nat.add_sub_cancel,
      List.headD_cons, List.tail_cons, bchEvalList_eq_bchEvalSlice]
    by_cases hn : 3 ≤ ws.length + 1
    · simp only [show ¬ ws.length + 1 < 3 by omega, ↓reduceIte, hn, ↓reduceDIte]
      rfl
    · simp [show ws.length + 1 < 3 by omega, hn]

private theorem computableInPolyTime_bchSyndromeZero :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : List Bool × ℕ => bchSyndromeZero q.1 q.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  have htab := BinaryField.computableInPolyTime_fieldTable
    (by polytime :
      ComputableInPolyTime (fun xs : List Bool => Nat.clog 2 xs.length) encBits encUnary)
    (by growth_poly [fun xs : List Bool => Nat.two_pow_clog_two_le xs.length])
  exact bitsAllWithInput (bitsXorWithInput (by polytime) (mapWithInput (by polytime)
    ((by polytime :
      ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1.getD q.2 false) _ encBool).ite'
      (BinaryField.powerWord_polyTime (htab.comp (by polytime))
        (BinaryField.computableInPolyTime_bits_unary.comp (by polytime))
        (by polytime : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => 2 * q.1.2 + 1) _ _))
      (const [])))) (by polytime)

/-- **Polynomial-time decidability**: if `t` is unary-to-unary polynomial-time computable, then
`muxBchEvalLang t ∈ P Turing.MultiTapeTM.encBits`. -/
theorem muxBchEvalLang_mem_P {t : ℕ → ℕ}
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary) :
    (muxBchEvalLang t : Set (List Bool)) ∈ P Turing.MultiTapeTM.encBits := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  refine ⟨muxBchEvalList t, ?_, fun w => (muxBchEvalList_eq_true_iff t w).symm⟩
  have hsyn := computableInPolyTime_bchSyndromeZero
  have heval : ComputableInPolyTime (fun p : ℕ × List Bool => bchEvalList p.1 p.2)
      (encProd encUnary encBits) encBool := by polytime [bchEvalList]
  have hcall : ComputableInPolyTime
      (fun w : List Bool => bchEvalList (t (w.length - 1)) w.tail) encBits encBool :=
    heval.comp ((ht.comp (by polytime)).prod
      ((show (fun w : List Bool => w.tail) = fun w => w.drop 1 from
        funext fun w => by cases w <;> rfl) ▸
        by polytime))
  polytime [muxBchEvalList]

/-- `ppszBchParam` is computable in polynomial time on unary counters. -/
theorem computableInPolyTime_ppszBchParam :
    Turing.MultiTapeTM.ComputableInPolyTime ppszBchParam
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  exact binary_to_unary_bounded
    (binary_sqrt.comp (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun m : ℕ => m / (Nat.clog 2 m + 1)) encUnary encUnary)))
    id' fun m => (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)

/-! ### Depth-Three Size Lower Bounds Across All Three Regimes -/

private theorem two_rpow_le_min_muxBchEvalLang {n k : ℕ} (hn : 3 ≤ n) (t : ℕ → ℕ) :
    let m := n - 1
    let d := Nat.clog 2 m
    let τ := t m
    ENNReal.ofReal ((2 : ℝ) ^ (PPSZ.qbar k (2 * τ + 1) * (m : ℝ) - ((d * τ + 1 : ℕ) : ℝ))) ≤
      (min (sigmaThreeSize k ((muxBchEvalLang t).slice n))
           (piThreeSize k ((muxBchEvalLang t).slice n)) : ℝ≥0∞) := by
  intro m d τ
  have hm : 2 ≤ m := by omega
  rw [slice_muxBchEvalLang]
  refine le_trans ?_ (le_min
    (ENat.toENNReal_le.2 ((sigmaThreeSize_bchEvalSlice_le_min_mux hn t).trans (min_le_left _ _)))
    (ENat.toENNReal_le.2 ((sigmaThreeSize_bchEvalSlice_le_min_mux hn t).trans (min_le_right _ _))))
  set A : ℝ := (1 - PPSZ.qbar k (2 * τ + 1)) * (m : ℝ)
  set B : ℝ := ((d * τ + 1 : ℕ) : ℝ)
  rw [show PPSZ.qbar k (2 * τ + 1) * (m : ℝ) - B = (m : ℝ) - (A + B) by
      simp only [A]
      ring,
    Real.rpow_sub zero_lt_two, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    Real.rpow_natCast]
  have hcode := card_true_le_sigmaThreeSize_mul_two_rpow (k := k) (d := 2 * τ + 1)
    (bchEvalSlice m τ) fun _ _ hx hy hne => two_mul_add_one_lt_hammingDist_bchEvalSlice hm hx hy hne
  have hcard : ENNReal.ofReal ((2 : ℝ) ^ m) ≤
      (↑(#(univ.filter fun x : BitString m => bchEvalSlice m τ x = true)) : ℝ≥0∞) *
        ENNReal.ofReal ((2 : ℝ) ^ (d * τ + 1)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast two_pow_le_card_bchEvalSlice_mul (t := τ) hm)
  refine (hcard.trans (mul_le_mul_of_nonneg_right hcode zero_le)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) (d * τ + 1),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two]

private theorem ppszBchParam_bounds (m : ℕ) :
    let d := Nat.clog 2 m
    let τ := ppszBchParam m
    (τ : ℝ) ≤ Real.sqrt ((m : ℝ) / ((d : ℝ) + 1)) ∧
      Real.sqrt ((m : ℝ) / ((d : ℝ) + 1)) ≤ (τ : ℝ) + 1 := by
  intro d τ
  set q : ℕ := m / (d + 1)
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hupper1 : (m : ℝ) / ((d : ℝ) + 1) ≤ (q : ℝ) + 1 :=
    (div_le_iff₀ hd1).2 <| by
      have := Nat.lt_div_mul_add (a := m) (b := d + 1) (Nat.succ_pos d)
      exact_mod_cast (show m ≤ (q + 1) * (d + 1) by
        dsimp only [q]
        linarith)
  have hupper2 : (q : ℝ) + 1 ≤ ((τ : ℝ) + 1) ^ 2 := by
    exact_mod_cast (pow_two (τ + 1)).symm ▸ Nat.lt_succ_sqrt q
  exact ⟨Real.le_sqrt_of_sq_le
    ((by exact_mod_cast (pow_two τ).symm ▸ Nat.sqrt_le q : (τ : ℝ) ^ 2 ≤ q).trans
      ((le_div_iff₀ hd1).2 (by exact_mod_cast Nat.div_mul_le_self m (d + 1)))),
    Real.sqrt_le_iff.2 ⟨by positivity, hupper1.trans hupper2⟩⟩

private theorem bch_redundancy_le_sqrt (m : ℕ) :
    (Nat.clog 2 m : ℝ) * (ppszBchParam m : ℝ) ≤
      Real.sqrt ((m : ℝ) * ((Nat.clog 2 m : ℝ) + 1)) := by
  refine (mul_le_mul (by linarith : (Nat.clog 2 m : ℝ) ≤ (Nat.clog 2 m : ℝ) + 1)
    (ppszBchParam_bounds m).1 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  conv_lhs =>
    arg 1
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Nat.clog 2 m : ℝ) + 1)]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have : (Nat.clog 2 m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem tendsto_sqrt_div_clog_atTop :
    Tendsto (fun m : ℕ => Real.sqrt ((m : ℝ) / ((Nat.clog 2 m : ℝ) + 1))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_sqrt_atTop.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const zero_lt_two))
  filter_upwards [eventually_ge_atTop 17] with m hm
  set d : ℕ := Nat.clog 2 m
  have hd4 : 4 < d := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
  have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le <| by
    exact_mod_cast ((Nat.sq_le_two_pow (by omega : 4 ≤ d - 1)).trans_lt
      (Nat.pred_eq_sub_one (n := d) ▸ Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m))).le
  have h2_le : (2 : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 2 ^ 2 ≤ m by omega))
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hd_sub
  dsimp only [Function.comp_apply]
  refine Real.sqrt_le_sqrt ((div_le_div_iff₀ zero_lt_two (by positivity)).2 ?_)
  nlinarith only [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ m), hd_sub, h2_le,
    Real.sqrt_nonneg (m : ℝ)]

/-- **Paturi–Saks–Zane `2 ^ (n - O(√(n log n)))` lower bound for `Σ₃^2` and `Π₃^2`**
(after [PaturiSaksZane2000], proved here for the explicit `P`-uniform language
`muxBchEvalLang ppszBchParam ∈ P encBits` rather than uniform `NC¹`): both `Σ₃^2` and `Π₃^2`
sizes are at least `2 ^ (n - 4 * √(n * (⌈log₂ n⌉ + 1)))` for all sufficiently large `n`. -/
theorem eventually_ppsz_two_near_full_exp :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 4 * Real.sqrt ((n : ℝ) * (Nat.clog 2 n + 1 : ℝ)))) ≤
        (min (sigmaThreeSize 2 ((muxBchEvalLang ppszBchParam).slice n))
             (piThreeSize 2 ((muxBchEvalLang ppszBchParam).slice n)) : ℝ≥0∞) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
    (two_rpow_le_min_muxBchEvalLang (k := 2) hn ppszBchParam)
  set m : ℕ := n - 1
  set D : ℝ := (Nat.clog 2 m : ℝ) + 1
  have hDpos : 0 < D := by positivity
  have hmpos : (0 : ℝ) < m := by cast_linarith [show 2 ≤ m by omega]
  have hsqrt_mD : Real.sqrt ((m : ℝ) * D) ≤ Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) := by
    dsimp only [D]
    gcongr
    · exact_mod_cast Nat.sub_le n 1
    · exact Nat.sub_le n 1
  have hterm1 : (m : ℝ) / (2 * ((ppszBchParam m : ℝ) + 1)) ≤ Real.sqrt ((m : ℝ) * D) / 2 :=
    (div_le_div_iff₀ (by positivity) zero_lt_two).2 <| by
      have hsq : Real.sqrt ((m : ℝ) * D) * Real.sqrt ((m : ℝ) / D) = m := by
        rw [← Real.sqrt_mul (by positivity), mul_assoc, mul_div_cancel₀ _ hDpos.ne',
          Real.sqrt_mul_self hmpos.le]
      nlinarith only [hsq, (ppszBchParam_bounds m).2, Real.sqrt_nonneg ((m : ℝ) * D)]
  have hterm2 := bch_redundancy_le_sqrt m
  have htwo_le : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) :=
    Real.le_sqrt_of_sq_le
      (by cast_nlinarith [hn, (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega : 2 ^ 1 < n)])
  rw [PPSZ.qbar_two, show (((2 * ppszBchParam m + 1 : ℕ) : ℝ) /
      (((2 * ppszBchParam m + 1 : ℕ) : ℝ) + 1)) * (m : ℝ) =
      (m : ℝ) - (m : ℝ) / (2 * ((ppszBchParam m : ℝ) + 1)) by
    have : (ppszBchParam m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring]
  cast_linarith [show m + 1 = n by omega]

/-- **Paturi–Pudlák–Saks–Zane `2 ^ ((μ_k / (k - 1) - ε) * n)` lower bound for fixed `k ≥ 3`**
(instantiating [PaturiPudlakSaksZane2005, Section 1, Theorem 5 (p. 344) and Section 5 (p. 363)] on
the explicit `P`-uniform language `muxBchEvalLang ppszBchParam ∈ P encBits`): for every fixed
`k ≥ 3` and `ε > 0`, both `Σ₃^k` and `Π₃^k` sizes are at least
`2 ^ ((PPSZ.mu k / (k - 1) - ε) * n)` for all sufficiently large `n`. -/
theorem eventually_ppsz_fixed_width (k : ℕ) (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ ((PPSZ.mu k / ((k : ℝ) - 1) - ε) * (n : ℝ))) ≤
        (min (sigmaThreeSize k ((muxBchEvalLang ppszBchParam).slice n))
             (piThreeSize k ((muxBchEvalLang ppszBchParam).slice n)) : ℝ≥0∞) := by
  have hmu_nonneg : 0 ≤ PPSZ.mu k / ((k : ℝ) - 1) :=
    PPSZ.integral_R (k := k) (by omega) ▸
      intervalIntegral.integral_nonneg zero_le_one fun _ hr => PPSZ.R_nonneg hr
  filter_upwards [
    eventually_ge_atTop (max 18 (Nat.ceil ((PPSZ.mu k / ((k : ℝ) - 1) + 1) / (ε / 3)))),
    (tendsto_sub_atTop_nat 1).eventually ((tendsto_atTop.1 tendsto_sqrt_div_clog_atTop) (6 / ε))]
    with n hn hsqn
  have hn18 : 18 ≤ n := le_trans (le_max_left _ _) hn
  have hnbig : PPSZ.mu k / ((k : ℝ) - 1) + 1 ≤ (ε / 3) * (n : ℝ) := by
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < ε / 3)).1
      ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hn)))]
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
    (two_rpow_le_min_muxBchEvalLang (n := n) (k := k) (by omega) ppszBchParam)
  set m : ℕ := n - 1
  set τ : ℕ := ppszBchParam m
  have htrunc := PPSZ.mu_div_sub_qbar_le_eps hk (show 1 ≤ 2 * τ + 1 by omega)
  have hloss1 : 3 / ((((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2) ≤ ε / 3 := by
    have hden_ge : 2 * ((τ : ℝ) + 1) ≤ (((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2 := by
      cast_nlinarith [hk]
    rw [div_le_iff₀ (by linarith [show (0 : ℝ) < 2 * ((τ : ℝ) + 1) by positivity])]
    nlinarith only [hden_ge, (div_le_iff₀ hε).1 (hsqn.trans (ppszBchParam_bounds m).2), hε]
  have hd_le_m : (Nat.clog 2 m : ℝ) * (τ : ℝ) ≤ (ε / 3) * (n : ℝ) := by
    have hmpos : (0 : ℝ) < m := by cast_linarith [show 2 ≤ m by omega]
    have hDpos : (0 : ℝ) < (Nat.clog 2 m : ℝ) + 1 := by positivity
    have hdtau := (bch_redundancy_le_sqrt m).trans <|
      (show Real.sqrt ((m : ℝ) * ((Nat.clog 2 m : ℝ) + 1)) =
        (m : ℝ) / Real.sqrt ((m : ℝ) / ((Nat.clog 2 m : ℝ) + 1)) by real_log).trans_le <|
      (div_le_div_of_nonneg_left hmpos.le (by positivity) hsqn).trans_eq
        (show (m : ℝ) / (6 / ε) = (ε / 6) * (m : ℝ) by field_simp)
    cast_nlinarith [show m ≤ n by omega, hε]
  have hmul_m := mul_le_mul_of_nonneg_right (by linarith : PPSZ.mu k / ((k : ℝ) - 1) - ε / 3 ≤
    PPSZ.qbar k (2 * τ + 1)) (Nat.cast_nonneg m)
  cast_nlinarith [show m + 1 = n by omega]

/-- Combining `PPSZ.pi_sq_div_six_mul_le_mu_div` and `PPSZ.mu_div_sub_qbar_le_eps` yields
`(π ^ 2 / 6 - ε / 2) / (k - 1) ≤ PPSZ.qbar k (2 * τ + 1)` once `k` and `τ` are large enough. -/
private theorem qbar_growing_lb {k τ : ℕ} {ε : ℝ} (hε : 0 < ε) (hk : 3 ≤ k)
    (hk_big : 8 / ε ≤ (k : ℝ)) (hτ_big : 12 / ε ≤ (τ : ℝ)) :
    (Real.pi ^ 2 / 6 - ε / 2) / ((k : ℝ) - 1) ≤ PPSZ.qbar k (2 * τ + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith [hk]
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have hmu := PPSZ.pi_sq_div_six_mul_le_mu_div (by omega : 2 ≤ k)
  have htrunc := PPSZ.mu_div_sub_qbar_le_eps hk (show 1 ≤ 2 * τ + 1 by omega)
  have herr1 : (Real.pi ^ 2 / 6 - ε / 4) / ((k : ℝ) - 1) ≤ Real.pi ^ 2 / (6 * (k : ℝ)) :=
    (div_le_div_iff₀ hk1 (by positivity)).2
      (by nlinarith only [hpi, (div_le_iff₀ hε).1 hk_big, hk1])
  have hτpos : (0 : ℝ) < τ := lt_of_lt_of_le (by positivity) hτ_big
  have herr2 : 3 / ((((2 * τ + 1 : ℕ) : ℝ) - 1) * ((k : ℝ) - 2) + 2) ≤
      (ε / 4) / ((k : ℝ) - 1) :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by cast_nlinarith [hk] : (τ : ℝ) * ((k : ℝ) - 1) ≤ _)).trans <|
      (div_div (3 : ℝ) _ _).symm ▸ div_le_div_of_nonneg_right
        ((div_le_iff₀ hτpos).2 (by linarith [(div_le_iff₀ hε).1 hτ_big])) hk1.le
  linarith [show (Real.pi ^ 2 / 6 - ε / 4) / ((k : ℝ) - 1) - (ε / 4) / ((k : ℝ) - 1) =
    (Real.pi ^ 2 / 6 - ε / 2) / ((k : ℝ) - 1) by ring]

/-- **Growing-width Euler `π² / 6` lower bound on `muxBchEvalLang ppszBchParam ∈ P encBits`**
(combining [PaturiPudlakSaksZane2005, Section 5, Theorem 5 and proof of Theorem 6 (p. 363)] in the
bounded-width regime): for any `k n → ∞` with `k n * √(⌈log₂ n⌉ + 1) = o(√n)` and any `ε > 0`,
both `Σ₃^{k n}` and `Π₃^{k n}` sizes are at least `2 ^ ((π ^ 2 / 6 - ε) * (n / (k n - 1)))` for
all sufficiently large `n`. -/
theorem eventually_ppsz_growing_width_pi_sq_div_six {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (hko : (fun n => (k n : ℝ) * Real.sqrt (Nat.clog 2 n + 1 : ℝ)) =o[atTop]
      fun n => Real.sqrt (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ ((Real.pi ^ 2 / 6 - ε) * ((n : ℝ) / ((k n : ℝ) - 1)))) ≤
        (min (sigmaThreeSize (k n) ((muxBchEvalLang ppszBchParam).slice n))
             (piThreeSize (k n) ((muxBchEvalLang ppszBchParam).slice n)) : ℝ≥0∞) := by
  filter_upwards [(tendsto_atTop.1 hk) (max 3 (Nat.ceil (8 / ε))),
    (tendsto_sub_atTop_nat 1).eventually
      ((tendsto_atTop.1 tendsto_sqrt_div_clog_atTop) (12 / ε + 1)),
    hko.bound (by positivity : 0 < ε / 8),
    eventually_ge_atTop (max 18 (Nat.ceil (4 * (Real.pi ^ 2 / 6) / ε) + 1))]
    with n hkn hsqn hon hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hon
  have hn3 : 3 ≤ n := le_trans (by omega) (le_trans (le_max_left _ _) hn)
  have hk3 : 3 ≤ k n := le_trans (le_max_left _ _) hkn
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
    (two_rpow_le_min_muxBchEvalLang (k := k n) hn3 ppszBchParam)
  have hk1 : (0 : ℝ) < (k n : ℝ) - 1 := by cast_linarith [hk3]
  have hnpos : (0 : ℝ) < n := by positivity
  have hmul_m := mul_le_mul_of_nonneg_right (qbar_growing_lb (τ := ppszBchParam (n - 1)) hε hk3
    ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hkn))
    (by linarith [hsqn.trans (ppszBchParam_bounds (n - 1)).2])) (Nat.cast_nonneg (n - 1))
  have hpi_div : (Real.pi ^ 2 / 6) / ((k n : ℝ) - 1) ≤ (ε / 4) * ((n : ℝ) / ((k n : ℝ) - 1)) :=
    mul_div_assoc' (ε / 4) (n : ℝ) ((k n : ℝ) - 1) ▸ div_le_div_of_nonneg_right
      (by linarith [(div_le_iff₀ hε).1 ((Nat.le_ceil _).trans
        (by exact_mod_cast le_trans (by omega) (le_trans (le_max_right _ _) hn) :
          (Nat.ceil (4 * (Real.pi ^ 2 / 6) / ε) : ℝ) ≤ n))]) hk1.le
  have herr4 : ((Nat.clog 2 (n - 1) * ppszBchParam (n - 1) + 1 : ℕ) : ℝ) ≤
      (ε / 4) * ((n : ℝ) / ((k n : ℝ) - 1)) := by
    have hdtau : (Nat.clog 2 (n - 1) : ℝ) * (ppszBchParam (n - 1) : ℝ) ≤
        Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) :=
      (bch_redundancy_le_sqrt (n - 1)).trans <| by
        gcongr
        · exact_mod_cast Nat.sub_le n 1
        · exact Nat.sub_le n 1
    have h1_le : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) :=
      Real.one_le_sqrt.2 (by cast_nlinarith [hn3])
    have hsq_eq : Real.sqrt ((n : ℝ) * ((Nat.clog 2 n : ℝ) + 1)) =
        Real.sqrt (n : ℝ) * Real.sqrt ((Nat.clog 2 n : ℝ) + 1) := Real.sqrt_mul hnpos.le _
    push_cast
    rw [mul_div_assoc', le_div_iff₀ hk1]
    nlinarith only [hdtau, h1_le, hsq_eq, hon, Real.mul_self_sqrt hnpos.le,
      Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((Nat.clog 2 n : ℝ) + 1), hk1, hε]
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  linarith [show (0 : ℝ) ≤ (ε / 2) / ((k n : ℝ) - 1) by positivity,
    show (Real.pi ^ 2 / 6 - ε / 2) / ((k n : ℝ) - 1) * ((n - 1 : ℕ) : ℝ) =
      (Real.pi ^ 2 / 6 - ε) * ((n : ℝ) / ((k n : ℝ) - 1)) +
        (ε / 4) * ((n : ℝ) / ((k n : ℝ) - 1)) + (ε / 4) * ((n : ℝ) / ((k n : ℝ) - 1)) -
        (Real.pi ^ 2 / 6) / ((k n : ℝ) - 1) + (ε / 2) / ((k n : ℝ) - 1) by
      rw [hsub]
      ring]

/-- **Unified single-language `P` lower bound across all three depth-3 regimes**: a single
language `L ∈ P Turing.MultiTapeTM.encBits` (witnessed by `muxBchEvalLang ppszBchParam`)
simultaneously attains the `k = 2` near-full-exponential bound ([PaturiSaksZane2000]), the fixed
`k ≥ 3` PPSZ bound for every `k ≥ 3` and `ε > 0` ([PaturiPudlakSaksZane2005, Section 5,
Theorem 5]), and the growing-width Euler `π² / 6` bound for every `k n → ∞` with
`k n * √(⌈log₂ n⌉ + 1) = o(√n)` and `ε > 0`. -/
theorem exists_mem_P_sigmaThree_piThree_ppsz :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P Turing.MultiTapeTM.encBits ∧
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 4 * Real.sqrt ((n : ℝ) * (Nat.clog 2 n + 1 : ℝ)))) ≤
          (min (sigmaThreeSize 2 (L.slice n)) (piThreeSize 2 (L.slice n)) : ℝ≥0∞)) ∧
      (∀ (k : ℕ), 3 ≤ k → ∀ {ε : ℝ}, 0 < ε →
        ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal ((2 : ℝ) ^ ((PPSZ.mu k / ((k : ℝ) - 1) - ε) * (n : ℝ))) ≤
            (min (sigmaThreeSize k (L.slice n)) (piThreeSize k (L.slice n)) : ℝ≥0∞)) ∧
      (∀ {k : ℕ → ℕ}, Tendsto k atTop atTop →
        ((fun n => (k n : ℝ) * Real.sqrt (Nat.clog 2 n + 1 : ℝ)) =o[atTop]
          fun n => Real.sqrt (n : ℝ)) →
        ∀ {ε : ℝ}, 0 < ε →
          ∀ᶠ n : ℕ in atTop,
            ENNReal.ofReal ((2 : ℝ) ^ ((Real.pi ^ 2 / 6 - ε) * ((n : ℝ) / ((k n : ℝ) - 1)))) ≤
              (min (sigmaThreeSize (k n) (L.slice n))
                   (piThreeSize (k n) (L.slice n)) : ℝ≥0∞)) :=
  ⟨muxBchEvalLang ppszBchParam,
   muxBchEvalLang_mem_P computableInPolyTime_ppszBchParam,
   eventually_ppsz_two_near_full_exp,
   fun k hk _ hε => eventually_ppsz_fixed_width k hk hε,
   fun hk hko _ hε => eventually_ppsz_growing_width_pi_sq_div_six hk hko hε⟩

end Cslib.Circuits.Boolean.DepthThree
