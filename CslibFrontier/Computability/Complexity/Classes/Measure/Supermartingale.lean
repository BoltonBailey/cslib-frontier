/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Measure.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumRing

/-!
# Supermartingales, Ville's Inequality, and Polynomial-Time Exactification

This module extends Lutz's resource-bounded measure framework
(`CslibFrontier.Computability.Complexity.Classes.Measure.Basic`, [Lutz1992][Lutz1997]) with
**supermartingales** (Lutz's density functions) `d : List Bool → ℝ` satisfying `0 ≤ d w` and
`(d (w ++ [false]) + d (w ++ [true])) / 2 ≤ d w`, and their polynomial-time approximable
counterparts (`IsPSupermartingale`).

## Main definitions

* `Cslib.Complexity.Measure.IsSupermartingale`: supermartingales on binary words.
* `Cslib.Complexity.Measure.exactify`: converts a supermartingale `d` into an exact martingale
  with initial capital `d []` by adding back the accumulated one-step capital shortfall along all
  proper prefixes of `w`.
* `Cslib.Complexity.Measure.IsPSupermartingale`: supermartingales admitting a polynomial-time
  dyadic rational approximation within `2 ^ (-r)`.
* `Cslib.Complexity.Measure.biasedMartingale`: concrete asymmetric p-martingale
  `w ↦ 3 ^ (w.count false) / 2 ^ w.length`.
* `Cslib.Complexity.Measure.twoThirdsSparse`: class of languages omitting `stdWord (3 * k)` and
  `stdWord (3 * k + 1)` for all `k` while leaving `stdWord (3 * k + 2)` unconstrained.

## Main results

* `Cslib.Complexity.Measure.IsSupermartingale.sum_extensions_le`,
  `Cslib.Complexity.Measure.IsMartingale.sum_extensions_eq`: level-sum inequality and exact
  conservation across all `2 ^ k` length-`k` extensions.
* `Cslib.Complexity.Measure.IsSupermartingale.sum_prefixFree_le`,
  `Cslib.Complexity.Measure.IsSupermartingale.cylinderMeasure_le_div`: prefix-free supermartingale
  inequality and Ville's maximal cylinder-measure inequality [Ville1939].
* `Cslib.Complexity.Measure.IsSupermartingale.exists_mem_cylinder_notMem_successSet`: every
  cylinder contains a language outside the success set of any supermartingale.
* `Cslib.Complexity.Measure.IsSupermartingale.isMartingale_exactify`,
  `Cslib.Complexity.Measure.IsPSupermartingale.isPMartingale_exactify`,
  `Cslib.Complexity.Measure.hasPMeasureZero_iff_exists_pSupermartingale`,
  `Cslib.Complexity.Measure.hasMeasureZeroInE_iff_exists_pSupermartingale`: polynomial-time
  exactification of p-supermartingales into p-martingales and equivalence of the resulting
  p-measure-zero and measure-zero-in-`E` predicates [Lutz1992][Lutz1997].
* `Cslib.Complexity.Measure.isPMartingale_biasedMartingale`,
  `Cslib.Complexity.Measure.hasPMeasureZero_twoThirdsSparse`,
  `Cslib.Complexity.Measure.not_countable_twoThirdsSparse`: `twoThirdsSparse` is an uncountable
  class of p-measure zero (showing that `HasPMeasureZero` is not restricted to countable classes).

## References

* [J. Ville, *Étude critique de la notion de collectif*][Ville1939]
* [J. H. Lutz, *Almost everywhere high nonuniform complexity*][Lutz1992]
* [J. H. Lutz, *The quantitative structure of exponential time*][Lutz1997]
-/

public section

namespace Cslib.Complexity.Measure

open Turing Turing.MultiTapeTM

/-! ### Supermartingales, level-sum bounds, and Ville's maximal inequality -/

/-- A **supermartingale** (density function) on binary words: a nonnegative function
`d : List Bool → ℝ` whose value at each word is at least the average of its values at the two
one-bit extensions [Ville1939][Lutz1992]. -/
structure IsSupermartingale (d : List Bool → ℝ) : Prop where
  /-- Capital is nonnegative on every binary word. -/
  nonneg : ∀ w, 0 ≤ d w
  /-- Average capital across one-bit extensions never exceeds current capital. -/
  super : ∀ w, (d (w ++ [false]) + d (w ++ [true])) / 2 ≤ d w

/-- Every exact martingale is a supermartingale. -/
theorem IsMartingale.isSupermartingale {d : List Bool → ℝ} (hd : IsMartingale d) :
    IsSupermartingale d :=
  ⟨hd.nonneg, fun w => (hd.average w).ge⟩

/-- Constant nonnegative functions are supermartingales. -/
theorem isSupermartingale_const {c : ℝ} (hc : 0 ≤ c) : IsSupermartingale fun _ => c :=
  (isMartingale_const hc).isSupermartingale

/-- Supermartingales are closed under pointwise addition. -/
theorem IsSupermartingale.add {d d' : List Bool → ℝ} (hd : IsSupermartingale d)
    (hd' : IsSupermartingale d') : IsSupermartingale (d + d') where
  nonneg w := add_nonneg (hd.nonneg w) (hd'.nonneg w)
  super w := by simp only [Pi.add_apply]; linarith [hd.super w, hd'.super w]

/-- Supermartingales are closed under nonnegative scalar multiplication. -/
theorem IsSupermartingale.smul {d : List Bool → ℝ} (hd : IsSupermartingale d) {c : ℝ}
    (hc : 0 ≤ c) : IsSupermartingale (fun w => c * d w) where
  nonneg w := mul_nonneg hc (hd.nonneg w)
  super w := by linarith [mul_le_mul_of_nonneg_left (hd.super w) hc]

private theorem sum_extensions_succ (d : List Bool → ℝ) (w : List Bool) (k : ℕ) :
    ∑ u : Fin (k + 1) → Bool, d (w ++ List.ofFn u) =
      (∑ v : Fin k → Bool, d ((w ++ [false]) ++ List.ofFn v)) +
      (∑ v : Fin k → Bool, d ((w ++ [true]) ++ List.ofFn v)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.append_assoc,
    List.singleton_append]

/-- **Level-sum supermartingale inequality**: the sum of a supermartingale across all `2 ^ k`
length-`k` extensions of `w` is at most `2 ^ k * d w`. -/
theorem IsSupermartingale.sum_extensions_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (w : List Bool) (k : ℕ) :
    ∑ u : Fin k → Bool, d (w ++ List.ofFn u) ≤ (2 : ℝ) ^ k * d w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [sum_extensions_succ, pow_succ]
    nlinarith [ih (w ++ [false]), ih (w ++ [true]), hd.super w,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]

/-- **Level-sum martingale conservation**: the sum of an exact martingale across all `2 ^ k`
length-`k` extensions of `w` equals `2 ^ k * d w`. -/
theorem IsMartingale.sum_extensions_eq {d : List Bool → ℝ} (hd : IsMartingale d)
    (w : List Bool) (k : ℕ) :
    ∑ u : Fin k → Bool, d (w ++ List.ofFn u) = (2 : ℝ) ^ k * d w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [sum_extensions_succ, ih (w ++ [false]), ih (w ++ [true]), hd.average w, pow_succ]
    ring

private theorem IsSupermartingale.sum_prefixFree_aux {d : List Bool → ℝ}
    (hd : IsSupermartingale d) :
    ∀ k (r : List Bool) (S : Finset (List Bool)),
      (∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v) →
      (∀ w ∈ S, r <+: w ∧ w.length ≤ r.length + k) →
      ∑ w ∈ S, d w / (2 : ℝ) ^ w.length ≤ d r / (2 : ℝ) ^ r.length := fun k r S hpf hbound => by
  by_cases hr : r ∈ S
  · rw [Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hr, fun w hw => (hpf r hr w hw (hbound w hw).1).symm⟩, Finset.sum_singleton]
  · cases k with
    | zero =>
      rw [Finset.eq_empty_of_forall_notMem (s := S) fun w hw => hr <|
        (hbound w hw).1.eq_of_length (le_antisymm (hbound w hw).1.length_le (hbound w hw).2) ▸ hw,
        Finset.sum_empty]
      exact div_nonneg (hd.nonneg r) (by positivity)
    | succ k =>
      have hbranch (b : Bool) (T : Finset (List Bool)) (hT : T ⊆ S)
          (hp : ∀ w ∈ T, (r ++ [b]) <+: w) :
          ∑ w ∈ T, d w / (2 : ℝ) ^ w.length ≤ d (r ++ [b]) / (2 : ℝ) ^ (r.length + 1) := by
        simpa only [List.length_append, List.length_singleton] using
          hd.sum_prefixFree_aux k (r ++ [b]) T (fun u hu v hv => hpf u (hT hu) v (hT hv))
            fun w hw => ⟨hp w hw,
              by simpa [Nat.add_assoc, Nat.add_comm 1 k] using (hbound w (hT hw)).2⟩
      rw [← Finset.sum_filter_add_sum_filter_not S (fun w => (r ++ [false]) <+: w)]
      have hfalse := hbranch false _ (Finset.filter_subset (fun w => (r ++ [false]) <+: w) S)
        fun w hw => (Finset.mem_filter.mp hw).2
      have htrue := hbranch true _ (Finset.filter_subset (fun w => ¬ (r ++ [false]) <+: w) S)
        fun w hw => by
          obtain ⟨hwS, hnf⟩ := Finset.mem_filter.mp hw
          obtain ⟨_ | ⟨_ | _, rest⟩, rfl⟩ := (hbound w hwS).1
          · exact absurd (by simpa using hwS) hr
          · exact absurd ⟨rest, by simp⟩ hnf
          · exact ⟨rest, by simp⟩
      calc _ ≤ d (r ++ [false]) / (2 : ℝ) ^ (r.length + 1) +
              d (r ++ [true]) / (2 : ℝ) ^ (r.length + 1) := add_le_add hfalse htrue
        _ = (d (r ++ [false]) + d (r ++ [true])) / 2 / (2 : ℝ) ^ r.length := by
            rw [← add_div, pow_succ, div_mul_eq_div_div, div_right_comm]
        _ ≤ d r / (2 : ℝ) ^ r.length := div_le_div_of_nonneg_right (hd.super r) (by positivity)

/-- **Prefix-free supermartingale inequality**: for any prefix-free finite set `S` of binary words
and any supermartingale `d`, `∑ w ∈ S, d w / 2 ^ w.length ≤ d []` [Ville1939]. -/
theorem IsSupermartingale.sum_prefixFree_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {S : Finset (List Bool)} (hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v) :
    ∑ w ∈ S, d w / (2 : ℝ) ^ w.length ≤ d [] := by
  simpa only [List.length_nil, pow_zero, div_one] using
    hd.sum_prefixFree_aux (S.sup List.length) [] S hpf fun w hw =>
      ⟨List.nil_prefix, by simpa using Finset.le_sup (f := List.length) hw⟩

/-- **Ville's maximal cylinder-measure inequality** [Ville1939]: if a supermartingale `d` attains
at least `C > 0` on every word of a prefix-free finite set `S`, then the total cylinder measure
`∑ w ∈ S, 1 / 2 ^ w.length` is at most `d [] / C`. -/
theorem IsSupermartingale.cylinderMeasure_le_div {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {S : Finset (List Bool)} (hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v)
    {C : ℝ} (hC : 0 < C) (hS : ∀ w ∈ S, C ≤ d w) :
    ∑ w ∈ S, (1 : ℝ) / (2 : ℝ) ^ w.length ≤ d [] / C := by
  rw [le_div_iff₀' hC, Finset.mul_sum]
  exact (Finset.sum_le_sum fun w hw => by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hS w hw) (by positivity)).trans (hd.sum_prefixFree_le hpf)

/-! ### Non-computable cylinder survival for arbitrary supermartingales -/

private noncomputable def minStep (d : List Bool → ℝ) (w : List Bool) : List Bool :=
  open Classical in
  w ++ [decide (d (w ++ [true]) < d (w ++ [false]))]

private theorem length_iterate_minStep (d : List Bool → ℝ) (z : List Bool) :
    ∀ n, ((minStep d)^[n] z).length = z.length + n
  | 0 => rfl
  | n + 1 => by
      simp [Function.iterate_succ_apply', minStep, length_iterate_minStep d z n, Nat.add_assoc]

private theorem iterate_minStep_prefix (d : List Bool → ℝ) (z : List Bool) {m n : ℕ}
    (h : m ≤ n) : (minStep d)^[m] z <+: (minStep d)^[n] z := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [Function.iterate_succ_apply', minStep]
    exact ih.trans (List.prefix_append _ _)

private theorem le_of_iterate_minStep {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (z : List Bool) : ∀ n, d ((minStep d)^[n] z) ≤ d z
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', minStep]
    by_cases h : d ((minStep d)^[n] z ++ [true]) < d ((minStep d)^[n] z ++ [false]) <;>
      simp only [h, decide_true, decide_false] <;>
      linarith [hd.super ((minStep d)^[n] z), le_of_iterate_minStep hd z n]

/-- **Cylinder survival for supermartingales** [Ville1939]: for every supermartingale `d` and every
prefix `z`, the cylinder `cylinder z` contains a language outside `successSet d` (in fact one
whose capital never exceeds `d z` past prefix length `z.length`). -/
theorem IsSupermartingale.exists_mem_cylinder_notMem_successSet {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (z : List Bool) :
    ∃ A ∈ cylinder z, A ∉ successSet d := by
  let A : Set (List Bool) :=
    {x | ((minStep d)^[stdIndex x + 1] z)[stdIndex x]'(by
      rw [length_iterate_minStep]; omega) = true}
  have hchar (m : ℕ) : charPrefix A (z.length + m) = (minStep d)^[m] z := by
    rw [← length_iterate_minStep d z m, charPrefix_eq_iff]
    intro j hj
    have hlen : j < ((minStep d)^[j + 1] z).length := by rw [length_iterate_minStep]; omega
    have hget : ((minStep d)^[m] z)[j] = ((minStep d)^[j + 1] z)[j] :=
      (le_total m (j + 1)).elim (fun h => (iterate_minStep_prefix d z h).getElem hj)
        (fun h => ((iterate_minStep_prefix d z h).getElem hlen).symm)
    simp only [A, Set.mem_ofPred_eq, stdIndex_stdWord, hget]
  refine ⟨A, mem_cylinder_iff.mpr (by simpa using hchar 0), notMem_successSet_iff.mpr ?_⟩
  refine ⟨max ((Finset.range (z.length + 1)).sup' Finset.nonempty_range_add_one
      fun n => d (charPrefix A n)) (d z), fun n => ?_⟩
  by_cases hn : n ≤ z.length
  · exact (Finset.le_sup' (fun k => d (charPrefix A k))
      (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
  · rw [show n = z.length + (n - z.length) by omega, hchar]
    exact (le_of_iterate_minStep hd z _).trans (le_max_right _ _)

/-! ### Exactification of supermartingales and p-supermartingales -/

/-- **Exactification** of a supermartingale `d`: adds back the accumulated one-step capital
shortfall `d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2` across all
proper prefixes of `w`, yielding an exact martingale with the same initial capital `d []`. -/
@[expose] noncomputable def exactify (d : List Bool → ℝ) (w : List Bool) : ℝ :=
  d w + ∑ i ∈ Finset.range w.length,
    (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2)

@[simp]
theorem exactify_nil (d : List Bool → ℝ) : exactify d [] = d [] := by
  simp [exactify]

/-- Every supermartingale is pointwise bounded above by its exactification. -/
theorem IsSupermartingale.le_exactify {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (w : List Bool) : d w ≤ exactify d w :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hd.super (w.take i))

/-- The exactification of any supermartingale is an exact martingale. -/
theorem IsSupermartingale.isMartingale_exactify {d : List Bool → ℝ} (hd : IsSupermartingale d) :
    IsMartingale (exactify d) where
  nonneg w := (hd.nonneg w).trans (hd.le_exactify w)
  average w := by
    have h (b : Bool) : exactify d (w ++ [b]) =
        exactify d w + d (w ++ [b]) - (d (w ++ [false]) + d (w ++ [true])) / 2 := by
      simp only [exactify, List.length_append, List.length_singleton, Finset.sum_range_succ,
        List.take_left]
      rw [Finset.sum_congr rfl fun i hi => by
        rw [List.take_append_of_le_length (Finset.mem_range.mp hi).le]]
      ring
    rw [h false, h true]
    ring

/-- Exactification only enlarges the success set of a supermartingale. -/
theorem IsSupermartingale.successSet_subset_exactify {d : List Bool → ℝ}
    (hd : IsSupermartingale d) : successSet d ⊆ successSet (exactify d) :=
  successSet_mono hd.le_exactify

/-- A **p-supermartingale** (polynomial-time density function [Lutz1992]): a supermartingale `d`
admitting a polynomial-time approximation `dhat : ℕ × List Bool → ℕ` (with precision in unary and
word in binary) within `2 ^ (-r)`. -/
structure IsPSupermartingale (d : List Bool → ℝ) : Prop where
  /-- The underlying supermartingale condition. -/
  isSupermartingale : IsSupermartingale d
  /-- Polynomial-time dyadic rational approximation `dhat (r, w) / 2 ^ r`. -/
  exists_approx : ∃ dhat : ℕ × List Bool → ℕ,
    ComputableInPolyTime dhat (encProd encUnary encBits) encNat ∧
      ∀ r w, |(dhat (r, w) : ℝ) / 2 ^ r - d w| ≤ 1 / 2 ^ r

/-- Every p-martingale is a p-supermartingale. -/
theorem IsPMartingale.isPSupermartingale {d : List Bool → ℝ} (hd : IsPMartingale d) :
    IsPSupermartingale d :=
  ⟨hd.isMartingale.isSupermartingale, hd.exists_approx⟩

private def exactifyApprox (dhat : ℕ × List Bool → ℕ) (p : ℕ × List Bool) : ℕ :=
  let s := p.1 + p.2.length + 3
  let posPart :=
    2 * (dhat (s, p.2) + ((List.range p.2.length).map fun i => dhat (s, p.2.take i)).sum)
  let negPart :=
    ((List.range p.2.length).map fun i =>
      dhat (s, p.2.take i ++ [false]) + dhat (s, p.2.take i ++ [true])).sum
  (posPart - negPart + 2 ^ (p.2.length + 3)) >>> (p.2.length + 4)

private theorem exactifyApprox_error {d : List Bool → ℝ} {dhat : ℕ × List Bool → ℕ}
    (hd : IsSupermartingale d)
    (happ : ∀ s u, |(dhat (s, u) : ℝ) / 2 ^ s - d u| ≤ 1 / 2 ^ s)
    (r : ℕ) (w : List Bool) :
    |(exactifyApprox dhat (r, w) : ℝ) / 2 ^ r - exactify d w| ≤ 1 / 2 ^ r := by
  set s := r + w.length + 3
  set posPart := 2 * (dhat (s, w) + ((List.range w.length).map fun i => dhat (s, w.take i)).sum)
  set negPart :=
    ((List.range w.length).map fun i =>
      dhat (s, w.take i ++ [false]) + dhat (s, w.take i ++ [true])).sum
  set M : ℕ := posPart - negPart
  set q : ℕ := exactifyApprox dhat (r, w)
  have hcast (f : ℕ → ℕ) : (((List.range w.length).map f).sum : ℝ) =
      ∑ i ∈ Finset.range w.length, (f i : ℝ) := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum]
  have herr : |((posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1)) - exactify d w| ≤
      1 / (2 * 2 ^ r) := by
    have hdiff : ((posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1)) - exactify d w =
        ((dhat (s, w) : ℝ) / 2 ^ s - d w) + ∑ i ∈ Finset.range w.length,
          (((dhat (s, w.take i) : ℝ) / 2 ^ s - d (w.take i)) -
            (((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s - d (w.take i ++ [false])) +
              ((dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s - d (w.take i ++ [true]))) / 2) := by
      sum_ring [posPart, negPart, exactify, hcast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
        pow_succ, div_eq_mul_inv, mul_inv]
    refine ((hdiff ▸ abs_add_le _ _).trans (add_le_add (happ s w)
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (g := fun _ => 2 * ((1 : ℝ) / 2 ^ s)) fun i _ => by
          have := abs_le.mp (happ s (w.take i))
          have := abs_le.mp (happ s (w.take i ++ [false]))
          have := abs_le.mp (happ s (w.take i ++ [true]))
          exact abs_le.mpr ⟨by linarith, by linarith⟩)))).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnat : (2 * w.length + 1 : ℝ) ≤ (2 : ℝ) ^ (w.length + 2) := by
      norm_cast
      rw [pow_add]
      have := @Nat.lt_two_pow_self w.length
      omega
    rw [show s = r + (w.length + 2) + 1 by omega, pow_succ, pow_add]
    field_simp
    linarith
  have hclamp : |(M : ℝ) / 2 ^ (s + 1) - exactify d w| ≤ 1 / (2 * 2 ^ r) := by
    by_cases hpn : negPart ≤ posPart
    · rwa [Nat.cast_sub hpn, sub_div]
    · have : (posPart : ℝ) / 2 ^ (s + 1) ≤ (negPart : ℝ) / 2 ^ (s + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_not_ge hpn) (by positivity)
      rw [show M = 0 from Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hpn), Nat.cast_zero, zero_div,
        zero_sub, abs_neg, abs_of_nonneg ((hd.nonneg w).trans (hd.le_exactify w))]
      linarith [(abs_le.mp herr).1]
  have hround : |(q : ℝ) / 2 ^ r - (M : ℝ) / 2 ^ (s + 1)| ≤ 1 / (2 * 2 ^ r) := by
    have hq1 : (2 : ℝ) ^ (w.length + 4) * q ≤ (M : ℝ) + 2 ^ (w.length + 3) := by
      exact_mod_cast (Nat.shiftRight_eq_div_pow _ _).symm ▸ Nat.mul_div_le _ _
    have hq2 :
        (M : ℝ) + 2 ^ (w.length + 3) < (2 : ℝ) ^ (w.length + 4) * q + 2 ^ (w.length + 4) := by
      exact_mod_cast (Nat.shiftRight_eq_div_pow _ _).symm ▸ (Nat.mul_comm _ _ ▸
        Nat.lt_div_mul_add (a := M + 2 ^ (w.length + 3)) (by positivity))
    rw [show s + 1 = r + (w.length + 4) by omega, pow_add, abs_le]
    rw [pow_succ (2 : ℝ) (w.length + 3)] at hq1 hq2 ⊢
    constructor <;> field_simp <;> linarith
  linarith [abs_sub_le ((q : ℝ) / 2 ^ r) ((M : ℝ) / 2 ^ (s + 1)) (exactify d w),
    show (1 : ℝ) / (2 * 2 ^ r) + 1 / (2 * 2 ^ r) = 1 / 2 ^ r by ring]

private theorem computableInPolyTime_exactifyApprox {dhat : ℕ × List Bool → ℕ}
    (hdhat : ComputableInPolyTime dhat (encProd encUnary encBits) encNat) :
    ComputableInPolyTime (exactifyApprox dhat) (encProd encUnary encBits) encNat := by
  unfold exactifyApprox
  polytime

/-- **Polynomial-time exactification of p-supermartingales** [Lutz1992][Lutz1997]: for every
p-supermartingale `d`, its exactification `exactify d` is an exact p-martingale dominating `d`
with `exactify d [] = d []`. -/
theorem IsPSupermartingale.isPMartingale_exactify {d : List Bool → ℝ}
    (hd : IsPSupermartingale d) : IsPMartingale (exactify d) where
  isMartingale := hd.isSupermartingale.isMartingale_exactify
  exists_approx :=
    let ⟨dhat, hdhat, happ⟩ := hd.exists_approx
    ⟨exactifyApprox dhat, computableInPolyTime_exactifyApprox hdhat,
      exactifyApprox_error hd.isSupermartingale happ⟩

/-- A class of languages has p-measure zero if and only if some p-supermartingale succeeds on
every member of the class [Lutz1992][Lutz1997]. -/
theorem hasPMeasureZero_iff_exists_pSupermartingale {X : Set (Set (List Bool))} :
    HasPMeasureZero X ↔ ∃ d, IsPSupermartingale d ∧ X ⊆ successSet d := by
  rw [hasPMeasureZero_iff]
  exact ⟨fun ⟨d, hd, hX⟩ => ⟨d, hd.isPSupermartingale, hX⟩,
    fun ⟨d, hd, hX⟩ => ⟨exactify d, hd.isPMartingale_exactify,
      hX.trans hd.isSupermartingale.successSet_subset_exactify⟩⟩

/-- A class of languages has measure zero in `E` if and only if some p-supermartingale succeeds on
every member of `X ∩ E encBits` [Lutz1992][Lutz1997]. -/
theorem hasMeasureZeroInE_iff_exists_pSupermartingale {X : Set (Set (List Bool))} :
    HasMeasureZeroInE X ↔ ∃ d, IsPSupermartingale d ∧ X ∩ E encBits ⊆ successSet d :=
  hasMeasureZeroInE_iff.trans hasPMeasureZero_iff_exists_pSupermartingale

/-- No cylinder `cylinder z` has p-measure zero. -/
theorem not_hasPMeasureZero_cylinder (z : List Bool) : ¬ HasPMeasureZero (cylinder z) := by
  rw [hasPMeasureZero_iff]
  rintro ⟨d, hd, hsub⟩
  obtain ⟨A, hA, hnot⟩ := hd.isMartingale.isSupermartingale.exists_mem_cylinder_notMem_successSet z
  exact hnot (hsub hA)

/-! ### Biased p-martingale and an uncountable class of p-measure zero -/

/-- Asymmetric exact martingale betting factor `3 / 2` on `false` (word absent) and `1 / 2` on
`true` (word present): `biasedMartingale w = 3 ^ (w.count false) / 2 ^ w.length`. -/
@[expose] noncomputable def biasedMartingale (w : List Bool) : ℝ :=
  (3 : ℝ) ^ w.count false / (2 : ℝ) ^ w.length

/-- `biasedMartingale` is an exact martingale with initial capital `1`. -/
theorem isMartingale_biasedMartingale : IsMartingale biasedMartingale where
  nonneg w := by unfold biasedMartingale; positivity
  average w := by
    simp [biasedMartingale, List.count_append, pow_succ]; ring

/-- `biasedMartingale` is a p-martingale. -/
theorem isPMartingale_biasedMartingale : IsPMartingale biasedMartingale where
  isMartingale := isMartingale_biasedMartingale
  exists_approx := ⟨fun p => 3 ^ p.2.count false * 2 ^ p.1 / 2 ^ p.2.length, by polytime,
    fun r w => by
      have h1 : ((3 ^ w.count false * 2 ^ r / 2 ^ w.length : ℕ) : ℝ) * 2 ^ w.length ≤
          3 ^ w.count false * 2 ^ r := by exact_mod_cast Nat.div_mul_le_self _ _
      have h2 : (3 : ℝ) ^ w.count false * 2 ^ r <
          ((3 ^ w.count false * 2 ^ r / 2 ^ w.length : ℕ) : ℝ) * 2 ^ w.length + 2 ^ w.length := by
        exact_mod_cast Nat.lt_div_mul_add (a := 3 ^ w.count false * 2 ^ r) (by positivity)
      rw [biasedMartingale, abs_le]
      constructor <;> field_simp <;> linarith [pow_pos (by norm_num : (0 : ℝ) < 2) w.length]⟩

/-- The class of languages excluding `stdWord (3 * k)` and `stdWord (3 * k + 1)` for every `k : ℕ`
while placing no restriction on `stdWord (3 * k + 2)`. -/
@[expose] def twoThirdsSparse : Set (Set (List Bool)) :=
  {A | ∀ k : ℕ, stdWord (3 * k) ∉ A ∧ stdWord (3 * k + 1) ∉ A}

/-- `twoThirdsSparse` has p-measure zero, witnessed by `biasedMartingale`. -/
theorem hasPMeasureZero_twoThirdsSparse : HasPMeasureZero twoThirdsSparse := by
  rw [hasPMeasureZero_iff]
  refine ⟨biasedMartingale, isPMartingale_biasedMartingale,
    fun A hA => mem_successSet_iff.mpr fun C => ?_⟩
  classical
  have hpref (n : ℕ) : charPrefix A n = (List.range n).map fun j => decide (stdWord j ∈ A) := by
    simpa using (charPrefix_eq_iff (A := A)
      (l := (List.range n).map fun j => decide (stdWord j ∈ A))).mpr (by simp)
  have hcnt (m : ℕ) : 2 * m ≤ (charPrefix A (3 * m)).count false := by
    rw [hpref]
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [show 3 * (m + 1) = (3 * m + 1) + 1 + 1 by omega, List.range_succ, List.range_succ,
        List.range_succ]
      simp only [List.map_append, List.map_singleton, List.count_append, List.count_singleton,
        (hA m).1, (hA m).2, decide_false, beq_self_eq_true, ↓reduceIte]
      omega
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * C)
  refine ⟨3 * m, (by linarith [one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 8) m] :
    C < (1 + 1 / 8 : ℝ) ^ m).trans_le ?_⟩
  rw [biasedMartingale, length_charPrefix, show (1 + 1 / 8 : ℝ) = 3 ^ 2 / 2 ^ 3 by norm_num,
    div_pow, ← pow_mul, ← pow_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hcnt m)) (by positivity)

/-- `twoThirdsSparse` is uncountable: embedding `ω : ℕ → Bool` on the unconstrained indices
`3 * k + 2` injects Cantor space into `twoThirdsSparse`. -/
theorem not_countable_twoThirdsSparse : ¬ twoThirdsSparse.Countable := by
  let embed (ω : ℕ → Bool) : Set (List Bool) := {x | ∃ k, x = stdWord (3 * k + 2) ∧ ω k = true}
  have hmem (ω : ℕ → Bool) : embed ω ∈ twoThirdsSparse := fun k =>
    ⟨fun ⟨_, hj, _⟩ => by have := stdWord_injective hj; omega,
     fun ⟨_, hj, _⟩ => by have := stdWord_injective hj; omega⟩
  intro hcnt
  obtain ⟨f, hf⟩ := hcnt.exists_eq_range ⟨embed fun _ => false, hmem _⟩
  classical
  obtain ⟨k, hk⟩ : embed (fun k => !decide (stdWord (3 * k + 2) ∈ f k)) ∈ Set.range f :=
    hf ▸ hmem _
  have hmemk := Set.ext_iff.mp hk (stdWord (3 * k + 2))
  simp [embed, stdWord_injective.eq_iff] at hmemk

end Cslib.Complexity.Measure
