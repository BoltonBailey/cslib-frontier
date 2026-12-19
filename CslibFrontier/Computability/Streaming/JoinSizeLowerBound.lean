/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Computability.Streaming.HeavyHittersLowerBound -- shake: keep
public import CslibFrontier.Computability.Streaming.SeedChargedMomentLowerBound -- shake: keep
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Computability.Streaming.GapHammingLowerBound
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space lower bounds for join-size estimation, heavy hitters, and distinct elements

This module proves signature-level and one-pass streaming space lower bounds, with the streaming
bounds stated directly on canonical `Cslib.Streaming.Randomized` algorithms
(`CslibFrontier.Computability.Streaming.Basic`):

1. **Alon–Gibbons–Matias–Szegedy join-size space lower bounds:**
   For tagged equijoin streams `s : List (α ⊕ α)` (matching
   `CslibFrontier.Computability.Streaming.JoinSize`, where `Sum.inl` populates the left relation
   `s.filterMap Sum.getLeft?` and `Sum.inr` populates the right relation
   `s.filterMap Sum.getRight?`):
   * **Asymptotic sanity-bound step (`joinSize_sanity_signature_lower_bound`)**
     (an asymptotic `Ω(min(|α|, M² / B))` lower-bound step toward, not the finite endpoint of,
     [AlonGibbonsMatiasSzegedy1999, Theorem 4.3]): signatures of relations of `M` tuples that
     estimate every join size `≥ B` within relative error `ε < 1 / 3`, except with probability
     `1 / 3`, satisfy `min |α| (M ^ 2 / (4 * max B M)) ≤ 50 * b + 132` (forcing `b ≥ 1` once
     `0 < M`, `532 * max B M ≤ M ^ 2`, and `133 ≤ |α|`). `joinSize_sanity_space_lower_bound` is
     the form for one-pass streaming algorithms. This does not prove the source's finite bound
     `b ≥ (M - √B) ^ 2 / B` throughout `M ≤ B ≤ M ^ 2 / 2`, which remains open in
     `roadmap/models.md`. The proof reduces one-way INDEX
     (`Cslib.Streaming.oneWay_index_lower_bound_exp`): Alice repeats key `i` about `B / M` times
     when her bit `i` is set, Bob repeats one key about `M` times, and a common key keeps every
     join size at least `B`, so that the bit decides between join sizes `J` and at least `2 J`.
   * **Multiplicative approximation lower bound (`joinSize_multiplicative_space_lower_bound`):**
     approximating `joinSize` within any finite multiplicative factor `C ≥ 1`, with no sanity
     bound, on streams of length at most `2 |α|` requires `|α| ≤ 50 * b + 130`, by the same
     reduction without the common key. This is not a theorem of the source.
   * **Precision lower bound on balanced joins (`joinSize_approx_space_lower_bound`,
     `joinSize_inv_sq_space_lower_bound`):** estimating `joinSize` within additive error
     `ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with error at most
     `1 / 3` satisfies `N ≤ 7056 * b + 21312` on `Fin M ⊕ Fin M` whenever `2 * N ≤ M` and
     `9 * ε ^ 2 * N < 1` (`joinSize_approx_space_lower_bound`), and over any finite key type `α`
     with `0 < ε` and `1 / (5 * ε ^ 2) ≤ |α|` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`
     (`joinSize_inv_sq_space_lower_bound`, via
     `Cslib.Streaming.oneWay_gapHamming_lower_bound_one_third`, matching the `O(ε⁻²)` tug-of-war
     sketch in `CslibFrontier.Computability.Streaming.JoinSize`).
  2. **Heavy-hitter lower bounds** (re-exported from
     `CslibFrontier.Computability.Streaming.HeavyHittersLowerBound`, matching [MisraGries1982] in
     `CslibFrontier.Computability.Streaming.MisraGries`):
     `heavyHitters_randomized_space_lower_bound` and
     `heavyHitters_pointQuery_randomized_space_lower_bound`.
  3. **Seed-charged `Ω(log n)` moment lower bounds** (re-exported from
     `CslibFrontier.Computability.Streaming.SeedChargedMomentLowerBound`, adapting
     [AlonMatiasSzegedy1999, Proposition 3.7] and complementing [Woodruff2004]):
     `freqMoment_seedCharged_log_lower_bound` and `distinctElements_seedCharged_log_lower_bound`.

## Scope

* **Signature schemes and insert-only streams:** `joinSize_sanity_signature_lower_bound` is proved
  for randomized one-way `b`-bit signature schemes on length-`M` relations. All streaming lower
  bounds in this module and its re-exported submodules (`HeavyHittersLowerBound`,
  `SeedChargedMomentLowerBound`) are proved on canonical insert-only `Cslib.Streaming.Randomized`
  algorithms over `List α` (without deletions or turnstile updates); turnstile join sketches and
  turnstile heavy-hitter algorithms are outside this module.
* **Tagged equijoin streams (`α ⊕ α`):** Join-size lower bounds follow
  `CslibFrontier.Computability.Streaming.JoinSize`, representing the two relations as
  `s.filterMap Sum.getLeft?` and `s.filterMap Sum.getRight?` on a single tagged stream
  `s : List (α ⊕ α)`.

## Main results

* `Cslib.Streaming.joinSize_sanity_signature_lower_bound`: an asymptotic `Ω(min(|α|, M² / B))`
  lower-bound step on signatures for estimating join sizes `≥ B ≥ M` (after
  [AlonGibbonsMatiasSzegedy1999, Theorem 4.3]; the source's finite `(M - √B)² / B` bound stays
  open), and `Cslib.Streaming.joinSize_sanity_space_lower_bound`, its streaming form.
* `Cslib.Streaming.joinSize_multiplicative_space_lower_bound`: `Ω(|α|)` lower bound for any
  multiplicative join-size approximation without a sanity bound.
* `Cslib.Streaming.joinSize_approx_space_lower_bound`,
  `Cslib.Streaming.joinSize_inv_sq_space_lower_bound`: `Ω(min(|α|, ε⁻²))` precision lower bounds
  for estimating join size within `ε * √(F₂(L) * F₂(R))` via Gap-Hamming Distance
  [AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1].
* `Cslib.Streaming.heavyHitters_randomized_space_lower_bound`,
  `Cslib.Streaming.heavyHitters_pointQuery_randomized_space_lower_bound`: re-exported from
  `HeavyHittersLowerBound`.
* `Cslib.Streaming.freqMoment_seedCharged_log_lower_bound`,
  `Cslib.Streaming.distinctElements_seedCharged_log_lower_bound`: re-exported from
  `SeedChargedMomentLowerBound`.

## References

* [N. Alon, P. B. Gibbons, Y. Matias, and M. Szegedy, *Tracking join and self-join sizes in
  limited storage*][AlonGibbonsMatiasSzegedy1999]
* [N. Alon, Y. Matias, and M. Szegedy, *The space complexity of approximating the frequency
  moments*][AlonMatiasSzegedy1999]
* [T. S. Jayram, R. Kumar, and D. Sivakumar, *The one-way communication complexity of Hamming
  distance*][JayramKumarSivakumar2008]
* [J. Misra and D. Gries, *Finding repeated elements*][MisraGries1982]
* [D. P. Woodruff, *Optimal space lower bounds for all frequency moments*][Woodruff2004]
-/

public section

namespace Cslib.Streaming

open Finset

/-! ### Section 1: AGMS join-size space lower bounds via INDEX -/

/-- If `f p` avoids the event `bad` whenever `p` is good, then `bad` is at most as likely under the
image distribution as failing to be good. -/
private theorem toOuterMeasure_map_le_of_good {P Q : Type*} {ν : PMF P} {f : P → Q}
    {good : P → Prop} {bad : Q → Prop} {δ : ℝ} (h : (ν.toOuterMeasure {p | ¬ good p}).toReal ≤ δ)
    (hgood : ∀ p, good p → ¬ bad (f p)) : ((ν.map f).toOuterMeasure {y | bad y}).toReal ≤ δ := by
  rw [PMF.toOuterMeasure_map_apply]
  exact (Probability.PMF.toOuterMeasure_toReal_mono_on_support ν
    fun p _ hp hg => hgood p hg hp).trans h

/-- `oneWay_index_lower_bound_exp` for public-coin protocols with error at most `1 / 3` on every
input, in linear form. -/
private theorem oneWay_index_lower_bound_one_third {r b : ℕ}
    (ν : PMF ((BitString r → BitString b) × (BitString b → Fin r → Bool)))
    (hν : ∀ x i, (ν.toOuterMeasure {p | p.2 (p.1 x) i ≠ x i}).toReal ≤ 1 / 3) :
    r ≤ 50 * b + 130 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨p, -, hp⟩ := Probability.PMF.exists_mem_support_toOuterMeasure_le ν
    (Probability.PMF.uniformOfFintype (BitString r × Fin r))
    (fun p y => p.2 (p.1 y.1) y.2 ≠ y.1 y.2) fun y _ => hν y.1 y.2
  have hcount : #{y : BitString r × Fin r | p.2 (p.1 y.1) y.2 ≠ y.1 y.2} =
      ∑ x : BitString r, hammingDist x (p.2 (p.1 x)) := by
    simp only [Finset.card_filter, Fintype.sum_prod_type, hammingDist, ne_comm]
  have hsum : (∑ x : BitString r, (hammingDist x (p.2 (p.1 x)) : ℝ)) ≤
      (1 / 2 - 2 * (1 / 12)) * r * 2 ^ r := by
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_le_iff₀ (by positivity)] at hp
    simp only [Set.mem_ofPred_eq, hcount, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hp
    cast_linarith
  have h := oneWay_index_lower_bound_exp (by norm_num) (by norm_num) p.1 p.2 hsum
  have hlog : (r : ℝ) / 72 ≤ b * Real.log 2 + Real.log 6 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by norm_num),
      Real.le_log_iff_exp_le (by positivity)]
    rw [show 2 * (1 / 12 : ℝ) ^ 2 * r = r / 72 by ring] at h
    linarith
  have h6 : 5 * Real.log 6 ≤ 9 := by
    rw [← Nat.cast_ofNat (n := 5), ← Real.log_pow, Real.log_le_iff_le_exp (by norm_num),
      ← mul_one (9 : ℝ), ← Nat.cast_ofNat (n := 9), Real.exp_natCast_mul]
    calc ((6 : ℝ) ^ 5) ≤ 2.718 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) 9
  have hreal : (r : ℝ) ≤ 50 * b + 130 := by
    nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) b]
  exact_mod_cast hreal

/-- The left relation of the INDEX reduction: the items `w`, then key `e i` with multiplicity `q`
for each `i` with `x i = true`. -/
private def indexRelation {α : Type*} {r : ℕ} (w : List α) (e : Fin r ↪ α) (q : ℕ)
    (x : BitString r) : List α :=
  w ++ (List.finRange r).flatMap fun i => List.replicate (if x i then q else 0) (e i)

private theorem length_indexRelation_le {α : Type*} {r : ℕ} (w : List α) (e : Fin r ↪ α) (q : ℕ)
    (x : BitString r) : (indexRelation w e q x).length ≤ w.length + r * q := by
  simp only [indexRelation, List.length_append, List.length_flatMap, List.length_replicate,
    ← Fin.sum_univ_def]
  gcongr
  exact (Finset.sum_le_card_nsmul _ _ q fun i _ => by split <;> omega).trans (by simp)

/-- Joining with `t` copies of key `e i` reads the bit `x i` off the join size: it adds `t * q` to
the join of the common items `w` exactly when `x i = true`. Items `z` outside `w` and `e` only pad
the left relation. -/
private theorem joinSize_indexRelation {α : Type*} [DecidableEq α] {r : ℕ} {w z : List α}
    {e : Fin r ↪ α} (hw : ∀ i, e i ∉ w) (hzw : ∀ a ∈ z, a ∉ w) (hze : ∀ i, e i ∉ z) (q t : ℕ)
    (x : BitString r) (i : Fin r) :
    joinSize (indexRelation w e q x ++ z) (w ++ List.replicate t (e i)) =
      joinSize w w + if x i then t * q else 0 := by
  have hcount (a : α) : (indexRelation w e q x ++ z).count a =
      w.count a + (∑ j, if x j ∧ e j = a then q else 0) + z.count a := by
    simp only [indexRelation, List.count_append, List.count_flatMap, ← Fin.sum_univ_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hx : x j <;> by_cases h : e j = a <;> simp [hx, h, List.count_replicate]
  have hwc : ∀ a ∈ w, (indexRelation w e q x ++ z).count a = w.count a := fun a ha => by
    have hne (j) : e j ≠ a := fun h => hw j (h ▸ ha)
    simp [hcount, List.count_eq_zero.2 fun h => hzw a h ha, hne]
  have hec : (indexRelation w e q x ++ z).count (e i) = if x i then q else 0 := by
    simp [hcount, List.count_eq_zero.2 (hw i), List.count_eq_zero.2 (hze i),
      e.injective.eq_iff, and_comm (a := x _ = true), ite_and]
  rw [joinSize_comm, joinSize_eq_sum_map_count, List.map_append, List.sum_append,
    List.map_congr_left hwc, ← joinSize_eq_sum_map_count, List.map_replicate, hec,
    List.sum_replicate, smul_eq_mul, mul_ite, mul_zero]

/-- Sizes for the INDEX reduction with sanity bound `D` on relations of `M` tuples: `s` copies of a
common key on both sides, `t` copies of Bob's key and multiplicity `q` for each of Alice's `r`
keys. -/
private theorem exists_indexRelation_sizes {M D r : ℕ} (hMD : M ≤ D) (hD : 532 * D ≤ M ^ 2)
    (hM : 0 < M) (hr : r * (4 * D) ≤ M ^ 2) :
    ∃ s t q, D ≤ s ^ 2 ∧ s + t = M ∧ s + r * q ≤ M ∧ s ^ 2 ≤ t * q := by
  have hM532 : 532 ≤ M := by nlinarith
  obtain ⟨a, ha, haD, hDa⟩ : ∃ a, 23 ≤ a ∧ a ^ 2 ≤ D ∧ D ≤ (a + 1) ^ 2 :=
    ⟨Nat.sqrt D, Nat.le_sqrt.2 (by omega), Nat.sqrt_le' D, (Nat.lt_succ_sqrt' D).le⟩
  have hsD : 10 * (a + 1) ^ 2 ≤ 11 * D := by nlinarith
  have hsM : 20 * (a + 1) ≤ M := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    rw [mul_pow]
    omega
  obtain ⟨t, ht⟩ : ∃ t, a + 1 + t = M := ⟨M - (a + 1), by omega⟩
  refine ⟨a + 1, t, (a + 1) ^ 2 / t + 1, hDa, ht, ?_, (Nat.lt_mul_div_succ _ (by omega)).le⟩
  have hdiv := Nat.div_mul_le_self ((a + 1) ^ 2) t
  set c := (a + 1) ^ 2 / t
  have hr4 : 4 * r ≤ M := by
    refine Nat.le_of_mul_le_mul_right ?_ hM
    nlinarith [Nat.mul_le_mul_left r hMD]
  have hrc : 38 * (r * c) ≤ 11 * M := by
    refine Nat.le_of_mul_le_mul_right ?_ hM
    calc 38 * (r * c) * M = 2 * (r * c) * (19 * M) := by ring
      _ ≤ 2 * (r * c) * (20 * t) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * r * (10 * (c * t)) := by ring
      _ ≤ 4 * r * (11 * D) := Nat.mul_le_mul_left _ (by omega)
      _ = 11 * (r * (4 * D)) := by ring
      _ ≤ 11 * M * M := by nlinarith
  rw [mul_add, mul_one]
  omega

/-- **Asymptotic `Ω(min(|α|, M² / B))` sanity-bound lower-bound step on signatures for join-size
estimation** (an asymptotic step toward, not the finite endpoint of,
[AlonGibbonsMatiasSzegedy1999, Theorem 4.3]): if a randomized scheme `ν` assigns `b`-bit strings
to relations so that, for all relations `u` and `v` of `M` tuples with `B ≤ joinSize u v`, the
string of `u` together with `v` gives an estimate of `joinSize u v` within relative error
`ε < 1 / 3`, except with probability `1 / 3`, then
`min |α| (M ^ 2 / (4 * max B M)) ≤ 50 * b + 132`. No accuracy is asked below the sanity bound `B`,
and the bound forces `b ≥ 1` once `0 < M`, `532 * max B M ≤ M ^ 2`, and `133 ≤ |α|`.

This step captures the growing `M ^ 2 / B` scale (via one-way INDEX rather than the source's
set-system proof) and leaves open the source's finite bound `b ≥ (M - √B) ^ 2 / B` throughout
`M ≤ B ≤ M ^ 2 / 2` (for example, at `M = 1000`, `B = 10000`, Theorem 4.3 gives `81` bits while
this bound is consistent with `b = 0`). The source compresses both relations, `D (Φ u) (Φ v)`,
with `1%` relative error and `99%` probability over an unrestricted key domain, which is the
special case `p.2 m v = D m (Φ v)`; `|α|` enters here because the key type is fixed. -/
theorem joinSize_sanity_signature_lower_bound {α : Type*} [Fintype α] [DecidableEq α]
    {M B b : ℕ} {ε : ℝ} (hε : ε < 1 / 3)
    (ν : PMF ((List α → BitString b) × (BitString b → List α → ℝ)))
    (hν : ∀ u v : List α, u.length = M → v.length = M → B ≤ joinSize u v →
      (ν.toOuterMeasure {p | ¬ |p.2 (p.1 u) v - joinSize u v| ≤ ε * joinSize u v}).toReal ≤
        1 / 3) :
    min (Fintype.card α) (M ^ 2 / (4 * max B M)) ≤ 50 * b + 132 := by
  by_contra! hlt
  obtain ⟨hα, hM⟩ := lt_min_iff.1 hlt
  set D := max B M
  set r := min (Fintype.card α) (M ^ 2 / (4 * D)) - 2
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at hM
  have hD0 : 0 < 4 * D := by have := le_max_right B M; omega
  -- `s` copies of a common key lift every join size to `s ^ 2 ≥ B`
  obtain ⟨s, t, q, hDs, hst, hrq, hqt⟩ := exists_indexRelation_sizes (r := r) (le_max_right B M)
    (by have := (Nat.le_div_iff_mul_le hD0).1 (show 133 ≤ M ^ 2 / (4 * D) by omega); omega) hM0
    ((Nat.le_div_iff_mul_le hD0).1 (by omega))
  let k : Fin (r + 2) ↪ α :=
    (Fin.castLEEmb (by omega)).trans (Fintype.equivFin α).symm.toEmbedding
  let e : Fin r ↪ α := (Fin.castAddEmb 2).trans k
  let w := List.replicate s (k (Fin.natAdd r 0))
  let u (x : BitString r) := indexRelation w e q x ++
    List.replicate (M - (indexRelation w e q x).length) (k (Fin.natAdd r 1))
  let v (i : Fin r) := w ++ List.replicate t (e i)
  have hu (x) : (u x).length = M := by
    have := length_indexRelation_le w e q x
    rw [show w.length = s from List.length_replicate] at this
    simp only [u, List.length_append, List.length_replicate]
    omega
  have hjoin (x i) : joinSize (u x) (v i) = s ^ 2 + if x i then t * q else 0 := by
    rw [joinSize_indexRelation, joinSize_eq_sum_map_count]
    · simp [w, sq]
    · exact fun j h => absurd (congrArg Fin.val (k.injective (List.eq_of_mem_replicate h)))
        (by simp; omega)
    · intro a hz hw
      rw [List.eq_of_mem_replicate hz] at hw
      exact absurd (congrArg Fin.val (k.injective (List.eq_of_mem_replicate hw))) (by simp)
    · exact fun j h => absurd (congrArg Fin.val (k.injective (List.eq_of_mem_replicate h)))
        (by simp; omega)
  have hs : (0 : ℝ) < (s : ℝ) ^ 2 := by exact_mod_cast (by omega : 0 < s ^ 2)
  have h := oneWay_index_lower_bound_one_third
    (ν.map fun p => (fun x => p.1 (u x),
      fun m i => decide ((4 / 3 : ℝ) * s ^ 2 ≤ p.2 m (v i)))) fun x i => by
    refine toOuterMeasure_map_le_of_good
      (hν (u x) (v i) (hu x) (by simp [v, w, hst]) (by rw [hjoin]; omega))
      fun p hgood => not_not.2 ?_
    rw [hjoin, abs_le] at hgood
    cases hx : x i
    · simp only [hx, Bool.false_eq_true, ite_false, add_zero] at hgood
      push_cast at hgood
      exact decide_eq_false (by nlinarith)
    · simp only [hx, ite_true] at hgood
      have hqt' : (s : ℝ) ^ 2 ≤ t * q := by exact_mod_cast hqt
      push_cast at hgood
      exact decide_eq_true (by nlinarith)
  omega

open scoped Classical in
/-- Package a one-pass streaming algorithm `A` with `b` bits of memory on streams of length at most
`m` as a one-way protocol: send the state after the first stream, continue on the second. -/
private noncomputable def streamingToOneWay {σ α β : Type*} (m b : ℕ) (A : Algorithm σ α β) :
    (List α → BitString b) × (BitString b → List α → β) :=
  if hA : A.SpaceLE m b then
    haveI : Nonempty σ := ⟨A.init⟩
    (fun u => Classical.choose hA (A.state u), fun msg v =>
      A.output (A.stateFrom (Function.invFunOn (Classical.choose hA) (A.reachable m) msg) v))
  else
    (fun _ _ => false, fun _ _ => A.output A.init)

private theorem streamingToOneWay_run {σ α β : Type*} {m b : ℕ} {A : Algorithm σ α β}
    (hA : A.SpaceLE m b) {u : List α} (hu : u.length ≤ m) (v : List α) :
    (streamingToOneWay m b A).2 ((streamingToOneWay m b A).1 u) v = A.run (u ++ v) := by
  have : Nonempty σ := ⟨A.init⟩
  simp only [streamingToOneWay, dite_eq_left hA]
  rw [(Classical.choose_spec hA).leftInvOn_invFunOn (A.state_mem_reachable hu), Algorithm.run,
    Algorithm.state_append]

/-- A streaming algorithm on tagged streams that solves a problem `R` about the two relations gives
a randomized one-way protocol for `R`, where Alice holds the left relation and Bob the right one. -/
private theorem exists_oneWay_of_streaming {σ α β : Type*} {m n b : ℕ} {δ : ℝ}
    {R : List α → List α → β → Prop} (μ : Randomized σ (α ⊕ α) β)
    (hsolves : μ.Solves δ
      (fun s ans => R (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) ans) n)
    (hspace : μ.SpaceLE m b) :
    ∃ ν : PMF ((List α → BitString b) × (BitString b → List α → β)),
      ∀ u v, u.length ≤ m → u.length + v.length ≤ n →
        (ν.toOuterMeasure {p | ¬ R u v (p.2 (p.1 u) v)}).toReal ≤ δ := by
  refine ⟨μ.map fun A => ((streamingToOneWay m b A).1 ∘ List.map Sum.inl,
    fun msg v => (streamingToOneWay m b A).2 msg (v.map Sum.inr)), fun u v hu huv => ?_⟩
  refine le_trans ?_ (hsolves (u.map Sum.inl ++ v.map Sum.inr) (by simpa using huv))
  rw [PMF.toOuterMeasure_map_apply, Randomized.errorProb]
  refine Probability.PMF.toOuterMeasure_toReal_mono_on_support _ fun A hA hbad => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply] at hbad
  rw [streamingToOneWay_run (hspace A hA) (by simpa using hu)] at hbad
  simpa [List.filterMap_append, List.filterMap_map, Function.comp_def] using hbad

/-- **Asymptotic `Ω(min(|α|, M² / B))` sanity-bound space lower-bound step for join-size
estimation**: the one-pass streaming form of `joinSize_sanity_signature_lower_bound` (an
asymptotic step toward, not the finite endpoint of, [AlonGibbonsMatiasSzegedy1999, Theorem 4.3]).
A randomized one-pass streaming algorithm over tagged equijoin streams `α ⊕ α` that, on streams of
length at most `2 * M` whose join size is at least `B`, estimates `joinSize` within relative error
`ε < 1 / 3`, except with probability `1 / 3`, and uses at most `b` bits of memory on streams of
length at most `M` satisfies `min |α| (M ^ 2 / (4 * max B M)) ≤ 50 * b + 132`. -/
theorem joinSize_sanity_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {M B b : ℕ} {ε : ℝ} (hε : ε < 1 / 3) (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      B ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) →
        |ans - joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?)| ≤
          ε * joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?)) (2 * M))
    (hspace : μ.SpaceLE M b) :
    min (Fintype.card α) (M ^ 2 / (4 * max B M)) ≤ 50 * b + 132 := by
  obtain ⟨ν, hν⟩ := exists_oneWay_of_streaming
    (R := fun u v ans => B ≤ joinSize u v → |ans - (joinSize u v : ℝ)| ≤ ε * joinSize u v)
    μ hsolves hspace
  refine joinSize_sanity_signature_lower_bound (B := B) hε ν fun u v hu hv hB => ?_
  simpa only [hB, true_imp_iff] using hν u v hu.le (by omega)

/-- **Multiplicative approximation of join sizes needs linear space**: any randomized one-pass
streaming algorithm over `α ⊕ α` that approximates `joinSize` within a finite multiplicative factor
`C ≥ 1` (`joinSize / C ≤ ans ≤ C * joinSize`) with error at most `1 / 3` on streams of length at
most `2 * |α|` and uses at most `b` bits of memory on streams of length at most `|α|` satisfies
`|α| ≤ 50 * b + 130`. Without a sanity bound such an algorithm must recognize empty joins, so
the bound holds for every `C ≥ 1`. This is not stated in [AlonGibbonsMatiasSzegedy1999]; it follows
from the same INDEX reduction as `joinSize_sanity_signature_lower_bound`, without the common
key. -/
theorem joinSize_multiplicative_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {b : ℕ} {C : ℝ} (hC : 1 ≤ C) (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ) / C ≤ ans ∧
      ans ≤ C * (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ))
      (2 * Fintype.card α))
    (hspace : μ.SpaceLE (Fintype.card α) b) :
    Fintype.card α ≤ 50 * b + 130 := by
  obtain ⟨ν, hν⟩ := exists_oneWay_of_streaming
    (R := fun u v ans => (joinSize u v : ℝ) / C ≤ ans ∧ ans ≤ C * joinSize u v) μ hsolves hspace
  let e : Fin (Fintype.card α) ↪ α := (Fintype.equivFin α).symm.toEmbedding
  refine oneWay_index_lower_bound_one_third
    (ν.map fun p => (fun x => p.1 (indexRelation [] e 1 x),
      fun m i => decide (1 / C ≤ p.2 m [e i]))) fun x i => ?_
  have hu := length_indexRelation_le [] e 1 x
  have hjoin : joinSize (indexRelation [] e 1 x) [e i] = if x i then 1 else 0 := by
    simpa [joinSize] using joinSize_indexRelation (w := []) (z := []) (e := e) (by simp) (by simp)
      (by simp) 1 1 x i
  have hpos : 0 < 1 / C := by positivity
  refine toOuterMeasure_map_le_of_good
    (hν (indexRelation [] e 1 x) [e i] (by simpa using hu) (by
      have := i.pos
      simp only [List.length_nil, List.length_singleton] at hu ⊢
      omega)) fun p hgood => not_not.2 ?_
  rw [hjoin] at hgood
  cases hx : x i
  · simp only [hx, Bool.false_eq_true, ite_false, Nat.cast_zero, mul_zero] at hgood
    exact decide_eq_false (by linarith)
  · simp only [hx, ite_true, Nat.cast_one] at hgood
    exact decide_eq_true hgood.1

/-! ### Section 2: Precision lower bounds via Gap-Hamming Distance -/

private theorem freqMoment_two_graphStream_map {N M : ℕ} (e : Fin N × Bool ↪ Fin M)
    (u : BitString N) :
    freqMoment 2 ((graphStream u).map e) = N := by
  rw [freqMoment_map e.injective, freqMoment]
  have hT : (graphStream u).toFinset =
      (Finset.univ : Finset (Fin N)).image fun i => (i, u i) := by
    ext ⟨i, b⟩
    simp [mem_graphStream, eq_comm]
  have hinj : Function.Injective fun i : Fin N => (i, u i) :=
    fun _ _ h => (Prod.ext_iff.mp h).1
  have hterm (i : Fin N) : (graphStream u).count (i, u i) ^ 2 = 1 := by
    simp [count_graphStream]
  rw [hT, Finset.sum_image fun _ _ _ _ h => hinj h]
  simp [hterm]

private theorem joinSize_graphStream_map {N M : ℕ} (e : Fin N × Bool ↪ Fin M)
    (u v : BitString N) :
    joinSize ((graphStream u).map e) ((graphStream v).map e) = N - hammingDist u v := by
  have hsub : ((graphStream u).map e).toFinset ⊆
      (Finset.univ : Finset (Fin N × Bool)).image e := by
    intro a ha
    rw [List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨p, _, rfl⟩
    exact Finset.mem_image_of_mem e (Finset.mem_univ p)
  rw [joinSize_eq_sum_of_subset hsub, Finset.sum_image fun _ _ _ _ h => e.injective h]
  have hterm (p : Fin N × Bool) :
      ((graphStream u).map e).count (e p) * ((graphStream v).map e).count (e p) =
        if u p.1 = p.2 ∧ v p.1 = p.2 then 1 else 0 := by
    rw [List.count_map_of_injective _ _ e.injective, List.count_map_of_injective _ _ e.injective,
      count_graphStream, count_graphStream]
    by_cases hu : u p.1 = p.2 <;> by_cases hv : v p.1 = p.2 <;> simp [hu, hv]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hcoord (i : Fin N) :
      (∑ c : Bool, if u i = c ∧ v i = c then (1 : ℕ) else 0) = if u i = v i then 1 else 0 := by
    cases hu : u i <;> cases hv : v i <;> simp
  simp_rw [hcoord, Finset.sum_boole, Nat.cast_id]
  have hcard := card_filter_eq_add_hammingDist u v
  rw [Fintype.card_fin] at hcard
  omega

private theorem solvesOneWayGapHamming_of_joinSize_approx {σ : Type*} {M N b : ℕ} {ε : ℝ}
    (hNpos : 0 < N) (hMN : 2 * N ≤ M) (hN : 9 * ε ^ 2 * (N : ℝ) < 1)
    (μ : Randomized σ (Fin M ⊕ Fin M) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (2 * N))
    (hspace : μ.SpaceLE N b) :
    ∃ ν : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)),
      SolvesOneWayGapHamming ν (Real.sqrt N) (1 / 3) := by
  obtain ⟨ν, hν⟩ := exists_oneWay_of_streaming
    (R := fun u v ans => |ans - (joinSize u v : ℝ)| ≤
      ε * Real.sqrt ((freqMoment 2 u : ℝ) * (freqMoment 2 v : ℝ))) μ hsolves hspace
  let e : Fin N × Bool ↪ Fin M := pairBoolEmbedding hMN
  let enc : BitString N → List (Fin M) := fun u => (graphStream u).map e
  have hlen (u : BitString N) : (enc u).length = N := by simp [enc, length_graphStream]
  let accept : ℝ → Bool := fun ans => decide ((N : ℝ) / 2 ≤ ans)
  have hεN_lt : ε * (N : ℝ) < Real.sqrt N := by
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hsq : (ε * (N : ℝ)) ^ 2 < (Real.sqrt N) ^ 2 := by
      rw [Real.sq_sqrt hNR.le, mul_pow]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg N) hsq
  have hprob_le (u v : BitString N) (target : Bool)
      (htarget : ∀ ans : ℝ, |ans - ((N : ℝ) - (hammingDist u v : ℝ))| ≤ ε * (N : ℝ) →
        accept ans = target) :
      ((ν.map fun p => (p.1 ∘ enc, fun m v => accept (p.2 m (enc v)))).toOuterMeasure
        {p | p.2 (p.1 u) v ≠ target}).toReal ≤ 1 / 3 := by
    refine toOuterMeasure_map_le_of_good
      (hν (enc u) (enc v) (hlen u).le (by rw [hlen, hlen, two_mul])) fun p hgood => not_not.2 ?_
    have hd_le : hammingDist u v ≤ N := by
      simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := u) (y := v)
    rw [joinSize_graphStream_map, freqMoment_two_graphStream_map, freqMoment_two_graphStream_map,
      Nat.cast_sub hd_le, Real.sqrt_mul_self (Nat.cast_nonneg N)] at hgood
    exact htarget _ hgood
  refine ⟨_, fun u v hle => hprob_le u v true fun ans hans => ?_,
    fun u v hge => hprob_le u v false fun ans hans => ?_⟩
  · have h := (abs_le.mp hans).1
    simp only [accept, decide_eq_true_eq]
    linarith
  · have h := (abs_le.mp hans).2
    simp only [accept, decide_eq_false_iff_not, not_le]
    linarith

/-- **AGMS precision lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1]:
any randomized one-pass streaming algorithm over `Fin M ⊕ Fin M` that estimates `joinSize` within
additive error `ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with
error at most `1 / 3` on streams of length at most `2 * N` (`2 * N ≤ M`, `9 * ε ^ 2 * N < 1`) and
uses at most `b` bits of memory on streams of length at most `N` satisfies
`N ≤ 7056 * b + 21312`. See `joinSize_inv_sq_space_lower_bound` for the general finite-key
`1 / (10 * ε ^ 2) ≤ 7056 * b + 21313` corollary whenever `0 < ε` and `1 / (5 * ε ^ 2) ≤ |α|`
(matching the `O(ε⁻²)` tug-of-war join sketch of
`CslibFrontier.Computability.Streaming.JoinSize`). -/
theorem joinSize_approx_space_lower_bound {σ : Type*} {M N b : ℕ} {ε : ℝ}
    (hMN : 2 * N ≤ M) (hN : 9 * ε ^ 2 * (N : ℝ) < 1)
    (μ : Randomized σ (Fin M ⊕ Fin M) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (2 * N))
    (hspace : μ.SpaceLE N b) :
    N ≤ 7056 * b + 21312 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact Nat.zero_le _
  obtain ⟨ν, hν⟩ := solvesOneWayGapHamming_of_joinSize_approx hNpos hMN hN μ hsolves hspace
  exact oneWay_gapHamming_lower_bound_one_third ν hν

private theorem joinSize_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u v : List α) :
    joinSize (u.map f) (v.map f) = joinSize u v := by
  have hT : (u.map f).toFinset = u.toFinset.image f := Finset.ext fun _ => by simp
  rw [joinSize, hT, Finset.sum_image fun _ _ _ _ h => hf h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.count_map_of_injective _ _ hf, List.count_map_of_injective _ _ hf]

/-- **Precision `Ω(ε⁻²)` space lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1]:
over any finite key type `α` with `1 / (5 * ε ^ 2) ≤ |α|` (`0 < ε`), any one-pass randomized
streaming algorithm over `α ⊕ α` that estimates `joinSize` within additive error
`ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with error at most
`1 / 3` on streams of length at most `|α|` and uses at most `b` bits of memory on streams of length
at most `|α| / 2` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`. -/
theorem joinSize_inv_sq_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {b : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hα : 1 / (5 * ε ^ 2) ≤ (Fintype.card α : ℝ))
    (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ)))
      (Fintype.card α))
    (hspace : μ.SpaceLE (Fintype.card α / 2) b) :
    1 / (10 * ε ^ 2) ≤ 7056 * (b : ℝ) + 21313 := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let eSum : Fin (Fintype.card α) ⊕ Fin (Fintype.card α) → α ⊕ α := Sum.map e e
  have hL (s : List (Fin (Fintype.card α) ⊕ Fin (Fintype.card α))) :
      (s.map eSum).filterMap Sum.getLeft? = (s.filterMap Sum.getLeft?).map e := by
    induction s with
    | nil => rfl
    | cons x xs ih => rcases x with a | a <;> [exact congrArg (e a :: ·) ih; exact ih]
  have hR (s : List (Fin (Fintype.card α) ⊕ Fin (Fintype.card α))) :
      (s.map eSum).filterMap Sum.getRight? = (s.filterMap Sum.getRight?).map e := by
    induction s with
    | nil => rfl
    | cons x xs ih => rcases x with a | a <;> [exact ih; exact congrArg (e a :: ·) ih]
  let μ' : Randomized σ (Fin (Fintype.card α) ⊕ Fin (Fintype.card α)) ℝ :=
    μ.map fun A => A.reduce [] eSum id
  have hμ' : μ'.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ)))
      (Fintype.card α) := by
    intro s hs
    have hmap := Randomized.errorProb_map_reduce_le μ [] eSum id s
      (R := fun t ans =>
        |ans - (joinSize (t.filterMap Sum.getLeft?) (t.filterMap Sum.getRight?) : ℝ)| ≤
          ε * Real.sqrt ((freqMoment 2 (t.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (t.filterMap Sum.getRight?) : ℝ)))
      (R' := fun t ans =>
        |ans - (joinSize (t.filterMap Sum.getLeft?) (t.filterMap Sum.getRight?) : ℝ)| ≤
          ε * Real.sqrt ((freqMoment 2 (t.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (t.filterMap Sum.getRight?) : ℝ)))
      (fun ans ht => by
        simpa only [List.nil_append, id, hL s, hR s, joinSize_map e.injective,
          freqMoment_map e.injective] using ht)
    exact hmap.trans (hsolves (s.map eSum) (by simpa [List.length_map] using hs))
  have hspace' : μ'.SpaceLE (Fintype.card α / 2) b :=
    Randomized.SpaceLE.map_reduce [] (by simpa only [List.length_nil, Nat.zero_add] using hspace)
      eSum id
  have h := inv_sq_le_of_floor_bound hε0 hα fun N h2NM hNε =>
    joinSize_approx_space_lower_bound h2NM hNε μ'
      (hμ'.mono le_rfl h2NM) (hspace'.mono (by omega))
  cast_linarith [h]

end Cslib.Streaming
